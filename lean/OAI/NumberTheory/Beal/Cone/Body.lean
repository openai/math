module
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Family

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Bodies (finite families of placed tensors modulo mutual simulation).
We consider families that can be dropped by local integral maps, i.e.,
can produce constant one. -/
structure Body (L : PriceModel) (X : Type) where
  lower : Set (Fam L.K X)
  principal : ∃ t : Fam L.K X, lower = {s | t.Sim L.int s}
  init : Fam.unit _ _ ∈ lower

namespace Body
variable {L : PriceModel} {X Y Z : Type}
variable {b c d : Body L X} {t u : Fam L.K X}

/-- `b` is represented by `t`. -/
def Gen (b : Body L X) (t : Fam L.K X) := b.lower = {s | t.Sim L.int s}

def out (b : Body L X) : Fam L.K X := b.principal.choose

theorem out_gen (b : Body L X) : b.Gen b.out := b.principal.choose_spec

theorem lower_injective : Function.Injective (lower (L := L) (X := X)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl

instance : PartialOrder (Body L X) := PartialOrder.lift lower lower_injective

theorem Gen.mem (h : b.Gen t) : t ∈ b.lower := by rw [h]; exact Fam.sim_refl _

theorem Gen.sim (h : b.Gen t) (hu : u ∈ b.lower) : t.Sim L.int u := by
  rw [h] at hu
  exact hu

theorem Gen.init (h : b.Gen t) : t.Init L.int := h.sim b.init

theorem Gen.le_iff (h : b.Gen t) (k : c.Gen u) :
    b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  refine ⟨fun hle => k.sim (hle h.mem), fun hs => ?_⟩
  rw [h,k]
  exact fun _ hv => hs.trans hv

theorem Gen.eq_iff (h : b.Gen t) (k : c.Gen u) :
    b = c ↔ t.Sim L.int u ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, and_comm]

theorem Gen.unique (h : b.Gen t) (k : c.Gen t) : b = c :=
  lower_injective (Eq.trans h (Eq.symm k))

theorem Gen.change (h : b.Gen t) (hs : t.Sim L.int u) (hr : u.Sim L.int t) : b.Gen u := by
  rw [Gen,h]
  exact Set.ext fun _ => ⟨fun hv => hr.trans hv, fun hv => hs.trans hv⟩

theorem Gen.reindex (h : b.Gen t) (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : b.Gen u :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2

def ofFam (L : PriceModel) (t : Fam L.K X) (h : t.Init L.int) : Body L X :=
  ⟨_, ⟨t,rfl⟩, h⟩

theorem ofFam_gen (h : t.Init L.int) : (ofFam L t h).Gen t := rfl

instance : Zero (Body L X) := ⟨ofFam L _ Fam.init_unit⟩

theorem zero_gen : (0 : Body L X).Gen (Fam.unit _ _) := rfl

@[simp] theorem nonneg (b : Body L X) : 0 ≤ b :=
  (zero_gen.le_iff b.out_gen).mpr b.out_gen.init

instance : Add (Body L X) :=
  ⟨fun b c => ofFam L _ (b.out_gen.init.tmul c.out_gen.init)⟩

theorem Gen.add (h : b.Gen t) (k : c.Gen u) : (b + c).Gen (t.tmul u) :=
  (show (b + c).Gen (b.out.tmul c.out) from rfl).change
    ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))

instance : AddCommMonoid (Body L X) where
  zero_add b := by
    refine (zero_gen.add b.out_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.uniqueProd _ _)
    · intro a i j; exact and_iff_right trivial
    · exact fun _ _ => one_mul _
  add_zero b := by
    refine (b.out_gen.add zero_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.prodUnique _ _)
    · intro a i j; exact and_iff_left trivial
    · exact fun _ _ => mul_one _
  add_assoc b c d :=
    (((b.out_gen.add c.out_gen).add d.out_gen).eq_iff
      (b.out_gen.add (c.out_gen.add d.out_gen))).mpr <|
      Fam.sim_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc) (fun _ _ => mul_assoc ..)
  add_comm b c :=
    ((b.out_gen.add c.out_gen).eq_iff (c.out_gen.add b.out_gen)).mpr <|
      Fam.sim_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ _ => mul_comm ..)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Body L X) where
  add_le_add_left b c h d :=
    ((b.out_gen.add d.out_gen).le_iff (c.out_gen.add d.out_gen)).mpr
      (((b.out_gen.le_iff c.out_gen).mp h).tmul (Fam.sim_refl d.out))

theorem le_add (b c : Body L X) : b ≤ b + c := le_add_of_nonneg_right c.nonneg

/-- Pull back along an assignment map. -/
def comap (b : Body L X) (f : Y → X) : Body L Y := ofFam L _ (b.out_gen.init.comap f)

theorem Gen.comap (h : b.Gen t) (f : Y → X) : (b.comap f).Gen (t.comap f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).comap f) ((h.sim b.out_gen.mem).comap f)

theorem comap_mono (h : b ≤ c) (f : Y → X) : b.comap f ≤ c.comap f :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).comap f)

@[simp] theorem comap_zero (f : Y → X) : (0 : Body L X).comap f = 0 :=
  (zero_gen.comap f).unique zero_gen

@[simp] theorem comap_add (b c : Body L X) (f : Y → X) :
    (b+c).comap f = b.comap f + c.comap f :=
  ((b.out_gen.add c.out_gen).comap f).unique
    ((b.out_gen.comap f).add (c.out_gen.comap f))

@[simp] theorem comap_id (b : Body L X) : b.comap id = b :=
  (b.out_gen.comap id).unique b.out_gen

@[simp] theorem comap_comap (b : Body L X) (f : Y → X) (g : Z → Y) :
    (b.comap f).comap g = b.comap (f ∘ g) :=
  ((b.out_gen.comap f).comap g).unique (b.out_gen.comap (f ∘ g))

/-- Change sites. -/
def map (b : Body L X) (f : Plane → Plane) : Body L X := ofFam L _ (b.out_gen.init.map f)

theorem Gen.map (h : b.Gen t) (f : Plane → Plane) : (b.map f).Gen (t.map f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)

theorem map_mono (h : b ≤ c) (f : Plane → Plane) : b.map f ≤ c.map f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).map f)

@[simp] theorem zero_map (f : Plane → Plane) : (0 : Body L X).map f = 0 := by
  apply ((zero_gen.map f).eq_iff zero_gen).mpr
  exact Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩)
    (fun _ _ => rfl)

@[simp] theorem add_map (b c : Body L X) (f : Plane → Plane) :
    (b+c).map f = b.map f + c.map f := by
  apply ((b.out_gen.add c.out_gen).map f).unique
  dsimp only [Fam.map,Fam.tmul]
  rw [Layout.map_prod]
  exact (b.out_gen.map f).add (c.out_gen.map f)

@[simp] theorem map_id (b : Body L X) : b.map id = b := by
  apply (b.out_gen.map id).unique
  unfold Fam.map
  rw [Layout.map_id]
  exact b.out_gen

@[simp] theorem map_map (b : Body L X) (f g : Plane → Plane) :
    (b.map f).map g = b.map (g ∘ f) := by
  apply ((b.out_gen.map f).map g).unique
  dsimp only [Fam.map]
  rw [← Layout.map_comp]
  exact b.out_gen.map (g ∘ f)

@[simp] theorem comap_map (b : Body L X) (f : Plane → Plane) (g : Y → X) :
    (b.map f).comap g = (b.comap g).map f :=
  ((b.out_gen.map f).comap g).unique ((b.out_gen.comap g).map f)

/-- Translate sites. -/
def shift (b : Body L X) (a : Plane) : Body L X := b.map (· + a)

theorem shift_mono (h : b ≤ c) (a : Plane) : b.shift a ≤ c.shift a :=
  map_mono h _

@[simp] theorem shift_zero (b : Body L X) : b.shift 0 = b := by
  unfold shift
  rw [show (· + (0 : Plane)) = id from funext fun _ => add_zero _, map_id]

@[simp] theorem zero_shift (a : Plane) : (0 : Body L X).shift a = 0 :=
  zero_map _

@[simp] theorem add_shift (b c : Body L X) (a : Plane) :
    (b+c).shift a = b.shift a + c.shift a :=
  add_map ..

@[simp] theorem comap_shift (b : Body L X) (a : Plane) (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  comap_map ..

@[simp] theorem shift_shift (b : Body L X) (a a' : Plane) :
    (b.shift a).shift a' = b.shift (a+a') := by
  unfold shift
  rw [map_map, show (· + a') ∘ (· + a) = (· + (a+a')) from funext fun _ => add_assoc ..]

variable {I : Type*}

@[simp] theorem comap_sum (s : Finset I) (b : I → Body L X) (f : Y → X) :
    (∑ i ∈ s, b i).comap f = ∑ i ∈ s, (b i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, comap_add, ih]

@[simp] theorem sum_map (s : Finset I) (b : I → Body L X) (f : Plane → Plane) :
    (∑ i ∈ s, b i).map f = ∑ i ∈ s, (b i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_map, ih]

@[simp] theorem sum_shift (s : Finset I) (b : I → Body L X) (a : Plane) :
    (∑ i ∈ s, b i).shift a = ∑ i ∈ s, (b i).shift a :=
  sum_map ..

end Body
end OAI.NumberTheory.Beal.Cone
