module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import Mathlib.Order.Filter.AtTopBot.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Warm quotients

Rather than use derived slot maps throughout, we can represent
relevant slots by literal quotients of holomorphic sections.
This file gives the exactness lemma when all corners are warm,
and the meromorphic version using a monoid of shifts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) {K : Set D} {a b c d e : D}

def rinse (K : Set D) (d : D) : F.W d →ₗ[R] (F.slot K d).cycles 0 :=
  ((F.rf K d).cycles 0).comp (F.Wcycles d).toLinearMap

omit [IsOrderedAddMonoid D] in
theorem rinse_to {L : Set D} (h : F.To K d L e) (de : d ≤ e) (x : F.W d) :
    h.map.cycles 0 (rinse F K d x) = rinse F L e ⟨x,F.W_mono de x.2⟩ := rfl

omit [IsOrderedAddMonoid D] in
theorem rinse_zero (x : F.W d) :
    rinse F K d x = 0 ↔ x.val ∈ (F.den K d).space :=
  Subtype.ext_iff.trans (F.rf_zero K d _)

section
variable {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}

private theorem surj_of (hp : Y.Nonneg) (h : Surjective (f.H 0)) :
    Surjective (f.cycles 0) := by
  intro y
  obtain ⟨x,hx⟩ := h (Y.mkH 0 y)
  obtain ⟨x,rfl⟩ := X.mkH_surjective 0 x
  exact ⟨x,hp.inj hx⟩

theorem bij_zero (hp : Y.Nonneg) (h : Bijective f.f) : Bijective (f.cycles 0) :=
  ⟨fun _ _ he => Subtype.ext (h.1 (congrArg Subtype.val he)),
    surj_of hp ((f.quasi_of_bijective h) 0).2⟩

theorem roll_surj (s : Short f g) (hp : Z.Nonneg) (h : X.Van 1) :
    Surjective (g.cycles 0) :=
  surj_of hp fun _ => (s.exact_H_δ 0 1 rfl _).mp (h.allEq _ _)

private theorem roll_exact (s : Short f g) (hp : Y.Nonneg) (y : Y.cycles 0)
    (hy : g.cycles 0 y = 0) : ∃ x, f.cycles 0 x = y := by
  obtain ⟨x,hx⟩ := (s.exact_H 0 (Y.mkH 0 y)).mp (by rw [Hom.H_mkH, hy, map_zero])
  obtain ⟨x,rfl⟩ := X.mkH_surjective 0 x
  exact ⟨x,hp.inj hx⟩

theorem roll_inj (s : Short f g) (hp : Y.Nonneg) (h : X.Van 0) :
    Injective (g.cycles 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := roll_exact s hp y hy
  apply hp.inj
  rw [← Hom.H_mkH, h.allEq (X.mkH 0 x) 0, map_zero, map_zero]

end

structure Rinsed (K : Set D) (d : D) : Prop where
  upper : (F.slot K d).AtMost 0
  surj : Surjective (rinse F K d)
  den : F.A.cycles 0 ⊓ (F.den K d).space ≤ ⨆ c ∈ K, F.W (d-c)

theorem rinsed (hp : F.Pos) (hf : K.Finite) (hr : F.Reg K)
    (h : ∀ e ∈ corners K d, (F.w e).cx.AtMost 0) : Rinsed F K d := by
  induction K, hf using Set.Finite.induction_on generalizing d with
  | empty =>
    have b := F.rf_empty_bij d
    refine ⟨(Hom.Quasi.atMost_iff ((F.rf _ _).quasi_of_bijective b)).mp
      (h d (mem_corners_self ..)), ?_, ?_⟩
    · exact (bij_zero (hp.slot _ _) b).2.comp (F.Wcycles d).surjective
    · simp
  | @insert c K hc _ ih =>
    have reg := hr.subset (Set.subset_insert c K)
    rw [corners_insert hc] at h
    have r := ih (d := d) reg (fun e he => h e (Or.inl he))
    have l := ih (d := d-c) reg (fun e he => h e (Or.inr he))
    have s := (hr.monic hc).short d
    constructor
    · exact fun i hi => s.van_right i (r.upper i hi) (l.upper _ (by omega))
    · exact (roll_surj s (hp.slot _ _) (l.upper _ (by decide))).comp r.surj
    rintro x ⟨cy,den⟩
    let x' : F.W d := ⟨x,F.den_le_w _ _ den,cy⟩
    obtain ⟨y,hy⟩ := roll_exact s (hp.slot _ _) (rinse F K d x')
      ((rinse_zero F (K := insert c K) x').mpr den)
    obtain ⟨y,rfl⟩ := l.surj y
    let y' : F.W d := ⟨y,F.W_mono (sub_le_self d (hr.monic hc).nonneg) y.2⟩
    change rinse F K d y' = _ at hy
    have sum := r.den (show (x' - y').val ∈ _ from
      ⟨(x'-y').prop.2,(rinse_zero F _).mp (by rw [map_sub, hy, sub_self])⟩)
    rw [← sub_add_cancel x y.val]
    apply Submodule.add_mem
    · refine SetLike.le_def.mp ?_ sum
      exact iSup_mono fun _ => iSup_mono' fun h => ⟨Set.mem_insert_of_mem _ h,le_rfl⟩
    · exact Submodule.mem_iSup_of_mem c
        (Submodule.mem_iSup_of_mem (Set.mem_insert _ _) y.2)

open Filter

structure Fuel (D : Type) [AddCommGroup D] [PartialOrder D] where
  has : D → Prop
  zero : has 0
  add {x y} : has x → has y → has (x+y)
  nonneg {x} : has x → 0 ≤ x

namespace Fuel

variable (H : Fuel D)

def rush : Filter D := .map Subtype.val (atTop : Filter {x // H.has x})

instance : NeBot H.rush := by
  have : Nonempty {x // H.has x} := ⟨0,H.zero⟩
  have : IsDirectedOrder {x // H.has x} :=
    ⟨fun x y => ⟨⟨x.1+y.1,H.add x.2 y.2⟩,le_add_of_nonneg_right (H.nonneg y.2),
      le_add_of_nonneg_left (H.nonneg x.2)⟩⟩
  unfold rush; infer_instance

section
omit [IsOrderedAddMonoid D]

theorem large (ha : H.has a) : ∀ᶠ u in H.rush, a ≤ u :=
  eventually_map.mpr (eventually_ge_atTop (⟨a,ha⟩ : {x // H.has x}))

theorem fueled : ∀ᶠ u in H.rush, H.has u := eventually_map.mpr (.of_forall fun x => x.2)

attribute [irreducible] rush

def V (d : D) : Submodule R F.A where
  carrier := {x | ∀ᶠ u in H.rush, x ∈ F.W (d+u)}
  zero_mem' := .of_forall fun _ => Submodule.zero_mem _
  add_mem' hx hy := (Eventually.and hx hy).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' r _ hx := Eventually.mono hx fun _ => Submodule.smul_mem _ r

theorem mem {x} : x ∈ H.V F d ↔ ∀ᶠ u in H.rush, x ∈ F.W (d+u) := .rfl

def Warm (d : D) : Prop :=
  ∀ᶠ u in H.rush, (F.w (d+u)).cx.AtMost 0

def Deno (K : Set D) (d : D) : Submodule R F.A :=
  ⨆ c ∈ K, H.V F (d-c)

theorem single (hc : c ∈ K) : H.V F (d-c) ≤ H.Deno F K d :=
  le_iSup₂_of_le c hc le_rfl

def Fresh (K : Set D) (d : D) : Prop :=
  (∀ c ∈ K, 0 ≤ c) ∧ ∀ᶠ u in H.rush, Rinsed F K (d+u)

end

theorem birth (ha : H.has a) (d : D) : F.W (d+a) ≤ H.V F d :=
  fun _ hx => (H.large ha).mono fun _ h => F.W_mono (by gcongr) hx

theorem pick {x} (hx : x ∈ H.V F d) :
    ∃ a, H.has a ∧ x ∈ F.W (d+a) :=
  (H.fueled.and hx).exists

theorem spread (J : Fuel D) (h : ∀ u, H.has u → J.has u) (de : d ≤ e) :
    H.V F d ≤ J.V F e := by
  intro x hx
  obtain ⟨a,ha,xa⟩ := H.pick F hx
  exact J.birth F (h _ ha) e (F.W_mono (by gcongr) xa)

theorem mono : Monotone (H.V F) := fun _ _ => H.spread F H (fun _ => id)

theorem deno_sub (hn : ∀ c ∈ K, 0 ≤ c) : H.Deno F K d ≤ H.V F d :=
  iSup₂_le fun c hc => H.mono F (sub_le_self _ (hn c hc))

theorem refuel (ha : H.has a) (d) : H.V F (d+a) = H.V F d := by
  refine le_antisymm ?_ (H.mono F (le_add_of_nonneg_right (H.nonneg ha)))
  intro x hx
  obtain ⟨u,hu,xu⟩ := H.pick F hx
  rw [add_assoc] at xu
  exact H.birth F (H.add ha hu) d xu

theorem fresh (hp : F.Pos) (hf : K.Finite) (hr : F.Reg K)
    (h : ∀ e ∈ corners K d, H.Warm F e) : H.Fresh F K d := by
  refine ⟨fun c hc => hr.nonneg hc, ?_⟩
  filter_upwards [(eventually_all_finite (corners_finite hf d)).mpr h] with u hu
  apply rinsed F hp hf hr
  intro e he
  have he' := corners_add he (-u)
  simp only [add_neg_cancel_right] at he'
  simpa using hu _ he'

private def back (K : Set D) (d : D) : Submodule R F.A where
  carrier := {x | ∀ᶠ u in H.rush, x ∈ (F.den K (d+u)).space}
  zero_mem' := .of_forall fun _ => Submodule.zero_mem _
  add_mem' hx hy := (Eventually.and hx hy).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' r _ hx := Eventually.mono hx fun _ => Submodule.smul_mem _ r

omit [IsOrderedAddMonoid D] in
theorem liq (hn : ∀ c ∈ K, 0 ≤ c) {x} (hx : x ∈ H.Deno F K d) :
    ∀ᶠ u in H.rush, x ∈ (F.den K (d+u)).space := by
  suffices H.Deno F K d ≤ H.back F K d from this hx
  refine iSup₂_le fun c hc y hy => ?_
  exact ((H.mem F).mp hy).mono fun u hu => F.le_den hc (hn c hc) _ (by
    rw [← sub_add_eq_add_sub]
    exact hu.1)

variable {F H}

theorem Fresh.sep (h : H.Fresh F K d) {x} (hx : x ∈ H.V F d)
    (hz : ∀ᶠ u in H.rush, x ∈ (F.den K (d+u)).space) :
    x ∈ H.Deno F K d := by
  obtain ⟨u,hu,f,v,z⟩ := (H.fueled.and (h.2.and (((H.mem F).mp hx).and hz))).exists
  refine SetLike.le_def.mp ?_ (f.den ⟨v.2,z⟩)
  refine iSup₂_le fun c hc => ?_
  rw [← sub_add_eq_add_sub]
  exact (H.birth F hu _).trans (H.single F hc)

theorem Fresh.guard (h : H.Fresh F K d) (g : F.Guard K c) :
    H.V F (d-c) ≤ H.Deno F K d := by
  intro x hx
  refine h.sep (H.mono F (sub_le_self _ g.nonneg) hx) ?_
  filter_upwards [(H.mem F).mp hx] with u hu
  simpa [sub_add_eq_add_sub] using g.le _ hu.1

theorem Fresh.reflect (h : H.Fresh F K d) (m : F.Monic K c) :
    H.V F d ⊓ H.Deno F K (d+c) ≤ H.Deno F K d := by
  rintro x ⟨hx,hz⟩
  refine h.sep hx ?_
  filter_upwards [(H.mem F).mp hx,H.liq F h.1 hz] with u hu h2
  have r := (F.monic_iff m.nonneg K).mp m (d+c+u)
  rw [← sub_add_eq_add_sub, add_sub_cancel_right] at r
  exact r ⟨hu.1,h2⟩

/-- A slot reading by a compatible family of injections. -/
structure Reading (F : Fabric R D) (H : Fuel D) (K : Set D) (d : D)
    (X : Type) [AddCommGroup X] [Module R X] where
  shot {a : D} : H.has a → (F.slot K (d+a)).cycles 0 →ₗ[R] X
  inj {a : D} (ha : H.has a) : Injective (shot ha)
  fit {a b : D} (ha : H.has a) (hb : H.has b) (h : d+a ≤ d+b) (x) :
    shot hb ((F.up K h).cycles 0 x) = shot ha x

namespace Reading

variable {X : Type} [AddCommGroup X] [Module R X] (r : Reading F H K d X)

private theorem choose (x : H.V F d) :
    ∃ y, ∀ {a : D} (ha : H.has a) (hx : x.val ∈ F.W (d+a)),
      y = r.shot ha (rinse F K _ ⟨x,hx⟩) := by
  obtain ⟨b,hb,hx⟩ := H.pick F x.2
  refine ⟨r.shot hb (rinse F K _ ⟨x,hx⟩),?_⟩
  intro a ha hy
  obtain ⟨u,hu,p,q⟩ := (H.fueled.and ((H.large ha).and (H.large hb))).exists
  rw [← r.fit hb hu (by gcongr), ← r.fit ha hu (by gcongr)]
  rfl

@[no_expose] def view : H.V F d →ₗ[R] X where
  toFun x := (r.choose x).choose
  map_add' x y := by
    obtain ⟨u,hu,p,q⟩ := (H.fueled.and (((H.mem F).mp x.2).and ((H.mem F).mp y.2))).exists
    rw [(r.choose x).choose_spec hu p, (r.choose y).choose_spec hu q,
      (r.choose (x+y)).choose_spec hu (Submodule.add_mem _ p q),
      ← map_add, ← map_add]
    rfl
  map_smul' c x := by
    obtain ⟨u,hu,p⟩ := H.pick F x.2
    rw [RingHom.id_apply, (r.choose x).choose_spec hu p,
      (r.choose (c • x)).choose_spec hu (Submodule.smul_mem _ c p),
      ← map_smul, ← map_smul]
    rfl

theorem applied (x : H.V F d) (ha : H.has a) (hx : x.val ∈ F.W (d+a)) :
    r.view x = r.shot ha (rinse F K _ ⟨x,hx⟩) :=
  (r.choose x).choose_spec ha hx

theorem zero (h : H.Fresh F K d) (x : H.V F d) :
    r.view x = 0 ↔ x.val ∈ H.Deno F K d := by
  constructor
  · intro he
    refine h.sep x.2 ?_
    filter_upwards [H.fueled,(H.mem F).mp x.2] with u hu hx
    rw [r.applied x hu hx, ← map_zero (r.shot hu)] at he
    exact (rinse_zero F _).mp (r.inj hu he)
  intro hx
  obtain ⟨u,hu,wx,zx⟩ := (H.fueled.and (((H.mem F).mp x.2).and (H.liq F h.1 hx))).exists
  rw [r.applied x hu wx, (rinse_zero F _).mpr zx, map_zero]

theorem hits (h : H.Fresh F K d) (ha : H.has a) (y) :
    ∃ x, r.view x = r.shot ha y := by
  obtain ⟨u,hu,p,g⟩ := (H.fueled.and ((H.large ha).and h.2)).exists
  rw [← r.fit ha hu (by gcongr)]
  generalize (F.up _ _).cycles _ y = y'
  obtain ⟨x,rfl⟩ := g.surj y'
  exact ⟨⟨x,H.birth F hu d x.2⟩,r.applied _ hu x.2⟩

end Reading

/-- Each slot offset is a terminal reading. -/
structure Terminal (F : Fabric R D) (H : Fuel D) (K : Set D) (d : D) : Prop where
  fresh : H.Fresh F K d
  up {a : D} (ha : H.has a) :
    Bijective ((F.up K (le_add_of_nonneg_right (H.nonneg ha) : d ≤ _)).cycles 0)

namespace Terminal

variable (h : H.Terminal F K d)

def bij (ha : H.has a) :
    (F.slot K d).cycles 0 ≃ₗ[R] (F.slot K (d+a)).cycles 0 :=
  LinearEquiv.ofBijective _ (h.up ha)

def reading : Reading F H K d ((F.slot K d).cycles 0) where
  shot ha := (h.bij ha).symm.toLinearMap
  inj ha := (h.bij ha).symm.injective
  fit ha hb p x := by
    obtain ⟨y,rfl⟩ := (h.bij ha).surjective x
    have hy : (F.up K p).cycles 0 (h.bij ha y) = h.bij hb y :=
      Subtype.ext (F.up_up K (le_add_of_nonneg_right (H.nonneg ha)) p y.val)
    rw [hy]
    exact ((h.bij hb).symm_apply_apply y).trans ((h.bij ha).symm_apply_apply y).symm

abbrev read := h.reading.view

theorem spec (x : H.V F d) (ha : H.has a) (hx : x.val ∈ F.W (d+a)) :
    h.bij ha (h.read x) = rinse F K _ ⟨x,hx⟩ := by
  unfold read
  rw [h.reading.applied x ha hx]
  exact (h.bij ha).apply_symm_apply _

theorem surj : Surjective h.read := by
  intro y
  obtain ⟨x,hx⟩ := h.reading.hits h.fresh H.zero (h.bij H.zero y)
  exact ⟨x,hx.trans ((h.bij H.zero).symm_apply_apply y)⟩

theorem zero (x) : h.read x = 0 ↔ x.val ∈ H.Deno F K d := h.reading.zero h.fresh x

variable {J : Fuel D} (k : J.Terminal F (insert c K) d)

theorem commute (p : ∀ u, H.has u → J.has u) (x : H.V F d) :
    k.read ⟨x,H.spread F J p le_rfl x.2⟩ = (F.cut K c d).cycles 0 (h.read x) := by
  obtain ⟨a,ha,hx⟩ := H.pick F x.2
  apply (k.bij (p a ha)).injective
  rw [k.spec _ _ hx]
  refine Eq.trans ?_ (show (F.cut K c (d+a)).cycles 0 (h.bij ha (h.read x)) = _ from
    Subtype.ext (F.res_up (Set.subset_insert c K)
      (le_add_of_nonneg_right (H.nonneg ha)) (h.read x).val))
  rw [h.spec _ ha hx]
  rfl

include h k

theorem tight (p : ∀ u, H.has u → J.has u) (m : F.Monic K c) (hp : F.Pos)
    (v : (F.slot K (d-c)).Van 0) :
    H.V F d ⊓ J.Deno F (insert c K) d ≤ H.Deno F K d := by
  rintro x ⟨hx,hz⟩
  apply (h.zero ⟨x,hx⟩).mp
  apply roll_inj (m.short d) (hp.slot _ _) v
  rw [← h.commute k p, map_zero]
  exact (k.zero _).mpr hz

theorem cover (p : ∀ u, H.has u → J.has u) (m : F.Monic K c) (hp : F.Pos)
    (v : (F.slot K (d-c)).Van 1) :
    J.V F d ≤ H.V F d ⊔ J.Deno F (insert c K) d := by
  intro y hy
  let y' : J.V F d := ⟨y,hy⟩
  obtain ⟨x,hx⟩ := roll_surj (m.short d) (hp.slot _ _) v (k.read y')
  obtain ⟨x,rfl⟩ := h.surj x
  rw [← h.commute k p] at hx
  let x' : J.V F d := ⟨x,H.spread F J p le_rfl x.2⟩
  exact Submodule.mem_sup.mpr ⟨x,x.2,y-x,
    (k.zero (y'-x')).mp (by rw [map_sub, show k.read x' = _ from hx, sub_self]),
    add_sub_cancel _ _⟩

end Terminal
end Fuel
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
