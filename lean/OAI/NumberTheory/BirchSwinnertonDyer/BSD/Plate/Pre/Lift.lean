module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre

/-! # Maps out of the sheaf of a local presentation -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
open Filter Topology

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {P : Pre X A}
variable {x : X}

section
variable (P)

/-- Choose a representative of a germ. Normally just use `P.exists_germ`. -/
def representative (z : P.sheaf.stalk x) : A :=
  (P.exists_germ z).choose

lemma good_representative (z : P.sheaf.stalk x) : P.Good (P.representative z) x :=
  (P.exists_germ z).choose_spec.1

@[simp] lemma germ_representative (z : P.sheaf.stalk x) : P.germ x (P.representative z) = z :=
  (P.exists_germ z).choose_spec.2

lemma representative_germ {a} (h : P.Good a x) :
    P.Rel x (P.representative (P.germ x a)) a :=
  (P.germ_eq (P.good_representative _) h).mp (P.germ_representative _)

end

section Add

variable {M : Type*} [AddCommGroup M] {φ : A → M}

lemma agree_of_null
    (add : ∀ a b, P.Good a x → P.Good b x → φ (a+b) = φ a + φ b)
    (nul : ∀ a, P.Null a x → φ a = 0)
    {a b} (hb : P.Good b x) (e : P.Rel x a b) : φ a = φ b := by
  simpa [nul (a-b) e] using add (a-b) b e.sub_null.good hb

/-- Additive map out of a stalk by specifying values on valid raw data. -/
def descAdd (P : Pre X A) (x : X) (φ : A → M)
    (add : ∀ a b, P.Good a x → P.Good b x → φ (a+b) = φ a + φ b)
    (nul : ∀ a, P.Null a x → φ a = 0) : P.sheaf.stalk x →+ M :=
  .mk' (fun z => φ (P.representative z)) (by
    intro a b
    rw [← add _ _ (P.good_representative _) (P.good_representative _)]
    have h := (P.good_representative a).add (P.good_representative b)
    apply agree_of_null add nul h
    rw [← P.germ_eq (P.good_representative _) h, P.germ_add (P.good_representative _)
      (P.good_representative _)]
    simp)

lemma descAdd_germ (add nul) {a} (h : P.Good a x) :
    P.descAdd x φ add nul (P.germ x a) = φ a :=
  agree_of_null add nul h (P.representative_germ h)

end Add

variable {Y : Type} [TopologicalSpace Y]
variable {F : Sheaf Y} {f : CMap Y X} {k : ℤ}

lemma map_ext {u v : P.sheaf.Map f F k}
    (h : ∀ y a, P.Good a (f y) → u y (P.germ (f y) a) = v y (P.germ (f y) a)) : u = v := by
  ext y z
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  exact h y a ha

lemma map_ext_deg {u v : P.sheaf.Map f F k}
    (h : ∀ y i a, P.Good a (f y) → P.Deg i a →
      u y (P.germ (f y) a) = v y (P.germ (f y) a)) : u = v := by
  ext y z
  induction z using DG.induction with
  | add => rw [map_add, map_add]; congr 1
  | deg i _ dz =>
    obtain ⟨a,ha,da,rfl⟩ := P.exists_germ_deg dz
    exact h y i a ha da

lemma rebase_eq {f' : CMap Y X} (u : P.sheaf.Map f F k) (v : P.sheaf.Map f' F k) (e : f = f')
    (h : ∀ y a, P.Good a (f y) → u y (P.germ (f y) a) = v y (P.germ (f' y) a)) :
    u.rebase e = v := by
  subst f'
  exact map_ext h

/-- Data on germs defining a map. -/
structure IsLift (P : Pre X A) (f : CMap Y X) (F : Sheaf Y) (k : ℤ)
    (φ : ∀ y, A → F.stalk y) : Prop where
  good (y a) : P.Good a (f y) → F.Good y (fun z => φ z a)
  add (y a b) : P.Good a (f y) → P.Good b (f y) → φ y (a+b) = φ y a + φ y b
  nul (y a) : P.Null a (f y) → φ y a = 0
  deg (y i a) : P.Good a (f y) → P.Deg i a → (F.stalk y).Deg (i+k) (φ y a)
  d (y a) : P.Good a (f y) → (F.stalk y).d (φ y a) = tw k (φ y (P.d a))

variable {φ : ∀ y, A → F.stalk y}

/-- Map by values on germs. -/
def IsLift.lift (h : P.IsLift f F k φ) : P.sheaf.Map f F k where
  at_ y := {
    toAddMonoidHom := P.descAdd (f y) (φ y) (h.add y) (h.nul y)
    map_deg i z hz := by
      obtain ⟨a,ha,da,rfl⟩ := P.exists_germ_deg hz
      rw [descAdd_germ _ _ ha]
      exact h.deg y i a ha da
    d_map z := by
      obtain ⟨a,ha,rfl⟩ := P.exists_germ z
      rw [descAdd_germ _ _ ha, P.d_germ ha, descAdd_germ _ _ ha.d]
      exact h.d y a ha
  }
  good' {y s} hs := by
    obtain ⟨a,ha,e⟩ := P.sheaf_good.mp hs
    apply (h.good y a ha).congr
    filter_upwards [(f.tendsto y).eventually e, (f.tendsto y).eventually ha.eventually]
      with z ez hz
    rw [← ez]
    exact (descAdd_germ (h.add z) (h.nul z) hz).symm

lemma IsLift.lift_germ (h : P.IsLift f F k φ) (y) {a} (ha : P.Good a (f y)) :
    h.lift y (P.germ (f y) a) = φ y a :=
  descAdd_germ (h.add y) (h.nul y) ha

variable {B : Type} [AddCommGroup B]

/-- Criteria for a map between presentations. The degree condition is
stated modulo vanishing, on homogeneous inputs. -/
structure IsMap (P : Pre X A) (f : CMap Y X) (Q : Pre Y B) (k : ℤ) (g : A → B) : Prop where
  good (y a) : P.Good a (f y) → Q.Good (g a) y
  add (y a b) : P.Good a (f y) → P.Good b (f y) → Q.Rel y (g (a+b)) (g a + g b)
  nul (y a) : P.Null a (f y) → Q.Null (g a) y
  deg (y i a) : P.Good a (f y) → P.Deg i a → Q.Rel y (Q.part (i+k) (g a)) (g a)
  d (y a) : P.Good a (f y) → Q.Rel y (Q.d (g a)) (tw k (g (P.d a)))

variable {Q : Pre Y B} {g : A → B}

namespace IsMap

lemma mk₀
    (good : ∀ y a, P.Good a (f y) → Q.Good (g a) y)
    (nul : ∀ y a, P.Null a (f y) → Q.Null (g a) y)
    (add : ∀ a b, g (a+b) = g a + g b)
    (part : ∀ i a, g (P.part i a) = Q.part i (g a))
    (d : ∀ y a, P.Good a (f y) → Q.Rel y (Q.d (g a)) (g (P.d a))) :
    P.IsMap f Q 0 g where
  good := good
  nul := nul
  add y a b _ _ := by rw [add]
  deg y i a _ da := by rw [add_zero, ← part, da.eq]
  d y a ha := d y a ha

variable (h : P.IsMap f Q k g)
include h

lemma isLift : P.IsLift f Q.sheaf k (fun y a => Q.germ y (g a)) where
  good y a ha := (h.good y a ha).germ
  nul y a ha := (h.nul y a ha).germ
  add y a b ha hb := by
    rw [← Q.germ_add (h.good y a ha) (h.good y b hb)]
    exact (h.add y a b ha hb).germ
  deg y i a ha da := (Q.deg_germ_iff (h.good y a ha)).mpr (h.deg y i a ha da)
  d y a ha := by
    rw [Q.d_germ (h.good y a ha), ← Q.germ_tw]
    exact (h.d y a ha).germ

/-- Map from compatible raw data. -/
def map : P.sheaf.Map f Q.sheaf k := h.isLift.lift

lemma map_germ (y) {a} (ha : P.Good a (f y)) :
    h.map y (P.germ (f y) a) = Q.germ y (g a) :=
  h.isLift.lift_germ y ha

lemma rel (y) {a b} (ha : P.Good a (f y)) (e : P.Rel (f y) a b) :
    Q.Rel y (g a) (g b) := by
  have hb := ha.congr e
  rw [← Q.germ_eq (h.good y a ha) (h.good y b hb), ← h.map_germ y ha, ← h.map_germ y hb,
    e.germ]

lemma map_injective (y) (inj : ∀ a, P.Good a (f y) → Q.Null (g a) y → P.Null a (f y)) :
    Function.Injective (h.map y) := by
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  rw [h.map_germ y ha, Q.germ_eq_zero (h.good y a ha), P.germ_eq_zero ha]
  exact inj a ha

lemma map_surjective (y)
    (surj : ∀ b, Q.Good b y → ∃ a, P.Good a (f y) ∧ Q.Rel y (g a) b) :
    Function.Surjective (h.map y) := by
  intro z
  obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
  obtain ⟨a,ha,e⟩ := surj b hb
  exact ⟨_, (h.map_germ y ha).trans e.germ⟩

end IsMap

section Scalar

variable {R S : Type} [CommRing R] [CommRing S] [Module R A] [P.Linear R]

lemma semilinear [∀ y, Module S (F.stalk y)] {u : P.sheaf.Map f F k}
    {σ : R →+* S}
    (smul : ∀ y r a, P.Good a (f y) →
      u y (P.germ (f y) (r • a)) = σ r • u y (P.germ (f y) a)) :
    u.Semilinear σ := by
  intro y r z
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  rw [← P.germ_smul ha]
  exact smul y r a ha

lemma linear [∀ y, Module R (F.stalk y)] {u : P.sheaf.Map f F k}
    (smul : ∀ y (r : R) a, P.Good a (f y) →
      u y (P.germ (f y) (r • a)) = r • u y (P.germ (f y) a)) :
    u.Linear R :=
  semilinear smul

lemma IsLift.lift_semilinear [∀ y, Module S (F.stalk y)] (h : P.IsLift f F k φ)
    {σ : R →+* S}
    (smul : ∀ y r a, P.Good a (f y) → φ y (r • a) = σ r • φ y a) :
    h.lift.Semilinear σ := by
  refine semilinear fun y r a ha => ?_
  rw [h.lift_germ y (ha.smul r), h.lift_germ y ha, smul y r a ha]

lemma IsLift.lift_linear [∀ y, Module R (F.stalk y)] (h : P.IsLift f F k φ)
    (smul : ∀ y (r : R) a, P.Good a (f y) → φ y (r • a) = r • φ y a) :
    h.lift.Linear R :=
  h.lift_semilinear smul

lemma IsMap.map_semilinear [Module S B] [Q.Linear S] (h : P.IsMap f Q k g)
    {σ : R →+* S}
    (smul : ∀ y r a, P.Good a (f y) → Q.Rel y (g (r • a)) (σ r • g a)) :
    h.map.Semilinear σ := by
  refine semilinear fun y r a ha => ?_
  rw [h.map_germ y (ha.smul r), h.map_germ y ha, ← Q.germ_smul (h.good y a ha)]
  exact (smul y r a ha).germ

lemma IsMap.map_linear [Module R B] [Q.Linear R] (h : P.IsMap f Q k g)
    (smul : ∀ y (r : R) a, P.Good a (f y) → Q.Rel y (g (r • a)) (r • g a)) :
    h.map.Linear R :=
  h.map_semilinear smul

end Scalar

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
