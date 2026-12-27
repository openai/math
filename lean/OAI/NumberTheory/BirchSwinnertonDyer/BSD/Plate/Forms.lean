module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre

/-!
# Sheaves of logarithmic forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace View

/-- Wrapper: twist the constants on raw forms. Needed just to implement
`Pre`, including matching its integer scalar action. -/
structure Paper (v : View R) (X : QP R) where
  un : X.Raw

namespace Paper

variable {v : View R}

lemma inj : Function.Injective (un : v.Paper X → _) :=
  fun ⟨_⟩ ⟨_⟩ => congrArg mk

instance : Zero (v.Paper X) := ⟨⟨0⟩⟩
instance : Add (v.Paper X) := ⟨fun a b => ⟨a.un + b.un⟩⟩
instance : Neg (v.Paper X) := ⟨fun a => ⟨-a.un⟩⟩
instance : Sub (v.Paper X) := ⟨fun a b => ⟨a.un - b.un⟩⟩
instance : SMul ℕ (v.Paper X) := ⟨fun n a => ⟨n • a.un⟩⟩
instance : SMul ℤ (v.Paper X) := ⟨fun n a => ⟨v.val X n • a.un⟩⟩

instance : AddCommGroup (v.Paper X) :=
  Function.Injective.addCommGroup un inj rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun a n => by
      change v.val X _ • _ = _
      rw [map_intCast, Int.cast_smul_eq_zsmul])

def addEquiv : v.Paper X ≃+ X.Raw where
  toFun := un
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance : SMul v.K (v.Paper X) :=
  ⟨fun c a => ⟨v.val X c • a.un⟩⟩

lemma un_smul (c : v.K) (a : v.Paper X) :
    (c • a).un = v.val X c • a.un := rfl

instance : Module v.K (v.Paper X) where
  one_smul a := inj (by rw [un_smul, map_one, one_smul])
  mul_smul c d a := inj (by rw [un_smul, map_mul, mul_smul, un_smul, un_smul])
  smul_zero c := inj (by rw [un_smul]; exact smul_zero _)
  smul_add c a b := inj (by rw [un_smul]; exact smul_add _ a.un b.un)
  add_smul c d a := inj (by rw [un_smul, map_add, add_smul]; rfl)
  zero_smul a := inj (by rw [un_smul, map_zero, zero_smul]; rfl)


def wrap (t : X.Raw →ₗ[ℂ] X.Raw) : v.Paper X →+ v.Paper X where
  toFun a := ⟨t a.un⟩
  map_zero' := inj (map_zero t)
  map_add' a b := inj (map_add t a.un b.un)

lemma fin (a : v.Paper X) :
    ∃ s : Finset ℤ, ∑ i ∈ s, wrap (X.part i) a = a := by
  obtain ⟨s,h⟩ := X.tint.fin a.un
  refine ⟨s, addEquiv.injective ?_⟩
  rw [map_sum]; exact h

end Paper
end View

namespace Boundary

variable (D : Boundary X) (v : View R)

open View.Paper

/-- Presentation by valid fields modulo punctured equality. -/
@[instance_reducible]
def pre : Pre (v.site X) (v.Paper X) where
  Good a := D.Valid v a.un
  Null a x := X.Match (D.punct v x) a.un 0
  part i := wrap (X.part i)
  d := wrap X.d
  good_eventually := Valid.eventually
  good_add h k := h.add k
  good_neg h := h.neg
  good_part h i := h.part i
  good_d h := h.d
  null_zero _ := .rfl
  null_eventually h := D.punct_persistent v h
  null_add h k := (h.add k).trans (.of_eq (add_zero _))
  null_neg h := h.neg.trans (.of_eq neg_zero)
  null_part h i := (h.part i).trans (.of_eq (map_zero _))
  null_d h := (d_match h).trans (.of_eq (map_zero _))
  good_of_null h := Valid.zero.congr h
  part_part i j a := inj (by
    change X.tint.part i (X.tint.part j a.un) = _
    rw [X.tint.part_part]
    split
    · subst i; rfl
    · rfl)
  d_part i a := inj (X.d_part i a.un)
  d_d h := h.d_d
  sum_part {a _} _ := by
    obtain ⟨s,h⟩ := a.fin
    exact ⟨s, by rw [h, sub_self]; exact .rfl⟩
  bdd := ⟨0, fun _ hi {_ _} _ => .of_eq (X.tint.nonneg hi _)⟩

lemma pre_rel (x : v.site X) (a b : v.Paper X) :
    (D.pre v).Rel x a b ↔ X.Match (D.punct v x) a.un b.un :=
  QP.Match.sub_zero

lemma pre_deg (i : ℤ) (a : v.Paper X) :
    (D.pre v).Deg i a ↔ X.Deg i a.un :=
  inj.eq_iff.symm

instance : (D.pre v).Linear v.K where
  good_smul h c := Valid.smul h (.val c)
  null_smul h c := by
    have e := QP.Match.smul h (EventuallyEq.refl _ (v.val X c))
    rw [smul_zero] at e
    exact e
  part_smul c i a := inj (funext fun x => (Blade.part i).map_smul (v.val X c x) _)
  d_smul _ c := (D.pre_rel ..).mpr (.of_eq (X.d_val_smul v c _))

/-- Complex of sheaves of logarithmic forms. -/
@[instance_reducible]
def forms : Sheaf (v.site X) :=
  (D.pre v).sheaf

instance instModuleForms (x : v.site X) : Module v.K ((D.forms v).stalk x) :=
  (inferInstance : Module v.K ((D.pre v).sheaf.stalk x))

instance instLinearForms : (D.forms v).Linear v.K :=
  (inferInstance : (D.pre v).sheaf.Linear v.K)

/- Specialized instances for the concrete views; use no_index for
the implicit site as it also occurs in various definitional guises. -/

instance (x : X.space.All) :
    Module R (@Sheaf.stalk (no_index X.space.All) _ (D.forms .alg) x) :=
  D.instModuleForms .alg x
instance :
    @Sheaf.Linear (no_index X.space.All) _ (D.forms .alg) R _ (fun _ => inferInstance) :=
  D.instLinearForms .alg

instance (r : R →+* ℂ) (x : X.space.pt r) :
    Module (no_index ℂ) (@Sheaf.stalk (no_index (X.space.pt r)) _ (D.forms (.hol r)) x) :=
  D.instModuleForms (.hol r) x
instance (r : R →+* ℂ) :
    @Sheaf.Linear (no_index (X.space.pt r)) _ (D.forms (.hol r)) (no_index ℂ) _ (fun _ => inferInstance) :=
  D.instLinearForms (.hol r)

/-- Germ. Use with a Valid proof. -/
def germ (x : v.site X) (α : X.Raw) : (D.forms v).stalk x :=
  (D.pre v).germ x ⟨α⟩

lemma germ_zero (x : v.site X) : D.germ v x 0 = 0 :=
  (D.pre v).germ_zero x

lemma germ_neg (x : v.site X) (α : X.Raw) :
    D.germ v x (-α) = -D.germ v x α :=
  (D.pre v).germ_neg x ⟨α⟩

variable {x : v.site X} {α β : X.Raw}

lemma exists_germ (a : (D.forms v).stalk x) :
    ∃ α, D.Valid v α x ∧ D.germ v x α = a :=
  let ⟨b,h⟩ := (D.pre v).exists_germ a
  ⟨b.un,h⟩

lemma exists_germ_deg {i : ℤ} {a : (D.forms v).stalk x} (h : ((D.forms v).stalk x).Deg i a) :
    ∃ α, D.Valid v α x ∧ X.Deg i α ∧ D.germ v x α = a :=
  let ⟨b,h,h',he⟩ := (D.pre v).exists_germ_deg h
  ⟨b.un,h,(D.pre_deg ..).mp h',he⟩

lemma forms_good {s} : (D.forms v).Good x s ↔
    ∃ α, D.Valid v α x ∧ ∀ᶠ y in 𝓝 x, D.germ v y α = s y :=
  (D.pre v).sheaf_good.trans
    ⟨fun ⟨b,h⟩ => ⟨b.un,h⟩, fun ⟨α,h⟩ => ⟨⟨α⟩,h⟩⟩

lemma germ_congr (h : X.Match (D.punct v x) α β) :
    D.germ v x α = D.germ v x β :=
  ((D.pre_rel v x ⟨α⟩ ⟨β⟩).mpr h).germ

lemma move_germ {y} (e : x = y) (α : X.Raw) :
    (D.forms v).move e (D.germ v x α) = D.germ v y α := by subst y; rfl

lemma deg_germ (x : v.site X) {i : ℤ} (h : X.Deg i α) :
    ((D.forms v).stalk x).Deg i (D.germ v x α) :=
  (D.pre v).deg_germ ((D.pre_deg v i ⟨α⟩).mpr h) x

namespace Valid

variable {D v}

lemma pre_good (h : D.Valid v α x) : (D.pre v).Good ⟨α⟩ x := h

lemma good_germ (h : D.Valid v α x) :
    (D.forms v).Good x (fun y => D.germ v y α) :=
  h.pre_good.germ

lemma germ_eq (h : D.Valid v α x) (k : D.Valid v β x) :
    D.germ v x α = D.germ v x β ↔ X.Match (D.punct v x) α β :=
  ((D.pre v).germ_eq h.pre_good k.pre_good).trans (D.pre_rel ..)

lemma germ_eq_zero (h : D.Valid v α x) :
    D.germ v x α = 0 ↔ X.Match (D.punct v x) α 0 :=
  (D.pre v).germ_eq_zero h.pre_good

lemma germ_add (h : D.Valid v α x) (k : D.Valid v β x) :
    D.germ v x (α+β) = D.germ v x α + D.germ v x β :=
  (D.pre v).germ_add h.pre_good k.pre_good

lemma germ_sub (h : D.Valid v α x) (k : D.Valid v β x) :
    D.germ v x (α-β) = D.germ v x α - D.germ v x β :=
  (D.pre v).germ_sub h.pre_good k.pre_good

lemma part_germ (h : D.Valid v α x) (i : ℤ) :
    ((D.forms v).stalk x).part i (D.germ v x α) = D.germ v x (X.part i α) :=
  (D.pre v).part_germ h.pre_good i

lemma d_germ (h : D.Valid v α x) :
    ((D.forms v).stalk x).d (D.germ v x α) = D.germ v x (X.d α) :=
  (D.pre v).d_germ h.pre_good

lemma germ_smul (h : D.Valid v α x) (c : v.K) :
    D.germ v x (v.val X c • α) = c • D.germ v x α :=
  (D.pre v).germ_smul h.pre_good c

lemma deg_germ (h : D.Valid v α x) (i : ℤ) :
    ((D.forms v).stalk x).Deg i (D.germ v x α) ↔ X.Match (D.punct v x) (X.part i α) α := by
  rw [DG.deg_iff, h.part_germ, (h.part i).germ_eq h]

lemma cycle_germ (h : D.Valid v α x) :
    ((D.forms v).stalk x).Cycle (D.germ v x α) ↔ X.Match (D.punct v x) (X.d α) 0 :=
  (D.pre v).cycle_germ h.pre_good

end Valid

lemma germ_sum {ι : Type*} {s : Finset ι} {f : ι → X.Raw}
    (h : ∀ i ∈ s, D.Valid v (f i) x) :
    D.germ v x (∑ i ∈ s, f i) = ∑ i ∈ s, D.germ v x (f i) := by
  change (D.pre v).germ x (addEquiv.symm _) = _
  rw [map_sum]
  exact (D.pre v).germ_sum (fun i hi => (h i hi).pre_good)

lemma vanishes_stalk (x : v.site X) (i : ℤ) :
    ((D.forms v).stalk x).Vanishes i ↔
      ∀ α, D.Valid v α x → X.Match (D.punct v x) (X.part i α) 0 :=
  (D.pre v).vanishes_stalk.trans ⟨fun h α => h ⟨α⟩, fun h a => h a.un⟩

lemma forms_ge : (D.forms v).GE 0 :=
  fun _ _ hi => (D.vanishes_stalk ..).mpr (fun _ _ => .of_eq (X.tint.nonneg hi _))

/-- A priori upper bound (real dimension); later sharpened to complex dimension. -/
lemma forms_bounded {n : ℕ} (h : X.WithinDim n) : (D.forms v).LE (2*n) :=
  fun _ _ hi => (D.vanishes_stalk ..).mpr (fun _ _ =>
    .of_eq (h.tint_bound _ (by rw [Finset.mem_Icc]; omega) _))

lemma forms_exists_le : ∃ i, (D.forms v).LE i :=
  let ⟨_,h⟩ := X.exists_withinDim; ⟨_, D.forms_bounded v h⟩

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
