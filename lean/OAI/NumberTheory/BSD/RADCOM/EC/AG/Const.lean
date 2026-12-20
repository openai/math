module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Fn
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Universal constancy of regular functions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

/-- Just the property of universally having pointwise-constant regular functions.
No topological content or nonemptiness required. -/
class ProperConnected (X : Space A) : Prop where
  base_const : ∀ {B : Type} [CommRing B] (φ : A →+* B)
    (s : (X.base φ).Fn), s ∈ (X.base φ).Reg →
    ∀ {R} (x y : X.base φ R), s x = s y

variable {X Y Z : Space A}

instance [X.ProperConnected] (φ : A →+* B) : (X.base φ).ProperConnected where
  base_const ψ := ProperConnected.base_const (X := X) (ψ.comp φ)

theorem reg_const [X.ProperConnected] {s : X.Fn} (h : s ∈ X.Reg)
    {R} (x y : X R) : s x = s y :=
  ProperConnected.base_const (X := X) (.id A) s h x y

theorem reg_comap_const [X.ProperConnected] {s : X.Fn} (h : s ∈ X.Reg)
    (f g : Y ⟶ X) : f.comap s = g.comap s :=
  Fn.ext _ _ fun _ => reg_const h _ _

instance : (pt A).ProperConnected where
  base_const _ _ _ _ _ _ := rfl

/-- Constructor testing pairs of global points over local bases. -/
theorem properConnected_of_local
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B)
      (s : (X.base φ).Fn), s ∈ (X.base φ).Reg →
      ∀ x y : pt B ⟶ X.base φ, s (value x) = s (value y)) :
    X.ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    induction R using LR.induction_self with
    | step C ψ =>
      let f := ψ.comp φ
      have hh := h C f ((X.base φ).extend ψ s) (extend_reg ψ hs)
        (ofValue (X := X.base f) x) (ofValue (X := X.base f) y)
      rw [value_ofValue, value_ofValue] at hh
      exact hh

theorem ProperConnected.of_retract [X.ProperConnected] (i : Y ⟶ X) (p : X ⟶ Y)
    (h : i ≫ p = 𝟙 Y) : Y.ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    have hh := reg_const ((p.base φ).comap_reg hs) (i.base φ x) (i.base φ y)
    change s ((i ≫ p).base φ x) = s ((i ≫ p).base φ y) at hh
    rw [h] at hh
    exact hh

theorem ProperConnected.of_iso [X.ProperConnected] (e : X ≅ Y) : Y.ProperConnected :=
  ProperConnected.of_retract e.inv e.hom e.inv_hom_id

private theorem prod_aux [X.ProperConnected] [Y.ProperConnected] [IsLocalRing A]
    {s : (X.prod Y).Fn} (h : s ∈ (X.prod Y).Reg)
    (x y : pt A ⟶ X.prod Y) : s (value x) = s (value y) :=
  calc
    _ = s (R := LR.self A) ((value y).1, (value x).2) :=
      reg_const ((Hom.pair (𝟙 X) (X.toPt ≫ x ≫ snd _ _)).comap_reg h)
        (value x).1 (value y).1
    _ = _ := reg_const ((Hom.pair (Y.toPt ≫ y ≫ fst _ _) (𝟙 Y)).comap_reg h)
      (value x).2 (value y).2

instance [X.ProperConnected] [Y.ProperConnected] : (X.prod Y).ProperConnected :=
  properConnected_of_local fun _ _ _ φ _ hs => prod_aux (X := X.base φ) (Y := Y.base φ) hs

variable {ι : Type} {F : ι → Space A} {R : LR A}

open Filter

private theorem germ_local (U : Ultrafilter ι) [IsLocalRing A] :
    IsLocalRing (Germ (U : Filter ι) A) := by
  classical
  let l : Filter ι := U
  have unit (a : ι → A) (h : ∀ᶠ i in l, IsUnit (a i)) :
      IsUnit (a : Germ l A) := by
    let b := fun i => if hu : IsUnit (a i) then (↑hu.unit⁻¹ : A) else 0
    refine IsUnit.of_mul_eq_one b ?_
    change ((a * b : ι → A) : Germ l A) = ↑(1 : ι → A)
    exact Germ.coe_eq.mpr (h.mono fun i hi => by
      change a i * b i = 1
      simpa only [b, dite_eq_left hi] using hi.mul_val_inv)
  constructor
  intro a b
  refine Germ.inductionOn₂ a b ?_
  intro f g e
  have he : f + g =ᶠ[l] 1 := Germ.coe_eq.mp e
  have hor : ∀ᶠ i in l, IsUnit (f i) ∨ IsUnit (g i) :=
    he.mono fun _ hi => IsLocalRing.isUnit_or_isUnit_of_add_one hi
  exact (Ultrafilter.eventually_or.mp hor).imp (unit f) (unit g)

/-- Grid compactness for infinite products: finite-coordinate approximants
have the same grid image as their target, with diagonal scalar map injective.
This allows propagation of zeros of regular functions or sections. -/
theorem grid_pi_limit (x : pi F R) (z : Finset ι → pi F R)
    (h : ∀ t i, i ∈ t → z t i = x i) :
    ∃ (S : LR A) (g : Grid (fun _ : Finset ι => R) S),
      Function.Injective (fun a : R => g (fun _ => a)) ∧
        (pi F).map g z = (pi F).map g (fun _ => x) := by
  classical
  let U : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  let l : Filter (Finset ι) := U
  let q : (Finset ι → R) →+* Germ l R := Germ.coeRingHom l
  let S : LR A := {
    carrier := Germ l R
    loc := germ_local U
    alg := (q.comp (algebraMap A (Finset ι → R))).toAlgebra
  }
  let src := fun _ : Finset ι => R
  let : Algebra A S := S.alg
  let g : Grid src S := ⟨q, fun _ => rfl⟩
  refine ⟨S, g, ?_, ?_⟩
  · intro a b e
    have he : (fun _ => a) =ᶠ[l] fun _ => b := Germ.coe_eq.mp e
    exact he.exists.choose_spec
  · funext i
    change (F i).map g (fun t => z t i) = (F i).map g (fun _ => x i)
    let p : ∀ t, Grid src (src t) := fun t => Grid.proj src (insert i t)
    have hg : Grid.thenMap p g = g := by
      apply AlgHom.ext
      intro a
      change q (fun t => a (insert i t)) = q a
      apply Germ.coe_eq.mpr
      apply (Ultrafilter.of_le _)
      change ∀ᶠ t : Finset ι in atTop, a (insert i t) = a t
      refine (eventually_ge_atTop ({i} : Finset ι)).mono fun t ht => ?_
      have hi := Finset.singleton_subset_iff.mp ht
      rw [Finset.insert_eq_of_mem hi]
    calc
      _ = (F i).map (Grid.thenMap p g) (fun t => z t i) := by rw [hg]
      _ = _ := by
        rw [map_thenMap]
        congr 1
        funext t
        rw [show p t = Grid.proj src (insert i t) from rfl, map_proj]
        exact h _ _ (Finset.mem_insert_self _ _)

/-- Insert a variable in one coordinate. -/
def vary (x : pt A ⟶ pi F) (j : ι) : F j ⟶ pi F := by
  classical
  exact Hom.pi (Function.update (fun i => (F j).toPt ≫ x ≫ proj F i) j (𝟙 (F j)))

@[simp] theorem vary_same (x : pt A ⟶ pi F) (j : ι) (y : F j R) :
    vary x j y j = y := by
  classical
  simp [vary]

theorem vary_ne (x : pt A ⟶ pi F) {i j : ι} (h : i ≠ j) (y : F j R) :
    vary x j y i = x (R := R) () i := by
  classical
  simp [vary, h]
  rfl

theorem vary_eq [IsLocalRing A] (x y : pi F (LR.self A)) (j : ι)
    (h : ∀ i, i ≠ j → x i = y i) :
    vary (ofValue x) j (y j) = y := by
  funext i
  by_cases he : i = j
  · subst i; exact vary_same ..
  rw [vary_ne _ he]
  change value (ofValue x) i = _
  rw [value_ofValue]
  exact h i he

private theorem pi_aux [∀ i, (F i).ProperConnected] [IsLocalRing A]
    {s : (pi F).Fn} (hs : s ∈ (pi F).Reg)
    (x y : pi F (LR.self A)) : s x = s y := by
  classical
  let z : Finset ι → pi F (LR.self A) :=
    fun t i => if i ∈ t then x i else y i
  have hz (t : Finset ι) : s (z t) = s y := by
    induction t using Finset.induction_on with
    | empty =>
      have e : z ∅ = y := by funext i; simp [z]
      rw [e]
    | @insert j t _ ih =>
      have e := reg_const ((vary (ofValue (z t)) j).comap_reg hs)
        (z (insert j t) j) (z t j)
      have h (i : ι) (hne : i ≠ j) : z t i = z (insert j t) i := by
        simp [z, hne]
      rw [Hom.comap_apply, Hom.comap_apply, vary_eq _ _ _ h,
        vary_eq _ _ _ (fun _ _ => rfl)] at e
      exact e.trans ih
  obtain ⟨S,g,hinj,he⟩ := grid_pi_limit x z (fun _ _ h => ite_eq_left h)
  apply hinj
  change g (fun _ => s x) = g (fun _ => s y)
  rw [← mem_Reg.mp hs g (fun _ => x), ← he, mem_Reg.mp hs]
  exact congrArg g (funext hz)

instance [∀ i, (F i).ProperConnected] : (pi F).ProperConnected :=
  properConnected_of_local fun _ _ _ φ _ hs x y =>
    pi_aux (F := fun i => (F i).base φ) hs (value x) (value y)

end OAI.NumberTheory.BSD.RADCOM.AG.Space
