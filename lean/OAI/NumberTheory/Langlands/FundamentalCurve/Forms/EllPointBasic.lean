module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQBasic

/-!
# Elliptic points for harmonic sections — interface

Core data for "bills" and "symbols" (Paper 2 §§57,70, Paper 3 §10)
coming from the elliptic curve. We package them here in a class
`Points k` to keep dependencies of definitions light.

Interpretation in the intended instance on an algebraically closed
`k` of characteristic zero:

* `Phi R`: rationalized group of R-points of E, with Gaussian action.
* `a : BillAtom k n`: the data that must be fixed in a *summand* of a bill,
  namely an abelian variety J, a map J → E, a generated symmetric ample
  line L on J with h⁰(L)=1+n.
* `a.Coord f p u`: for some J-point on the source of f representing p
  by the fixed map, u gives its L-coordinates in some k-basis, with frame
  over the target of f. Here p does not yet include a rational coefficient.
* `BillAtom.theta k`: E with twice-origin line and identity map.

The class itself includes only functoriality and elementary properties of
these data, with further properties to be stated separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

/-- Core data for elliptic bills. -/
class Points (k : Type) [Field k] where
  obj : CommAlgCat.{0} k → Type
  [addGroup (R) : AddCommGroup (obj R)]
  [module (R) : Module ℚ (obj R)]
  [lcqModule (R : CommAlgCat.{0} k) : Module (LCQ R) (obj R)]
  i {R} : obj R →ₗ[ℚ] obj R
  i_i {R} (p : obj R) : i (i p) = -p
  i_lcq_smul {R : CommAlgCat.{0} k} (z : LCQ R) (p : obj R) : i (z • p) = z • i p
  map {R S} : (R ⟶ S) → (obj R →ₗ[ℚ] obj S)
  map_id {R} (p : obj R) : map (𝟙 _) p = p
  map_comp {R S T} (f : R ⟶ S) (g : S ⟶ T) (p : obj R) :
    map (f ≫ g) p = map g (map f p)
  map_i {R S} (f : R ⟶ S) (p : obj R) : map f (i p) = i (map f p)
  map_lcq_smul {R S : CommAlgCat.{0} k} (f : R ⟶ S) (z : LCQ R) (p : obj R) :
    map f (z • p) = LCQ.map f.hom.toRingHom z • map f p
  map_injective {R S : CommAlgCat.{0} k} {f : R ⟶ S} :
    Function.Injective f → Function.Injective (map f)
  bijective_pi {ι : Type} [Finite ι] {R} {S : ι → CommAlgCat.{0} k} (f : ∀ j, R ⟶ S j) :
    Function.Bijective (fun r : R => fun j => f j r) →
    Function.Bijective (fun p : obj R => fun j => map (f j) p)
  atom : ℕ → Type 1
  theta : atom 1
  turn {n} : atom n → atom n
  coord {n} : atom n → ∀ {R S}, (R ⟶ S) → obj R → (Option (Fin n) → S) → Prop
  coord_spans {n} {a : atom n} {R S} {f : R ⟶ S} {p u} :
    coord a f p u → Ideal.span (Set.range u) = ⊤
  coord_map {n} {a : atom n} {R S R' S'} {f : R ⟶ S} {g : R' ⟶ S'}
      (r : R ⟶ R') (s : S ⟶ S') {p u} :
    f ≫ s = r ≫ g → coord a f p u → coord a g (map r p) (fun j => s (u j))
  coord_zero {n} (a : atom n) {R S} (f : R ⟶ S) : coord a f 0 (fun _ => 1)
  coord_turn {n} {a : atom n} {R S} {f : R ⟶ S} {p u} :
    coord a f p u → coord (turn a) f (i p) u

attribute [implicit_reducible] Points.addGroup Points.module Points.lcqModule
attribute [instance] Points.addGroup Points.module Points.lcqModule

variable {k : Type} [Field k] [Points k] {n : ℕ} {R S T : CommAlgCat.{0} k}

/-- Rationalized elliptic points. -/
abbrev Phi (R : CommAlgCat.{0} k) : Type := Points.obj R

namespace Phi

/-- Action of i. -/
def i : Phi R →ₗ[ℚ] Phi R := Points.i

@[simp] lemma i_i (p : Phi R) : i (i p) = -p := Points.i_i _

lemma i_lcq_smul (z : LCQ R) (p : Phi R) : i (z • p) = z • i p := Points.i_lcq_smul _ _

/-- Extension of scalars. -/
def map (f : R ⟶ S) : Phi R →ₗ[ℚ] Phi S := Points.map f

@[simp] lemma map_id (p : Phi R) : map (𝟙 _) p = p := Points.map_id _

@[simp] lemma map_comp (f : R ⟶ S) (g : S ⟶ T) (p : Phi R) :
    map (f ≫ g) p = map g (map f p) := Points.map_comp _ _ _

@[simp] lemma map_i (f : R ⟶ S) (p : Phi R) : map f (i p) = i (map f p) := Points.map_i _ _

lemma map_lcq_smul (f : R ⟶ S) (z : LCQ R) (p : Phi R) :
    map f (z • p) = LCQ.map f.hom.toRingHom z • map f p := Points.map_lcq_smul _ _ _

lemma map_injective {f : R ⟶ S} (hf : Function.Injective f) :
    Function.Injective (map f) := Points.map_injective hf

lemma bijective_pi {ι : Type} [Finite ι] {S : ι → CommAlgCat.{0} k} (f : ∀ j, R ⟶ S j)
    (h : Function.Bijective (fun r : R => fun j => f j r)) :
    Function.Bijective (fun p : Phi R => fun j => map (f j) p) := Points.bijective_pi _ h

instance [Subsingleton R] : Subsingleton (Phi R) := by
  let f : ∀ _ : Empty, R ⟶ R := fun _ => 𝟙 _
  have h := (bijective_pi f ⟨fun _ _ _ => Subsingleton.elim .., fun _ =>
    ⟨0, Subsingleton.elim ..⟩⟩).injective
  exact ⟨fun _ _ => h (Subsingleton.elim ..)⟩

end Phi

variable (k) in
/-- A bill atom. -/
abbrev BillAtom (n : ℕ) : Type 1 := Points.atom k n

namespace BillAtom

variable (k) in
/-- The twice-origin atom. -/
def theta : BillAtom k 1 := Points.theta

/-- Compose the fixed map J → E with i. -/
def turn (a : BillAtom k n) : BillAtom k n := Points.turn a

/-- Coordinatization relation. -/
def Coord (a : BillAtom k n) (f : R ⟶ S) (p : Phi R) (u : Option (Fin n) → S) : Prop :=
  Points.coord a f p u

lemma coord_zero (a : BillAtom k n) (f : R ⟶ S) :
    a.Coord f 0 (fun _ => 1) := Points.coord_zero _ _

namespace Coord

variable {a : BillAtom k n} {f : R ⟶ S} {p : Phi R} {u : Option (Fin n) → S}

lemma spans (h : a.Coord f p u) : Ideal.span (Set.range u) = ⊤ := Points.coord_spans h

lemma map (h : a.Coord f p u) {R' S' : CommAlgCat.{0} k} {g : R' ⟶ S'}
    (r : R ⟶ R') (s : S ⟶ S') (e : f ≫ s = r ≫ g) :
    a.Coord g (Phi.map r p) (fun j => s (u j)) := Points.coord_map _ _ e h

lemma post (h : a.Coord f p u) (s : S ⟶ T) :
    a.Coord (f ≫ s) p (fun j => s (u j)) := by
  simpa only [Phi.map_id] using h.map (𝟙 _) s (Category.id_comp _).symm

lemma apply (h : a.Coord f p u) : a.Coord (𝟙 _) (Phi.map f p) u :=
  h.map f (𝟙 _) rfl

lemma push {u : Option (Fin n) → R} (h : a.Coord (𝟙 _) p u) (g : R ⟶ T) :
    a.Coord (𝟙 _) (Phi.map g p) (fun j => g (u j)) := h.map g g (by simp)

lemma turn (h : a.Coord f p u) : a.turn.Coord f (Phi.i p) u := Points.coord_turn h

end Coord

end BillAtom

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
