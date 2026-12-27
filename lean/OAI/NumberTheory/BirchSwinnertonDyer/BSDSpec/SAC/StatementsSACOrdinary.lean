module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSensors

/-!
# Joint lengths: compatibility with ordinary sections

We give the explicit list meaning of the prescribed lengths of the
flag expressions. We only need weak levels to specify all laws
(strict levels by limits from above).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open Filter
open scoped ENNReal

/-- Working number fields. -/
structure FieldOfWork where
  K : IntermediateField ℚ Qbar
  [finite : NumberField K]

attribute [instance] FieldOfWork.finite

instance : CoeSort FieldOfWork Type := ⟨fun F => F.K⟩

/-- Place profile. -/
abbrev Profile := {p : Pole // Pin p}

abbrev Direction := {p : Pole // Pin p ∧ 0 < p}

/-- Descends to F (for place poles). -/
def Over (p : Pole) (F : FieldOfWork) : Prop :=
  ∀ v w : Place Qbar, (∀ x : F, v.val x = w.val x) →
    p.val (.inl v) = p.val (.inl w)

/-- Every arithmetic profile at F pulls up to a pole. -/
def CoversProfiles : Prop :=
  ∀ (F : FieldOfWork) (a : Place F → ℝ), (Function.support a).Finite →
    ∃ p : Profile, Over p.val F ∧
      ∀ (v : Place Qbar) (w : Place F), (∀ x : F, v.val x = w.val x) →
        p.val.val (.inl v) = a w


namespace Ordinary

variable {I : Type} (s : I → Slot)

abbrev Marker := Direction ⊕ ((i : I) × (s i).P.Point)

abbrev Bases := ∀ i, (s i).P.Splitting

/-- List at one scale, in the tensor basis, uses one coordinate per tuple. -/
abbrev Frame (G : Bases s) (n : ℕ) :=
  ∀ i, (G i).Mon ⌊(s i).a * n.factorial / (s i).P.deg⌋₊

variable {s}

structure Condition (s : I → Slot) where
  p : Profile
  e : Expr (Marker s)
  t : ℝ

def rational (F : FieldOfWork) {P : Pencil} (x : P.Point) : Prop :=
  ∃ (f : P.K →+* F) (h : F.K.val.toRingHom.comp f = P.j)
    (y : P.Pt f), P.map _ h y = x

def Ready (F : FieldOfWork) (c : Condition s) : Prop :=
  Over c.p.val F ∧ c.e.UsesOnly (fun
    | .inl d => Over d.val F
    | .inr ⟨_,x⟩ => rational F x)

/-- The pencil fields are in F. -/
def Based (s : I → Slot) (F : FieldOfWork) : Prop :=
  ∀ i x, (s i).P.j x ∈ F.K

variable (u : Ultrafilter ℕ) (F : FieldOfWork) (G : Bases s)

abbrev Lists (G : Bases s) (L : ℕ → Type) :=
  (n : ℕ) → L n → Frame s G n → Qbar

variable {L : ℕ → Type}

/-- Rate of cardinality of range. The list index sets L n must be finite. -/
def rate (a : Lists G L) : ℝ≥0∞ :=
  limUnder u.toFilter fun n =>
    ENNReal.ofReal (Real.log (Set.range (a n)).ncard /
      (n.factorial * (Nat.card (Frame s G n) : ℝ) * degree F))

/-- Bounds on the coefficients at profile p. Integrality outside
a fixed finite set; place by place, upper exponential rate ≤ p,
uniformly over coordinates and entries. Thus an o(n!) additive error
in the exponent, which need not depend on the place as there are
only finitely many places (of F) of concern. All conditions are
understood at the ultrafilter, as is field membership. -/
def BoundedAt (p : Pole) (a : Lists G L) : Prop :=
  (∀ᶠ n in u.toFilter, ∀ i m, a n i m ∈ F.K) ∧
  (∃ S : Finset (ℚ → ℝ), ∀ᶠ n in u.toFilter,
    ∀ i m, ∀ v : Place Qbar, base v ∉ S → v.val (a n i m) ≤ 1) ∧
  ∀ (v : Place Qbar) (ε : ℝ), 0 < ε → ∀ᶠ n in u.toFilter,
    ∀ i m, v.val (a n i m) ≤ Real.exp (n.factorial * (p.val (.inl v) + ε))

open Classical in
/-- Vanishing in slot i, other factors unrestricted: test each slice. -/
def Vanishes (i : I) (x : (s i).P.Point) (t : ℝ) (a : Lists G L) : Prop :=
  ∀ᶠ n in u.toFilter, ∀ j m,
    (s i).P.Vanishes (G i) x ⌊n.factorial * t⌋₊
      (fun g => a n j (Function.update m i g))

variable (p : Pole)

/-- Test on the class of a list bounded at p.
Lists being identified modulo negligible range of differences,
“sum” means existence of a decomposition modulo that equivalence. -/
def weak : Expr (Marker s) → ℝ → Lists G L → Prop
  | .atom (.inl d), t, a =>
    ∃ b, rate u F G (a-b) = 0 ∧ BoundedAt u F G (p - t⁺ • d.val) b
  | .atom (.inr ⟨i,x⟩), t, a =>
    ∃ b, rate u F G (a-b) = 0 ∧ BoundedAt u F G p b ∧ Vanishes u G i x t b
  | .const c, t, a => t ≤ c ∨ rate u F G a = 0
  | .shift e c, t, a => weak e (t-c) a
  | .scale e c _, t, a => weak e (t/c) a
  | .inf e f, t, a => weak e t a ∧ weak f t a
  | .add e f, t, a =>
    ∀ r s, r+s < t → ∃ b c, rate u F G (b+c-a) = 0 ∧
      BoundedAt u F G p b ∧ BoundedAt u F G p c ∧ weak e r b ∧ weak f s c

variable {D : Type}

/-- Range rates witnessed by lists satisfying all the conditions.
We compare the levels in the common top profile p. -/
def rates (c : D → Condition s) : Set ℝ≥0∞ :=
  {r | ∃ (L : ℕ → Type) (_ : ∀ n, Fintype (L n)) (a : Lists G L),
    rate u F G a = r ∧ BoundedAt u F G p a ∧
    ∀ i, ∃ b, rate u F G (a-b) = 0 ∧ BoundedAt u F G (c i).p.val b ∧
      weak u F G (c i).p.val (c i).e (c i).t b}

open CategoryTheory Limits

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] meetSet joinSet

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Length C]
variable (w : Weights) {W : Pole ⥤ C} (J : Jets W)

def marks (A : Pole) : Marker s → ℝ → Subobject (W.obj A)
  | .inl d, t =>
    lower W A (show 0 ≤ t⁺ • d.val from fun l => mul_nonneg (posPart_nonneg t) (d.prop.2.le l))
  | .inr ⟨i,x⟩, t => J.level A (s i) x t

/-- The expression level at the translated pole, then mapped into p+z. -/
def cut (z : Pole) (c : Condition s) (h : c.p.val ≤ p) :
    Subobject (W.obj (p+z)) :=
  imageSubobject
    ((c.e.weak (marks J (c.p.val+z)) c.t).arrow ≫ inc W (add_le_add_left h z))

variable {p}

/-- Ordinary section laws. In any finite list of slots, use distinct
entries (up to isomorphism; to repeat a pencil at a given width use
different repetition indices). Thus in particular one may take
representatives for all the pencils and use all the slots on them.

Take any splitting bases, any finite list of conditions (place profile,
expression, threshold), any upper profile and any translation by an
arbitrary pole of width zero. Work over any common number field for
the data (over which the bases are defined).
Then in the category the length of the intersection of the levels
(at the translated poles) equals the maximum of the rates computed with
ordinary sections (at the indicated profiles). -/
structure Laws : Prop where
  covers : CoversProfiles
  /-- The weak and strict jet levels agree, even at the endpoint. -/
  strict (A s x t) : J.level A s x t = ⨆ r, ⨆ (_ : t < r), J.level A s x r
  geometry (P : Pencil) :
    0 < P.deg ∧ P.zeros = P.deg ∧ ∃ G : P.Splitting, G.Over (Set.range P.j)
  field {I D : Type} [Finite I] [Finite D] (s : I → Slot) (G : Bases s)
    (p : Profile) (c : D → Condition s) :
    ∃ F : FieldOfWork, Based s F ∧ Over p.val F ∧
      (∀ i, Ready F (c i)) ∧ ∀ i, (G i).Over F.K
  lengths {I D : Type} [Finite I] [Finite D] (s : I → Slot)
    (distinct : Pairwise fun i j => ¬ (s i).Same (s j))
    (G : Bases s)
    (p : Profile) (c : D → Condition s) (h : ∀ i, (c i).p.val ≤ p.val)
    (z : Pole) (zero : w.width z = 0)
    (F : FieldOfWork) (based : Based s F)
    (overF : Over p.val F) (ready : ∀ i, Ready F (c i))
    (basis : ∀ i, (G i).Over F.K) :
    IsGreatest (rates u F G p.val c)
      (ENNReal.ofReal (size (⨅ i, cut p.val J z (c i) (h i))))

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
