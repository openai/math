module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Bulk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Assay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull
public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.LField.Basic

/-!
# Eligibility by a small coupon at a chosen multisite bath

Interface to clients producing quiz wins in the common system.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Topology _root_.NumberField Tensor

variable {E B F : Type} [Field F] [NumberField F]

/-- A small coupon page gives a win in *any* pure system covering
small pages in a realization if it has the bulk & touch promises. -/
def Bankable (u : RawX F E) (p : Parcel) (h : ℝ)
    (s : Assay F B) {m : B → ℕ+} (ℓ : Layout E m) (b : B) : Prop :=
  ∃ (A : Row s.C) (x : s.Page m A), A.Same (s.bath b) ∧ x.Small ∧
    ∀ (G : Sheet F) (H : G.Sym s m),
      Bulk ℓ u H → Touch ℓ u H x →
      ∀ (R : H.volume.Realization) (S : LMS s.fabric.C)
        (e : S.Embedding (s.fabric.pull R.S)), S.Pure →
        (∀ (D : Row s.fabric.C) (y : s.Page m (s.fabric.drop D)),
          y.Small → ∃ z : S D, s.fabric.view (e z) = R.point y) →
        ∃ D : Row s.fabric.C, D.dim = 1 ∧ p.Won S D h

/-- An issue is a tape format in the pool such that, whenever a label
is set to this format, one can issue a small coupon. -/
def CanIssue (u : RawX F E) (pool : Set E) (p : Parcel) (h : ℝ) : Prop :=
  ∃ (n : ℕ+) (D : Format E (Fin n.val)), ↑D.support ⊆ pool ∧
    ∀ {B : Type} (s : Assay F B) {m} (ℓ : Layout E m) (b : B), ℓ.On pool →
      (⟨m b, ℓ.book b⟩ : Σ i : ℕ+, Format E (Fin i.val)) = ⟨n, D⟩ →
      Bankable u p h s ℓ b

variable [PseudoMetricSpace E]

/-- Eligibility criterion. Every located totally complex field,
with the restricted global price, permits issues at all small scales. -/
def Eligible (r : Runway E) (pool : Set E) (g : Price E (AlgClosure ℚ)) (p : Parcel) : Prop :=
  ∀ (K : LField) [IsTotallyComplex K], (g.over K.emb).MetricLaw .trivial →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), CanIssue (r.ofPrice (g.over K.emb)) pool p h

/-- Backdrop common to all parcel requests. -/
structure Underwritten [SMul ℝ E] (r : Runway E) (pool : Set E) (g : Price E (AlgClosure ℚ)) :
    Prop where
  geo : g.IsAdelic .all ∅
  plane : ∃ e : ℂ → E, Isometry e ∧ (∀ t : ℝ, e t = r.far t) ∧ e Complex.I ∈ pool
  cover : ∃ k, r.Cover pool k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
