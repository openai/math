module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.Filter Filter Topology

namespace Macro

variable {I : Type} {e : Macro I}

/-!
# Grid endpoints: common vocabulary

The input diamond `GermDiamond` has weights (length above meet) 0,1,1,2; after
clipping it will have weights 0,1/2,1/2,1.
-/

/-- Dyadic restriction used on both sides. -/
def Dy (e : Macro I) : Prop :=
  ∀ᶠ i in e.filter, ∃ p : ℕ, (e.s i).k = (2 ^ p) ^ 2

namespace Roll

variable {J : Span}

/-- Marker-like uniform tails. -/
structure Step (x : e.Roll J (Fin 2)) : Prop where
  cool : x.Cool 0
  warm : x.Warm 0

/-- Quantitative amplification across the interval [m,x]. -/
def Amplify (c : ℝ) (x m : e.Roll J (Fin 2)) : Prop :=
  ∀ (d : I → ℕ) (b : ℝ), b < 1 →
    Tendsto (fun i => Real.log (1 + (d i : ℝ)) / (e.s i).r) e.filter (𝓝 b) →
    Dim.ofReal _ (c - 2*b) ≤ (x.dilate (fun i => d i * Real.log 2)).full.D m.full

end Roll

/-- Active-band lens used as a finite resolution witness. -/
def active (e : Macro I) : Strip I (Fin 2) :=
  fun i _ => ⟨-(Nat.log 2 (e.s i).k : ℤ), 0, by omega⟩

/-- Lattice-theoretic seed diamond. -/
structure GermDiamond (e : Macro I) (M A B J : e.Roll .unit (Fin 2)) : Prop where
  step : M.Step
  meet : M.full = A.full ⊓ B.full
  join : J.full = A.full ⊔ B.full
  left : A.full.len = M.full.len + 1
  right : B.full.len = M.full.len + 1
  hot : J.restrict e.active = e.full.anchor _ 1
  amp : Roll.Amplify 2 J M

end Macro

namespace Span

/-- Output temperature caps. -/
def core : Span := ⟨1/4,3/4, by norm_num, by norm_num⟩

lemma core_le_unit : core ≤ unit := ⟨by norm_num [core], by norm_num [core]⟩

@[simp] lemma core_lo : core.lo = 1/4 := rfl
@[simp] lemma core_hi : core.hi = 3/4 := rfl

@[simp] lemma core_width : core.width = 1/2 := by norm_num [width]

end Span

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
