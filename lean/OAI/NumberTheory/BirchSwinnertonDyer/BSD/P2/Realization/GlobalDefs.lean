module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMotion

/-!
# Global marker operators: estimates

We package the quantitative conclusions here (see Global).
Constructed using the literal comparison of jet flags, the splitting
argument and integral lifting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open BSD.P3 Marker
open BSD.SharedCat Log

variable (R : Realization) [R.World]

/-- Supported shifting operators on a unary wire. -/
abbrev Operator (x : ℝ) := Motion (R.sWire x) (R.sWire x)

/-- Quantitative estimates on the global marker calculus. -/
structure GlobalEstimates (O : ∀ x, Ops Qbar (R.Operator x)) : Prop where
  costs (x) : Costs (O x) Motion.Admits
  /-- Frequency projections. -/
  tidy_proj {ι : Type} (b : Budget ι) (x : ι → ℝ) (u : ι → Ori)
      (I : ι → NonemptyInterval ℝ) :
    TidyMotion R.plot b (fun i => (O (x i)).proj (u i) (I i))
  /-- Any valid table piece is tidy if a pole shift with controlled positive width
  is known. Even if this control holds only after precomposition with a tidy map,
  the composite is tidy. -/
  tidy_term_mul {ι : Type} {b : Budget ι} {x : ι → ℝ} {α : ι → Type}
      [∀ i, Fintype (α i)] {P : ∀ i, Palette Qbar (α i)} {u : ι → Ori}
      {g : ∀ i, R.Operator (x i)}
      (hv : ∀ i, (P i).Valid (u i)) (j : ∀ i, α i)
      (hg : TidyMotion R.plot b g) {d : ι → Pole}
      (hd : WidthOK b (fun i => (d i)⁺))
      (ha : ∀ i, ((P i).term (O (x i)) (u i) (j i) * g i).Admits (d i)) :
    TidyMotion R.plot b (fun i => (P i).term (O (x i)) (u i) (j i) * g i)
  /-- Rewrite operators. -/
  tidy_repl_mul {ι : Type} {b : Budget ι} {x : ι → ℝ}
      {u : ι → Ori} {t : ι → Qbar} {J : ι → NonemptyInterval ℝ}
      {g : ∀ i, R.Operator (x i)}
      (hg : TidyMotion R.plot b g) {d : ι → Pole}
      (hd : WidthOK b (fun i => (d i)⁺))
      (ha : ∀ i, ((O (x i)).repl (u i) (t i) (J i) * g i).Admits (d i)) :
    TidyMotion R.plot b (fun i => (O (x i)).repl (u i) (t i) (J i) * g i)

namespace GlobalEstimates

variable {R} {O : ∀ x, Ops Qbar (R.Operator x)} (H : R.GlobalEstimates O)
variable {ι : Type} {b : Budget ι} {x : ι → ℝ} {u : ι → Ori} {d : ι → Pole}
include H

theorem laws (x) : (O x).Laws (· ≠ 0) := (H.costs x).laws

theorem full (x) : (O x).Full := (H.costs x).full

theorem tidy_term {α : ι → Type} [∀ i, Fintype (α i)] {P : ∀ i, Palette Qbar (α i)}
    (hv : ∀ i, (P i).Valid (u i)) (j : ∀ i, α i)
    (hd : WidthOK b (fun i => (d i)⁺))
    (ha : ∀ i, ((P i).term (O (x i)) (u i) (j i)).Admits (d i)) :
    TidyMotion R.plot b (fun i => (P i).term (O (x i)) (u i) (j i)) := by
  simpa only [mul_one] using H.tidy_term_mul hv j
    (.one (R.tidy_sWire b x)) hd (by simpa only [mul_one])

theorem tidy_repl {t : ι → Qbar} {J : ι → NonemptyInterval ℝ}
    (hd : WidthOK b (fun i => (d i)⁺))
    (ha : ∀ i, ((O (x i)).repl (u i) (t i) (J i)).Admits (d i)) :
    TidyMotion R.plot b (fun i => (O (x i)).repl (u i) (t i) (J i)) := by
  simpa only [mul_one] using H.tidy_repl_mul (u := u) (t := t) (J := J)
    (.one (R.tidy_sWire b x)) hd (by simpa only [mul_one])

theorem tidy_tay {t : ι → Qbar} {s : ι → ℝ}
    (hd : WidthOK b (fun i => (d i)⁺))
    (ha : ∀ i, ((O (x i)).tay (u i) (t i) (s i)).Admits (d i)) :
    TidyMotion R.plot b (fun i => (O (x i)).tay (u i) (t i) (s i)) :=
  H.tidy_repl hd ha

theorem tidy_repl_proj {t : ι → Qbar} {I J : ι → NonemptyInterval ℝ}
    (hd : WidthOK b (fun i => (d i)⁺))
    (ha : ∀ i, ((O (x i)).repl (u i) (t i) (J i) * (O (x i)).proj (u i) (I i)).Admits (d i)) :
    TidyMotion R.plot b
      (fun i => (O (x i)).repl (u i) (t i) (J i) * (O (x i)).proj (u i) (I i)) :=
  H.tidy_repl_mul (H.tidy_proj ..) hd ha

end GlobalEstimates
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
