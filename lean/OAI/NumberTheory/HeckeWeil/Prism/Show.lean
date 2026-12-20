module

public import OAI.NumberTheory.HeckeWeil.Prism.Sensor
public import OAI.NumberTheory.HeckeWeil.Prism.Therm

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T OAI.NumberTheory.Transcendence.Tensor

attribute [local instance] Sensor.decided

/-- Convert a displayed exposure to physical units,
at temperature scale r (typically 1/√N) and depth B. -/
def PL.phys (f : PL Plane) (r B : ℝ) : PL Site :=
  (r / B) • ⟨(fun x => f (B • x.ofLp.2)), by
    induction f using PL.induction with
    | pair p =>
      convert IsPL.pair ⟨cloud B p.site, p.b⟩ using 1
      ext x
      simp [Pair.apply_def, real_inner_smul_right, cloud,
          WithLp.prod_inner_apply, real_inner_smul_left]
    | sup _ _ i j => exact i.sup j
    | inf _ _ i j => exact i.inf j⟩

lemma PL.phys_apply (f : PL Plane) (r B : ℝ) (x) :
    f.phys r B x = (r / B) * f (B • x.ofLp.2) := rfl

variable {L M V K : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Profile conversion. -/
def Sensor.phys (s : Sensor Plane L K) (r B : ℝ) : Sensor Site L K :=
  ⟨s.q, s.h.phys r B, s.e.phys r B, s.y⟩

/-- Convert sensors. -/
def Kit.phys (c : Kit Plane L K) (r B : ℝ) : Kit Site L K :=
  c.image (·.phys r B)

namespace Kit

/-- Independent pair. -/
def pair (c : Kit V L K) (d : Kit V M K) : Kit V (L × M) K :=
  c.pull Prod.fst ∪ d.pull Prod.snd

/-- Score can be built additively from sensor partitions. -/
inductive Scores (c : Kit V L K) : (L → ℝ) → Prop
| const (r) : Scores c (fun _ => r)
| basic {s f} : s ∈ c → SetoidHas s.q f → Scores c f
| add {f g} : Scores c f → Scores c g → Scores c (f + g)

/-- Common Lipschitz bound. -/
def Lip (c : Kit V L K) (R : ℝ) : Prop :=
  ∀ s ∈ c, LipschitzWith R.toNNReal s.h ∧ LipschitzWith R.toNNReal s.e

variable [Field K]

/-- Valid with bound. -/
structure Ready (c : Kit V L K) (v : K → ℝ) (R : ℝ) : Prop where
  ok : c.OK v
  nonneg : 0 ≤ R
  lip : c.Lip R

end Kit

end OAI.NumberTheory.HeckeWeil.Prism
