module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {B : EvalBase} {G : QGroup}

/-- Normalized tape-kernel cost, at actual width. -/
abbrev Price (G : QGroup) := ℝ → Profile G → EReal

/-- Normalized slot charge, at width zero. Used on profiles below the box. -/
abbrev Charge (G : QGroup) := Box → Profile G → EReal

/-- Local shifted integral. -/
def overlap (P Q : Profile G) (x : Z G) : ℝ :=
  ∫ z, z.R * P z * Q (z*x) ∂kappa G

/-- Local correlation with positive shifts by prime powers 1 and 2 only. -/
def savings (R : Rotation B G) (P Q : Profile G) (p : B.good) : ℝ :=
  logPrime p * ∑ j ∈ Finset.Icc 1 2,
    ∫ ω, overlap P Q ((R.α ⟨p, ω⟩) ^ (j : ℕ)) ∂(B.μ p)

structure CollisionLaw (R : Rotation B G) (h : Price G) (c : Charge G) : Prop where
  ae {P Q : Profile G} (heq : P =ᵐ[kappa G] Q) {w} (hw : 0 < w) :
    h w P = h w Q
  zero {w} (hw : 0 < w) : h w 0 = 0
  limit {P : Profile G} (hP : P.Lsc) {A : Box} (hA : P ≤ A.profile) :
    Tendsto (fun w => h w P - ↑(w * P.comass : ℝ)) atTop (𝓝 (c A P))

  lsc (A : Box) : LowerSemicontinuous (c A)
  lattice (A : Box) (P Q : Profile G) :
    c A (P ⊔ Q) + c A (P ⊓ Q) ≤ c A P + c A Q
  box (A : Box) : c A A.profile ≠ ⊤
  bump {U : Set (Z G)} (hU : U ∈ 𝓝 (1 : Z G)) :
    ∃ P : Profile G, P.Lsc ∧ P.support ⊆ U ∧ 0 < P 1 ∧
      ∃ A : Box, P ≤ A.profile ∧ c A P ≠ ⊤

  collision {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (hd : P ⊓ Q = 0)
      {A : Box} (ha : Q ≤ A.profile) (hq : c A Q ≠ ⊤)
      {w : ℝ} (hw : (P + Q).mass < w) (hfin : h w P ≠ ⊤)
      (T : Finset B.good) :
    h w (P+Q) ≤
      h w P + ↑(w * Q.comass : ℝ) + c A Q - ↑(∑ p ∈ T, savings R P Q p)

/-- Properties from the kernel theorem. -/
structure ScalingLaw (h : Price G) : Prop where
  lower {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ h w P
  rt {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) (y : Z G) :
    h w (P.rt y) = ↑y.R * h w P
  scale {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) {r : ℝ} (hr : 0 < r) :
    h (r*w) (P.scale r) = ↑(r^2 : ℝ) * h w P

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
