module

public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.FiberJet
public import OAI.Analysis.AsymptoticField.Vacuum

/-!
# Matching and gluing across a boundary

We will use this at the vacuum boundaries of Paper II §A16.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Verify

open Set Filter Function
open Analysis.AsymptoticField
open scoped Topology FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Gluing -/

/-- A closed splitting of `D`. -/
structure Split (D A B : Set X) : Prop where
  union : A ∪ B = D
  left : OpenRep (D \ A)
  right : OpenRep (D \ B)
  isOpen : IsOpen D

/-- Regular on some open extension; in particular all the jets used below
will be computed with `univ`. -/
def RegPast (f : X → Y) (A : Set X) : Prop := ∃ S, IsOpen S ∧ A ⊆ S ∧ RegularOn f S

/-- All jets agree on `A`. -/
def JetAgree (A : Set X) (f g : X → Y) : Prop :=
  ∀ vs, EqOn (cds univ vs f) (cds univ vs g) A

section

variable {D A B : Set X} {f g h : X → Y}

theorem RegPast.atPt (hf : RegPast f A) {x} (hx : x ∈ A) : RegularAt f x :=
  let ⟨_, ho, ha, hr⟩ := hf; hr.regAt (ho.mem_nhds (ha hx))

theorem RegPast.cdsNI (hf : RegPast f A) (vs : List X) :
    NearlyInternalOn (cds univ vs f) A := by
  obtain ⟨_, ho, ha, hr⟩ := hf
  exact (hr.cds_univ ho vs).ni.mono ha

omit [Model X X₀] [Model Y Y₀] in
theorem JetAgree.symm (h : JetAgree A f g) : JetAgree A g f := fun vs => (h vs).symm

omit [Model X X₀] [Model Y Y₀] in
theorem JetAgree.eqOn (h : JetAgree A f g) : EqOn f g A := h []

omit [Scale] [NormedSpace 𝓡 X] in
theorem Split.subset (s : Split D A B) : A ⊆ D := s.union ▸ subset_union_left

omit [Scale] [NormedSpace 𝓡 X] in
theorem Split.swap (s : Split D A B) : Split D B A :=
  ⟨(union_comm ..).trans s.union, s.right, s.left, s.isOpen⟩

private theorem stitch_deriv [ModelVectorSpace X X₀] (s : Split D A B)
    (hf : RegPast f A) (hg : RegPast g B)
    (hm : JetAgree (A ∩ B) f g)
    (vs : List X)
    (h₁ : EqOn h (cds univ vs f) A) (h₂ : EqOn h (cds univ vs g) B)
    {x} (hx : x ∈ A) :
    HasFDerivWithinAt h (fderiv 𝓡 (cds univ vs f) x) D x := by
  rw [← s.union]
  refine (((hf.atPt hx).cds vs).diff.hasFDerivAt.hasFDerivWithinAt.congr h₁ (h₁ hx)).union ?_
  by_cases hy : x ∈ B
  · have he : fderiv 𝓡 (cds univ vs f) x = fderiv 𝓡 (cds univ vs g) x := by
      ext v
      simpa only [cds_cons, dirDerivWithin_univ] using hm (v :: vs) (x := x) ⟨hx, hy⟩
    rw [he]
    exact ((hg.atPt hy).cds vs).diff.hasFDerivAt.hasFDerivWithinAt.congr h₂ (h₂ hy)
  · apply HasFDerivWithinAt.of_notMem_closure
    rw [mem_closure_iff]
    intro he
    obtain ⟨_, hlo, hB⟩ := he _ s.right.isOpen ⟨s.subset hx, hy⟩
    exact hlo.2 hB

structure Stitches (D A B : Set X) (u f g : X → Y) : Prop where
  reg : RegularOn u D
  left : JetAgree A u f
  right : JetAgree B u g

open scoped Classical in
/-- Gluing along a relatively closed cover. If extensions of the
two pieces agree to all orders, then the joint function is regular
and its jets can be read from either piece. -/
theorem Split.stitch [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] [ModelVectorSpace Y Y₀]
    (s : Split D A B) (hf : RegPast f A) (hg : RegPast g B)
    (hm : JetAgree (A ∩ B) f g) :
    Stitches D A B (A.piecewise f g) f g := by
  let h := A.piecewise f g
  have hm' : JetAgree (B ∩ A) g f := inter_comm A B ▸ hm.symm
  have hu := s.isOpen.uniqueDiffOn (𝕜 := 𝓡)
  have eq (vs : List X) :
      EqOn (cds D vs h) (cds univ vs f) A ∧ EqOn (cds D vs h) (cds univ vs g) B := by
    induction vs with
    | nil =>
      refine ⟨piecewise_eqOn _ _ _, ?_⟩
      change EqOn (A.piecewise f g) g B
      intro x hx
      by_cases ha : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ ha]
        exact hm.eqOn ⟨ha, hx⟩
      · exact piecewise_eq_of_notMem _ _ _ ha
    | cons v vs ih =>
      constructor <;> intro x hx <;> rw [cds_cons, cds_cons, dirDerivWithin_univ, dirDerivWithin]
      · rw [(stitch_deriv s hf hg hm vs ih.1 ih.2 hx).fderivWithin (hu x (s.subset hx))]
      · rw [(stitch_deriv s.swap hg hf hm' vs ih.2 ih.1 hx).fderivWithin
          (hu x (s.swap.subset hx))]
  have he {x} (hx : x ∈ D) (vs) : cds univ vs h x = cds D vs h x :=
    (cds_of_mem_nhds (s.isOpen.mem_nhds hx) vs).symm
  refine ⟨(regularOn_iff_cds hu).mpr ?_,
    fun vs _ hx => (he (s.subset hx) vs).trans ((eq vs).1 hx),
    fun vs _ hx => (he (s.swap.subset hx) vs).trans ((eq vs).2 hx)⟩
  intro vs
  obtain ⟨e₁, e₂⟩ := eq vs
  constructor
  · refine niOn_of_diff s.left s.right ?_
      (((hf.cdsNI vs).congr e₁).mono ?_)
      (((hg.cdsNI vs).congr e₂).mono ?_)
    · intro x hx
      rw [← s.union] at hx
      exact hx.imp (fun h e => e.2 h) (fun h e => e.2 h)
    all_goals exact fun _ h => not_not.mp fun hn => h.2 ⟨h.1, hn⟩
  · intro x hx
    rw [← s.union] at hx
    rcases hx with ha | hb
    · exact (stitch_deriv s hf hg hm vs e₁ e₂ ha).differentiableWithinAt
    · exact (stitch_deriv s.swap hg hf hm' vs e₂ e₁ hb).differentiableWithinAt

end

/-! ## Matching -/

theorem cds_of_often {x : X} {f g : X → Y}
    (hf : RegularAt f x) (hg : RegularAt g x)
    (he : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) (vs) :
    cds univ vs f x = cds univ vs g x :=
  tendsto_nhds_unique_of_frequently_eq
    (hf.cds vs).diff.continuousAt (hg.cds vs).diff.continuousAt
    (he.mono fun _ h => cds_congr_nhds h _)

open scoped Matrix

/-- Hypersurface tangent test: modulo one spatial direction, any direction is tangent. -/
def Crossed (S : Set (X × AsymptoticVector3)) : Prop :=
  ∀ x ∈ S, ∃ n : AsymptoticVector3, ∀ v, ∃ a : 𝓡, v - a • (0, n) ∈ tangentConeAt 𝓡 S x

/-- Spatial Jacobian. -/
def jac (f : X × AsymptoticVector3 → AsymptoticVector3) (p : X × AsymptoticVector3) :=
  jacobianWithin univ (fun x => f (p.1, x)) p.2

variable {S : Set (X × AsymptoticVector3)} {x : X × AsymptoticVector3}
  {f g : X × AsymptoticVector3 → AsymptoticVector3}

theorem jac_mul (hf : RegularAt f x) (v) :
    jac f x *ᵥ v = dirDerivWithin univ (0, v) f x := by
  rcases x
  rw [jac, jacobianWithin_mulVec, hf.dirDerivWithin_right]

theorem regJac (hf : RegularAt f x) : RegularAt (jac f) x := hf.jacobianWithin_slice

/-- Change spatial coordinates while keeping parameters. -/
def along (f : X × AsymptoticVector3 → AsymptoticVector3) (p : X × AsymptoticVector3) := (p.1, f p)

theorem dirDerivWithin_along (hf : RegularAt f x) (v) :
    dirDerivWithin univ v (along f) x = (v.1, dirDerivWithin univ v f x) :=
  hf.dirDerivWithin_fiber v

theorem crossed_along (hc : Crossed S)
    (hf : ∀ p ∈ S, RegularAt f p)
    (hd : ∀ p ∈ S, Bijective (fderiv 𝓡 (along f) p)) :
    Crossed (along f '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨n, hn⟩ := hc p hp
  have hr := hf p hp
  refine ⟨dirDerivWithin univ (0, n) f p, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := (hd p hp).2 v
  obtain ⟨a, ht⟩ := hn w
  have hd : DifferentiableAt 𝓡 (along f) p := (RegularAt.id.fst.prod hr).diff
  have hat := hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone ht
  rw [map_sub, map_smul, ← dirDerivWithin_univ (v := (0, n)), dirDerivWithin_along hr] at hat
  exact ⟨a, hat⟩

variable [ModelVectorSpace X X₀]

theorem cds_jac (hf : RegularAt f x) (vs) :
    cds univ vs (jac f) x = jac (cds univ vs f) x := by
  suffices ∀ v, cds univ vs (jac f) x *ᵥ v = jac (cds univ vs f) x *ᵥ v from
    Matrix.ext_of_mulVec_single fun _ => this _
  intro v
  let L : AsymptoticMatrix3 →L[𝓡] AsymptoticVector3 :=
    ((Matrix.mulVecBilin 𝓡 𝓡).flip v).toContinuousLinearMap
  rw [jac_mul (hf.cds vs), ← hf.cds_dirDerivWithin]
  refine ((regJac hf).cdr.cds_clm L vs).symm.trans ?_
  exact cds_congr_nhds (hf.eventually.mono fun _ hy => jac_mul hy v) _

def axialCLM : AsymptoticMatrix3 →L[𝓡] AsymptoticVector3 := (axial_linear.mk' _).toContinuousLinearMap

/-- On each side, with the div/curl equations needed only on
interiors accumulating at the seam. -/
def VacuumEdge (S : Set (X × AsymptoticVector3))
    (f : X × AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ x ∈ S, RegularAt f x ∧
    (∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, (jac f z).trace = 0 ∧ axial (jac f z) = 0)

private theorem VacuumEdge.test (hf : VacuumEdge S f) (hx : x ∈ S) (vs) :
    VacuumStrain (jac (cds univ vs f) x) := by
  obtain ⟨hr, he⟩ := hf x hx
  let L := (Matrix.traceLinearMap _ _ _).toContinuousLinearMap.prod axialCLM
  have H := cds_of_often ((regJac hr).clm L) (RegularAt.const 0)
    (he.mono fun _ hy => hy.mono fun _ hz => Prod.ext hz.1 hz.2) vs
  rw [(regJac hr).cdr.cds_clm, cds_jac hr, cds_zero] at H
  exact ⟨(axial_eq_zero _).mp (congrArg Prod.snd H), congrArg Prod.fst H⟩

omit [ModelVectorSpace X X₀] in
/-- Bootstrap jet matching across the seam. If lower jets agree, so do
the next derivatives in every tangent direction. Thus the jump in any
direction is a multiple of the jump in direction `(0, n)`. We just
need a way to rule out such a jump for the spatial derivatives. -/
private theorem Crossed.match_jets (hc : Crossed S) {f g : X × AsymptoticVector3 → Y}
    (hf : ∀ x ∈ S, RegularAt f x) (hg : ∀ x ∈ S, RegularAt g x) (he : EqOn f g S)
    (step : ∀ x ∈ S, ∀ vs n,
      let Δ := fun v => dirDerivWithin univ (0, v)
        (cds univ vs f) x - dirDerivWithin univ (0, v) (cds univ vs g) x
      (∀ v, ∃ a : 𝓡, Δ v = a • Δ n) → Δ n = 0) : JetAgree S f g := by
  intro vs
  induction vs with
  | nil => exact he
  | cons v vs ih =>
    intro x hx
    obtain ⟨n, hn⟩ := hc x hx
    let D := fderiv 𝓡 (cds univ vs f) x - fderiv 𝓡 (cds univ vs g) x
    have prop (w) : ∃ a : 𝓡, D w = a • D (0, n) := by
      obtain ⟨a, ha⟩ := hn w
      use a
      rw [← map_smul, ← sub_eq_zero, ← map_sub, sub_apply, sub_eq_zero]
      have h₁ := ((hf x hx).cds vs).diff.hasFDerivAt.hasFDerivWithinAt (s := S)
      have h₂ := ((hg x hx).cds vs).diff.hasFDerivAt.hasFDerivWithinAt (s := S)
      exact h₁.unique_on (h₂.congr ih (ih hx)) ha
    simp only [dirDerivWithin_univ] at step
    have h : D (0, n) = 0 := step x hx vs n fun _ => prop _
    obtain ⟨a, ha⟩ := prop v
    rw [cds_cons, cds_cons, dirDerivWithin_univ, dirDerivWithin_univ, ← sub_eq_zero]
    exact show D v = 0 by rw [ha, h, smul_zero]

private theorem rank_one {D : AsymptoticMatrix3} (h : VacuumStrain D) (w : AsymptoticVector3)
    (prop : ∀ v, ∃ a : 𝓡, D *ᵥ v = a • w) : D = 0 := by
  choose a ha using fun i => prop (asymptoticUnitVec i)
  have rank : D = Matrix.vecMulVec w a := by
    ext i j
    simpa only [mulVec_asymptoticUnitVec, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (a j), Matrix.vecMulVec_apply] using congrFun (ha j) i
  rw [← VacuumStrain.recovered h.symm h.trace w a, rank, sub_self]
  simp [VacuumStrain.recover, VacuumStrain.column]

/-- On a crossed seam the two vacuum velocities agree to all orders if
they agree in value. The only possible jump in spatial derivatives has
rank ≤ 1, impossible for a nonzero vacuum strain. -/
theorem Crossed.velocity (hc : Crossed S) (hf : VacuumEdge S f) (hg : VacuumEdge S g)
    (he : EqOn f g S) : JetAgree S f g := by
  refine hc.match_jets (fun x hx => (hf x hx).1) (fun x hx => (hg x hx).1) he ?_
  intro x hx vs n
  simp only [← jac_mul ((hf x hx).1.cds vs), ← jac_mul ((hg x hx).1.cds vs),
    ← Matrix.sub_mulVec]
  intro prop
  rw [rank_one ((hf.test hx vs).sub (hg.test hx vs)) _ prop, Matrix.zero_mulVec]

/-- For potentials, also assuming matching spatial derivatives. -/
theorem Crossed.potential [ModelVectorSpace Y Y₀] (hc : Crossed S) {φ ψ : X × AsymptoticVector3 → Y}
    (hf : ∀ x ∈ S, RegularAt φ x) (hg : ∀ x ∈ S, RegularAt ψ x) (he : EqOn φ ψ S)
    (h : ∀ n, JetAgree S (dirDerivWithin univ (0, n) φ) (dirDerivWithin univ (0, n) ψ)) :
    JetAgree S φ ψ := by
  refine hc.match_jets hf hg he fun x hx vs n _ => ?_
  dsimp only
  rw [← (hf x hx).cds_dirDerivWithin, ← (hg x hx).cds_dirDerivWithin, h n vs hx, sub_self]

end HarmonicTransfer.Verify

end

end OAI.MathematicalPhysics.NavierStokes
