module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantPrice
public import OAI.Analysis.Calculus.JetBounds.Holder
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameDefinition

open OAI.Analysis.Calculus.JetBounds OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec

open Filter Set
open scoped Analysis.NormEstimates.FastNormed Topology

variable {P Q : Sec} {kb kd k : ℕ} {A₀ A B₀ B : ℝ}
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Jets -/

/-- Graded jet bill. May be local in space.
`M₀`: absolute allowance at base only;
`M`: multiplier on variation costs. -/
structure Jets (P : Sec) (kb kd k : ℕ) (M₀ M : ℝ)
    (f : Fork → E → F) (S : Set E) : Prop where
  base : JetBoundOn kb 1 1 (f .base) S M₀
  diff (l) : JetBoundOn kd 1 1 (chg l f) S (P.cost l * M)
  defect : JetBoundOn k 1 1 (bend P.t f) S (P.d * M)

variable {f g : Fork → E → F} {S T : Set E}

namespace Jets

private theorem jet_iff {r : ℝ} (hr : 0 < r) (u : E → F) :
    JetBoundOn k 1 1 (r⁻¹ • u) S A ↔ JetBoundOn k 1 1 u S (r * A) := by
  constructor
  · intro h
    simpa only [Pi.smul_apply, smul_inv_smul₀ hr.ne', Real.norm_of_nonneg hr.le]
      using h.const_smul r
  · intro h
    exact (h.const_smul r⁻¹).weaken (by
      rw [norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'])

theorem read (h : P.Jets kb kd k A₀ A f S) (a : Grade) :
    JetBoundOn (a.pick kb kd k) 1 1 (a.read P f) S (a.pick A₀ A A) := by
  cases a with
  | base => exact h.base
  | diff l => exact (jet_iff (P.cost_pos l) _).mpr (h.diff l)
  | defect => exact (jet_iff P.d_pos _).mpr h.defect

theorem variation (h : P.Jets kb kd k A₀ A f S) {a : Grade} (ha : a ≠ .base) :
    JetBoundOn (a.pick kb kd k) 1 1 (a.read P f) S A := by
  simpa only [Grade.pick_of_ne_base ha] using h.read a

theorem of_read (h : ∀ a : Grade, JetBoundOn (a.pick kb kd k) 1 1 (a.read P f) S (a.pick A₀ A A)) :
    P.Jets kb kd k A₀ A f S :=
  ⟨h .base, fun l => (jet_iff (P.cost_pos l) _).mp (h (.diff l)),
    (jet_iff P.d_pos _).mp (h .defect)⟩

theorem relax (h : P.Jets kb kd k A₀ A f S) (h₀ : A₀ ≤ B₀) (h₁ : P.Relax A Q B) :
    Q.Jets kb kd k B₀ B f S :=
  ⟨h.base.weaken h₀, fun l => (h.diff l).weaken (h₁.cost l),
    by rw [← h₁.same]; exact h.defect.weaken h₁.d⟩

theorem weaken (h : P.Jets kb kd k A₀ A f S) (h₀ : A₀ ≤ B₀) (h₁ : A ≤ B) :
    P.Jets kb kd k B₀ B f S :=
  h.relax h₀ (.mono h₁)

theorem order (h : P.Jets kb kd k A₀ A f S) {kb' kd' k' : ℕ}
    (hb : kb' ≤ kb) (hd : kd' ≤ kd) (hk : k' ≤ k) :
    P.Jets kb' kd' k' A₀ A f S :=
  ⟨h.base.order hb, fun l => (h.diff l).order hd, h.defect.order hk⟩

theorem subset (h : P.Jets kb kd k A₀ A f S) (hs : T ⊆ S) :
    P.Jets kb kd k A₀ A f T :=
  of_read fun a => (h.read a).subset hs

theorem nonneg (h : P.Jets kb kd k A₀ A f S) (hs : S.Nonempty) : 0 ≤ A₀ ∧ 0 ≤ A :=
  ⟨h.base.nonneg hs, (h.read .defect).nonneg hs⟩

theorem tip (h : P.Jets kb kd k A₀ A f S) (hb : kd ≤ kb) (l : Prong) :
    JetBoundOn kd 1 1 (f (.tip l)) S (A₀ + P.cost l * A) := by
  rw [← add_sub_cancel (f .base) (f (.tip l))]
  exact (h.base.order hb).add (h.diff l)

theorem eval (h : P.Jets kb kd k A₀ A f S) {x} (hx : x ∈ S) :
    P.Bill A (fun b => f b x) :=
  ⟨fun l => (h.diff l x hx).norm_le, (h.defect x hx).norm_le⟩

theorem of_nonempty (h : S.Nonempty → P.Jets kb kd k A₀ A f S) :
    P.Jets kb kd k A₀ A f S :=
  of_read fun a x hx => (h ⟨x, hx⟩).read a x hx

/-- Fields constant in space. -/
theorem const {x : Fork → F} (h₀ : ‖x .base‖ ≤ A₀) (h : P.Bill A x) :
    P.Jets kb kd k A₀ A (fun b _ => x b) S :=
  ⟨(JetBoundOn.const _).weaken h₀, fun l => (JetBoundOn.const _).weaken (h.diff l),
    (JetBoundOn.const _).weaken h.defect⟩

/-- Fields constant across forks. -/
theorem same {x : E → F} (h : JetBoundOn kb 1 1 x S A₀) :
    P.Jets kb kd k A₀ 0 (fun _ => x) S := by
  refine ⟨h, ?_, ?_⟩
  · simp only [chg, sub_self, mul_zero]; exact fun _ _ _ => JetBoundAt.zero
  · simp only [bend, chg, sub_self, smul_zero, mul_zero]; exact fun _ _ => JetBoundAt.zero

theorem zero : P.Jets kb kd k 0 0 (fun _ => (0 : E → F)) S :=
  same fun _ _ => JetBoundAt.zero

theorem add (hf : P.Jets kb kd k A₀ A f S) (hg : P.Jets kb kd k B₀ B g S) :
    P.Jets kb kd k (A₀ + B₀) (A + B) (fun b => f b + g b) S := by
  refine of_read fun a => ?_
  rw [a.read_add, a.pick_add]
  exact (hf.read a).add (hg.read a)

theorem sub (hf : P.Jets kb kd k A₀ A f S) (hg : P.Jets kb kd k B₀ B g S) :
    P.Jets kb kd k (A₀ + B₀) (A + B) (fun b => f b - g b) S := by
  refine of_read fun a => ?_
  rw [a.read_sub, a.pick_add]
  exact (hf.read a).sub (hg.read a)

theorem const_smul (r : ℝ) (hf : P.Jets kb kd k A₀ A f S) :
    P.Jets kb kd k (‖r‖ * A₀) (‖r‖ * A) (fun b => r • f b) S := by
  refine of_read fun a => ?_
  rw [a.read_smul, a.pick_mul]
  exact (hf.read a).const_smul r

theorem sum {ι : Type*} {s : Finset ι} {A B : ι → ℝ} {x : ι → Fork → E → F}
    (h : ∀ i ∈ s, P.Jets kb kd k (A i) (B i) (x i) S) :
    P.Jets kb kd k (∑ i ∈ s, A i) (∑ i ∈ s, B i) (fun b => ∑ i ∈ s, x i b) S := by
  refine of_read fun a => ?_
  have c : a.pick (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, B i) =
      ∑ i ∈ s, a.pick (A i) (B i) (B i) := by
    cases a <;> rfl
  rw [a.read_sum, c, Finset.sum_fn]
  exact JetBoundOn.sum fun i hi => (h i hi).read a

end Jets

/-! ## Hölder bonus -/

/-- Bonus half derivative at base and on both changes. -/
structure Holders (P : Sec) (kb kd : ℕ) (M₀ M : ℝ)
    (f : Fork → E → F) (S : Set E) : Prop where
  base : HolderJetOn kb 0.5 1 (f .base) S M₀
  diff (l) : HolderJetOn kd 0.5 1 (chg l f) S (P.cost l * M)

namespace Holders

/-- The base and normalized differences have the bonus. -/
theorem of_read
    (h : HolderJetOn kb 0.5 1 (f .base) S A₀)
    (d : ∀ l, HolderJetOn kd 0.5 1 ((Grade.diff l).read P f) S A) :
    P.Holders kb kd A₀ A f S :=
  ⟨h, fun l => by
    rw [← Grade.read_diff P]
    exact ((d l).const_smul _).weaken (by rw [Real.norm_of_nonneg (P.cost_pos l).le])⟩

theorem relax (h : P.Holders kb kd A₀ A f S) (h₀ : A₀ ≤ B₀) (h₁ : P.Relax A Q B) :
    Q.Holders kb kd B₀ B f S :=
  ⟨h.base.weaken h₀, fun l => (h.diff l).weaken (h₁.cost l)⟩

theorem weaken (h : P.Holders kb kd A₀ A f S) (h₀ : A₀ ≤ B₀) (h₁ : A ≤ B) :
    P.Holders kb kd B₀ B f S :=
  h.relax h₀ (.mono h₁)

theorem subset (h : P.Holders kb kd A₀ A f S) (hs : T ⊆ S) :
    P.Holders kb kd A₀ A f T :=
  ⟨h.base.subset hs, fun l => (h.diff l).subset hs⟩

theorem nonneg (h : P.Holders kb kd A₀ A f S) (hs : S.Nonempty) : 0 ≤ A₀ ∧ 0 ≤ A :=
  ⟨h.base.nonneg hs, nonneg_of_mul_nonneg_right ((h.diff .fst).nonneg hs) (P.cost_pos _)⟩

theorem congr (h : P.Holders kb kd A₀ A f S)
    (he : ∀ b, ∀ x ∈ S, g b =ᶠ[𝓝 x] f b) : P.Holders kb kd A₀ A g S :=
  ⟨h.base.congr (he _), fun l => (h.diff l).congr fun x hx =>
    (he _ x hx).sub (he _ x hx)⟩

end Holders

/-! ## Frames -/

open scoped Analysis.VectorCalculus.FastVector

/-- A family of parabolic frames with secant coefficients billed
and absolute costs at all three points (including inverse length). -/
structure Frames (P : Sec) (M₀ M : ℝ) (G : Fork → Frame) : Prop where
  l : P.Load M₀ M (fun b => (G b).l)
  linv (b) : (G b).l⁻¹ ≤ M₀
  R : P.Bill M (fun b => (G b).R)
  c : P.Load M₀ M (fun b => (G b).c)
  u : P.Load M₀ M (fun b => (G b).u)

theorem Frames.l_le {p : Fork → Frame} (h : P.Frames A₀ A p) (b) : (p b).l ≤ A₀ :=
  (le_abs_self _).trans (h.l.bound b)

theorem Frames.weaken {p : Fork → Frame} (h : P.Frames A₀ A p) (h₀ : A₀ ≤ B₀) (h₁ : A ≤ B) :
    P.Frames B₀ B p :=
  ⟨h.l.weaken h₀ h₁, fun b => (h.linv b).trans h₀, h.R.weaken h₁,
    h.c.weaken h₀ h₁, h.u.weaken h₀ h₁⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec
