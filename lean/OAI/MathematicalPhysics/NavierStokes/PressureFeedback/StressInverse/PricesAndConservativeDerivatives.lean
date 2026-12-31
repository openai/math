module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.Chain


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Re-anchored frame -/

lemma static_dot
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {p : ST} {f : ST → E} (hf : RegularAt f p) (he : ∀ t, f (t, p.2) = f p) :
    MovingDomain.dot f p = 0 := by
  rw [MovingDomain.dot]
  have h := RegularAt.dirDerivWithin_left (x := p.1) (y := p.2) hf 1
  rw [funext he, dirDerivWithin_const] at h
  exact h.symm

namespace ProbeBudget
variable (d : ProbeBudget)

/-- Dual columns. -/
def theta (i : Fin 3) (p : ST) := (d.frameLate p)⁻¹ᵀ *ᵥ asymptoticUnitVec i

variable {d}

lemma beta_frame (p : ST) (i) : d.beta i p = MovingDomain.frame d.Y p *ᵥ d.axis i p :=
  (Matrix.mulVec_mulVec ..).symm

variable [Params]

namespace Climate
variable {p : ST} (c : d.Climate)
include c

lemma germ
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : ST → E} (h : RegularOn f d.D) (hp : p ∈ d.D) : RegularAt f p :=
  h.regAt (c.op.isOpen.mem_nhds hp)

variable {x : AsymptoticVector3}

lemma label (hp : p ∈ d.D) : p.2 ∈ d.omega := c.layout.sub _ (c.time hp) hp

lemma basis_det (hx : x ∈ d.omega) : (d.basis x).det ≠ 0 := by
  rw [basis, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (c.psi_change.det _ hx)

lemma basis_reg : RegularOn d.basis d.omega :=
  c.psi_change.reg_invJac

lemma basis_simple (hk : d.tier ≠ .K) (x) : d.basis x = 1 := by
  rw [basis, c.columns.simple hk, jacobianWithin_id]
  simp

lemma frameLate_det (hp : p ∈ d.D) : (d.frameLate p).det ≠ 0 := by
  rw [frameLate, Matrix.det_mul, c.move.vol p hp, one_mul]
  exact c.basis_det (c.label hp)

lemma frameLate_reg : RegularOn d.frameLate d.D :=
  c.move.reg_frame.matMul (c.basis_reg.comp RegularOn.id.snd (fun _ => c.label))

lemma frameLate_simple (hk : d.tier ≠ .K) : d.frameLate = MovingDomain.frame d.Y := by
  funext q
  rw [frameLate, c.basis_simple hk, mul_one]

lemma basis_last (hx : x ∈ d.omega) (v : AsymptoticVector3) : (d.basis x *ᵥ v) 2 = v 2 := by
  have hj (w : AsymptoticVector3) : (jacobianWithin univ d.psi x *ᵥ w) 2 = w 2 := by
    have he : dirDerivWithin univ w (fun y => d.psi y 2) x = dirDerivWithin univ w (fun y => y 2) x :=
      cds_congr_nhds (by filter_upwards [c.psi_change.nhds hx] using fun _ => c.psi_last) [w]
    rw [jacobianWithin_mulVec, ← (c.psi_change.regAt hx).cdr.dirDerivWithin_apply, he,
      (RegularAt.id (p := x)).cdr.dirDerivWithin_apply, dirDerivWithin_id uniqueDiffWithinAt_univ]
  rw [← hj (d.basis x *ᵥ v), basis, mulVec_inv _ (c.psi_change.det x hx).isUnit]

variable {i : Fin 3}

lemma axis_last (hp : p ∈ d.D) (hi : i ≠ 2) : d.axis i p 2 = 0 := by
  rw [axis, c.basis_last (c.label hp)]
  simp [asymptoticUnitVec, hi.symm]

lemma axis_simple (hk : d.tier ≠ .K) (i) : d.axis i = fun _ => asymptoticUnitVec i := by
  funext q
  rw [axis, c.basis_simple hk, Matrix.one_mulVec]

lemma axis_reg (i) : RegularOn (d.axis i) d.D :=
  (c.basis_reg.comp RegularOn.id.snd (fun _ => c.label)).mulVec (.const _)

lemma axis_bill (hi : i ≠ 2) : MovingDomain.LineExtensionBound d.L (d.axis i) 1 := by
  by_cases hk : d.tier = .K
  · exact (c.columns.anchor hk).basis _ hi
  rw [c.axis_simple hk]
  exact (LineExtensionBound.const _ _).mono (norm_asymptoticUnitVec _).le

lemma axis_div_bill (hi : i ≠ 2) :
    MovingDomain.LineExtensionBound d.L
      (fun p => (MovingDomain.frame (d.axis i) p).trace) d.tier.G := by
  by_cases hk : d.tier = .K
  · exact (c.columns.anchor hk).div _ hi
  rw [c.axis_simple hk]
  refine ((LineExtensionBound.zero _).mono (by ratify d.tier [])).congr fun p _ => ?_
  exact (congrArg Matrix.trace (MovingDomain.jacobianWithin_const (x := p.2)
    (asymptoticUnitVec i))).trans (Matrix.trace_zero ..)

/-! ### Physical columns: derivatives, duality -/

lemma frameInv_reg : RegularOn (fun p => (d.frameLate p)⁻¹) d.D :=
  c.frameLate_reg.matInv fun _ => c.frameLate_det

lemma beta_reg (i) : RegularOn (d.beta i) d.D :=
  c.frameLate_reg.mulVec (.const _)

lemma theta_reg (i) : RegularOn (d.theta i) d.D :=
  c.frameInv_reg.transpose.mulVec (.const _)

lemma dot_frameLate (hp : p ∈ d.D) : MovingDomain.dot d.frameLate p = d.A p * d.frameLate p := by
  let F := fun q : ST => d.basis q.2
  have hb : RegularAt F p := c.germ (c.basis_reg.comp RegularOn.id.snd (fun _ => c.label)) hp
  have hb0 : dirDerivWithin univ (1, 0) F p = 0 := static_dot hb fun _ => rfl
  have hm : dirDerivWithin univ (1, 0) (MovingDomain.frame d.Y) p =
    d.A p * MovingDomain.frame d.Y p := c.move.dot_frame hp
  change dirDerivWithin univ _ (fun q => MovingDomain.frame d.Y q * F q) p = _
  rw [(c.germ c.move.reg_frame hp).cdr.dirDerivWithin_matMul hb.cdr,
    hb0, hm, mul_zero, add_zero, mul_assoc]
  rfl

lemma dot_beta (hp : p ∈ d.D) (i) : MovingDomain.dot (d.beta i) p = d.A p *ᵥ d.beta i p := by
  have hd : dirDerivWithin univ (1, 0) d.frameLate p = d.A p * d.frameLate p := c.dot_frameLate hp
  unfold MovingDomain.dot beta
  rw [(c.germ c.frameLate_reg hp).cdr.dirDerivWithin_mulVec
    (RegularAt.const _).cdr, dirDerivWithin_const, hd,
    Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]

lemma dot_theta (hp : p ∈ d.D) (i) :
    MovingDomain.dot (d.theta i) p = -((d.A p)ᵀ *ᵥ d.theta i p) := by
  have hd : dirDerivWithin univ (1, 0) d.frameLate p = d.A p * d.frameLate p := c.dot_frameLate hp
  have hi := c.germ c.frameInv_reg hp
  unfold MovingDomain.dot theta
  rw [hi.transpose.cdr.dirDerivWithin_mulVec (RegularAt.const _).cdr,
    dirDerivWithin_const, Matrix.mulVec_zero,
    add_zero, hi.cdr.dirDerivWithin_transpose,
    (c.germ c.frameLate_reg hp).cdr.dirDerivWithin_matInv (c.frameLate_det hp), hd,
    mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ (c.frameLate_det hp).isUnit, mul_one,
    Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

omit [Params] c in
private lemma dual {F : AsymptoticMatrix3} (h : F.det ≠ 0) (v : AsymptoticVector3) (j) :
    (F *ᵥ v) ⬝ᵥ F⁻¹ᵀ *ᵥ asymptoticUnitVec j = v j := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, inv_mulVec _ h.isUnit]
  simp [asymptoticUnitVec]

lemma pair_beta (hp : p ∈ d.D) (i j) : d.beta i p ⬝ᵥ d.theta j p = asymptoticUnitVec i j :=
  dual (c.frameLate_det hp) _ _

lemma beta_ext (hp : p ∈ d.D) {v w}
    (he : ∀ i, d.beta i p ⬝ᵥ v = d.beta i p ⬝ᵥ w) : v = w := by
  have unit : IsUnit (d.frameLate p)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (c.frameLate_det hp).isUnit
  apply Matrix.mulVec_injective_of_isUnit unit
  ext i
  change (d.frameLate p).col i ⬝ᵥ v = (d.frameLate p).col i ⬝ᵥ w
  simpa only [beta, asymptoticUnitVec, Matrix.mulVec_single_one] using he i

lemma theta_two (hp : p ∈ d.D) : d.theta 2 p =
    (MovingDomain.frame d.Y p)⁻¹ᵀ *ᵥ asymptoticUnitVec 2 := by
  apply c.beta_ext hp
  intro i
  rw [c.pair_beta hp, beta_frame, dual (c.move.det _ hp)]
  exact (c.basis_last (c.label hp) (asymptoticUnitVec i)).symm

-- In coordinates v=F a, w=F b, the pairing is aᵀ (Fᵀ B F) b.
lemma tangent_pair (hp : p ∈ d.D) (ht : d.tier = .E ∨ p.1 ∈ d.active)
    {v w : AsymptoticVector3} (hv : v ⬝ᵥ d.theta 2 p = 0) (hw : w ⬝ᵥ d.theta 2 p = 0) :
    v ⬝ᵥ d.B p *ᵥ w = 0 := by
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (c.move.det _ hp).isUnit)
  obtain ⟨a, rfl⟩ := onto v
  obtain ⟨b, rfl⟩ := onto w
  rw [c.theta_two hp, dual (c.move.det _ hp)] at hv hw
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← mul_assoc]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 2
  · rw [hj, hw, mul_zero]
  refine mul_eq_zero_of_left ?_ _
  change (∑ i, a i * ((MovingDomain.frame d.Y p)ᵀ * d.B p * MovingDomain.frame d.Y p) i j) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = 2
  · rw [hi, hv, zero_mul]
  exact mul_eq_zero_of_right _ (c.columns.tangent p hp ht i hi j hj)

end Climate

/-! ## Stretch factors and prices -/

variable {t s : 𝓡}

/-- Working days: all in E; active otherwise. -/
structure Workday (d : ProbeBudget) (t : 𝓡) : Prop where
  time : t ∈ d.U
  turn : d.tier = .E ∨ t ∈ d.active

-- ray/coral: vectors to recover basis vectors/covectors after normalization.
def ray (d : ProbeBudget) (t : 𝓡) (i : Fin 3) : AsymptoticVector3 :=
  (Geo.scale (d.stretch t))⁻¹ *ᵥ asymptoticUnitVec i

def coral (d : ProbeBudget) (t : 𝓡) (i : Fin 3) : AsymptoticVector3 :=
  (Geo.scale (d.stretch t))ᵀ *ᵥ asymptoticUnitVec i

/-- Stretch factor of the column: horizontal or vertical. -/
def flare (d : ProbeBudget) (t : 𝓡) (i : Fin 3) :=
  if i = 2 then d.stretch t ^ 2 else (d.stretch t)⁻¹

/-- Normalized frame at day `t`. -/
def wheel (d : ProbeBudget) (t : 𝓡) (p : ST) :=
  Geo.bar (d.stretch t) (d.frameLate p)

section
omit [Params]

lemma flare_two : d.flare t 2 = d.stretch t ^ 2 := ite_eq_left rfl

lemma flare_h {i} (hi : i ≠ 2) : d.flare t i = (d.stretch t)⁻¹ := ite_eq_right hi

lemma wheel_ray (t) (p : ST) (i) :
    d.wheel t p *ᵥ d.ray t i = d.beta i p := by
  rw [ray, wheel, Matrix.mulVec_mulVec, Geo.bar_unscale, beta]

lemma wheel_coral (t) (p : ST) (i) :
    (d.wheel t p)⁻¹ᵀ *ᵥ d.coral t i = d.theta i p := by
  rw [coral, wheel, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Geo.scale_inv_bar, theta]

lemma stretch_E (he : d.tier = .E) (t) : d.stretch t = d.depth t := ite_eq_left he

lemma stretch_other (hne : d.tier ≠ .E) (t) : d.stretch t = 1 := ite_eq_right hne

end

namespace Climate
variable (c : d.Climate)
include c

lemma stretch_pos (ht : t ∈ d.U) : 0 < d.stretch t :=
  zero_lt_one.trans_le (c.stretch_lo ht)

lemma stretch_hi [HarmonicTransfer.FarApart] (ht : t ∈ d.U) : d.stretch t ≤ d.tier.resolution := by
  unfold stretch
  split
  · exact (c.depth ‹_›).hi _ ht
  · ratify d.tier []

lemma stretch_same (ht : t ∈ d.U) (hs : d.clock.same t s) : d.stretch t = d.stretch s := by
  by_cases he : d.tier = .E
  · rw [stretch_E he, stretch_E he]
    exact (c.depth he).same _ ht _ hs
  · rw [stretch_other he, stretch_other he]

lemma stretch_reach (ht : t ∈ d.U) (hs : d.Reaches s t) : d.stretch t ≤ d.stretch s := by
  have hs' := c.timing.ord.uIcc_subset c.timing.start ht hs
  by_cases he : d.tier = .E
  · rw [stretch_E he, stretch_E he]
    rcases mem_uIcc.mp hs with h | h
    · exact (c.depth he).mono hs' ht h.2
    · rw [(c.depth he).earlier _ ht (h.1.trans h.2), (c.depth he).earlier _ hs' h.2]
  · rw [stretch_other he, stretch_other he]

lemma stretch_one (ht : t ∈ d.days) : d.stretch t = 1 := by
  unfold stretch
  split
  · exact (c.depth ‹_›).late _ ht
  · rfl

lemma flare_pos (ht : t ∈ d.U) (i) : 0 < d.flare t i := by
  have h := c.stretch_pos ht
  unfold flare
  split <;> positivity

omit c [Params] in
private lemma norm_diag (v : AsymptoticVector3) (i : Fin 3) :
    ‖Matrix.diagonal v *ᵥ asymptoticUnitVec i‖ = ‖v i‖ := by
  have e : Matrix.diagonal v *ᵥ asymptoticUnitVec i = Pi.single i (v i) := by
    ext j
    by_cases h : j = i <;> simp [Matrix.mulVec_diagonal, asymptoticUnitVec, h]
  rw [e, Pi.norm_single]

lemma norm_ray (ht : t ∈ d.U) (i) : ‖d.ray t i‖ = d.flare t i := by
  rw [ray, Geo.scale_inverse, norm_diag]
  fin_cases i <;> simp [flare, Geo.norm_rod (c.stretch_pos ht)]

lemma norm_coral (ht : t ∈ d.U) (i) : ‖d.coral t i‖ = (d.flare t i)⁻¹ := by
  rw [coral, Geo.scale, Matrix.diagonal_transpose, norm_diag]
  fin_cases i <;> simp [flare, Geo.norm_rod (c.stretch_pos ht)]

lemma wheel_E (he : d.tier = .E) (t) : d.wheel t = Geo.fb d.Y (d.depth t) := by
  funext p
  rw [wheel, stretch_E he, c.frameLate_simple (he ▸ by decide)]
  rfl

private lemma wheel_late (ht : t ∈ d.days) : d.wheel t = d.frameLate := by
  funext p
  rw [wheel, c.stretch_one ht, Geo.bar_one]

variable [HarmonicTransfer.FarApart]

lemma wheel_bill (w : d.Workday t) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.wheel t) d.tier.G ∧
    MovingDomain.LineExtensionBound (d.L.day t) (fun p => (d.wheel t p)⁻¹) d.tier.G := by
  by_cases he : d.tier = .E
  · have dep := c.depth he
    rw [c.wheel_E he]
    exact ⟨(dep.tape t w.time).frame, (dep.tape t w.time).inv⟩
  have ht : t ∈ d.days := ⟨w.time, w.turn.resolve_left he⟩
  rw [c.wheel_late ht]
  by_cases hk : d.tier = .K
  · exact ⟨(c.columns.anchor hk).frame t ht, (c.columns.anchor hk).inv t ht⟩
  have hp : d.tier = .P := by
    cases e : d.tier <;> first | rfl | contradiction
  have r := c.magazine_ribbon hp
  rw [← c.journal_day ht, c.frameLate_simple hk]
  exact ⟨(r.jac.restrict c.journal_magazine).day t, (r.inv.restrict c.journal_magazine).day t⟩

lemma beta_day (w : d.Workday t) (i) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.beta i) (d.tier.G * d.flare t i) := by
  rw [← c.norm_ray w.time]
  exact ((c.wheel_bill w).1.mulVec
    (LineExtensionBound.const _ _)).congr fun _ _ => (wheel_ray ..).symm

lemma theta_day (w : d.Workday t) (i) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.theta i) (d.tier.G * (d.flare t i)⁻¹) := by
  rw [← c.norm_coral w.time]
  exact ((c.wheel_bill w).2.transpose.mulVec
    (LineExtensionBound.const _ _)).congr fun _ _ =>
    (wheel_coral ..).symm

lemma beta_post (w : d.Workday t) (i) :
    Post (d.L.day t) (1, 0) 1 (d.beta i) (d.tier.G ^ 2 * d.flare t i) := by
  have b := c.beta_day w i
  have a := (c.ribbon.geometry t w.time).grad
  refine Post.make (c.ok.day w.time).sheet (b.mono ?_) ?_
  · ratify d.tier [c.flare_pos w.time i]
  rw [one_mul, sq, mul_assoc]
  exact (a.mulVec b).congr fun _ hp => c.dot_beta hp.1 _

lemma theta_post (w : d.Workday t) (i) :
    Post (d.L.day t) (1, 0) 1 (d.theta i) (d.tier.G ^ 2 / d.flare t i) := by
  have b := c.theta_day w i
  have a := (c.ribbon.geometry _ w.time).grad
  refine Post.make (c.ok.day w.time).sheet (b.mono ?_) ?_
  · ratify d.tier [c.flare_pos w.time i]
  rw [one_mul, sq, div_eq_mul_inv, mul_assoc]
  exact (a.transpose.mulVec b).neg.congr fun _ hp => c.dot_theta hp.1 _

omit [HarmonicTransfer.FarApart] in
lemma skew_day (ht : t ∈ d.U) : MovingDomain.LineExtensionBound
    (d.L.day t) d.B (d.tier.G / d.stretch t) := by
  by_cases he : d.tier = .E
  · have dep := c.depth he
    rw [stretch_E he]
    exact (dep.tape _ ht).curl
  rw [stretch_other he, div_one]
  exact c.belt.curl.day t

private lemma late_bill (ht : t ∈ d.days) :
    MovingDomain.LineExtensionBound (d.journal.day t) d.frameLate d.tier.G ∧
    MovingDomain.LineExtensionBound (d.journal.day t) (fun q => (d.frameLate q)⁻¹) d.tier.G := by
  rw [c.journal_day ht, ← c.wheel_late ht]
  exact c.wheel_bill ⟨ht.1, .inr ht.2⟩

private lemma frameLate_bill : MovingDomain.LineExtensionBound d.journal d.frameLate d.tier.G :=
  LineExtensionBound.of_days c.journal_ok
    (by ratify d.tier []) (c.frameLate_reg.ni.mono c.yard_sub)
    fun _ ht => (c.late_bill ht).1

lemma frameInv_bill : MovingDomain.LineExtensionBound d.journal
    (fun q => (d.frameLate q)⁻¹) d.tier.G :=
  LineExtensionBound.of_days c.journal_ok
    (by ratify d.tier []) (c.frameInv_reg.ni.mono c.yard_sub)
    fun _ ht => (c.late_bill ht).2

variable {x : AsymptoticVector3}

lemma beta_bill (i) : MovingDomain.LineExtensionBound d.journal (d.beta i) d.tier.G :=
  (c.frameLate_bill.mulVec (LineExtensionBound.const _ (asymptoticUnitVec i))).mono
    (by simp [norm_asymptoticUnitVec])

lemma frame_ratio (ht : t ∈ d.days) (hs : s ∈ d.days) (hx : x ∈ d.omega) :
    ‖(MovingDomain.frame d.Y (t, x))⁻¹ᵀ * (MovingDomain.frame d.Y (s, x))ᵀ‖ ≤ d.tier.G ^ 2 := by
  have e : d.frameLate (s, x) * (d.frameLate (t, x))⁻¹ =
      MovingDomain.frame d.Y (s, x) * (MovingDomain.frame d.Y (t, x))⁻¹ :=
    ratio_cancel _ _ (c.basis_det hx).isUnit
  rw [← Matrix.transpose_mul, Matrix.norm_transpose, ← e, sq]
  exact (norm_matMul_le ..).trans (mul_le_mul (c.frameLate_bill.bound ⟨hs, hx⟩)
    (c.frameInv_bill.bound ⟨ht, hx⟩) (norm_nonneg _) c.frameLate_bill.nonneg)

end Climate
end ProbeBudget

/-! ## Conservative spill and stress decomposition

Label divergence exactly as physical divergence after aligning
the tensor column. Thus a stress without normal column has divergence
given by horizontal spills. No joint condition on the stress's normal
column is needed in a slice calculation. -/

lemma sdiv_sum {Y : Vec} {p : ST} {ι : Type} {s : Finset ι} {f : ι → ST → AsymptoticMatrix3}
    (h : ∀ i ∈ s, RegularAt (f i) p) :
    MovingDomain.sdivY Y (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, MovingDomain.sdivY Y (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MovingDomain.sdivY_const]
  | @insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := fun j (hj : j ∈ s) => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [MovingDomain.sdivY_add h₁ (RegularAt.sum h₂), ih h₂]

lemma mass_to_cdiv {p : ST} {u f : Vec} (hu : RegularAt u p) (hf : RegularAt f p) (i) :
    MovingDomain.massDiv u f p i =
      cdiv univ (MovingDomain.freeze (fun q => f q i • u q) p.1) p.2 := by
  rw [MovingDomain.massDiv_eq hu hf, Finset.sum_apply, cdiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MovingDomain.dirDerivWithin_freeze
    ((hf.apply i).smul hu), ← ((hu.apply j).smul hf).cdr.dirDerivWithin_apply,
    ← ((hf.apply i).smul hu).cdr.dirDerivWithin_apply]
  exact congrArg (fun g => dirDerivWithin univ (0, asymptoticUnitVec j) g p)
    (funext fun _ => mul_comm _ _)

lemma mass_to_sdiv {S : Set ST} {Y u f b : Vec} {p : ST}
    (m : MovingDomain.Move S Y) (hp : p ∈ S)
    (hu : RegularAt u p) (hf : RegularAt f p) (hb : RegularAt b p)
    (he : ∀ q ∈ S, b q = MovingDomain.frame Y q *ᵥ u q) :
    MovingDomain.massDiv u f p = MovingDomain.sdivY Y (fun q => Matrix.vecMulVec (f q) (b q)) p := by
  ext i
  rw [mass_to_cdiv hu hf]
  let g := fun q => f q i • b q
  change _ = MovingDomain.divAt (MovingDomain.freeze Y p.1) (MovingDomain.freeze g p.1) p.2
  let z := m.place p.1
  have hr : RegularAt g p := (hf.apply i).smul hb
  rw [← z.div_pull hr.freeze hp]
  refine cdiv_congr ?_
  filter_upwards [z.nhds hp] with x hx
  change f _ i • u (p.1, x) = (MovingDomain.frame Y (p.1, x))⁻¹ *ᵥ (f _ i • b _)
  rw [Matrix.mulVec_smul, he (p.1, x) hx, inv_mulVec _ (m.det _ hx).isUnit]

omit [Scale] in
private lemma horiz_sum {E : Type} [AddCommMonoid E] (f : Fin 3 → E) (h : f 2 = 0) :
    ∑ i, f i = ∑ i : Horiz, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ 2)]
  refine (congrArg (fun y => (∑ i : Horiz, f i) + y) ?_).trans (add_zero _)
  exact Finset.sum_eq_zero fun i _ => by rw [not_not.mp i.prop, h]

namespace ProbeBudget.Climate
variable [Params] {d : ProbeBudget} {p : ST} (c : d.Climate)
include c

lemma spill_to_sdiv (hp : p ∈ d.D) {f : Vec} (hf : RegularAt f p) (i : Horiz) :
    d.spill i f p = MovingDomain.sdivY d.Y (fun q => Matrix.vecMulVec (f q) (d.beta i q)) p :=
  mass_to_sdiv c.move hp (c.germ (c.axis_reg i) hp) hf (c.germ (c.beta_reg i) hp)
    fun _ _ => beta_frame ..

private lemma dyad_sum (hp : p ∈ d.D) (M : AsymptoticMatrix3) :
    ∑ i, Matrix.vecMulVec (M *ᵥ d.theta i p) (d.beta i p) = M := by
  calc
    _ = (M * (d.frameLate p)⁻¹ᵀ) * (d.frameLate p)ᵀ := by
      ext j k
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [theta, beta, Matrix.mulVec_mulVec, asymptoticUnitVec,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      rfl
    _ = M := by
      rw [mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (c.frameLate_det hp).isUnit,
        Matrix.transpose_one, mul_one]

private lemma dyad_horizontal (hp : p ∈ d.D) {M : AsymptoticMatrix3} (hn : M *ᵥ d.theta 2 p = 0) :
    M = ∑ i : Horiz, Matrix.vecMulVec (M *ᵥ d.theta i p) (d.beta i p) :=
  (c.dyad_sum hp M).symm.trans (horiz_sum _ (by simp [hn]))

/-- Horizontal reduction; only normal column on this slice matters. -/
lemma overflow (hp : p ∈ d.D) {Q : ST → AsymptoticMatrix3} (hr : RegularAt Q p)
    (hn : ∀ x ∈ MovingDomain.fibre d.D p.1, Q (p.1, x) *ᵥ d.theta 2 (p.1, x) = 0) :
    MovingDomain.sdivY d.Y Q p =
      ∑ i : Horiz, d.spill i (fun q => Q q *ᵥ d.theta i q) p := by
  let u (i : Horiz) q := Q q *ᵥ d.theta i q
  let dyad (i : Horiz) q := Matrix.vecMulVec (u i q) (d.beta i q)
  have hu (i) : RegularAt (u i) p := hr.mulVec (c.germ (c.theta_reg i) hp)
  have hd (i) : RegularAt (dyad i) p := (hu i).vecMulVec (c.germ (c.beta_reg i) hp)
  calc
    _ = MovingDomain.sdivY d.Y (fun q => ∑ i, dyad i q) p := by
      refine MovingDomain.sdivAt_congr (x := p.2) (σ := MovingDomain.freeze Q p.1)
        (τ := MovingDomain.freeze (fun q => ∑ i, dyad i q) p.1) .rfl ?_
      filter_upwards [(c.move.place p.1).nhds hp] with x hx
      exact c.dyad_horizontal hx (hn x hx)
    _ = _ := by
      rw [sdiv_sum (fun i _ => hd i)]
      exact Finset.sum_congr rfl fun i _ => (c.spill_to_sdiv hp (hu i) i).symm

end ProbeBudget.Climate

/-! ### Spills as operators: one horizontal derivative at cost H -/

namespace ProbeBudget

variable {d : ProbeBudget} {p : ST}
  {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f g : ST → E}

lemma spill_congr (h : Filter.EventuallyEq (nhds p) f g) (i : Horiz) :
    d.spill i f p = d.spill i g p := by
  rw [spill, spill, anchored, anchored, MovingDomain.dirDerivWithin_congr h, h.eq_of_nhds]

section
variable {E₀ : ℕ → Type} [Model E E₀]

lemma spill_add (hf : RegularAt f p) (hg : RegularAt g p) (i : Horiz) :
    d.spill i (fun q => f q + g q) p = d.spill i f p + d.spill i g p := by
  unfold spill anchored
  rw [hf.cdr.dirDerivWithin_add hg.cdr, smul_add, add_add_add_comm]

lemma spill_sub (hf : RegularAt f p) (hg : RegularAt g p) (i : Horiz) :
    d.spill i (fun q => f q - g q) p = d.spill i f p - d.spill i g p := by
  unfold spill anchored
  rw [hf.cdr.dirDerivWithin_sub hg.cdr, smul_sub, sub_add_sub_comm]

lemma spill_smul {h : ST → 𝓡} (hh : RegularAt h p) (hf : RegularAt f p) (i : Horiz) :
    d.spill i (fun q => h q • f q) p =
      d.anchored i h p • f p + h p • d.spill i f p := by
  unfold spill anchored
  rw [hh.cdr.dirDerivWithin_smul hf.cdr, add_assoc, smul_add,
    smul_comm (MovingDomain.frame (d.axis i) p).trace (h p)]

lemma spill_mulVec {M : ST → AsymptoticMatrix3} {v : Vec} (hm : RegularAt M p) (hv : RegularAt v p)
    (i : Horiz) :
    d.spill i (fun q => M q *ᵥ v q) p =
      d.anchored i M p *ᵥ v p + M p *ᵥ d.spill i v p := by
  unfold spill anchored
  rw [hm.cdr.dirDerivWithin_mulVec hv.cdr, add_assoc, Matrix.mulVec_add, Matrix.mulVec_smul]

end

namespace Climate
variable [Params] (c : d.Climate)
include c

private lemma anchored_sum (hp : p ∈ d.D) (f : ST → E) (i : Horiz) :
    d.anchored i f p =
      ∑ j : Horiz, d.axis i p j • dirDerivWithin univ (0, asymptoticUnitVec j) f p := by
  change dirDerivWithin univ (0, d.axis i p) f p = _
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec_right]
  exact horiz_sum _ (by rw [c.axis_last hp i.prop, zero_smul])

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

lemma spill_reg {S : Set ST} (ho : IsOpen S) (hs : S ⊆ d.D)
    (hf : RegularOn f S) (i : Horiz) : RegularOn (d.spill i f) S :=
  ((c.axis_reg i).mono hs).massDiv hf ho

omit [Model E E₀] [ModelVectorSpace E E₀] in
lemma axis_trace_at (hp : p ∈ d.D) (j) :
    RegularAt (fun q => (MovingDomain.frame (d.axis j) q).trace) p :=
  (c.germ (c.axis_reg j) hp).frame.trace

omit [ModelVectorSpace E E₀] in
private lemma anchored_at (hp : p ∈ d.D) (hf : RegularAt f p) (i : Horiz) :
    RegularAt (d.anchored i f) p :=
  (hf.cdir _).comp (f := fun q => (q, 0, d.axis i q))
    (RegularAt.id.prod ((RegularAt.const _).prod (c.germ (c.axis_reg i) hp)))

lemma dot_anchored (hp : p ∈ d.D) (hf : RegularAt f p) (i : Horiz) :
    MovingDomain.dot (d.anchored i f) p = d.anchored i (MovingDomain.dot f) p := by
  let v := ((0 : 𝓡), d.axis i p)
  unfold MovingDomain.dot
  rw [← (c.anchored_at hp hf i).dirDerivWithin_left]
  change dirDerivWithin univ _ (fun z => dirDerivWithin univ v f (z, p.2)) _ = _
  rw [(hf.cd v).dirDerivWithin_left, hf.dirDerivWithin_comm]
  rfl

lemma dot_spill (hp : p ∈ d.D) (hf : RegularAt f p) (i : Horiz) :
    MovingDomain.dot (d.spill i f) p = d.spill i (MovingDomain.dot f) p := by
  have hr := c.axis_trace_at hp i
  have hz : dirDerivWithin univ (1, 0) (fun q => (MovingDomain.frame (d.axis i) q).trace) p = 0 :=
    static_dot hr fun _ => rfl
  have he := c.dot_anchored hp hf i
  unfold MovingDomain.dot spill
  unfold MovingDomain.dot at he
  rw [(c.anchored_at hp hf i).cdr.dirDerivWithin_add
    (hr.smul hf).cdr, hr.cdr.dirDerivWithin_smul hf.cdr,
    he, hz, zero_smul, zero_add]

variable [HarmonicTransfer.FarApart] {A : ℝ} {t : 𝓡}

lemma horizontal_cap (ht : t ∈ d.U) {v : AsymptoticVector3} (hv : ‖v‖ ≤ 1) (h2 : v 2 = 0) :
    ‖d.L.cap t v‖ ≤ d.tier.H := by
  rw [show d.L.cap t = cap d.tier.H (d.z t) from rfl,
    cap_norm d.tier.H_pos (c.z_lb ht), h2, norm_zero, mul_zero]
  exact max_le (mul_le_of_le_one_right d.tier.H_pos.le hv) d.tier.H_pos.le

lemma axis_div_spend (i : Horiz) :
    MovingDomain.LineExtensionBound d.L (fun q => (MovingDomain.frame (d.axis i) q).trace) d.tier.H :=
  (c.axis_div_bill i.prop).mono (by ratify d.tier [])

variable [FiniteDimensional 𝓡 E]

lemma anchored_day (ht : t ∈ d.U) (hf : MovingDomain.LineExtensionBound (d.L.day t) f A) (i : Horiz) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.anchored i f) (d.tier.H * A) := by
  refine LineExtensionBound.congr ?_ (fun _ hp => c.anchored_sum hp.1 f i)
  apply LineExtensionBound.sum (mul_nonneg d.tier.H_pos.le hf.nonneg)
  intro j _
  apply ((((c.axis_bill i.prop).day t).apply j).smul
    (hf.dirDerivWithin_space_day c.ok ht (asymptoticUnitVec j))).mono
  rw [one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (c.horizontal_cap ht ?_ ?_) hf.nonneg
  · simp [norm_asymptoticUnitVec]
  · simp [asymptoticUnitVec, j.prop.symm]

lemma spill_day (ht : t ∈ d.U) (hf : MovingDomain.LineExtensionBound (d.L.day t) f A) (i : Horiz) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.spill i f) (d.tier.H * A) :=
  (c.anchored_day ht hf i).add_same (((c.axis_div_spend i).day t).smul hf)

lemma spill_bill (hf : MovingDomain.LineExtensionBound d.L f A) (i : Horiz) :
    MovingDomain.LineExtensionBound d.L (d.spill i f) (d.tier.H * A) :=
  LineExtensionBound.of_days c.ok (mul_nonneg d.tier.H_pos.le hf.nonneg)
    (c.spill_reg c.op.isOpen subset_rfl (hf.reg c.sheet) i).ni
    fun _ ht => c.spill_day ht (hf.day _) i

lemma spill_slice (hp : p ∈ d.D) (hr : RegularAt f p)
    (hf : MovingDomain.LineExtensionBound (d.L.slice p.1) (MovingDomain.freeze f p.1) A) (i : Horiz) :
    ‖d.spill i f p‖ ≤ d.tier.H * A := by
  have ht := c.time hp
  have hv := c.horizontal_cap ht ((c.axis_bill i.prop).bound hp) (c.axis_last hp i.prop)
  have ha : ‖d.anchored i f p‖ ≤ A * d.tier.H := by
    have hs := hf.dirDerivWithin_cap (c.ok.slice ht) (cap_linear ..) (d.axis i p)
    have hb := hs.bound (x := p.2) hp
    rw [MovingDomain.dirDerivWithin_freeze hr] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hv hf.nonneg)
  have hb : ‖f p‖ ≤ A := hf.bound (x := p.2) hp
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  unfold spill
  rw [mul_comm] at ha
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha ?_)
  rw [norm_smul]
  exact mul_le_mul ((c.axis_div_spend i).bound hp) hb (norm_nonneg _) d.tier.H_pos.le

end Climate
end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
