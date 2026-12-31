module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.SingleStepChartsAndVorticity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Solver
public import OAI.Analysis.AsymptoticField.Stress.Direction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.Analysis.AsymptoticField.Tropical.Matrix


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology
open O2 (readSpin)

variable [Scale]

section Equations

structure Slice where
  p : AsymptoticVector3 → AsymptoticVector3
  y : AsymptoticVector3 → AsymptoticVector3
  ω : AsymptoticVector3 → AsymptoticVector3
  q : AsymptoticVector3 → Tag
  B : AsymptoticVector3 → AsymptoticVector3

namespace Slice

variable (f : Slice)

/-- Actual chart. -/
def Φ : AsymptoticVector3 → AsymptoticVector3 := chart f.p f.y

/-- Coordinates transported from step entry, material on the active region.
Only invertibility of the differential will be needed. -/
def ξ : AsymptoticVector3 → AsymptoticVector3 := id + f.B

/-- Pulled spin. -/
def Z (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ f.ξ x)⁻¹ *ᵥ O2.spin (f.ξ x)

/-- Space vector on labels. -/
def span (x : AsymptoticVector3) : AsymptoticVector3 := jacobianWithin univ f.Φ x *ᵥ f.Z x

def a (x : AsymptoticVector3) : 𝓡 := (f.q x).a

/-- Direction scaled by the string amplitude. -/
def stressDir (x : AsymptoticVector3) : AsymptoticVector3 := f.a x • Raw.dir (f.span x)

/-- Stress covector on labels. On the string (with marker), this is pullback
of the change of direction along the string vector, with coefficient `a²`. The commutator
form using `stressDir` facilitates global smoothness for trial states. -/
def force (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ f.Φ x)ᵀ *ᵥ
    (f.a x • dirDerivWithin univ (f.Z x) f.stressDir x -
      dirDerivWithin univ (f.Z x) f.a x • f.stressDir x)

def w : AsymptoticVector3 → AsymptoticVector3 := vorticity f.Φ f.ω

def ink : AsymptoticVector3 → Tag := f.q ∘ Function.invFun f.Φ

def stringVector (x : AsymptoticVector3) : AsymptoticVector3 := (f.q x).g • f.span x

/-- The physical fields. -/
def raw : Raw := fun x =>
  (f.w x, f.stringVector (Function.invFun f.Φ x), (f.ink x).a)

/-- Seam storage. -/
def data : Data := fun x => (O2.readSpin f.ω x, f.q x)

variable [Params]

def u (s : Shape) : AsymptoticVector3 → AsymptoticVector3 := U s f.p f.y f.ω

def yDot (s : Shape) : AsymptoticVector3 → AsymptoticVector3 := frameDot s f.p f.y f.ω

def ωDot (s : Shape) (τ : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  ccurl univ (fun x => (f.u s x ⨯₃ f.ω x) + τ • f.force x)

def qDot (s : Shape) (x : AsymptoticVector3) : Tag := -dirDerivWithin univ (f.u s x) f.q x

def bDot (s : Shape) (x : AsymptoticVector3) : AsymptoticVector3 :=
  -(f.q x).A • f.u s x - dirDerivWithin univ (f.u s x) f.B x

end Slice

/-- Packing the unknowns for the Picard lemma. -/
abbrev Fields := (AsymptoticVector3 × AsymptoticVector3) × (Tag × AsymptoticVector3)

/-- Increments from entry. -/
abbrev Delta := AsymptoticVector3 → Fields

def Fields.act (g : O2) : Fields →L[𝓡] Fields :=
  .prodMap (.prodMap g.act (g.sign • g.act)) (.prodMap (Tag.act g) g.act)

def Delta.act (g : O2) (d : Delta) : Delta := Fields.act g ∘ d ∘ g⁻¹.act

def Route.atPose (c : Route) (p : AsymptoticVector3 → AsymptoticVector3) (d : Delta) : Slice where
  p := p
  y x := c.y x + (d x).1.1
  ω x := c.data.ω x + (d x).1.2
  q x := c.data.tag x + (d x).2.1
  B x := (d x).2.2

variable [Params]

def Slice.drift (f : Slice) (s : Shape) (τ : 𝓡) : Delta :=
  fun x => ((f.yDot s x, f.ωDot s τ x), (f.qDot s x, f.bDot s x))

def Route.rhs (c : Route) (p : AsymptoticVector3 → AsymptoticVector3) (d : Delta) : Delta :=
  c.d • (c.atPose p d).drift c.shape c.stress

/-- Coarse bound for fields supported solely on marked cells. -/
structure Stamp {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] (s : Shape) (A : ℝ) (g : AsymptoticVector3 → Y) : Prop where
  reg : Regular g
  supp : ∀ ⦃x⦄, ¬s.mark x → g x = 0
  co : ∀ ⦃x⦄, s.mark x → s.Co x g A

/-- Budget for the material displacement. -/
structure Sway (s : Shape) (B : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular B
  supp : ∀ ⦃x⦄, ¬s.mark x → B x = 0
  cap : ∀ ⦃x⦄, s.mark x → s.cap x →
    s.Co x B (‖L x‖ * shortLen x * de 0.02)
  safe : ∀ ⦃x⦄, s.mark x → ¬s.cap x →
    s.Co x B (‖L x‖ * shortLen x * de (-0.91))
  normal : ∀ ⦃x⦄, s.mark x → ¬s.cap x →
    ‖s.normal x 0 (B x)‖ ≤ shortLen x * de (-1.22)

/-- Budgets for a slice. -/
structure Sound (s : Shape) (r R : ℝ) (f : Slice) : Prop where
  scene : Scene s r R f.p f.y
  splits : s.Splits f.ω
  film : Stamp s (pe 1) f.q
  sway : Sway s f.B

/-- Disk on increments. -/
structure Disk (s : Shape) (R : ℝ) (d : Delta) : Prop where
  tame : s.Tame R (de (-1.77)) (fun x => (d x).1.1)
  vort : s.Vort (de (-0.27)) (de (-1.835)) (fun x => (d x).1.2)
  film : Stamp s (de (-0.27)) (fun x => (d x).2.1)
  sway : Sway s (fun x => (d x).2.2)

/-- Strict gain into the disk. -/
def slack : 𝓡 := ds (-0.003)

namespace Route

def advance (c : Route) (t : 𝓡) : Delta :=
  Sig.solve (fun t => c.rhs (c.trek.p t)) 0 t

/-- The step trajectory. -/
def run (c : Route) (t : 𝓡) : Slice :=
  c.atPose (c.trek.p t) (c.advance t)

end Route

abbrev stepSolver : Solver where
  endData c := (c.run 1).data
  endY c := (c.run 1).y

abbrev stepEngine : Engine where
  raw c t := (c.run t).raw
  ink c t := (c.run t).ink

section
variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]

/-- Near-internal family of slices. -/
structure Batch (S : Set J) (s : J → Shape) (r R : ℝ) (f : J → Slice) : Prop where
  sound : ∀ j ∈ S, Sound (s j) r R (f j)
  p : NearlyInternalOn (fun z => (f z.1).p z.2) (S ×ˢ univ)
  y : NearlyInternalOn (fun z => (f z.1).y z.2) (S ×ˢ univ)
  ω : NearlyInternalOn (fun z => (f z.1).ω z.2) (S ×ˢ univ)
  q : NearlyInternalOn (fun z => (f z.1).q z.2) (S ×ˢ univ)
  B : NearlyInternalOn (fun z => (f z.1).B z.2) (S ×ˢ univ)

end

/-- Analytic plot of slices. -/
structure Pencil (s : Shape) (r R : ℝ) (f : 𝓡 → Slice) : Prop where
  sound : ∀ z, ‖z‖ < 1 → Sound s r R (f z)
  p : PosePlot (fun z => (f z).p)
  y : ∀ x, Disc (fun z => (f z).y x)
  ω : ∀ x, Disc (fun z => (f z).ω x)
  q : ∀ x, Disc (fun z => (f z).q x)
  B : ∀ x, Disc (fun z => (f z).B x)

/-- Covariance, with vorticity a pseudovector (like the pulled spin). -/
structure Slice.Turn (f : Slice) (g : O2) (f' : Slice) : Prop where
  p : ∀ x, f'.p (g.act x) = g.act (f.p x)
  y : ∀ x, f'.y (g.act x) = g.act (f.y x)
  ω : ∀ x, f'.ω (g.act x) = g.sign • g.act (f.ω x)
  q : ∀ x, f'.q (g.act x) = Tag.act g (f.q x)
  B : ∀ x, f'.B (g.act x) = g.act (f.B x)

end Equations

section

/-!
## Material chart inversion

A material displacement may have derivative of *large* norm. The
derivative applied along leaves is small; its image normal to the
leaves is small. Consequently its square is small; the material chart
has invertible derivative with only first-power loss.

This is used to transport the angular vector and evaluate string
stress without changing material coordinates along the step.
-/

theorem spin_length (x : AsymptoticVector3) : ‖O2.spin x‖ = ‖L x‖ := by simp [norm_L]

/-- Matrix used instead of Dξ to justify inversion despite large entries. -/
def squareFix (B : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : Mat :=
  1 - jacobianWithin univ B x * jacobianWithin univ B x

variable [Params] {s : Shape} {x : AsymptoticVector3}

namespace Sway

private abbrev slope (s : Shape) (x : AsymptoticVector3) : AsymptoticVector3 → AsymptoticVector3 :=
  fun y => (s.patch x).n (coord x y)

private theorem slope_data (hs : s.Good) (hx : s.mark x) (hc : ¬s.cap x) :
    s.Co x (slope s x) 1 ∧ RegularAt (slope s x) x ∧
      ∀ v, ‖dirDerivWithin univ v (slope s x) x‖ ≤ ‖v‖ / shortLen x := by
  have hp := hs.slope hx hc
  have hr : RegularAt (s.patch x).n (coord x x) := by
    rw [coord_self]; exact hp.reg.regAt (small_nhds (by simp))
  have hi := (regular_coord x).regAt (x := x) univ_mem
  refine ⟨?_, hr.comp hi, fun v => ?_⟩
  · have he : (fun y => slope s x (pos x y)) = (s.patch x).n := by
      funext y; rw [slope, (hs.box hx).coord_pos]
    refine ⟨by rw [he]; exact hp.reg, fun w hw => ?_⟩
    rw [he, Shape.fields_safe hc]
    exact hp.co hw
  · rw [hr.cdr.dirDerivWithin_comp hi.cdr (mapsTo_univ ..),
      dirDerivWithin_univ (coord x) v, fderiv_coord,
      coord_self, ← jacobianWithin_mulVec]
    apply (norm_mulVec_le ..).trans
    have hm : ‖jacobianWithin univ (s.patch x).n 0‖ ≤ 1 := by
      refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
      rw [jacobianWithin_apply]
      exact (norm_le_pi_norm _ _).trans (hp.co_dirDerivWithin _ (by simp)).le
    trop [hm, (hs.box hx).norm_Sinv_le, (Sinv x).le_opNorm v]

variable {B : AsymptoticVector3 → AsymptoticVector3}

variable [FarApart] (h : Sway s B) (hs : s.Good)
include h hs

theorem horiz (hx : s.mark x) :
    s.Co x B (‖L x‖ * de (-0.91)) := by
  by_cases hc : s.cap x
  · exact (h.cap hx hc).mono (by trop [(hs.cap_len hx hc).2])
  · exact (h.safe hx hc).mono (by trop [(hs.box hx).short_le])

theorem co (hx : s.mark x) : s.Co x B 1 :=
  (h.horiz hs hx).mono (by trop [(hs.box hx).horiz_le])

/-- The delicate cross-term: the normal output on an arbitrary input.
Interpolate the small bound on the moving normal component, then
differentiate; the term differentiating the normal itself is affordable. -/
theorem normal_dirDerivWithin (hx : s.mark x) (hc : ¬s.cap x) (v) :
    ‖s.normal x 0 (dirDerivWithin univ v B x)‖ ≤ de (-0.21) * ‖v‖ := by
  let P := len x (s.patch x).i • Sinv x
  have he w b : (s.patch x).n w ⬝ᵥ P b = s.normal x w b := by
    simp [P, Shape.normal_apply, Shape.row_apply, dotProduct_smul]
  have hb := hs.box hx
  have hP : ‖P‖ ≤ 1 := by
    unfold P
    rw [norm_smul, hs.pivot hx hc]
    trop [hb.norm_Sinv_le]
  obtain ⟨hn, hr, hd⟩ := slope_data hs hx hc
  have hf : s.Co x (fun y => slope s x y ⬝ᵥ P (B y)) (shortLen x * de (-1.22)) := by
    refine (hn.dot ((h.safe hx hc).clm P)).interp hs hx fun w hw => ?_
    rw [slope, hb.coord_pos, he, ← hs.normal_rebase hx hc hw,
      ← (len_pos_at hb hw).2.1]
    exact h.normal (hs.full hx hw) (fun hg => hc ((hs.cap_pos hx hw).mp hg))
  have h₁ := (hf.cd hb v).le
  have he₀ (b) : slope s x x ⬝ᵥ P b = s.normal x 0 b := by
    rw [slope, coord_self, he]
  rw [hr.dirDerivWithin_dotProduct (h.reg.atPoint.clm P),
    h.reg.gcdr.dirDerivWithin_clm, he₀] at h₁
  have h₂ := norm_dotProduct_le (dirDerivWithin univ v (slope s x) x) (P (B x))
  trop [h₁, h₂, hd v, P.le_opNorm (B x), hP, (h.safe hx hc).le, hb.horiz_le]

omit [FarApart] h hs in
private theorem jac_co {A : ℝ} (hb : s.Co x B A) (hx : Spot x) :
    s.Co x (jacobianWithin univ B) (A / (shortLen x * ‖fineAxis‖)) := by
  refine Shape.Co.matrix (by trop [hb.nonneg]) (fun i j => ?_)
  exact ((hb.cd hx (asymptoticUnitVec j)).apply i).mono
    (by trop [hb.nonneg, norm_asymptoticUnitVec j])

theorem cap_jac (hx : s.mark x) (hc : s.cap x) :
    s.Co x (jacobianWithin univ B) (de (-2)) :=
  (jac_co (h.cap hx hc) (hs.box hx)).mono (by trop [(hs.cap_len hx hc).2])

theorem jac (hx : s.mark x) :
    s.Co x (jacobianWithin univ B) (de 0.1) := by
  by_cases hc : s.cap x
  · exact (h.cap_jac hs hx hc).mono (by trop [])
  · exact (jac_co (h.safe hx hc) (hs.box hx)).mono (by trop [(hs.box hx).horiz_le])

theorem safe_dirDerivWithin (hx : s.mark x) (hc : ¬s.cap x) (v) :
    ‖dirDerivWithin univ v B x‖ ≤ max (de (-0.9) * ‖v‖) (de 0.1 * ‖s.normal x 0 v‖) := by
  have he := (h.safe hx hc).dirDerivWithin_est hs hx hc (v := 0) (by simp) v
  rw [pos_zero] at he
  trop [he, (hs.box hx).horiz_le]

omit [FarApart] in
theorem outside (hx : ¬s.mark x) :
    jacobianWithin univ B x = 0 := by
  rw [jacobianWithin_congr (g := fun _ => 0) (by
    filter_upwards [hs.open_unmark.mem_nhds hx] with _ hy
    exact h.supp hy)]
  exact jacobianWithin_const_univ _

theorem spin_cd (hx : s.mark x) :
    ‖jacobianWithin univ B x *ᵥ O2.spin x‖ ≤ ‖L x‖ * de (-0.9) := by
  by_cases hc : s.cap x
  · exact (norm_mulVec_le ..).trans (by trop [(h.cap_jac hs hx hc).le, spin_length x])
  · rw [jacobianWithin_mulVec]
    have ht : s.normal x 0 (O2.spin x) = 0 := (hs.normal_zero hx _).mpr (hs.spin hx hc)
    exact (h.safe_dirDerivWithin hs hx hc _).trans (by rw [ht, norm_zero]; trop [spin_length x])

/-- Even on the safe cells where DB need not be small, its square is. -/
theorem square (x : AsymptoticVector3) :
    ‖jacobianWithin univ B x * jacobianWithin univ B x‖ ≤ de (-0.1) := by
  by_cases hx : s.mark x; swap
  · rw [h.outside hs hx, mul_zero, norm_zero]; trop []
  by_cases hc : s.cap x
  · exact (norm_matMul_le ..).trans (by trop [(h.cap_jac hs hx hc).le])
  · refine (Matrix.norm_le_iff (by trop [])).mpr (fun i j => ?_)
    let v := dirDerivWithin univ (asymptoticUnitVec j) B x
    change ‖(jacobianWithin univ B x *ᵥ v) i‖ ≤ _
    apply (norm_le_pi_norm ..).trans
    rw [jacobianWithin_mulVec]
    have hv : ‖v‖ ≤ de 0.1 := by
      unfold v
      rw [← jacobianWithin_mulVec]
      exact (norm_mulVec_le ..).trans (by trop [(h.jac hs hx).le, norm_asymptoticUnitVec j])
    exact (h.safe_dirDerivWithin hs hx hc v).trans
      (by trop [hv, h.normal_dirDerivWithin hs hx hc (asymptoticUnitVec j), norm_asymptoticUnitVec j])

theorem fix_det (x : AsymptoticVector3) : ‖(squareFix B x).det‖ = 1 := by
  refine um_eq_one (MatRules.det_near ?_)
  rw [squareFix, sub_sub_cancel_left, norm_neg]
  exact (h.square hs x).trans_lt (by trop [])

private theorem fix_mul (x : AsymptoticVector3) :
    jacobianWithin univ (id + B) x * ((1 - jacobianWithin univ B x) * (squareFix B x)⁻¹) = 1 := by
  have he : (1 + jacobianWithin univ B x) * (1 - jacobianWithin univ B x) = squareFix B x := by
    rw [squareFix, add_mul, one_mul, mul_sub, mul_one]
    abel
  rw [jacobianWithin_plus h.reg, ← mul_assoc, he]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by
    rw [h.fix_det hs]; exact one_ne_zero)))

theorem unitJac (x : AsymptoticVector3) :
    IsUnit (jacobianWithin univ (id + B) x).det := by
  have hm := congrArg Matrix.det (h.fix_mul hs x)
  rw [Matrix.det_mul, Matrix.det_one] at hm
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hm)

theorem inv_eq (x : AsymptoticVector3) :
    (jacobianWithin univ (id + B) x)⁻¹ = (1 - jacobianWithin univ B x) * (squareFix B x)⁻¹ :=
  Matrix.inv_eq_right_inv (h.fix_mul hs x)

theorem inv_co (hx : s.mark x) :
    s.Co x (fun y => (jacobianWithin univ (id + B) y)⁻¹) (de 0.1) := by
  have h1 : s.Co x (fun _ => (1 : Mat)) 1 := Shape.Co.const norm_one.le
  have hj := h.jac hs hx
  have hf : s.Co x (squareFix B) 1 :=
    h1.sub_same ((hj.mat_mul hj).interp hs hx (fun _ _ => (h.square hs _).trans (by trop [])))
  have hi : s.Co x (fun y => (squareFix B y)⁻¹) 1 := by
    have hd := (hf.det.mono (one_pow _).le).inv zero_lt_one (fun _ _ => (h.fix_det hs _).ge)
    refine ((hd.smul (hf.adjugate (n := 2))).mono (by simp)).congr fun _ _ => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (((h1.sub hj).mat_mul hi).mono (by trop [])).congr
    (fun _ _ => h.inv_eq hs _)

end Sway

variable [FarApart]

theorem id_co (hs : s.Good) (hx : s.mark x) : s.Co x id 1 :=
  Shape.Co.of_jet hs hx RegularOn.id (fun _ hv => JetBound.id (hs.norm_le (hs.full hx hv))
    (fun _ hh => le_trans hh (by trop [(hs.box hx).long_le])))

theorem spin_co (hs : s.Good) (hx : s.mark x) : s.Co x O2.spin ‖L x‖ :=
  ((id_co hs hx).clm O2.spin).interp hs hx fun _ hv =>
    ((spin_length _).trans (len_pos_at (hs.box hx) hv).1).le

namespace Sound

variable {r R : ℝ} {f : Slice} (h : Sound s r R f)
include h

omit [FarApart] in
theorem good : s.Good := h.scene.good

omit [FarApart] in
theorem rate : Rates r R := h.scene.rates

theorem chart : Chart s r R f.Φ := h.scene.chart_ok

omit [FarApart] in
theorem ξ_regular : Regular f.ξ :=
  RegularOn.id.add h.sway.reg

theorem ξ_unit (x : AsymptoticVector3) : IsUnit (jacobianWithin univ f.ξ x).det :=
  h.sway.unitJac h.good x

theorem Z_regular : Regular f.Z :=
  ((h.ξ_regular.cjac uniqueDiffOn_univ).matInv (fun _ _ => (h.ξ_unit _).ne_zero)).mulVec
    (h.ξ_regular.clm O2.spin)

theorem Z_close (hx : s.mark x) :
    ‖f.Z x - O2.spin x‖ ≤ ‖L x‖ * de (-0.8) := by
  rw [← inv_mulVec _ (h.ξ_unit x) (O2.spin x), Slice.Z, ← Matrix.mulVec_sub]
  have he' : O2.spin (f.ξ x) - jacobianWithin univ f.ξ x *ᵥ O2.spin x =
      O2.spin (f.B x) - jacobianWithin univ f.B x *ᵥ O2.spin x := by
    rw [Slice.ξ, jacobianWithin_plus h.sway.reg, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, id_eq, map_add, add_sub_add_left_eq_sub]
  rw [he', Slice.ξ]
  exact (norm_mulVec_le ..).trans (by
    trop [(h.sway.inv_co h.good hx).le, h.sway.spin_cd h.good hx,
      (h.sway.horiz h.good hx).le, O2.opNorm_spin_le, O2.spin.le_opNorm (f.B x)])

theorem Z_length (hx : s.mark x) : ‖f.Z x‖ = ‖L x‖ := by
  trop [h.Z_close hx, spin_length x]

theorem Z_co (hx : s.mark x) : s.Co x f.Z ‖L x‖ := by
  have hi : s.Co x f.ξ 1 := (id_co h.good hx).add_same (h.sway.co h.good hx)
  exact Shape.Co.interp (f := f.Z) ((h.sway.inv_co h.good hx).mulVec (hi.clm O2.spin))
    h.good hx fun _ hv => ((h.Z_length (h.good.full hx hv)).trans
      (len_pos_at (h.good.box hx) hv).1).le

end Sound

end

/-!
## The stress direction

Pullback of angular transport: control vector length and
normalize it. Although the vector may be short, at each marked point
its length is set by the pose's differential alone. Moreover its norm
is constant on a finer-than-cell neighborhood that still admits
the conormal flow test.
-/

def leading (p : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  jacobianWithin univ p x *ᵥ O2.spin x

variable [Params] [FarApart] {s : Shape} {r R : ℝ} {x : AsymptoticVector3} {f : Slice}

namespace Sound

variable (h : Sound s r R f)
include h

theorem span_lower (hx : s.mark x) :
    ‖L x‖ ≤ r ^ 2 * ‖f.span x‖ := by
  rw [← h.Z_length hx]
  exact norm_le_mulVec (h.chart.det_unit x).ge (h.chart.jet _ (h.good.norm_le hx)).norm _

theorem span_ne (hx : s.mark x) : f.span x ≠ 0 :=
  norm_pos_iff.mp (by trop [h.span_lower hx, h.good.L_ge hx])

theorem span_norm (hx : s.mark x) :
    ‖f.span x‖ = ‖leading f.p x‖ := by
  have he : ‖f.span x - leading f.p x‖ ≤ ‖L x‖ * de (-0.7) := by
    have he : ‖jacobianWithin univ f.Φ x - jacobianWithin univ f.p x‖ ≤ de (-1.65) :=
      h.scene.jac_err (h.good.norm_le hx)
    exact (MatRules.mulVec_sub ..).trans (by
      trop [he, (h.chart.jet _ (h.good.norm_le hx)).norm,
        h.rate.pose, h.Z_close hx, spin_length x])
  trop [he, h.rate.pose, h.rate.pos, h.span_lower hx]

theorem span_local (hx : s.mark x)
    {v w : AsymptoticVector3} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hd : ‖v - w‖ ≤ te (-1)) :
    ‖f.span (pos x v)‖ = ‖f.span (pos x w)‖ := by
  let y := pos x v
  let z := pos x w
  have hy : s.mark y := h.good.full hx hv
  have hz : s.mark z := h.good.full hx hw
  have hb := h.good.box hx
  have hl : ‖L y‖ = ‖L x‖ := (len_pos_at hb hv).1
  have he : y - z = S x (v - w) := by simp [y, z, pos]
  have hd' : ‖y - z‖ ≤ te (-1) := by
    rw [he]
    trop [hd, (S x).le_opNorm (v - w), norm_S_le x, hb.long_le]
  have hs : ‖O2.spin y - O2.spin z‖ ≤ ‖L x‖ * te (-1) := by
    rw [← map_sub, O2.norm_spin, he, hor_S]
    trop [hd, norm_hor_le (v - w)]
  have ha : ‖leading f.p y - leading f.p z‖ ≤ ‖L x‖ * te (-0.9) := by
    exact (MatRules.mulVec_sub ..).trans (by
      trop [hd', (len_pos_at hb hw).1, spin_length z, hs, h.rate.pose, h.rate.pos,
        h.scene.pose.jac_lip (h.good.norm_le hy) (h.good.norm_le hz),
        (h.scene.pose.jac_jet (h.good.norm_le hy)).norm])
  rw [h.span_norm hz]
  trop [ha, hl, h.span_lower hy, h.span_norm hy, h.rate.pose, h.rate.pos]

theorem span_co (hx : s.mark x) :
    s.Co x f.span (r * ‖L x‖) :=
  (h.chart.jac_co h.good h.rate hx).mulVec (h.Z_co hx)

theorem span_regular : Regular f.span :=
  (h.chart.reg.cjac uniqueDiffOn_univ).mulVec h.Z_regular

/-- Normalize via disk tests along the conormal flow.
The generators are small enough that the flow stays in a region
of fixed length (`span_local`); this handles the denominator. -/
theorem dir_co (hx : s.mark x) :
    s.Co x (fun y => Raw.dir (f.span y)) 1 := by
  have hc := h.good.coChart hx
  have hs := h.span_co hx
  have hn : ∀ v ∈ small, f.span (pos x v) ≠ 0 :=
    fun v hv => h.span_ne (h.good.full hx (mem_small.mp hv))
  have hr : RegularOn (fun v => Raw.dir (f.span (pos x v))) small :=
    ((hs.reg.clen hn).inv (fun v hv => (clen_pos.mpr (hn v hv)).ne')).smul hs.reg
  refine ⟨hr, fun _ hv => hc.of_disc ?_ hr (fun _ _ => Raw.norm_dir_le_one _) ?_ (mem_small.mpr hv)⟩
  · exact fun _ hw => ⟨_, fun _ hv => h.good.field_co hx hw (mem_small.mp hv)⟩
  · intro w hw v hv
    have hdisc := hc.disc hs.reg (fun _ hu => hs.jets (mem_small.mp hu)) hw hv
    refine Raw.dir_disc hdisc (by rw [coFlow_zero]; exact hn v hv) ?_
    intro z hz
    rw [coFlow_zero]
    have hd := hc.norm_move' hw hv hz (fun _ hu => (h.good.field_co hx hw (mem_small.mp hu)).le)
    exact (h.span_local hx (by trop [hd, hz, mem_small.mp hv])
      (mem_small.mp hv) (by trop [hz, hd])).le

end Sound

/-! ## Global coarse bounds; the force -/

section Stamp

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {Y₀ : ℕ → Type} [Model Y Y₀]

variable {g : AsymptoticVector3 → Y} {A B : ℝ}

omit [FarApart] in
theorem supp_dirDerivWithin (hg : ∀ ⦃x⦄, ¬s.mark x → g x = 0)
    (hs : s.Good) (hx : ¬s.mark x) (v) : dirDerivWithin univ v g x = 0 := by
  have he : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hs.open_unmark.mem_nhds hx] with _ hy
    exact hg hy
  exact (dirDerivWithin_congr_near he v).trans (dirDerivWithin_const ..)

variable [ModelVectorSpace Y Y₀]

theorem Stamp.jet (hg : Stamp s A g) (hs : s.Good) (ha : 0 ≤ A) (x : AsymptoticVector3) :
    JetBound (box (de (-200))) g x A :=
  Shape.Co.global_jet hs (fun _ hx => hg.supp hx) ha (fun _ hx => hg.co hx) x

theorem co_dirDerivWithin (hs : s.Good) (hx : s.mark x) (hg : s.Co x g A) (i : Fin 3) :
    s.Co x (dirDerivWithin univ (asymptoticUnitVec i) g) (de 200 * A) :=
  (hg.cd (hs.box hx) _).mono (by trop [norm_asymptoticUnitVec i, hs.short_ge hx, hg.nonneg])

theorem co_cvd {v : AsymptoticVector3 → AsymptoticVector3} (hs : s.Good) (hx : s.mark x)
    (hv : s.Co x v A) (hg : s.Co x g B) :
    s.Co x (fun y => dirDerivWithin univ (v y) g y) (A * (de 200 * B)) := by
  simp_rw [dirDerivWithin_eq_sum_asymptoticUnitVec univ (v _) g]
  exact Shape.Co.sum (by trop [hg.nonneg, hv.nonneg])
    fun i _ => (hv.apply i).smul (co_dirDerivWithin hs hx hg i)

end Stamp

theorem Sway.stamp {B} (h : Sway s B) (hs : s.Good) : Stamp s 1 B :=
  ⟨h.reg, h.supp, fun _ => h.co hs⟩

namespace Sound

omit [FarApart] in
theorem a_stamp (h : Sound s r R f) : Stamp s (pe 1) f.a where
  reg := h.film.reg.fst.apply 0
  supp x hx := by rw [Slice.a, h.film.supp hx]; rfl
  co _ hx := (h.film.co hx).fst.apply 0

theorem ni_dir {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {F : X → Slice} {y : X → AsymptoticVector3}
    (h : ∀ x ∈ S, ∃ s r R, Sound s r R (F x))
    (ha : NearlyInternalOn (fun x => (F x).a (y x)) S)
    (hv : NearlyInternalOn (fun x => (F x).span (y x)) S) :
    NearlyInternalOn (fun x => (F x).stressDir (y x)) S := by
  refine (NearlyInternalOn.inv_smul_masked (ha.smul hv) hv.clen (c := ds (-100)) (cpowN_pos _)
    ?_).congr fun x _ => smul_comm _ _ _
  intro x hx hn
  obtain ⟨t, r, R, hs⟩ := h x hx
  have hm : t.mark (y x) := by
    by_contra e
    rw [hs.a_stamp.supp e, zero_smul] at hn
    contradiction
  refine ⟨clen_nonneg _, ?_⟩
  rw [norm_clen]
  trop [hs.span_lower hm, hs.rate.pos, hs.rate.pose, hs.good.L_ge hm]

theorem dir_stamp (h : Sound s r R f) : Stamp s (pe 1) f.stressDir := by
  have hn : NearlyInternal f.stressDir :=
    ni_dir (F := fun _ => f) (y := id) (fun _ _ => ⟨_, _, _, h⟩)
      h.a_stamp.reg.ni h.span_regular.ni
  have hs (x : AsymptoticVector3) (hx : ¬s.mark x) : f.stressDir x = 0 := by
    rw [Slice.stressDir, h.a_stamp.supp hx, zero_smul]
  have hc (x : AsymptoticVector3) (hx : s.mark x) : s.Co x f.stressDir (pe 1) :=
    ((h.a_stamp.co hx).smul (h.dir_co hx)).mono (by simp)
  exact ⟨Shape.Co.global_regular h.good hn hs hc, fun _ => hs _, fun _ => hc _⟩

theorem force_stamp (h : Sound s r R f) : Stamp s (de 201) f.force where
  reg := (h.chart.reg.cjac uniqueDiffOn_univ).transpose.mulVec
    ((h.a_stamp.reg.smul (h.dir_stamp.reg.dir h.Z_regular isOpen_univ)).sub
      ((h.a_stamp.reg.dir h.Z_regular isOpen_univ).smul h.dir_stamp.reg))
  supp x hx := by
    rw [Slice.force, h.a_stamp.supp hx, h.dir_stamp.supp hx,
      zero_smul, smul_zero, sub_zero, Matrix.mulVec_zero]
  co x hx := by
    have hj := h.chart.jac_co h.good h.rate hx
    have hz := h.Z_co hx
    have ha := h.a_stamp.co hx
    have hd := h.dir_stamp.co hx
    exact (hj.transpose.mulVec ((ha.smul (co_cvd h.good hx hz hd)).sub
      ((co_cvd h.good hx hz ha).smul hd))).mono
        (by trop [(h.good.box hx).horiz_le, h.rate.pos, h.rate.pose])

end Sound

theorem Sound.ω_stamp (h : Sound s r R f) : Stamp s (pe 1) f.ω :=
  ⟨h.splits.reg, fun _ hx => h.splits.supp hx, fun _ hx =>
    (h.splits.co hx).mono (by trop [(h.good.box hx).horiz_le])⟩

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
