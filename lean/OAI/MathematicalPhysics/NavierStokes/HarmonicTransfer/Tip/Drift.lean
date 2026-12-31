module

public import OAI.Analysis.AsymptoticField.Piola
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.EquationsForOneTipStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Tangent
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.StressTheory.AdvectionOfVorticity

/-!
# Step vector field

## Gain of the drift

Assemble the estimates in the actual disk used in solving.
The nontrivial weak drift estimate goes into the vorticity
budget directly. Material displacement uses the velocity estimate
and transport bound, testing its normal component as well. The
stress term needs none of these savings thanks to the tiny coefficient;
coarse conormal bounds suffice.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false

variable [Scale]

namespace Shape

variable [Params] {s : Shape} {A A' B B' R : ℝ} {f g : AsymptoticVector3 → AsymptoticVector3}

namespace Vort

theorem mono (hf : s.Vort A B f) (ha : A ≤ A') (hb : B ≤ B') : s.Vort A' B' f :=
  ⟨hf.reg, hf.supp, hf.div, fun _ hx => (hf.co hx).mono (by gcongr),
    fun _ hx hc => (hf.weak hx hc).mono (by gcongr)⟩

theorem add (hf : s.Vort A B f) (hg : s.Vort A B g) :
    s.Vort A B (fun x => f x + g x) where
  reg := hf.reg.add hg.reg
  supp x hx := by rw [hf.supp hx, hg.supp hx, add_zero]
  div x := by
    rw [hf.reg.atPoint.cdiv_add hg.reg.atPoint, hf.div, hg.div, add_zero]
  co _ hx := (hf.co hx).add_same (hg.co hx)
  weak _ hx hc := (hf.weak hx hc).add (hg.weak hx hc)

theorem smul (hf : s.Vort A B f) (a : 𝓡) :
    s.Vort (‖a‖ * A) (‖a‖ * B) (fun x => a • f x) where
  reg := (RegularOn.const a).smul hf.reg
  supp x hx := by rw [hf.supp hx, smul_zero]
  div x := by
    rw [cdiv_smul_post, hf.div, smul_zero]
  co _ hx := ((hf.co hx).const_smul a).mono (mul_left_comm ..).le
  weak _ hx hc := ((hf.weak hx hc).smul (Short.const Metric.isOpen_ball a)).mono
    (mul_left_comm ..).le

end Vort

namespace Tame
omit [Params]

theorem mono (hf : s.Tame R A f) (ha : A ≤ A') : s.Tame R A' f :=
  ⟨hf.reg, fun x => (hf.bound x).trans ha, fun x => (hf.jet x).mono ha⟩

theorem add (hf : s.Tame R A f) (hg : s.Tame R A g) : s.Tame R A (f + g) where
  reg := hf.reg.add hg.reg
  bound x := by rw [Pi.add_apply]; trop [hf.bound x, hg.bound x]
  jet x := by
    have he (z) : jacobianWithin univ (f + g) z = jacobianWithin univ f z + jacobianWithin univ g z :=
      jacobianWithin_add hf.reg.atPoint.diff hg.reg.atPoint.diff
    rw [funext he]
    exact ((hf.jet x).add (hg.jet x)).mono (max_self _).le

theorem smul (hf : s.Tame R A f) (a : 𝓡) : s.Tame R (‖a‖ * A) (fun x => a • f x) where
  reg := (RegularOn.const a).smul hf.reg
  bound x := by rw [norm_smul]; gcongr; exact hf.bound x
  jet x := by
    rw [funext (fun z => jacobianWithin_smul_left (x := z) f a)]
    exact (JetBound.const a).smul (hf.jet x)

end Tame
end Shape

namespace Step

/-- The non-string part of the forcing. -/
def Slice.nonlinear [Params] (f : Slice) (s : Shape) (x : AsymptoticVector3) : AsymptoticVector3 :=
  f.u s x ⨯₃ f.ω x

variable [Params] {s : Shape} {r R A A' : ℝ} {x : AsymptoticVector3} {f : Slice}

namespace Stamp

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {q v : AsymptoticVector3 → Y}

omit [ModelVectorSpace Y Y₀] in
theorem mono (h : Stamp s A q) (ha : A ≤ A') : Stamp s A' q :=
  ⟨h.reg, h.supp, fun _ hx => (h.co hx).mono ha⟩

theorem add (h : Stamp s A q) (g : Stamp s A v) : Stamp s A (fun x => q x + v x) where
  reg := h.reg.add g.reg
  supp x hx := by rw [h.supp hx, g.supp hx, add_zero]
  co _ hx := (h.co hx).add_same (g.co hx)

theorem smul (h : Stamp s A q) (a : 𝓡) :
    Stamp s (‖a‖ * A) (fun x => a • q x) where
  reg := (RegularOn.const a).smul h.reg
  supp x hx := by rw [h.supp hx, smul_zero]
  co _ hx := (h.co hx).const_smul _

end Stamp

theorem norm_slack : ‖slack‖ = de (-0.003) := by unfold slack; trop []

namespace Sound

theorem qQuiet (h : Sound s r R f) (hx : ¬s.mark x) : f.qDot s x = 0 := by
  rw [Slice.qDot, supp_dirDerivWithin h.film.supp h.good hx, neg_zero]

theorem bQuiet (h : Sound s r R f) (hx : ¬s.mark x) : f.bDot s x = 0 := by
  rw [Slice.bDot, supp_dirDerivWithin h.sway.supp h.good hx, h.film.supp hx,
    show Tag.A 0 = 0 from rfl, neg_zero, zero_smul, sub_zero]

variable [NearlyInternal.ColKernelTheory] [FarApart]

theorem induced (h : Sound s r R f) : Induced s f.Φ f.ω (f.u s) :=
  (velocity h.scene h.splits).induced

theorem drift (h : Sound s r R f) : Drift s (f.u s) := h.induced.toDrift

theorem drift_co (h : Sound s r R f) (hx : s.mark x) : s.Co x (f.u s) 1 := by
  have hb := h.good.box hx
  by_cases hc : s.cap x
  · exact (h.drift.cap hx hc).mono (by trop [(h.good.cap_len hx hc).2, hb.short_le])
  · exact (h.drift.safe hx hc).mono (by trop [hb.horiz_le, hb.short_le])

theorem nonlinear_stamp (h : Sound s r R f) : Stamp s (pe 1) (f.nonlinear s) where
  reg := h.drift.reg.cross h.ω_stamp.reg
  supp x hx := by rw [Slice.nonlinear, h.ω_stamp.supp hx, map_zero]
  co _ hx := ((h.drift_co hx).cross (h.ω_stamp.co hx)).mono (one_mul _).le

theorem qtd (h : Sound s r R f) : Stamp s (de (-0.3)) (f.qDot s) where
  reg := (h.film.reg.dir h.drift.reg isOpen_univ).neg
  supp _ := h.qQuiet
  co _ hx := (StressTheory.transport h.good h.drift hx (h.film.co hx)).neg.mono (by trop [])

theorem btd (h : Sound s r R f) : Sway s (fun x => slack⁻¹ • f.bDot s x) where
  reg := (RegularOn.const _).smul ((((h.film.reg.fst.apply 2).neg).smul h.drift.reg).sub
    (h.sway.reg.dir h.drift.reg isOpen_univ))
  supp x hx := by rw [h.bQuiet hx, smul_zero]
  cap x hx hc :=
    let ha := ((h.film.co hx).fst.apply 2).neg
    let hd := StressTheory.transport h.good h.drift hx (h.sway.cap hx hc)
    (((ha.smul (h.drift.cap hx hc)).sub hd).const_smul _).mono (by trop [norm_slack])
  safe x hx hc :=
    let ha := ((h.film.co hx).fst.apply 2).neg
    let hd := StressTheory.transport h.good h.drift hx (h.sway.safe hx hc)
    (((ha.smul (h.drift.safe hx hc)).sub hd).const_smul _).mono (by trop [norm_slack])
  normal x hx hc := by
    have ha : ‖(f.q x).A‖ ≤ pe 1 := ((h.film.co hx).fst.apply 2).le
    have hn := h.drift.normal hx hc 0 (by simp)
    rw [pos_zero] at hn
    have hd := StressTheory.transport h.good h.drift hx (h.sway.safe hx hc)
    rw [map_smul, Slice.bDot, map_sub, map_smul]
    trop [norm_slack, ha, hn, hd.le, h.good.normal_bound hx hc (v := 0) (by simp)
      (dirDerivWithin univ (f.u s x) f.B x), (h.good.box hx).horiz_le]

end Sound

variable [FarApart]

namespace Sound

theorem force_vort (h : Sound s r R f) :
    s.Vort (de 500) (de 500) (ccurl univ f.force) := by
  have hf := h.force_stamp
  have co {x : AsymptoticVector3} (hx : s.mark x) :
      s.Co x (ccurl univ f.force) (‖L x‖ * de 500) := by
    have hy (i k) := (co_dirDerivWithin h.good hx (hf.co hx) i).apply k
    refine .pi (by trop []) (fun i => ?_)
    simp only [ccurl_apply]
    exact ((hy _ _).sub_same (hy _ _)).mono (by trop [h.good.L_ge hx])
  exact
    { reg := hf.reg.ccurl uniqueDiffOn_univ
      supp := fun _ hx => by
        ext
        simp only [ccurl_apply, supp_dirDerivWithin hf.supp h.good hx, Pi.zero_apply, sub_zero]
      div := fun _ => hf.reg.atPoint.cdiv_ccurl
      co := fun _ => co
      weak := fun _ hx _ => Weak.of_sup (co hx).reg
        fun _ hv => ((co hx).jets (mem_small.mp hv)).le }

variable [NearlyInternal.ColKernelTheory]

theorem dω (h : Sound s r R f) (τ : 𝓡) :
    f.ωDot s τ = fun x =>
      ccurl univ (f.nonlinear s) x + τ • ccurl univ f.force x := by
  ext x i
  change ccurl univ (fun y => f.nonlinear s y + τ • f.force y) x i = _
  have hn := h.nonlinear_stamp.reg.regAt (x := x) univ_mem
  have hf := h.force_stamp.reg.regAt (x := x) univ_mem
  rw [hn.ccurl_add ((RegularAt.const τ).smul hf)]
  simp only [Pi.add_apply, ccurl_apply, Pi.smul_apply, hf.cdr.dirDerivWithin_const_smul, smul_sub]


theorem small (h : Sound s r R f) {τ : 𝓡} (ht : ‖τ‖ ≤ de (-100000)) :
    Disk s R (slack⁻¹ • f.drift s τ) where
  tame := ((velocity h.scene h.splits).tame.smul slack⁻¹).mono (by trop [norm_slack])
  vort := by
    have hv : s.Vort (de (-0.3)) (de (-1.85)) (f.ωDot s τ) := by
      rw [h.dω]
      exact (StressTheory.advect h.good h.rate h.chart h.splits h.induced).add
        ((h.force_vort.smul τ).mono (by trop [ht]) (by trop [ht]))
    exact (hv.smul slack⁻¹).mono (by trop [norm_slack]) (by trop [norm_slack])
  film := (h.qtd.smul slack⁻¹).mono (by trop [norm_slack])
  sway := h.btd

end Sound

end Step
namespace Step

/-! ## Covariance of the drift

The flow argument uses covariance of the full nonlinear drift, including
the cutoff material displacement. String orientation changes sign under
reflection; the curvature force does not.
-/

variable {g : O2}

namespace Slice.Turn

variable {f f' : Slice}

theorem chart (h : f.Turn g f') (x) : f'.Φ (g.act x) = g.act (f.Φ x) := by
  change f'.p (g.act x + f'.y (g.act x)) = _
  rw [h.y, ← map_add, h.p]; rfl

theorem xi (h : f.Turn g f') (x) : f'.ξ (g.act x) = g.act (f.ξ x) := by
  simp [Slice.ξ, h.B]

theorem a (h : f.Turn g f') (x) : f'.a (g.act x) = f.a x := by
  rw [Slice.a, h.q]; rfl

theorem z (h : f.Turn g f') (x) :
    f'.Z (g.act x) = g.sign • g.act (f.Z x) := by
  rw [Slice.Z, g.jacobianWithin_cov (.of_forall h.xi), O2.conjugate_inv, h.xi, O2.spin_act,
    Matrix.mulVec_smul, O2.conjugate_mulVec]; rfl

theorem span (h : f.Turn g f') (x) :
    f'.span (g.act x) = g.sign • g.act (f.span x) := by
  rw [Slice.span, g.jacobianWithin_cov (.of_forall h.chart),
    h.z, Matrix.mulVec_smul, O2.conjugate_mulVec]; rfl

theorem dir (h : f.Turn g f') (x) :
    f'.stressDir (g.act x) = g.sign • g.act (f.stressDir x) := by
  rw [Slice.stressDir, Slice.stressDir, h.a, h.span, Raw.dir_sign_act, map_smul, smul_comm]

theorem force (h : f.Turn g f') (x) :
    f'.force (g.act x) = g.act (f.force x) := by
  rw [Slice.force, Slice.force, g.jacobianWithin_cov (.of_forall h.chart), O2.conjugate_transpose,
    h.a, h.z, h.dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir,
      g.dirDerivWithin_cov_smul _ (.of_forall h.dir),
    g.dirDerivWithin_cov_scalar (.of_forall h.a), O2.sign_smul_sign, smul_eq_mul,
    mul_smul, smul_comm g.sign (dirDerivWithin ..), O2.sign_smul_sign, ← map_smul, ← map_smul,
    ← map_sub, O2.conjugate_mulVec]

variable [Params] [FarApart] [NearlyInternal.ColKernelTheory] {s : Shape} {r R : ℝ}

theorem drift (h : f.Turn g f') (hf : Sound s r R f) (hf' : Sound s r R f') (τ : 𝓡) :
    f'.drift s τ = Delta.act g (f.drift s τ) := by
  have wo : f'.ω = g.sign • conjugate g f.ω := by
    funext x
    obtain ⟨x, rfl⟩ := g.surjective_act x
    simp [h.ω, conjugate]
  have hv := velocity_symm hf.scene hf.splits g
  rw [← conjugate_eq g h.p, ← conjugate_eq g h.y, ← wo] at hv
  have hu (x) : f'.u s (g.act x) = g.act (f.u s x) := by
    simp [Slice.u, hv.2, conjugate]
  funext x
  obtain ⟨x, rfl⟩ := g.surjective_act x
  change _ = Fields.act g (f.drift s τ (g⁻¹.act (g.act x)))
  rw [g.inv_act_cancel]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change f'.yDot s (g.act x) = g.act (f.yDot s x)
    simp [Slice.yDot, hv.1, conjugate]
  · change ccurl univ (fun y => f'.nonlinear s y + τ • f'.force y) (g.act x) =
      g.sign • g.act (ccurl univ (fun y => f.nonlinear s y + τ • f.force y) x)
    refine g.ccurl_cov (.of_forall fun y => ?_)
    rw [Slice.nonlinear, Slice.nonlinear, hu, h.ω, O2.cross_cov, h.force, map_add, map_smul]
  · change f'.qDot s (g.act x) = Tag.act g (f.qDot s x)
    have e := congrArg (fun q => dirDerivWithin univ (f.u s x) q x) (funext h.q)
    have hr : RegularAt g.act x := RegularAt.id.clm g.act
    rw [hf'.film.reg.gcdr.dirDerivWithin_after hr.cdr, O2.dirDerivWithin_act,
      hf.film.reg.gcdr.dirDerivWithin_clm] at e
    rw [Slice.qDot, Slice.qDot, map_neg, hu, e]
  · change f'.bDot s (g.act x) = g.act (f.bDot s x)
    rw [Slice.bDot, Slice.bDot, hu, h.q, g.dirDerivWithin_cov (.of_forall h.B), map_sub, map_smul]
    rfl

end Slice.Turn

end Step
end HarmonicTransfer.Tip

/-!
## Analyticity of the nonlinear drift

Pointwise analytic discs of slices and the pair condition on the pose
suffice to make the drift analytic. The main issues are velocity (the
velocity theorem) and string-direction normalization. For the latter,
the pair condition survives differentiation as equality of norms;
hence length is analytic using the string-vector estimate – the sharp
norm of this vector depends only on that of the leading direction
obtained from the pose.

Also prove near-internality of the drift, here using differentiation
of families with uniform rate; and assemble the drift law.
-/

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false

variable [Scale]

variable [Params] {r R : ℝ}

section Family

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
  {s : J → Shape} {f : J → Slice}

namespace Batch

theorem Φ (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).Φ z.2) (S ×ˢ univ) :=
  h.p.comp (NearlyInternalOn.id.fst.prod
    (NearlyInternalOn.id.snd.add h.y)) fun _ hz => ⟨hz.1, trivial⟩

theorem vel [FarApart] [NearlyInternal.ColKernelTheory] (h : Batch S s r R f)
    (hr : NearlyInternalOn (fun j => (s j).radius) S) (hm : NearlyInternalOn (fun j => (s j).m) S) :
    NearlyInternalOn (fun z => (f z.1).yDot (s z.1) z.2) (S ×ˢ univ) ∧
    NearlyInternalOn (fun z => (f z.1).u (s z.1) z.2) (S ×ˢ univ) :=
  velocity_ni (p := fun j => (f j).p) (y := fun j => (f j).y) (ω := fun j => (f j).ω)
    (fun j hj => ⟨_, _, (h.sound j hj).scene⟩) (fun j hj => (h.sound j hj).splits)
    hr hm h.p h.y h.ω

theorem a (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).a z.2) (S ×ˢ univ) :=
  h.q.fst.apply 0

variable [FarApart]

theorem jac (h : Batch S s r R f) :
    NearlyInternalOn (fun z => jacobianWithin univ (f z.1).Φ z.2) (S ×ˢ univ) :=
  ni_jac_disp (f := fun j => (f j).Φ) (by trop []) h.Φ (fun j hj => (h.sound j hj).chart.reg)
    (fun j hj => (h.sound j hj).chart.coarse)

theorem Z (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).Z z.2) (S ×ˢ univ) := by
  have hx : NearlyInternalOn (fun z => (f z.1).ξ z.2) (S ×ˢ univ) := NearlyInternalOn.id.snd.add h.B
  have hx' : NearlyInternalOn (fun z => jacobianWithin univ (f z.1).ξ z.2) (S ×ˢ univ) := by
    refine ni_jac_disp (f := fun j => (f j).ξ) (r := de (-200)) (A := 1) (by trop []) hx
      (fun j hj => (h.sound j hj).ξ_regular) (fun j hj x => ?_)
    rw [Slice.ξ, add_sub_cancel_left]
    let hs := h.sound j hj; exact (hs.sway.stamp hs.good).jet hs.good zero_le_one x
  exact (hx'.matInv (fun _ hz => ((h.sound _ hz.1).ξ_unit _).ne_zero)).mulVec
    (hx.clm O2.spin)

theorem span (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).span z.2) (S ×ˢ univ) :=
  h.jac.mulVec h.Z

theorem dir (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).stressDir z.2) (S ×ˢ univ) :=
  Sound.ni_dir (fun _ hz => ⟨_, _, _, h.sound _ hz.1⟩) h.a h.span

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {A : ℝ}

private theorem cvd (h : Batch S s r R f)
    {u : J × AsymptoticVector3 → AsymptoticVector3} (hu : NearlyInternalOn u (S ×ˢ univ))
    {w : J → AsymptoticVector3 → Y} (hw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ))
    (hb : ∀ j ∈ S, Stamp (s j) A (w j)) (ha : 0 ≤ A) :
    NearlyInternalOn (fun z => dirDerivWithin univ (u z) (w z.1) z.2) (S ×ˢ univ) := by
  simp_rw [dirDerivWithin_eq_sum_asymptoticUnitVec _ (u _)]
  exact NearlyInternalOn.sum fun i _ => (hu.apply i).smul
    (hw.dirDerivWithin_of_map_ball (fun j hj => (hb j hj).reg)
      (fun j hj x => ((hb j hj).jet (h.sound j hj).good ha x).map) (by trop []) _)

private theorem curl (h : Batch S s r R f)
    {w : J → AsymptoticVector3 → AsymptoticVector3}
      (hw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ))
    (hb : ∀ j ∈ S, Stamp (s j) A (w j)) (ha : 0 ≤ A) :
    NearlyInternalOn (fun z => ccurl univ (w z.1) z.2) (S ×ˢ univ) := by
  have hd v i := (h.cvd (NearlyInternalOn.const v) hw hb ha).apply i
  refine NearlyInternalOn.pi fun i => ?_
  simp only [ccurl_apply]
  exact (hd _ _).sub (hd _ _)

theorem force (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).force z.2) (S ×ˢ univ) :=
  h.jac.transpose.mulVec ((h.a.smul (h.cvd h.Z (w := fun j => (f j).stressDir) h.dir
    (fun j hj => (h.sound j hj).dir_stamp) (by trop []))).sub
    ((h.cvd h.Z (w := fun j => (f j).a) h.a
      (fun j hj => (h.sound j hj).a_stamp) (by trop [])).smul h.dir))

variable [NearlyInternal.ColKernelTheory]

theorem drift (h : Batch S s r R f)
    (hr : NearlyInternalOn (fun j => (s j).radius) S) (hm : NearlyInternalOn (fun j => (s j).m) S)
    {τ : J → 𝓡} (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun z => (f z.1).drift (s z.1) (τ z.1) z.2) (S ×ˢ univ) := by
  obtain ⟨hy, hu⟩ := h.vel hr hm
  have hc := h.curl (w := fun j => (f j).nonlinear (s j)) (hu.cross h.ω)
    (fun j hj => (h.sound j hj).nonlinear_stamp) (by trop [])
  have hf := h.curl (w := fun j => (f j).force) h.force
    (fun j hj => (h.sound j hj).force_stamp) (by trop [])
  have hw : NearlyInternalOn (fun z => (f z.1).ωDot (s z.1) (τ z.1) z.2) (S ×ˢ univ) :=
    (hc.add ((ht.comp NearlyInternalOn.id.fst (fun _ hz => hz.1)).smul hf)).congr fun _ hz =>
      congrFun ((h.sound _ hz.1).dω _) _
  have hq := h.cvd hu (w := fun j => (f j).q) h.q
    (fun j hj => (h.sound j hj).film) (by trop [])
  have hb := h.cvd hu (w := fun j => (f j).B) h.B
    (fun j hj => (h.sound j hj).sway.stamp (h.sound j hj).good)
    zero_le_one
  exact (hy.prod hw).prod (hq.neg.prod (((h.q.fst.apply 2).neg.smul hu).sub hb))

end Batch

end Family

section Plot

variable {s : Shape} {f : 𝓡 → Slice} {x : AsymptoticVector3}

omit [Params] in
theorem unit_mem (hx : ‖x‖ ≤ 1) : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 :=
  (um_box_isOpen zero_lt_one).mem_nhds hx

namespace Pencil

theorem vel [FarApart] [NearlyInternal.ColKernelTheory] (h : Pencil s r R f) :
    VelocityPlot s (fun z => (f z).p) (fun z => (f z).y) (fun z => (f z).ω) :=
  velocityPlot (fun z hz => (h.sound z hz).scene) (fun z hz => (h.sound z hz).splits)
    h.p h.y h.ω

private theorem center (h : Pencil s r R f) : Sound s r R (f 0) := h.sound _ (by simp)

theorem a (h : Pencil s r R f) (x : AsymptoticVector3) : Disc (fun z => (f z).a x) :=
  (h.q x).fst.apply 0

theorem lead (h : Pencil s r R f) (hx : ‖x‖ ≤ 1) {z} (hz : ‖z‖ < 1) :
    ‖leading (f z).p x‖ = ‖leading (f 0).p x‖ := by
  simp only [leading, jacobianWithin_mulVec]
  exact dirDerivWithin_compare_eq
    (h.sound z hz).scene.pose.reg.atPoint.diff h.center.scene.pose.reg.atPoint.diff
    ((unit_mem hx).mono fun _ hv => h.p.pair _ _ hv hx _ hz) _

variable [FarApart]

theorem chart (h : Pencil s r R f) :
    PosePlot (fun z => (f z).Φ) :=
  Scene.plot (fun z hz => (h.sound z hz).scene) h.p h.y

theorem jac (h : Pencil s r R f) (hx : ‖x‖ ≤ 1) :
    Disc (fun z => jacobianWithin univ (f z).Φ x) :=
  Disc.cjac ((unit_mem hx).mono fun _ => h.chart.disc _)
    fun z hz => (h.sound z hz).chart.reg.atPoint

theorem Z (h : Pencil s r R f) (x : AsymptoticVector3) :
    Disc (fun z => (f z).Z x) := by
  have hd : Disc (fun z => jacobianWithin univ (f z).B x) :=
    Disc.cjac (Eventually.of_forall h.B) fun z hz => (h.sound z hz).sway.reg.atPoint
  have hf : Disc (fun z => squareFix (f z).B x) :=
    (Disc.const _).sub (hd.matMul hd)
  have hi := hf.matInv_of_norm_le (fun z hz => by
    have hs := h.sound z hz
    rw [hs.sway.fix_det hs.good, h.center.sway.fix_det h.center.good])
  have hj : Disc (fun z => (jacobianWithin univ (f z).ξ x)⁻¹) :=
    (((Disc.const 1).sub hd).matMul hi).congr fun z hz =>
      ((h.sound z hz).sway.inv_eq (h.sound z hz).good x).symm
  exact hj.mulVec ((Disc.const O2.spin).clm_apply ((Disc.const x).add (h.B x)))

theorem span (h : Pencil s r R f) (hx : ‖x‖ ≤ 1) :
    Disc (fun z => (f z).span x) :=
  (h.jac hx).mulVec (h.Z x)

theorem dir (h : Pencil s r R f) (x : AsymptoticVector3) :
    Disc (fun z => (f z).stressDir x) := by
  by_cases hx : s.mark x
  · have hx' := h.center.good.norm_le hx
    refine (h.a x).smul (Raw.dir_disc (h.span hx') (h.center.span_ne hx) fun z hz => ?_)
    rw [(h.sound z hz).span_norm hx, h.center.span_norm hx, h.lead hx' hz]
  · refine (Disc.const 0).congr fun z hz => ?_
    rw [Slice.stressDir, (h.sound z hz).a_stamp.supp hx, zero_smul]

end Pencil

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]

omit [Params] in
theorem disc_cvd {v : 𝓡 → AsymptoticVector3} {w : 𝓡 → AsymptoticVector3 → Y} (hv : Disc v)
    (hw : ∀ y, Disc (fun z => w z y))
    (hr : ∀ z, ‖z‖ < 1 → Regular (w z)) :
    Disc (fun z => dirDerivWithin univ (v z) (w z) x) := by
  simp only [dirDerivWithin_univ]
  exact (Disc.fderiv (Eventually.of_forall hw)
    (fun z hz => (hr z hz).atPoint.diff)).clm_apply hv

omit [Params] in
private theorem disc_curl {w : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hw : ∀ y, Disc (fun z => w z y))
    (hr : ∀ z, ‖z‖ < 1 → Regular (w z)) :
    Disc (fun z => ccurl univ (w z) x) := by
  have hd v := disc_cvd (x := x) (Disc.const v) hw hr
  refine Disc.pi fun i => ?_
  simp only [ccurl_apply]
  exact ((hd _).apply _).sub ((hd _).apply _)

namespace Pencil

variable [FarApart]

theorem force (h : Pencil s r R f) (x : AsymptoticVector3) :
    Disc (fun z => (f z).force x) := by
  by_cases hx : s.mark x
  · have hx' := h.center.good.norm_le hx
    have hd := disc_cvd (x := x) (h.Z x) h.dir (fun z hz => (h.sound z hz).dir_stamp.reg)
    have ha := disc_cvd (x := x) (h.Z x) h.a (fun z hz => (h.sound z hz).a_stamp.reg)
    exact (h.jac hx').transpose.mulVec (((h.a x).smul hd).sub (ha.smul (h.dir x)))
  · exact (Disc.const 0).congr fun z hz => ((h.sound z hz).force_stamp.supp hx).symm

variable [NearlyInternal.ColKernelTheory]

theorem drift (h : Pencil s r R f) {τ} (ht : Disc τ) (x) :
    Disc (fun z => (f z).drift s (τ z) x) := by
  have hn (y : AsymptoticVector3) : Disc (fun z => (f z).nonlinear s y) := by
    by_cases hy : s.mark y
    · exact (h.vel.drift y (h.center.good.norm_le hy)).cross (h.ω y)
    · exact (Disc.const 0).congr fun z hz => ((h.sound z hz).nonlinear_stamp.supp hy).symm
  have hw : Disc (fun z => (f z).ωDot s (τ z) x) :=
    disc_curl (w := fun z y => (f z).nonlinear s y + τ z • (f z).force y)
      (fun y => (hn y).add (ht.smul (h.force y)))
      (fun z hz => (h.sound z hz).nonlinear_stamp.reg.add
        ((RegularOn.const _).smul (h.sound z hz).force_stamp.reg))
  unfold Slice.drift
  refine ((h.vel.frame x).prodMk hw).prodMk ?_
  by_cases hx : s.mark x
  · have hu := h.vel.drift x (h.center.good.norm_le hx)
    have hq := disc_cvd (x := x) hu h.q (fun z hz => (h.sound z hz).film.reg)
    have hb := disc_cvd (x := x) hu h.B (fun z hz => (h.sound z hz).sway.reg)
    exact hq.neg.prodMk ((((h.q x).fst.apply 2).neg.smul hu).sub hb)
  · refine (Disc.const (0, 0)).congr fun z hz => ?_
    rw [(h.sound z hz).qQuiet hx, (h.sound z hz).bQuiet hx]

end Pencil

end Plot

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
