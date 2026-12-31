module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Attach
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Steer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AnalyticPadding
import OAI.Analysis.AsymptoticField.MotionOperators


open OAI.Analysis AsymptoticField.GaugeSpace
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open SymbolAlgebra MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

local notation "ST" => 𝓡 × AsymptoticVector3
variable {w : World I} {J : ℕ} {s : Score w J}

section

open Glue

/-! ## At unit baseline -/

namespace Score

theorem diag_one (hd : s.d0 = 1) (j) : s.diag j = 1 := by simp [diag, hd]

theorem jacScale_one (hd : s.d0 = 1) : s.jacScale = id := by
  ext; simp [jacScale, diag_one hd, hd]

theorem covScale_one (hd : s.d0 = 1) : s.covScale = id := by
  ext; simp [covScale, diag_one hd, hd]

theorem physical_one (hd : s.d0 = 1) : s.physical = w.padV := by
  funext f p; simp [physical, hd]

theorem stressAt_one (hd : s.d0 = 1) : s.stressAt = w.padM := by
  funext f p; simp [stressAt, hd]

theorem tag_one (hd : s.d0 = 1) (Y) : s.tag Y = w.writeV (aside Y) := by
  simp [tag, hd]

theorem tagFrame_one (hd : s.d0 = 1) (Y) :
    s.tagFrame Y = w.writeM (aside (frame Y)) := by simp [tagFrame, jacScale_one hd]

/-! ## General formulas -/

variable (s)

theorem physical_zero : s.physical 0 = 0 := by
  funext p; simp [physical, w.padV_zero]

theorem stressAt_zero : s.stressAt 0 = 0 := by
  funext p; simp [stressAt, w.padM_zero]

theorem lay_zero (z Y) : s.lay z Y 0 = aside Y := by
  simp [lay, offset_zero, physical_zero]

theorem lay_sub (z z' Y j j') :
    s.lay z Y j - s.lay z' Y j' =
      s.physical ((offset s.stack z j - offset s.stack z' j').1) := by
  funext p; simp [lay, physical, w.padV_sub, smul_sub]

end Score

namespace World.OK

variable (hw : w.OK)
include hw

variable {b : Banner I J} {S : Set (𝓡 × AsymptoticVector3)}

/-- Compatibility with a spatial banner. -/
theorem tag_pad {f} (hf : s.Gated f) (he : b.gate = s.gate) : b.Tag S (w.pad f) where
  loops t x _ θ k := hw.through_pad fun hp => by simpa [ea] using hw.loops f k _ hp
  gate _ _ _ _ i a hx := hw.through_pad fun hp => hf _ hp i a (he ▸ hx)

theorem tag_padV {f j} (hf : DifferentialLayer.VPred (s.stack.pref j) f) (he : b.gate = s.gate) :
    b.Tag S (w.padV f) :=
  Banner.Tag.pi fun i => hw.tag_pad (hf i).2 he

end World.OK

namespace Score

theorem regular_covUnscale : Regular s.covUnscale := by
  unfold covUnscale; fun_prop

namespace OK

variable (hs : s.OK) (op : OpenRep w.W) (hi : Inset w.W s.core)
include hs op hi

theorem sample_physical {f} (hf : DifferentialLayer.VPred s.Seal f) (a) :
    RegularOn (sample s.phase.theta a (s.physical f)) (w.U ×ˢ univ) :=
  (RegularOn.const _).smul (hs.phase.sample_padV hs.world op hi hf a)

theorem sample_stressAt {f} (hf : DifferentialLayer.MPred s.Seal f) (a) :
    RegularOn (sample s.phase.theta a (s.stressAt f)) (w.U ×ˢ univ) :=
  (RegularOn.const _).smul (hs.phase.sample_padM hs.world op hi hf a)

theorem sample_covector {f} (hf : DifferentialLayer.VPred s.Seal f) (a) :
    RegularOn (sample s.phase.theta a (s.covector f)) (w.U ×ˢ univ) :=
  regular_covUnscale.after (hs.phase.sample_padV hs.world op hi hf a)

end OK
end Score

namespace Glue.Weave

variable {stock : LayerSplice.Stock w.Sym} {t : Terms J} {z : DifferentialLayer.Run w.Sym J}
variable {k j : Node J} (h : Weave s.stack stock t z k)
include h

theorem badge_off (j) {p : Pt I} (ht : p.1 ∈ w.U) (hx : p.2.1 ∉ s.core) :
    s.badge z j p = 0 := by
  unfold Score.badge Score.covector
  rw [Score.seal_padV (VPred.core (h.seed_loc j)) ht hx]
  ext; simp [Score.covUnscale]

theorem lay_off (hj : j ≤ k) (Y) {p : Pt I} (ht : p.1 ∈ w.U) (hx : p.2.1 ∉ s.core) :
    s.lay z Y j p = aside Y p := by
  simp [Score.lay, Score.physical, Score.seal_padV (VPred.core (h.offset_loc _ hj).1) ht hx]

theorem tag_lay (hw : w.OK) (hj : j ≤ k) {b : Banner I J} {S} (he : b.gate = s.gate)
    (Y) : b.Tag S (s.lay z Y j) :=
  (Banner.Tag.base Y).add
    ((hw.tag_padV (VPred.pref (h.offset_loc j hj).1) he).map (s.d0⁻¹ • ·))

theorem early_lay (hw : w.OK) (hj : j ≤ k) (Y) (p : Pt I) (θ)
    (e : ∀ k, (s.slot k).castSucc < j → θ k = p.2.2 k) :
    s.lay z Y j (p.1, p.2.1, θ) = s.lay z Y j p := by
  have hp : w.padV (offset s.stack z j).1 (p.1, p.2.1, θ) = w.padV (offset s.stack z j).1 p :=
    funext fun i => hw.early_pad (VPred.pref (h.offset_loc j hj).1 i).1 p θ e
  simp [Score.lay, Score.physical, hp, aside]

theorem lay_start (hw : w.OK) (j) (Y x θ) :
    s.lay z Y j (w.start, x, θ) = Y (w.start, x) := by
  have hp : w.padV (offset s.stack z j).1 (w.start, x, θ) = 0 := by
    by_cases hx : x ∈ w.W
    · rw [w.padV_apply _ hx, ← hw.initial_vec _
        (show (w.start, x, θ) ∈ w.S from ⟨hw.start, hx, trivial⟩)]
      rw [show A.start ∘ _ = _ from h.offset_init j, A.vec_zero]
    · exact w.padV_of_notMem _ hx
  simp [Score.lay, aside, Score.physical, hp]

variable (hs : s.OK) (op : OpenRep w.W) (hi : Inset w.W s.core)
include hs op hi

variable {Y : ST → AsymptoticVector3} {S : Set ST}

theorem sample_lay (hj : j ≤ k) (hY : RegularOn Y S) (hS : S ⊆ w.U ×ˢ univ) (a) :
    RegularOn (sample s.phase.theta a (s.lay z Y j)) S :=
  hY.add ((hs.sample_physical op hi (VPred.core (h.offset_loc j hj).1) a).mono hS)

end Glue.Weave

/-! ## Shortcuts for absolute-root and leaf cases -/

namespace Score

/-- Root criterion without pure velocity correction. -/
theorem Root.abs {z Y} (hY : w.Nice (aside Y))
    (hv : ∀ p ∈ w.U ×ˢ w.W, (frame Y p).det = 1)
    (hF : z.F 0 = (s.tagFrame Y, s.tagFrame (MovingDomain.dot Y))) :
    s.Root z Y 0 where
  nice := hY
  niceP := ⟨.const _, fun _ _ _ => rfl, _, fun _ _ => JetBound.const 0⟩
  vol := hv
  curl _ _ := curlY_const _
  F := by rw [sub_zero, hF]

theorem stressAt_last {k z} (h : Done s.stack k z) :
    s.stressAt (s.stack.stress z k) = 0 := by
  rw [Stack.stress, h.last, smul_zero, stressAt_zero]

end Score

namespace Glue

theorem active_zero {U Ω t K h Y m f} :
    Active U Ω t K h Y 0 m f ↔
      Euler (U ×ˢ Ω) K Y (h ∘ along Y) f ∧
      Starts (U ×ˢ Ω) Y (MovingDomain.dot Y) t m := by
  rw [Active, show sdivY Y 0 = 0 from funext fun _ => sdivY_const _, sub_zero]

variable {Ω K h Y m j z b}

theorem Played.euler {f} (hp : Played s z Ω K h Y m j f b) (hz : Done s.stack j z) :
    Euler (w.U ×ˢ Ω) K (sample s.phase.theta b (s.lay z Y j))
      (h ∘ along (sample s.phase.theta b (s.lay z Y j)))
      (sample s.phase.theta b (s.physical f)) := by
  have ha := hp.active
  rw [Score.stressAt_last hz] at ha
  exact (active_zero.mp ha).1

end Glue
end

/-!
## Correspondence on a fixed section
-/

section

namespace Score

variable (s)

/-- A symbol and its natural representative on a section, factor k. -/
def Rep (b : I → 𝓡) (k : 𝓡) (u : w.Sym) (f : ST → 𝓡) : Prop :=
  ∀ p ∈ w.U ×ˢ w.W, u (s.phase.seat b p) = k * f p

/-- Position, velocity, physical force. -/
def RepV (b : I → 𝓡) (u : DifferentialLayer.Vec w.Sym) (f : ST → AsymptoticVector3) : Prop :=
  ∀ p ∈ w.U ×ˢ w.W, A.vec (s.phase.seat b p) u = s.d0 • f p

/-- Covector (on natural labels versus stack labels). -/
def RepC (b : I → 𝓡) (u : DifferentialLayer.Vec w.Sym) (f : ST → AsymptoticVector3) : Prop :=
  ∀ p ∈ w.U ×ˢ w.W, A.vec (s.phase.seat b p) u = s.covScale (f p)

/-- Stress. -/
def RepS (b : I → 𝓡) (u : DifferentialLayer.Mat3 w.Sym) (f : ST → AsymptoticMatrix3) : Prop :=
  ∀ p ∈ w.U ×ˢ w.W, A.mat (s.phase.seat b p) u = (s.d0 ^ 2) • f p

variable {s} (hs : s.OK) {b : I → 𝓡}

namespace OK

include hs

theorem open_base : IsOpen (w.U ×ˢ w.W) := hs.open_U.prod hs.open_W

theorem d0_sq : s.d0 ^ 2 ≠ 0 := pow_ne_zero _ hs.d0.ne'

theorem diag_pos (j) : 0 < s.diag j := by
  have := hs.d0
  unfold diag
  split <;> positivity

theorem cov_nonzero (j) : s.d0 ^ 2 * s.diag j ≠ 0 :=
  mul_ne_zero hs.d0_sq (hs.diag_pos j).ne'

theorem scale_cov (r) : s.covScale (s.covUnscale r) = r :=
  funext fun j => mul_inv_cancel_left₀ (hs.cov_nonzero j) _

theorem repV (u b) : s.RepV b u (sample s.phase.theta b (s.physical u)) := by
  intro _ hp
  unfold sample physical
  rw [smul_inv_smul₀ hs.d0.ne', w.padV_apply _ hp.2]; rfl

theorem repC (u b) : s.RepC b u (sample s.phase.theta b (s.covector u)) := by
  intro _ hp
  unfold sample covector
  rw [hs.scale_cov, w.padV_apply _ hp.2]; rfl

theorem repS (u b) : s.RepS b u (sample s.phase.theta b (s.stressAt u)) := by
  intro _ hp
  unfold sample stressAt
  rw [smul_inv_smul₀ hs.d0_sq, w.padM_apply _ hp.2]; rfl

end OK

namespace Rep

variable {u f k} (h : s.Rep b k u f) (hk : k ≠ 0)
include h hs hk

theorem reg : RegularOn f (w.U ×ˢ w.W) :=
  ((RegularOn.const k⁻¹).mul (hs.phase.reg hs.world b u)).congr fun _ hp => by
    dsimp; rw [h _ hp, inv_mul_cancel_left₀ hk]

private theorem cd {p} (hp : p ∈ w.U ×ˢ w.W) (d) :
    AsymptoticField.dirDerivWithin univ d (fun q => u (s.phase.seat b q)) p =
      k * AsymptoticField.dirDerivWithin univ d f p :=
  (dirDerivWithin_congr ((hs.open_base.eventually_mem hp).mono fun _ => h _) d).trans
    (((h.reg hs hk).regAt (hs.open_base.mem_nhds hp)).cdr.dirDerivWithin_const_smul k d)

theorem dt : s.Rep b k (s.stack.dt u) (MovingDomain.dot f) :=
  fun _ hp => (hs.phase.dt hs.world u b hp).trans (h.cd hs hk hp _)

theorem dx (j) :
    s.Rep b (k * s.diag j) (s.stack.dx j u)
      (AsymptoticField.dirDerivWithin univ (0, asymptoticUnitVec j) f) := by
  intro _ hp
  change ((A.const _ * s.phase.d j u : w.Sym) _) = _
  rw [A.mul_apply, A.const_apply, hs.phase.dSeat hs.world u j b hp,
      h.cd hs hk hp, ← mul_assoc, mul_comm _ k]

end Rep

variable {p : ST}

namespace Rep

variable {f : ST → AsymptoticVector3} {k u i}
variable (h : s.Rep b k u (fun p => f p i)) (hk : k ≠ 0)
include h hs hk

theorem dt_apply (hp : p ∈ w.U ×ˢ w.W) (hr : RegularAt f p) :
    (s.stack.dt u) (s.phase.seat b p) = k * MovingDomain.dot f p i := by
  unfold MovingDomain.dot; rw [← hr.cdr.dirDerivWithin_apply]; exact h.dt hs hk _ hp

theorem dx_apply (hp : p ∈ w.U ×ˢ w.W) (hr : RegularAt f p) (j) :
    (s.stack.dx j u) (s.phase.seat b p) = (k * s.diag j) * frame f p i j := by
  rw [frame_apply hr, ← hr.cdr.dirDerivWithin_apply]; exact h.dx hs hk j _ hp

end Rep

namespace RepV

variable {u v f g} (h : s.RepV b u f)
include h

theorem apply (i) : s.Rep b s.d0 (u i) (fun p => f p i) :=
  fun _ hp => congrFun (h _ hp) i

theorem congr (e : EqOn g f (w.U ×ˢ w.W)) : s.RepV b u g :=
  fun _ hp => (e hp).symm ▸ h _ hp

include hs

theorem reg : RegularOn f (w.U ×ˢ w.W) :=
  RegularOn.pi fun i => (h.apply i).reg hs hs.d0.ne'

theorem regAt (hp : p ∈ w.U ×ˢ w.W) : RegularAt f p :=
  (h.reg hs).regAt (hs.open_base.mem_nhds hp)

theorem unique (hg : s.RepV b u g) : EqOn f g (w.U ×ˢ w.W) :=
  fun _ hp => funext fun i => mul_left_cancel₀ hs.d0.ne'
    (((h.apply i) _ hp).symm.trans ((hg.apply i) _ hp))

theorem dot : s.RepV b (s.stack.velocity u) (MovingDomain.dot f) :=
  fun _ hp => funext fun i => (h.apply i).dt_apply hs hs.d0.ne' hp (h.regAt hs hp)

omit hs

theorem add (hg : s.RepV b v g) : s.RepV b (u + v) (f + g) :=
  fun _ hp => by rw [A.vec_add, h _ hp, hg _ hp, Pi.add_apply, smul_add]

theorem sub (hg : s.RepV b v g) : s.RepV b (u - v) (f - g) :=
  fun _ hp => by rw [A.vec_sub, h _ hp, hg _ hp, Pi.sub_apply, smul_sub]

end RepV

theorem RepV.jac {u f} (h : s.RepV b u f) (hyp : s.OK)
    (hp : p ∈ w.U ×ˢ w.W) :
    A.mat (s.phase.seat b p) (DifferentialLayer.jacobian s.stack.dx u) = s.jacScale (frame f p) :=
  Matrix.ext fun i => (h.apply i).dx_apply hyp hyp.d0.ne' hp (h.regAt hyp hp)

theorem covScale_add (s : Score w J) (x y) :
    s.covScale (x + y) = s.covScale x + s.covScale y :=
  funext fun _ => mul_add _ _ _

theorem covScale_sub (s : Score w J) (x y) :
    s.covScale (x - y) = s.covScale x - s.covScale y :=
  funext fun _ => mul_sub _ _ _

namespace RepC

variable {u v f g} (h : s.RepC b u f)
include h

theorem apply (i) : s.Rep b (s.d0 ^ 2 * s.diag i) (u i) (fun p => f p i) :=
  fun _ hp => congrFun (h _ hp) i

include hs

theorem reg : RegularOn f (w.U ×ˢ w.W) :=
  RegularOn.pi fun i => (h.apply i).reg hs (hs.cov_nonzero i)

theorem regAt (hp : p ∈ w.U ×ˢ w.W) : RegularAt f p :=
  (h.reg hs).regAt (hs.open_base.mem_nhds hp)

theorem unique (hg : s.RepC b u g) : EqOn f g (w.U ×ˢ w.W) :=
  fun _ hp => funext fun i => mul_left_cancel₀ (hs.cov_nonzero i)
    (((h.apply i) _ hp).symm.trans ((hg.apply i) _ hp))

theorem dot : s.RepC b (s.stack.velocity u) (MovingDomain.dot f) :=
  fun _ hp => funext fun i => (h.apply i).dt_apply hs (hs.cov_nonzero i) hp (h.regAt hs hp)

omit hs

theorem add (hg : s.RepC b v g) : s.RepC b (u + v) (f + g) :=
  fun _ hp => by rw [A.vec_add, h _ hp, hg _ hp, Pi.add_apply, covScale_add]

theorem sub (hg : s.RepC b v g) : s.RepC b (u - v) (f - g) :=
  fun _ hp => by rw [A.vec_sub, h _ hp, hg _ hp, Pi.sub_apply, covScale_sub]

end RepC

namespace RepS

variable {u f} (h : s.RepS b u f)
include h

theorem apply (i j) : s.Rep b (s.d0 ^ 2) (u i j) (fun p => f p i j) :=
  fun _ hp => Matrix.ext_iff.mpr (h _ hp) i j

include hs

theorem reg : RegularOn f (w.U ×ˢ w.W) :=
  RegularOn.pi fun i => RegularOn.pi fun j => (h.apply i j).reg hs hs.d0_sq

theorem regAt (hp : p ∈ w.U ×ˢ w.W) : RegularAt f p :=
  (h.reg hs).regAt (hs.open_base.mem_nhds hp)

end RepS
end Score
end

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
