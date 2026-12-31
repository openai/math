module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Motion
import OAI.Algebra.BigOperators.SumPair

/-!
# Scene computation

Bandedness, near-internal parameter dependence and disc-plot
propagation, through the instantaneous field computation.
Intermediate quantities are also of interest for rate arguments.

## Analytic sources for scene projections

Plot tests for the varying projection use only fixed sources.
By linearity and continuity, these also suffice to evaluate on
varying sources. We use linear domination followed by diagonalization.
-/

open OAI.Algebra.BigOperators OAI.Analysis AsymptoticField.AnalyticDisc
open NormEstimates
open scoped AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Source

namespace Scene

variable {e : EvalParams} {M N : ℝ} {k : Scene} {f g : Bool → AsymptoticVector3 → AsymptoticVector3}

namespace Source

theorem rebind (h : Source e f M) (hb : ∀ b p, ‖f b p‖ ≤ N) : Source e f N :=
  ⟨fun b => (h.band b).rebind (hb b), h.supp⟩

theorem zero (hn : 0 ≤ M) : Source e 0 M :=
  ⟨fun _ => Band.zero (inv_pos.mpr e.R_pos) hn, fun _ => .of_zero fun _ _ => rfl⟩

theorem add (hf : Source e f M) (hg : Source e g N) : Source e (f + g) (max M N) where
  band b := ((hf.band b).weaken (le_max_left M N)).add ((hg.band b).weaken (le_max_right M N))
  supp b := (hf.supp b).add (hg.supp b)

theorem smul (hf : Source e f M) (a : 𝓡) : Source e (a • f) (‖a‖ * M) where
  band b := (Band.const (hf.band b).pos le_rfl).smul (hf.band b)
  supp b := (hf.supp b).smul a

end Source

theorem OK.zero (hk : k.OK e) : k.P 0 = 0 := by
  simpa using hk.smul 0 (Source.zero (M := 0) le_rfl)

theorem OK.lip (hk : k.OK e) (hf : Source e f M) (hg : Source e g M)
    {B} (hb : ∀ b p, ‖f b p - g b p‖ ≤ B) (b p) :
    ‖k.P f b p - k.P g b p‖ ≤ e.L * B := by
  change ‖(k.P f - k.P g) b p‖ ≤ _
  have hs : Source e (f - g) M :=
    ⟨fun b => (hf.band b).sub (hg.band b), fun b => (hf.supp b).sub (hg.supp b)⟩
  rw [← sub_add_cancel f g, hk.add hs hg, add_sub_cancel_right]
  exact (hk.map (hs.rebind hb) b).bound p

/-- Acting by a fixed projection on a varying source. -/
lemma OK.map_bdisc (hk : k.OK e) {f : 𝓡 → Bool → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ z : 𝓡, ‖z‖ < 1 → Source e (f z) M)
    (hd : ∀ b p, Disc (fun z => f z b p)) (b p) :
    BDisc (fun z => k.P (f z) b p) (e.L * M) := by
  refine BDisc.dominated (fun i : Bool × AsymptoticVector3 =>
    (hd i.1 i.2).bdisc fun _ hz => ((hf _ hz).band i.1).bound i.2) e.L_pos.le ?_
  intro n y hy a c _ h
  have hl : ∃ A, Source e (∑ j, a j • f (y j)) A ∧
      k.P (∑ j, a j • f (y j)) b p = ∑ j, a j • k.P (f (y j)) b p := by
    refine sum_induction₂ (fun g v => ∃ A, Source e g A ∧ k.P g b p = v)
      ⟨0, .zero le_rfl, by rw [hk.zero]; rfl⟩ ?_ (fun j _ =>
        ⟨_, (hf _ (hy j)).smul _, by rw [hk.smul _ (hf _ (hy j))]; rfl⟩)
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.add hB, by rw [hk.add hA hB]; rfl⟩
  obtain ⟨_, hs, he⟩ := hl
  rw [← he]
  exact (hk.map (hs.rebind (fun b p => by
    simpa only [Finset.sum_apply, Pi.smul_apply] using h (b, p))) b).bound p

theorem Plot.map {k : 𝓡 → Scene} (h : Plot e k) (hk : ∀ z : 𝓡, ‖z‖ < 1 → (k z).OK e)
    {f : 𝓡 → Bool → AsymptoticVector3 → AsymptoticVector3} (hf : ∀ z : 𝓡, ‖z‖ < 1 → Source e (f z) M)
    (hd : ∀ b p, Disc (fun z => f z b p)) (b p) :
    Disc (fun z => (k z).P (f z) b p) :=
  (BDisc.diag (g := fun z y => (k z).P (f y) b p)
    (fun _ hy => (h.P (hf _ hy) b p).bdisc fun _ hz => ((hk _ hz).map (hf _ hy) b).bound p)
    (fun _ hz => (hk _ hz).map_bdisc hf hd b p)).disc

end Scene

end Source

/-!
## The velocity equation

Convergence of the Neumann iteration for parcel velocity,
and its frequency bound.
-/

section Velocity

namespace Scene

variable {e : EvalParams} {k : Scene} {w : State}

lemma iter_next (n) : k.iter w (n + 1) = k.step w (k.iter w n) :=
  Function.iterate_succ_apply' _ _ _

def Admissible (e : EvalParams) (v : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ b, Band e.R⁻¹ (v b) (e.L ^ 2 * e.R)

/-- The feedback matrix. -/
def fb (k : Scene) (w : State) (b : Bool) (p : AsymptoticVector3) :=
  k.adj w b p - (k.Z w b p)ᵀ

lemma fb_off (k : Scene) (hw : w.OK e) (b) {p} (hp : p ∉ tube (3 / 4)) :
    k.fb w b p = 0 := by
  rw [fb, k.adj_off hw _ hp, k.Z_off hw _ hp, Matrix.transpose_zero, sub_self]

variable {v v' : Bool → AsymptoticVector3 → AsymptoticVector3}

lemma source_sub (k : Scene) (w : State) (b p) :
    k.source w v b p - k.source w v' b p = k.fb w b p *ᵥ (v b p - v' b p) := by
  rw [source, source, add_sub_add_left_eq_sub, fb, Matrix.mulVec_sub]

namespace OK

variable (hk : k.OK e) (hw : w.OK e)
include hk hw

lemma bFb (b) : Band e.R⁻¹ (k.fb w b) (e.L⁻¹ ^ 3) :=
  (hk.bAdj hw b).sub (hk.bZ hw b).transpose

lemma bm (b) : Band e.R⁻¹ (k.m w b) (e.L * e.R) :=
  (hk.bB' b).transpose.mulVec (hw.bN b)

lemma bSource (hv : Admissible e v) : Source e (k.source w v) (e.L * e.R) where
  band b := (hk.bm hw b).add (((hk.bFb hw b).mulVec (hv b)).weaken (by eval_bound e))
  supp b := .of_zero fun p hp => by
    rw [source, m, (hw.supp_N b).eq_zero hp, ← fb, k.fb_off hw _ hp,
      Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

lemma bStep (hv : Admissible e v) : Admissible e (k.step w v) :=
  fun b => ((hk.map (hk.bSource hw hv) b).weaken (by eval_bound e)).sub
    (((hk.bAdj hw b).mulVec (hv b)).weaken (by eval_bound e))

lemma bIter (n) : Admissible e (k.iter w n) := by
  induction n with
  | zero =>
    exact fun _ => Band.zero (inv_pos.mpr e.R_pos) (mul_nonneg (sq_nonneg _) e.R_pos.le)
  | succ n ih =>
    rw [iter_next]
    exact hk.bStep hw ih

lemma iter_source (n) : Source e (k.source w (k.iter w n)) (e.L * e.R) :=
  hk.bSource hw (hk.bIter hw n)

lemma contract (hv : Admissible e v) (hv' : Admissible e v') {M}
    (h : ∀ b p, ‖v b p - v' b p‖ ≤ M) (b p) :
    ‖k.step w v b p - k.step w v' b p‖ ≤ e.L⁻¹ * M := by
  have hM := (norm_nonneg _).trans (h b p)
  rw [step, step, sub_sub_sub_comm, ← Matrix.mulVec_sub]
  apply um_sub
  · exact (hk.lip (hk.bSource hw hv) (hk.bSource hw hv')
      (fun b p => by rw [source_sub]; exact norm_mulVec_le_of_le ((hk.bFb hw b).bound p) (h b p))
      b p).trans (by eval_bound e hM)
  · exact (norm_mulVec_le_of_le ((hk.bAdj hw b).bound p) (h b p)).trans (by eval_bound e hM)

lemma error (n b p) :
    ‖k.iter w n b p - k.velocity w b p‖ ≤ e.L⁻¹ ^ n * (e.L ^ 2 * e.R) := by
  refine um_symm ((limit_of_le (u := fun n => k.iter w n b p) (e.decay _) ?_).2 n)
  intro n m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction n generalizing b p with
  | zero =>
    rw [pow_zero, one_mul]
    exact um_sub ((hk.bIter hw _ b).bound p) ((hk.bIter hw _ b).bound p)
  | succ n ih =>
    rw [Nat.succ_add, iter_next, iter_next, pow_succ', mul_assoc]
    exact hk.contract hw (hk.bIter hw _) (hk.bIter hw _) ih b p

lemma iter_tendsto (b p) :
    Tendsto (fun n => k.iter w n b p) atTop (𝓝 (k.velocity w b p)) :=
  squeeze_norm_sub (e.decay _) fun n => um_symm (hk.error hw n b p)

lemma bVelocity : Admissible e (k.velocity w) :=
  fun b => Band.limit (fun n => hk.bIter hw n b)
    (tendstoUniformlyOn_univ.mp (squeeze_uniformlyOn (e.decay _) fun n p _ =>
      um_symm (hk.error hw n b p)))

lemma fixed : k.velocity w = k.step w (k.velocity w) := by
  funext b p
  refine tendsto_nhds_unique ((hk.iter_tendsto hw b p).comp (tendsto_add_atTop_nat 1))
    (squeeze_norm_sub (e.decay (e.L⁻¹ * (e.L ^ 2 * e.R))) (fun n => um_symm ?_))
  rw [Function.comp_apply, iter_next, mul_left_comm _ e.L⁻¹]
  exact hk.contract hw (hk.bIter hw _) (hk.bVelocity hw) (hk.error hw n) b p

lemma bDrive (b) : Band e.R⁻¹ (k.drive w b) (e.L ^ 3 * e.R) :=
  ((hk.bBX hw b).mulVec (hk.bVelocity hw b)).weaken (by eval_bound e)

end OK
end Scene

end Velocity

section RHS

variable {e : EvalParams} {w : State} {k : Scene} {F : Force}

lemma EvalParams.bandR (e : EvalParams) : Band e.R⁻¹ e.χ 1 :=
  e.band.shrink (inv_pos.mpr e.R_pos) (by eval_bound e)

namespace Scene

lemma supp_rhs (hF : F.OK e) (b) : InTube (k.rhs w F e b) (3 / 4) :=
  .of_zero fun p hp => by
    rw [rhs, (hF.supp b).eq_zero hp, e.supp.eq_zero hp, zero_smul, zero_smul]
    exact smul_zero _

namespace OK

variable (hk : k.OK e) (hw : w.OK e) (hF : F.OK e)
include hk hw hF

lemma bRhs (b) : Band e.R⁻¹ (k.rhs w F e b) (e.L ^ 3 * e.R) :=
  (((e.bandR.smul (hk.bDrive hw b)).weaken (one_mul _).le).prodMk
    (((hF.ba b).smul (hk.bStress hw hF b)).weaken (by eval_bound e))).smul_le hk.gate_le

end OK
end Scene

end RHS

/-!
## Near-internality in the field computation

Joint NI propagates through the computation, including
velocity as a limit with uniform error.
-/

section FieldNI

variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}

lemma Band.ni_jacobianWithin {f : ι → AsymptoticVector3 → AsymptoticVector3} {r A}
    (hf : ∀ i ∈ s, Band r (f i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (s ×ˢ univ)) :
    NearlyInternalOn (fun q : ι ×
      AsymptoticVector3 => AsymptoticField.jacobianWithin univ (f q.1) q.2) (s ×ˢ univ) :=
  NearlyInternalOn.of_entry fun i j => (Band.ni_dirDerivWithin hf hn (asymptoticUnitVec j)).apply i

namespace Scene

structure LabNI (e : EvalParams) (k : ι → Scene) (w : ι → State) (s : Set ι) : Prop where
  scene : NIFam e k s
  state : State.NIFam w s
  ok {i} : i ∈ s → (k i).OK e
  wok {i} : i ∈ s → (w i).OK e

namespace LabNI

variable {e : EvalParams} {k : ι → Scene} {w : ι → State}
variable (h : LabNI e k w s)
include h

lemma ni_X (b) : NearlyInternalOn
    (fun q : ι × AsymptoticVector3 => (q.1, (w q.1).X b q.2)) (s ×ˢ univ) :=
  NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add (h.state.x b))

lemma ni_J (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).J (w q.1) b q.2) (s ×ˢ univ) :=
  ((h.scene.A b).comp (h.ni_X b) (fun _ hq => ⟨hq.1, mem_univ _⟩)).matMul
    ((NearlyInternalOn.const _).add
      (Band.ni_jacobianWithin (fun _ hi => (h.wok hi).bx b) (h.state.x b)))

lemma ni_Z (b) : NearlyInternalOn
    (fun q : ι × AsymptoticVector3 => (k q.1).Z (w q.1) b q.2) (s ×ˢ univ) :=
  ((h.ni_J b).sub (h.scene.A b)).matMul (h.scene.B b)

lemma ni_adj (b) : NearlyInternalOn
    (fun q : ι × AsymptoticVector3 => (k q.1).adj (w q.1) b q.2) (s ×ˢ univ) :=
  ((NearlyInternalOn.const _).add (h.ni_Z b)).adjugate.sub (NearlyInternalOn.const _)

lemma ni_m (b) : NearlyInternalOn
    (fun q : ι × AsymptoticVector3 => (k q.1).m (w q.1) b q.2) (s ×ˢ univ) :=
  (h.scene.B b).transpose.mulVec (h.state.N b)

lemma ni_source {v : ι → Bool → AsymptoticVector3 → AsymptoticVector3}
    (hv : ∀ b, NearlyInternalOn (fun q : ι × AsymptoticVector3 => v q.1 b q.2) (s ×ˢ univ)) (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).source
      (w q.1) (v q.1) b q.2) (s ×ˢ univ) :=
  (h.ni_m b).add (((h.ni_adj b).sub (h.ni_Z b).transpose).mulVec (hv b))

lemma ni_iter (n b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).iter (w q.1) n b q.2) (s ×ˢ univ) := by
  induction n generalizing b with
  | zero => exact NearlyInternalOn.const _
  | succ n ih =>
    simp only [iter_next]
    exact (h.scene.map (h.ni_source (v := fun i => (k i).iter (w i) n) ih)
      (fun _ hi => (h.ok hi).iter_source (h.wok hi) n) b).sub
      ((h.ni_adj b).mulVec (ih b))

lemma ni_iter_source (n b) :
    NearlyInternalOn (fun x : ι × AsymptoticVector3 =>
      (k x.1).source (w x.1) ((k x.1).iter (w x.1) n) b x.2) (s ×ˢ univ) :=
  h.ni_source (v := fun i => (k i).iter (w i) n) (h.ni_iter n) b

lemma ni_velocity (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).velocity (w q.1) b q.2) (s ×ˢ univ) :=
  niOn_of_tendstoUniformlyOn (fun n => h.ni_iter n b)
    (squeeze_uniformlyOn (e.decay _) fun n _ hq => um_symm ((h.ok hq.1).error (h.wok hq.1) n b _))

lemma ni_drive (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).drive (w q.1) b q.2) (s ×ˢ univ) :=
  ((h.scene.B b).comp (h.ni_X b) (fun _ hq => ⟨hq.1, mem_univ _⟩)).mulVec
    (h.ni_velocity b)

variable {F : ι → Force} (hF : Force.NIFam F s)
include hF

lemma ni_pushW (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).pushW (w q.1)
      (F q.1) b q.2) (s ×ˢ univ) :=
  (h.scene.h.inv (fun _ hi => (h.ok hi).h_pos.ne')).liftLeft.smul ((h.ni_J b).mulVec (hF.W b))

lemma ni_den (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).den (w q.1) (F q.1) b q.2)
      (s ×ˢ univ) :=
  ((h.ni_pushW hF b).dot (h.ni_pushW hF b)).add ((hF.d b).pow _)

variable (hf : ∀ i ∈ s, (F i).OK e)
include hf

lemma ni_dir (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).dir (w q.1) (F q.1) b q.2)
      (s ×ˢ univ) :=
  ((h.ni_den hF b).csqrt.inv (fun _ hq => (csqrt_pos.mpr
    ((h.ok hq.1).den_pos (h.wok hq.1) (hf _ hq.1) b _)).ne')).smul (h.ni_pushW hF b)

lemma ni_stress (b) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).stress (w q.1) (F q.1) b q.2)
      (s ×ˢ univ) := by
  simp only [stress, ← jacobianWithin_mulVec]
  exact (h.ni_J b).transpose.mulVec
    ((Band.ni_jacobianWithin (fun _ hi => (h.ok hi).bDir (h.wok hi) (hf _ hi) b)
      (h.ni_dir hF hf b)).mulVec (hF.W b))

end LabNI

lemma NIFam.ni_rhs {e k w F}
    (hk : NIFam e k s) (hw : State.NIFam w s) (hF : Force.NIFam F s)
    (ok : ∀ j ∈ s, (k j).OK e ∧ (w j).OK e ∧ (F j).OK e) :
    State.NIFam (fun j => (k j).rhs (w j) (F j) e) s := by
  have h : LabNI e k w s := ⟨hk, hw, fun hi => (ok _ hi).1, fun hi => (ok _ hi).2.1⟩
  exact fun b => hk.gate.liftLeft.smul
    ((e.band.ni.liftRight.smul (h.ni_drive b)).prod
      ((hF.a b).smul (h.ni_stress hF (fun i hi => (ok i hi).2.2) b)))

end Scene

end FieldNI

/-!
## Analyticity in the field computation

Pointwise-disc analyticity propagates through the computation,
using the source calculus for a varying linear projection.
-/

section FieldPlot

lemma Band.disc_jacobianWithin {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {r A}
    (hf : ∀ z, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) (p) :
    Disc (fun z => AsymptoticField.jacobianWithin univ (f z) p) :=
  Disc.of_entry fun i j => (Band.disc_dirDerivWithin hf hd (asymptoticUnitVec j) p).apply i

namespace Scene

structure LabPlot (e : EvalParams) (k : 𝓡 → Scene) (w : 𝓡 → State) : Prop where
  scene : Plot e k
  state : State.Disk e w
  ok {z} : ‖z‖ < 1 → (k z).OK e

namespace LabPlot

variable {e : EvalParams} {k : 𝓡 → Scene} {w : 𝓡 → State}
variable (h : LabPlot e k w)
include h

lemma bdisc_x (b p) : BDisc (fun z => (w z).x b p) e.L⁻¹ :=
  (h.state.plot.x b p).bdisc fun _ hz =>
    (((h.state.ok hz).bx b).bound p).trans (by eval_bound e)

lemma disc_J (b p) : Disc (fun z => (k z).J (w z) b p) :=
  (Band.diag (fun _ hz => (h.ok hz).bA b) (h.scene.A b) p (h.bdisc_x b p)).disc.matMul
    ((Disc.const _).add
      (Band.disc_jacobianWithin (fun _ hz => (h.state.ok hz).bx b) (h.state.plot.x b) p))

lemma disc_Z (b p) : Disc (fun z => (k z).Z (w z) b p) :=
  ((h.disc_J b p).sub (h.scene.A b p)).matMul (h.scene.B b p)

lemma disc_adj (b p) : Disc (fun z => (k z).adj (w z) b p) :=
  ((Disc.const _).add (h.disc_Z b p)).adjugate.sub (Disc.const _)

lemma disc_m (b p) : Disc (fun z => (k z).m (w z) b p) :=
  (h.scene.B b p).transpose.mulVec (h.state.plot.N b p)

lemma disc_source {v : 𝓡 → Bool → AsymptoticVector3 → AsymptoticVector3}
    (hv : ∀ b p, Disc (fun z => v z b p)) (b p) :
    Disc (fun z => (k z).source (w z) (v z) b p) :=
  (h.disc_m b p).add (((h.disc_adj b p).sub (h.disc_Z b p).transpose).mulVec (hv b p))

lemma disc_iter (n b p) : Disc (fun z => (k z).iter (w z) n b p) := by
  induction n generalizing b p with
  | zero => exact Disc.const _
  | succ n ih =>
    simp only [iter_next]
    exact (h.scene.map (fun _ => h.ok)
      (fun _ hz => (h.ok hz).iter_source (h.state.ok hz) n)
      (h.disc_source (v := fun z => (k z).iter (w z) n) ih) b p).sub
      ((h.disc_adj b p).mulVec (ih b p))

lemma disc_velocity (b p) : Disc (fun z => (k z).velocity (w z) b p) :=
  (BDisc.of_pointwise_limit
    (.of_forall fun n => (h.disc_iter n b p).bdisc fun _ hz =>
      ((h.ok hz).bIter (h.state.ok hz) n b).bound p)
    (fun _ hz => (h.ok hz).iter_tendsto (h.state.ok hz) b p)).disc

lemma disc_drive (b p) : Disc (fun z => (k z).drive (w z) b p) :=
  (Band.diag (fun _ hz => (h.ok hz).bB b) (h.scene.B b) p (h.bdisc_x b p)).disc.mulVec
    (h.disc_velocity b p)

variable {F : 𝓡 → Force} (hF : Force.Disk e F)
include hF

lemma disc_pushW (b p) : Disc (fun z => (k z).pushW (w z) (F z) b p) :=
  h.scene.hinv.smul ((h.disc_J b p).mulVec (hF.plot.W b p))

lemma disc_den (b p) : Disc (fun z => (k z).den (w z) (F z) b p) := by
  simp only [den, sq]
  exact ((h.disc_pushW hF b p).dot (h.disc_pushW hF b p)).add
    ((hF.plot.d b p).mul (hF.plot.d b p))

lemma disc_dir (b p) : Disc (fun z => (k z).dir (w z) (F z) b p) :=
  (invcsqrt_bdisc (h.disc_den hF b p)
    (fun _ hz => ⟨den_nonneg .., (h.ok hz).unit_den (h.state.ok hz) (hF.ok hz) b p⟩)).disc.smul
    (h.disc_pushW hF b p)

lemma disc_stress (b p) : Disc (fun z => (k z).stress (w z) (F z) b p) := by
  simp only [stress, ← jacobianWithin_mulVec]
  exact (h.disc_J b p).transpose.mulVec ((Band.disc_jacobianWithin
    (fun _ hz => (h.ok hz).bDir (h.state.ok hz) (hF.ok hz) b)
    (h.disc_dir hF b) p).mulVec (hF.plot.W b p))

lemma rhs_plot : State.Plot (fun z => (k z).rhs (w z) (F z) e) :=
  fun b p => h.scene.gate.smul (((Disc.const _).smul (h.disc_drive b p)).prodMk
    ((hF.plot.a b p).smul (h.disc_stress hF b p)))

end LabPlot
end Scene

end FieldPlot

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
