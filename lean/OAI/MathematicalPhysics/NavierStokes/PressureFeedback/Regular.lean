module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Score
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.Analysis.VectorCalculus.Adjugate

/-!
# Common operations on label fields

For the rough solve and its validation.

* elementary film operations
* interpreting currents in physical space
* qualitative regularity of currents and velocities
* consequences of the model conditions
* thermal operator on films
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.ChamberPackets
open RN VX Chamber Set Function
open scoped FastNormed FastVector FastPacket ContDiff

/-! ## Film operations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v η X : Wind} {F G : Tensor} {ρ : Scalar}

variable {g h : Film E}

lemma Good.dx_add (hg : Good g) (hh : Good h) : dx (g + h) = dx g + dx h := by
  funext t x; exact fderiv_add (hg.diff t x) (hh.diff t x)

lemma Good.dx_sub (hg : Good g) (hh : Good h) : dx (g - h) = dx g - dx h := by
  funext t x; exact fderiv_sub (hg.diff t x) (hh.diff t x)

lemma Good.rot_add (hu : Good u) (hv : Good v) : rot (u + v) = rot u + rot v := by
  funext t x; exact curl_op.add (hu.diff t x) (hv.diff t x)

lemma Good.rot_sub (hu : Good u) (hv : Good v) : rot (u - v) = rot u - rot v := by
  funext t x; exact curl_op.sub (hu.diff t x) (hv.diff t x)

lemma Good.dx {g : Film E} [CompleteSpace E] (hg : Good g) : Good (dx g) :=
  hg.fderiv

lemma Good.rot (hu : Good u) : Good (rot u) := hu.curl

lemma Good.wedge (hu : Good u) (hv : Good v) : Good (u ⋏₃ v) := hu.cross hv

lemma Good.act (hf : Good F) (hu : Good u) : Good (F ⊡ u) := hf.clm hu

lemma Good.tr (hf : Good F) : Good (tr F) := hf.transp

lemma Good.adj (hf : Good F) : Good (adj F) := hf.adjug

lemma Good.dets (hf : Good F) : Good (dets F) := hf.det

lemma Good.curlFrame (hG : Good G) (hu : Good u) : Good (curlFrame G u) :=
  .sum fun _ _ => (Good.const _).wedge (hu.dx.act (hG.act (.const _)))

namespace RN

@[simp]
lemma dx_zero : dx (0 : Film E) = 0 := by funext t; simp [dx]

@[simp]
lemma dx_neg : dx (-g) = -dx g := by funext t x; simp [dx, fderiv_neg]

@[simp]
lemma rot_zero : rot 0 = 0 := funext fun _ => curl_op.zero

@[simp]
lemma rot_neg : rot (-u) = -rot u := funext fun _ => curl_op.neg_pi _

lemma act_add : F ⊡ (u + v) = F ⊡ u + F ⊡ v := by funext t x; simp [act]

lemma act_sub : F ⊡ (u - v) = F ⊡ u - F ⊡ v := by funext t x; simp [act]

lemma sub_act : (F - G) ⊡ u = F ⊡ u - G ⊡ u := rfl

@[simp] lemma act_zero : F ⊡ 0 = 0 := by funext t x; simp [act]
@[simp] lemma zero_act : 0 ⊡ u = 0 := rfl
@[simp] lemma act_neg : F ⊡ (-u) = -(F ⊡ u) := by funext t x; simp [act]
@[simp] lemma wedge_zero : u ⋏₃ 0 = 0 := by funext t x; simp [wedge]
@[simp] lemma zero_wedge : 0 ⋏₃ u = 0 := by funext t x; simp [wedge]

lemma add_wedge : (u + v) ⋏₃ η = u ⋏₃ η + v ⋏₃ η := by funext t x; simp [wedge, ← crossCLM_apply]
lemma sub_wedge : (u - v) ⋏₃ η = u ⋏₃ η - v ⋏₃ η := by funext t x; simp [wedge, ← crossCLM_apply]
lemma wedge_sub : u ⋏₃ (v - η) = u ⋏₃ v - u ⋏₃ η := by funext t x; simp [wedge, ← crossCLM_apply]

end RN

namespace Wall.Kept

variable {w : Wall} {q : ℝ}

lemma dx (hg : w.Kept q g) : w.Kept q (dx g) := hg.fderiv

lemma rot (hu : w.Kept q u) : w.Kept q (rot u) := hu.curl

lemma act (hu : w.Kept q u) (F) : w.Kept q (F ⊡ u) := hu.clm _

lemma act_right (hF : w.Kept q F) (u) : w.Kept q (F ⊡ u) :=
  hF.of_imp (fun _ _ h => by rw [RN.act, h]; rfl)

lemma curlFrame (hu : w.Kept q u) (G) : w.Kept q (curlFrame G u) :=
  .sum fun _ _ => cross_left (hu.dx.act_right _) _

lemma tension (hu : w.Kept q u) (X ρ) : w.Kept q (tension X ρ u) :=
  (((hu.act _).smul_left _).curlFrame _).act _

lemma drive (hu : w.Kept q u) (X v) : w.Kept q (drive X v u) :=
  (hu.smul_left _).cross_left _

lemma diffuse (hu : w.Kept q u) (s X A) : w.Kept q (diffuse s X A u) :=
  (hu.tension _ _).smul_left _

lemma flux (hu : w.Kept q u) (s X A) : w.Kept q (flux s X u A) :=
  ((hu.tension _ _).smul_left _).neg

end Wall.Kept

/-! ## Moving frames -/

namespace Moves

lemma good_matrix (hX : Moves X) : Good (invT (dx X)) :=
  hX.good_inverse_jac

lemma good_density (hX : Moves X) : Good (density X) := by
  obtain ⟨_, hc, h⟩ := hX.pos
  exact hX.good.dx.dets.inv hc (fun _ _ => (h ..).trans (le_abs_self _))

lemma good_tension (hX : Moves X) (hr : Good ρ) (hu : Good u) :
    Good (tension X ρ u) :=
  hX.good.dx.tr.act (hX.good_matrix.curlFrame (hr.smul (hX.good.dx.act hu)))

lemma good_drive (hX : Moves X) (hu : Good u) (hv : Good v) : Good (drive X u v) :=
  (hX.good.dx.adj.act hu).wedge (hX.good_density.smul hv)

/-- Physical derivative in a moving frame. -/
lemma physical_pd (hX : Moves X) (hu : Good u) (i t x) :
    partialDeriv i (u t ∘ invFun (X t)) (X t x) = (dx u ⊡ invT (dx X) ⊡ basisV i) t x := by
  rw [partialDeriv, fderiv_comp _ (hu.diff ..)
    (hX.good_inv.diff ..), hX.inv_apply, hX.fderiv_inv_apply]; rfl

lemma physical_curl (hX : Moves X) (hu : Good u) (t x) :
    curl (u t ∘ invFun (X t)) (X t x) = curlFrame (invT (dx X)) u t x := by
  rw [curl_op.apply, curlFrame, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [curlCoeff_apply, hX.physical_pd hu]; rfl

lemma carry_eq_body (hX : Moves X) (u : Wind) (t) :
    carry (X t) (u t) = body X (density X) u t ∘ invFun (X t) := by
  funext x
  obtain ⟨y, rfl⟩ := hX.bijective t |>.2 x
  rw [comp_apply, hX.inv_apply, hX.carry_apply]; rfl

lemma tension_eq (hX : Moves X) (hu : Good u) (t) :
    tension X (density X) u t =
      pullOne (X t) (curl (carry (X t) (u t))) := by
  have hb : Good (body X (density X) u) := hX.good_density.smul (hX.good.dx.act hu)
  funext x
  rw [hX.carry_eq_body, pullOne, jacobian_eq_fderiv, ofRealMat_real, hX.physical_curl hb]; rfl

lemma drive_eq (hX : Moves X) (u η : Wind) (t) :
    drive X u η t = pullOne (X t)
      (fun y => cross (u t (invFun (X t) y)) (carry (X t) (η t) y)) := by
  funext x
  rw [pullOne, jacobian_eq_fderiv, ofRealMat_real, hX.inv_apply, hX.carry_apply, ← map_smul,
    transp_cross_right]
  rfl

end Moves

namespace RN

/-! ## Clamped loads -/

variable {a b : ℝ}

/-- Clamp time argument to the schedule. -/
@[expose] noncomputable def run (s : Schedule) {E : Type*} (g : ℝ → E) : ℝ → E :=
  fun t => g (clip s.a s.b t)

lemma clip_rc {D : Type*} [TopologicalSpace D] {f : ℝ → D} (h : ContinuousOnR f (Icc a b))
    (hab : a ≤ b) (t) :
    ContinuousWithinAt (fun v => f (clip a b v)) (Ici t) t :=
  (h _ (clip_mem hab t)).comp continuous_clip.continuousAt.continuousWithinAt
    fun _ ht => ⟨clip_mem hab _, mem_Ici.mpr (max_le_max le_rfl (min_le_min ht le_rfl))⟩

variable {s : Schedule}

lemma good_run (hs : s.a ≤ s.b) (hg : CxROn g s.I univ) :
    Good (run s g) where
  smooth _ := contDiff_iff_contDiffAt.mpr fun _ => hg.smooth (clip_mem hs _) trivial
  bdd n _ hc := (hg.bound (subset_univ _) hc n).imp fun _ h _ => h _ (clip_mem hs _)
  rc x := clip_rc (hg.continuousOnR (mem_univ x)) hs

lemma good_run_scalar {u : ℝ → ℝ} (hs : s.a ≤ s.b) (hu : BRCOn u s.I) :
    Good (fun t (_ : R3) => run s u t) := by
  obtain ⟨M, hb⟩ := hu.bdd
  refine .param ?_ fun t => hb _ (clip_mem hs _)
  exact fun t _ => (clip_rc hu.cont hs t).mono inter_subset_right

/-- Qualitative conditions for a velocity in moving coordinates. -/
structure Drift (X v : Wind) : Prop where
  good : Good v
  div (t) : coordDivergence ((adj (dx X) ⊡ v) t) = 0

variable {A : Load}

structure Mellow (s : Schedule) (A : Load) : Prop where
  H : Good (run s A.H)
  div (t) : coordDivergence (run s A.H t) = 0
  σ : Good (speed s A)
  ν : Good (visc s A)

lemma Mellow.zero : Mellow s 0 := ⟨.zero, fun _ => coordDivergence_op.zero, .zero, .zero⟩

lemma Mellow.smul (h : Mellow s A) (r : ℝ) : Mellow s (r • A) :=
  ⟨h.H.const_smul r, fun t => by
    change coordDivergence (r • run s A.H t) = _
    rw [coordDivergence_op.const_smul_pi, h.div, smul_zero],
   h.σ.const_smul r, h.ν.const_smul r⟩

lemma Drift.add (hu : Drift X u) (hv : Drift X v) (hX : Moves X) : Drift X (u + v) := by
  refine ⟨hu.good.add hv.good, fun t => ?_⟩
  rw [act_add]
  have h := hX.good.dx.adj
  funext x
  rw [Pi.add_apply, coordDivergence_op.add_pi ((h.act hu.good).diff ..) ((h.act hv.good).diff ..),
    hu.div, hv.div, Pi.zero_apply, add_zero]

lemma Drift.scale (hu : Drift X u) (ha : Mellow s A) : Drift X (speed s A • u) := by
  refine ⟨ha.σ.smul hu.good, fun t => ?_⟩
  have e : (adj (dx X) ⊡ (speed s A • u)) t =
      A.σ (clip s.a s.b t) • (adj (dx X) ⊡ u) t := by
    funext x; exact map_smul (adj (dx X) t x) (speed s A t x) (u t x)
  rw [e, coordDivergence_op.const_smul_pi, hu.div, smul_zero]

lemma drift_comp (hX : Moves X) (hu : Good u) (hd : ∀ t, coordDivergence (u t) = 0) :
    Drift X (fun t => u t ∘ X t) := by
  refine ⟨hu.comp hX.good, fun t => ?_⟩
  have e : (adj (dx X) ⊡ fun t => u t ∘ X t) t = pullTwo (X t) (u t) := by
    funext; rw [pullTwo, jacobian_eq_fderiv, ofRealMat_real]; rfl
  rw [e]
  funext x
  rw [coordDivergence_pullTwo (((hX.good.smooth t).of_le (by decide)).contDiffAt)
    (hu.diff ..), hd, Pi.zero_apply, mul_zero]
  rfl

/-! ## Compact winds -/

/-- Good with uniform compact support. -/
structure Light (u : Wind) : Prop where
  good : Good u
  support : ∃ K, IsCompact K ∧ ∀ t, Function.support (u t) ⊆ K

variable {p : CostBounds} {c : Camera p}

lemma Light.kept {w : Wall} {q} (hu : Good u) (hs : w.Kept q u) : Light u :=
  ⟨hu, _, isCompact_closedBall .., hs.support⟩

lemma Light.sub (hu : Light u) (hv : Light v) : Light (u - v) := by
  obtain ⟨_, hk, hs⟩ := hu.support
  obtain ⟨_, hl, ht⟩ := hv.support
  exact ⟨hu.good.sub hv.good, _, hk.union hl, fun t =>
    (support_sub ..).trans (union_subset_union (hs t) (ht t))⟩

lemma Role.light (h : Role c u) : Light u := .kept h.good h.compact

lemma Light.compact (hu : Light u) (t) : HasCompactSupport (u t) := by
  obtain ⟨_, hk, hs⟩ := hu.support
  exact HasCompactSupport.of_support_subset_isCompact hk (hs t)

lemma Light.carry (hu : Light u) (hX : Moves X) :
    Light (fun t => carry (X t) (u t)) := by
  obtain ⟨_, hk, hs⟩ := hu.support
  exact ⟨hX.good_carry hu.good, hX.carry_support hk hs⟩

variable [KernelTheory]

/-- Vortex velocities give drift even for inputs not closed. -/
lemma Light.drift (hu : Light u) (hX : Moves X) : Drift X (vortexX X u) := by
  have h := hu.carry hX
  obtain ⟨_, hk, hs⟩ := h.support
  exact drift_comp hX (h.good.bs hk hs 0) fun t =>
    coordDivergence_biotSavart ((h.good.smooth t).of_le (by decide)) (.inr (h.compact t))

lemma vortexX_add (hX : Moves X) (hu : Light u) (hv : Light v) :
    vortexX X (u + v) = vortexX X u + vortexX X v := by
  funext t
  have e : carry (X t) ((u + v) t) = carry (X t) (u t) + carry (X t) (v t) := by
    funext; simp [carry, pullTwo]
  have h := hu.carry hX
  have k := hv.carry hX
  rw [vortexX, vortex, e, biotSavart_add (h.good.smooth t).continuous
    (k.good.smooth t).continuous (.inr ⟨h.compact t, k.compact t⟩)]
  rfl

lemma vortexX_sub (hX : Moves X) (hu : Light u) (hv : Light v) :
    vortexX X (u - v) = vortexX X u - vortexX X v := by
  rw [eq_sub_iff_add_eq, ← vortexX_add hX (hu.sub hv) hv, sub_add_cancel]

end RN

/-! ## Regularity of velocities and currents -/

namespace Moves

variable {s : Schedule} {A : Load}

lemma good_diffuse (hX : Moves X) (hu : Good u) (ha : Mellow s A) :
    Good (diffuse s X A u) :=
  ha.ν.smul (hX.good_tension hX.good_density hu)

lemma good_flux (hX : Moves X) (hη : Good η) (ha : Mellow s A) :
    Good (flux s X η A) :=
  (ha.ν.smul (hX.good_tension
    (.of_contDiff (hX.good_density.smooth s.a)) hη)).neg

variable [KernelTheory]

lemma drift_vel (hX : Moves X) (hη : Light η) (ha : Mellow s A) :
    Drift X (velocity s X η A) :=
  (drift_comp hX ha.H ha.div).add ((hη.drift hX).scale ha) hX

end Moves

/-! ## Derivatives through time -/

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.HasDtR.dx
    [CompleteSpace E] {I : Set ℝ}
    (hd : HasDtR g h I) (hg : Good g) (hh : Good h) (hi : I.OrdConnected) :
    HasDtR (dx g) (dx h) I :=
  fun x => (hh.cxTime hi).deriv_fderiv (hg.cxOn fun y => (hd y).cont)
    (fun y _ => hd y) (mem_univ x) (by simp)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.HasDtR.rot {I : Set ℝ}
    (hd : HasDtR u v I) (hu : Good u) (hv : Good v) (hi : I.OrdConnected) :
    HasDtR (rot u) (rot v) I :=
  fun x => curl_op.hasDerivR (HasDtR.dx hd hu hv hi x)

/-! ## Model consequences -/

namespace RN.Model
variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (m : Model s c f)
include m

lemma span : f.period = s.I := by rw [Staff.period, m.a, m.b]

lemma ab : s.a ≤ s.b := by rw [← m.a, ← m.b]; exact m.woven.duration.le

lemma interval : s.I ⊆ Icc (0 : ℝ) 2 := by
  rw [← m.span]
  exact Icc_subset_Icc m.woven.start m.woven.stop

lemma moves : Moves f.Y₀ := m.woven.panel.moves _

lemma rad : 0 < c.wall.D := m.ok.wall_pos

lemma initial : f.Y₀ s.a = id := m.a ▸ m.woven.initial

lemma motion : HasDtR f.Y₀ f.Yt₀ s.I := by
  rw [← m.span]
  exact fun x => hasDerivR_of_deriv fun _ ht => m.woven.panel.deriv (x, 0) ht

lemma good_t : Good f.Yt₀ := m.woven.panel.good_t.comp (.prodMk .id (.const _))

lemma motionF : HasDtR f.F₀ f.Ft₀ s.I :=
  HasDtR.dx m.motion m.moves.good m.good_t ordConnected_Icc

lemma launch : Good f.η₀ := .of_contDiff m.woven.launch

lemma launch_kept : c.wall.In 0 f.η₀ := by
  intro _ x hx
  by_contra hn
  obtain ⟨y, hy, rfl⟩ := m.woven.support hn
  exact hx.not_ge (m.ok.inside_of_le (m.ok.cabins_inside (by norm_num) (by norm_num) hy)
    (by norm_num [Wall.rim]))

lemma launch_light : Light f.η₀ := .kept m.launch m.launch_kept

variable [p.Ready]

lemma pos : 0 < s.L := by rw [m.period]; spend []

lemma good_sky : Good (run s s.H) := good_run m.ab (m.ambient.cxROn m.pos)

lemma mellow {A : Load} (ha : Clean s A) : Mellow s A :=
  ⟨good_run m.ab (ha.reg.ambient.cxROn m.pos), fun _ => ha.div _ (clip_mem m.ab _),
   good_run_scalar m.ab ha.reg.speed, good_run_scalar m.ab ha.reg.nu⟩

end RN.Model

/-! ## The thermal operator -/

namespace RN

@[expose] noncomputable section

def col (U : Tensor) (i : Fin 3) := U ⊡ basisV i

def del (U : Tensor) (i : Fin 3) (u : Wind) := dx u ⊡ col U i

def lapFrame (U : Tensor) (u : Wind) := ∑ i, del U i (del U i u)

end

lemma good_col {U} (hU : Good U) (i) : Good (col U i) := hU.act (.const _)

lemma good_del {U} (hU : Good U) (i) (hu : Good u) : Good (del U i u) :=
  hu.dx.act (good_col hU i)

lemma good_lapFrame {U} (hU : Good U) (hu : Good u) : Good (lapFrame U u) :=
  .sum fun _ _ => good_del hU _ (good_del hU _ hu)

lemma del_sub (hu : Good u) (hv : Good v) (U i) :
    del U i (u - v) = del U i u - del U i v := by
  unfold del
  rw [hu.dx_sub hv]; rfl

lemma lapFrame_sub {U} (hU : Good U) (hu : Good u) (hv : Good v) :
    lapFrame U (u - v) = lapFrame U u - lapFrame U v := by
  unfold lapFrame
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [del_sub hu hv, del_sub (good_del hU i hu) (good_del hU i hv)]

lemma lapFrame_chill (staff : Staff) (bank : CostBounds) (u) :
    bank.ν • lapFrame staff.muteInv u = staff.chill bank u := by
  funext t x
  unfold lapFrame
  rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply]
  have e (U i u) : del U i u t = advect (col U i t) (u t) :=
    funext fun _ => (advect_eq_fderiv ..).symm
  simp_rw [e]
  rfl

end RN

namespace Staff.Primed

variable {p : CostBounds} {c : Camera p} {f : Staff} (hf : f.Primed c)
include hf

lemma mute_good : Good f.muteInv :=
  (hf.woven.muted.moves 0).good_matrix

lemma chill_good (hu : Good u) : Good (f.chill p u) := by
  rw [← lapFrame_chill]
  exact (good_lapFrame hf.mute_good hu).const_smul _

lemma chill_sub (hu : Good u) (hv : Good v) :
    f.chill p (u - v) = f.chill p u - f.chill p v := by
  simp only [← lapFrame_chill]
  rw [lapFrame_sub hf.mute_good hu hv, smul_sub]

lemma chill_add (hu : Good u) (hv : Good v) :
    f.chill p (u + v) = f.chill p u + f.chill p v := by
  rw [← sub_eq_iff_eq_add, ← hf.chill_sub (hu.add hv) hv, add_sub_cancel_right]

lemma chill_zero : f.chill p 0 = 0 := by simpa using hf.chill_add .zero .zero

end Staff.Primed
end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
