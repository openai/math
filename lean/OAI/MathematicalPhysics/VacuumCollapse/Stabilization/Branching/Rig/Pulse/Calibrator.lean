module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity.GravityUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Synthetic coefficient estimates

Verification of the remaining estimates in `StageOps`: normalize
frame scale and spatial scale simultaneously, and invoke smooth tame
estimates. In particular, we needn't establish weighted homogeneity
of every constituent algebra operation: covariance of the full
operator gave us the rescaling identities for its coefficients.

Uses the reduction to two lower coefficients from `Dials`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra _root_.Matrix _root_.Filter _root_.Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.WJ SmoothBranching.Render.Gravity SmoothBranching.Rig.Pulse.Coef
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {I : Type} [TopologicalSpace I]
  {K : Hy (Set I)} {t : Hy I}
  {b : Budget} {p : Hy P} {z : Hy X}
  {l α : Hy ℝ}

/-! ## Pointwise frame operations -/

lemma jet_action {S : Hy (P → M)}
    (hs : AllJetAt b α S p) :
    AllJetAt b (α^2) (fun q => action (S q)) p := by
  have h : AllJetAt b (α^2) (fun q (j : Fin 10) => ten (pull (mat (Pi.single j 1)) (S q))) p := by
    refine .pi fun j => ?_
    refine AllJetAt.map ten ?_
    unfold pull
    pjet [hs]
  let e : (Fin 10 → H) ≃ₗ[ℝ] D :=
    (Matrix.ofLinearEquiv ℝ).trans (Matrix.transposeLinearEquiv ..)
  exact h.map e.toLinearMap.toContinuousLinearMap

lemma jet_weigh {S : Hy (P → M)}
    (hs : AllJetAt b α S p) (hd : Ev ((S p).det ≠ 0))
    (hi : AllJetAt b α⁻¹ (fun q => (S q)⁻¹) p) :
    AllJetAt b (α^2) (fun q => weigh (S q)) p := by
  have h : AllJetAt b (α^4) (fun q => |(S q).det|) p := jet_abs (jet_det hs) hd
  simp only [weigh,← action_eq]
  pjet [h,jet_action hi]

lemma jet_encode {S : Hy (P → M)}
    (hs : AllJetAt b α S p) (hd : Ev ((S p).det ≠ 0))
    (hi : AllJetAt b α⁻¹ (fun q => (S q)⁻¹) p) :
    AllJetAt b (α^2) (fun q => encode (S q)) p := by
  unfold encode
  pjet [jet_weigh hs hd hi]

lemma jet_decode {S : Hy (P → M)}
    (hs : AllJetAt b α S p) (hd : Ev ((S p).det ≠ 0))
    (hi : AllJetAt b α⁻¹ (fun q => (S q)⁻¹) p) :
    AllJetAt b (α^2)⁻¹ (fun q => decode (S q)) p := by
  have h := jet_weigh hi (hd.mono fun d => det_inv_ne d) (by
    simp only [inv_inv]
    refine hs.congr ?_
    filter_upwards [hd,(hs 0).cd] with i d c
    exact (c.matrix_det.continuousAt.eventually_ne d).mono fun _ => mat_inv_inv)
  unfold decode
  pjet [h]

namespace Arrives
open SmoothBranching.Rig.Pulse.Arrives

lemma action_map {S : Hy (I → P → M)} (hs : Arrives K S t p) :
    Arrives K (fun u q => action (S u q)) t p :=
  hs.smooth _ (.of_forall (smooth_action contDiffWithinAt_id))

lemma encode_map {S : Hy (I → P → M)} (hs : Arrives K S t p)
    (hd : Ev ((S t p).det ≠ 0)) : Arrives K (fun u q => encode (S u q)) t p :=
  hs.smooth _ (hd.mono fun d => encode_cd contDiffAt_id d)

lemma decode_map {S : Hy (I → P → M)} (hs : Arrives K S t p)
    (hd : Ev ((S t p).det ≠ 0)) : Arrives K (fun u q => decode (S u q)) t p :=
  hs.smooth _ (hd.mono fun d => decode_cd contDiffAt_id d)

end Arrives

section Jets
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Joint.j1_map {f : Hy (P → X → F)} (hf : Joint b α f p z) :
    Joint b α (fun q => j1 (f q)) p z :=
  hf.prodMk (.pi fun i => hf.pd i)

lemma Joint.j2_map {f : Hy (P → X → F)} (hf : Joint b α f p z) :
    Joint b α (fun q => j2 (f q)) p z :=
  hf.j1_map.prodMk (.pi fun i => .pi fun j => (hf.pd j).pd i)

lemma Both.j1_map {f : Hy (I → P → X → F)} (hf : Both K f t p z) :
    Both K (fun u q => j1 (f u q)) t p z :=
  hf.prodMk (.pi fun i => hf.pd i)

lemma Both.j2_map {f : Hy (I → P → X → F)} (hf : Both K f t p z) :
    Both K (fun u q => j2 (f u q)) t p z :=
  hf.j1_map.prodMk (.pi fun i => .pi fun j => (hf.pd j).pd i)

end Jets

/-! ## Unit normalization -/

abbrev LevelCo (b : Budget) (S : Hy (P → Co)) (p : Hy P) (z : Hy X) :=
  Sturdy b 1 1 S p z

namespace LevelCo

variable {S : Hy (P → Co)} (hs : LevelCo b S p z)
include hs

lemma joint : Joint b 1 S p z :=
  Cell.unit.mp hs.cell

lemma joint_inv : Joint b 1 (fun q x => (S q x)⁻¹) p z := by
  simpa using Cell.unit.mp hs.inverse

lemma slots_j : Joint b 1 (fun q => slots (S q)) p z :=
  (jet_action hs.joint).mono (by ugrow [])

lemma decode_j : Joint b 1 (fun q x => decode (S q x)) p z :=
  (jet_decode hs.joint hs.det (Cell.unit.mp hs.inverse)).mono (by ugrow [])

lemma ground_j : Joint b 1 (fun q => ground (S q)) p z := by
  change Joint b 1 (fun q x => slots (S q) x *ᵥ mink) p z
  pjet [hs.slots_j]

lemma nondeg : Nondeg b (ground (S p) z) := by
  have h := hs.density_size
  unfold density at h
  unfold Nondeg ground
  simp only [mat_bg,det_pull,det_eta]
  ugrow [h]

variable [UltraAPI]

lemma box_j : Joint b 1 (fun q => box (S q)) p z := by
  have χ := hs.ground_j.j1_map
  have hρ := Cell.unit.mp hs.density_cell
  have hρ' := Cell.unit.mp (hs.density_cell.inv
    (hs.det.mono fun d => abs_ne_zero.mpr d) hs.density_size.2)
  refine Joint.congr (f := fun q x =>
    ((density (S q x))⁻¹ • pull 1 (S q x),
     density (S q x) • pull W (action (S q x)⁻¹),
     chr (j1 (ground (S q)) x))) ?_ ?_
  · refine AllJetAt.prodMk ?_ (.prodMk ?_ ?_)
    · unfold pull
      pjet [hρ',hs.joint]
    · unfold pull
      pjet [hρ,jet_action hs.joint_inv]
    · exact χ.comp_left (UltraAPI.chr_all χ.val hs.nondeg)
  · refine hs.near_sound.mono fun h => h.mono fun _ k => ?_
    exact Prod.ext (A_bg k.det) (Prod.ext (B_bg k.det) rfl)

private lemma ca_j (i j : Ix) : Joint b 1 (fun q => ca (S q) i j) p z := by
  have h := hs.ground_j.prodMk hs.box_j
  exact ((h.comp_left (UltraAPI.linA_all h.val hs.nondeg)).apply i).apply j

private lemma cb_j (i : Ix) : Joint b 1 (fun q => cb (S q) i) p z := by
  have h := hs.ground_j.j1_map.prodMk hs.box_j.j1_map
  exact (h.comp_left (UltraAPI.linB_all h.val hs.nondeg)).apply i

private lemma cc_j : Joint b 1 (fun q => cc (S q)) p z := by
  have u : Joint b 1 (fun _ _ => (0:X)) p z := .zero
  have h := u.prodMk (hs.ground_j.j2_map.prodMk hs.box_j.j2_map)
  exact h.comp_left (UltraAPI.linC_all h.val hs.nondeg)

omit hs [UltraAPI] in
private lemma mm {f g : Hy (P → D)} (hf : AllJetAt b 1 f p)
    (hg : AllJetAt b 1 g p) : AllJetAt b 1 (fun q => f q * g q) p := by
  pjet [hf,hg]

private lemma one (i : Ix) : Joint b 1 (fun q => lowerOne (S q) i) p z := by
  unfold lowerOne
  exact mm hs.decode_j
    (.add (mm (hs.cb_j i) hs.slots_j)
      (.sum fun j _ => mm (.add (hs.ca_j j i) (hs.ca_j i j)) (hs.slots_j.pd j)))

private lemma zero : Joint b 1 (fun q => lowerZero (S q)) p z := by
  unfold lowerZero
  exact mm hs.decode_j (.add (.add
    (.sum fun i _ => .sum fun j _ => mm (hs.ca_j i j) ((hs.slots_j.pd j).pd i))
    (.sum fun i _ => mm (hs.cb_j i) (hs.slots_j.pd i)))
    (mm hs.cc_j hs.slots_j))

end LevelCo

/-! ## Changing units -/

def standardCo (l α : ℝ) (S : Co) : Co := fun x => α⁻¹ • S (l • x)

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : Hy (P → X → F)}

lemma Cell.to_joint (hg : Cell b l α g p z) (hl : Ev (0 < l)) :
    Joint b α (fun q x => g q (l • x)) p (l⁻¹ • z) := by
  let y : Hy X := l⁻¹ • z
  have e : Ev (l • y = z) := hl.mono fun h => smul_inv_smul₀ h.ne' _
  refine hg.probe (u := Prod.fst) (v := fun x => l • x.2)
    hl (.of_forall rfl) e (jet_center_fst b p y) ?_
  have h : AllJetAt b l (fun x => l • (x.2-y)) (p,y) := by pjet [jet_center_snd b p y]
  refine h.congr (e.mono fun t => .of_forall fun _ => ?_)
  dsimp only
  rw [smul_sub,t]

lemma Joint.to_cell (hg : Joint b α g p (l⁻¹ • z)) (hl : Ev (0 < l)) :
    Cell b l α (fun q x => g q (l⁻¹ • x)) p z :=
  hg.probe (x := (p,(0:X))) (u := Prod.fst) (v := fun y => l⁻¹ • (z + l • y.2))
    (.of_forall rfl) (.of_forall (by simp)) (jet_center_fst b p 0)
    ((jet_snd_zero (E := X) b p).congr (hl.mono fun d => .of_forall fun _ => by
      dsimp only; rw [smul_add,add_sub_cancel_left,inv_smul_smul₀ d.ne']))

end

section
variable {l α : ℝ} (hl : l ≠ 0) (ha : α ≠ 0)
include hl ha

lemma from_standard (S : Co) (x : X) :
    S x = α • standardCo l α S (l⁻¹ • x) := by
  rw [standardCo,smul_inv_smul₀ hl,smul_inv_smul₀ ha]

lemma Sound.standard {S : Co} {x : X} (hs : Sound S x) :
    Sound (standardCo l α S) (l⁻¹ • x) := by
  have he := smul_inv_smul₀ hl x
  constructor
  · have c := hs.cd
    rw [← he] at c
    exact (contDiffAt_const (c := α⁻¹)).smul (c.comp _ ((contDiffAt_const (c := l)).smul contDiffAt_id))
  · rw [standardCo,he,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hs.det

end

namespace Sturdy

variable {S : Hy (P → Co)} (hs : Sturdy b l α S p z)
include hs

lemma standard : LevelCo b (fun q => standardCo l α (S q)) p (l⁻¹ • z) := by
  have d := hs.sound
  refine ⟨.of_forall one_pos,.of_forall one_pos,Cell.unit.mpr ?_,?_,?_⟩
  · unfold standardCo
    pjet [hs.cell.to_joint hs.width,hs.size]
  · filter_upwards [d,hs.width,hs.size] with i h v e using (h.standard v.ne' e.ne').det
  · have e : Ev ((standardCo l α (S p) (l⁻¹ • z))⁻¹ = α • (S p z)⁻¹) := by
      filter_upwards [hs.width] with i h
      rw [standardCo,smul_inv_smul₀ h.ne',mat_inv_real_smul,inv_inv]
    have eq := e.mono fun a => (congrArg norm a).trans (norm_smul _ _)
    ugrow [eq,hs.size,hs.inv]

private lemma build_rates [Gravity.API] [UltraAPI] [CovarianceAPI] :
    Rates b l α S p z := by
  apply hs.close_rates
  · intro i
    have h := (hs.standard.one i).to_cell hs.width
    refine Cell.congr (f := fun q x =>
      (l⁻¹ / α^2) • lowerOne (standardCo l α (S q)) i (l⁻¹ • x)) (by pjet [h]) ?_
    filter_upwards [hs.width,hs.size,hs.near_sound] with n hl ha hn
    exact hn.mono fun y d => lowerOne_rescale ha.ne' (inv_ne_zero hl.ne')
      (.of_forall fun _ => from_standard hl.ne' ha.ne' _ _) d
      (d.standard hl.ne' ha.ne') i
  · have h := hs.standard.zero.to_cell hs.width
    refine Cell.congr (f := fun q x =>
      (l⁻¹ / α)^2 • lowerZero (standardCo l α (S q)) (l⁻¹ • x)) (by pjet [h]) ?_
    filter_upwards [hs.width,hs.size,hs.near_sound] with n hl ha hn
    exact hn.mono fun y d => lowerZero_rescale ha.ne' (inv_ne_zero hl.ne')
      (.of_forall fun _ => from_standard hl.ne' ha.ne' _ _) d
      (d.standard hl.ne' ha.ne')

end Sturdy

/-! ## Continuity -/

lemma Arrives.smooth₂ {F G Y : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Hy (I → P → F)} {g : Hy (I → P → G)}
    (hf : Arrives K f t p) (hg : Arrives K g t p)
    (v : Hy (F → G → Y))
    (hv : Ev (ContDiffAt ℝ ∞ (fun y => v y.1 y.2) (f t p,g t p))) :
    Arrives K (fun u q => v (f u q) (g u q)) t p :=
  (hf.prodMk hg).smooth _ hv

namespace Both
open SmoothBranching.Rig.Pulse.Both

variable {S : Hy (I → P → Co)} (hs : Both K S t p z)
include hs

lemma slots_b : Both K (fun u q => slots (S u q)) t p z :=
  hs.action_map

lemma ground_b : Both K (fun u q => ground (S u q)) t p z :=
  hs.slots_b.mv (.constant mink)

variable (hd : Ev ((S t p z).det ≠ 0))
include hd

lemma up_b : Both K (fun u q => Pulse.up (S u q)) t p z :=
  (hs.minv hd).mv (.constant e₀)

lemma box_b : Both K (fun u q => box (S u q)) t p z := by
  unfold box rawBlock
  refine hs.ground_b.j1_map.smooth₂ (hs.up_b hd)
    (fun g y => block g y) (hd.mono fun d => ?_)
  refine block_cd contDiffAt_id.fst contDiffAt_id.snd (lorentz_bg d) ?_
  exact (bil_vert d).trans_lt (by norm_num)

private lemma ca_b (i j : Ix) : Both K (fun u q => ca (S u q) i j) t p z := by
  have e := hs.ground_b.smooth₂ (hs.box_b hd) linA
    (hd.mono fun d => linA_cd contDiffAt_id.fst contDiffAt_id.snd (lorentz_bg d).det_neg.ne)
  exact (e.apply i).apply j

private lemma cb_b (i : Ix) : Both K (fun u q => cb (S u q) i) t p z := by
  have e := hs.ground_b.j1_map.smooth₂ (hs.box_b hd).j1_map linB
    (hd.mono fun d => linB_cd contDiffAt_id.fst contDiffAt_id.snd (lorentz_bg d).det_neg.ne)
  exact e.apply i

private lemma cc_b : Both K (fun u q => cc (S u q)) t p z :=
  hs.ground_b.j2_map.smooth₂ (hs.box_b hd).j2_map (linC 0)
    (hd.mono fun d => linC_cd contDiffAt_const contDiffAt_id.fst contDiffAt_id.snd
      (lorentz_bg d).det_neg.ne)

private lemma one (i : Ix) : Both K (fun u q => lowerOne (S u q) i) t p z := by
  unfold lowerOne
  exact (hs.decode_map hd).mm
    (((hs.cb_b hd i).mm hs.slots_b).add
      (.sum fun j _ => ((hs.ca_b hd j i).add (hs.ca_b hd i j)).mm (hs.slots_b.pd j)))

private lemma zero : Both K (fun u q => lowerZero (S u q)) t p z := by
  unfold lowerZero
  exact (hs.decode_map hd).mm (.add (.add
    (.sum fun i _ => .sum fun j _ => (hs.ca_b hd i j).mm ((hs.slots_b.pd j).pd i))
    (.sum fun i _ => (hs.cb_b hd i).mm (hs.slots_b.pd i)))
    ((hs.cc_b hd).mm hs.slots_b))

end Both

theorem makeCalibrated [Gravity.API] [UltraAPI] [CovarianceAPI] : Calibrated where
  rates hs := hs.build_rates
  sails hs ht hd := hs.close_sails hd (hs.one hd) (hs.zero hd) ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.makeCalibrated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
