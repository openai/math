module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.KPhaseEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Badge


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack Phrase Master
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params]

/-- A banner with the K phases and compatible widths. -/
structure Surface (r : Master.Reed) (b : Banner (Fin 19) 16) : Prop extends
    gates : b.Gates where
  ready : r.Ready
  slot : b.slot = Master.slot
  ell : b.ell = Master.ell
  theta : b.theta = r.phase
  grad : b.grad = r.grad
  radius : ∀ x ∈ b.W, ‖x‖ ≤ exp (p.B 800)
  dx (i) : 0 < b.dx i
  da (k) : 0 < b.da k
  dx_size (i) : ‖b.dx i‖ ∈ Icc 1 (exp (p.B 813))
  dx_z : exp (p.B 811) ≤ ‖b.dx 2‖
  da_size (k) : ‖b.da k‖ ∈ Icc 1 (Master.ceiling k)
  w_add {x y} : x ∈ b.W → ‖b.dx * y‖ < 1 → x + y ∈ b.W
  ne : b.W.Nonempty
  core : IsOpen (b.W \ b.core)

/-!
## Quoting a surface

Use one set of frequency prices on all the K-phase surfaces. Earlier
carriers enter slow errors for later slots, cut out affordably at the
next wavelength gap. (Slot zero can have more precise errors.)
-/

omit [Scale] in
lemma ceiling_le [Separated p] (k) : ceiling k ≤ exp (p.B 800) := by
  unfold ceiling
  split
  · tfast
  · exact le_rfl

omit [Params] in
private lemma hor_cast (x : AsymptoticVector3) (i : Fin 2) : hor x i = x i.castSucc := by
  fin_cases i <;> rfl

section

variable {r : Reed} {b : Banner (Fin 19) 16}

namespace Surface
variable (h : Surface r b)
include h

lemma dx_dir_z {v} (hv : v ∈ b.xdirs) : ‖v 2‖ ≤ exp (-p.B 811) := by
  have he : ‖b.dx 2 * v 2‖ ≤ 1 := (norm_le_pi_norm (b.dx * v) 2).trans hv
  trop [he, h.dx_z]

lemma lift_all (k D) : b.Lift k D := by
  refine ⟨fun x => r.phase x k, ((Phrase.reg h.ready).apply k).mono (subset_univ _), ?_, ?_⟩
  · simp [h.theta]
  · intro x _ j
    rw [dirDerivWithin_phase h.ready, h.grad]; simp [asymptoticUnitVec]

variable [Separated p]

lemma grad_bound (k j) {x} (hx : x ∈ b.W) :
    ‖b.grad k x j‖ ≤ exp (p.B 801) / ‖pitch k‖ := by
  rw [h.grad]
  exact ((grad_jet h.ready k (h.radius x hx)).apply j).norm

lemma da_bound (k) : ‖b.da k‖ ≤ exp (p.B 800) :=
  (h.da_size k).2.trans (ceiling_le k)

lemma dirs_window : b.xdirs ⊆ window := by
  intro v hv
  have hv1 := Banner.dx_lower zero_lt_one (fun j => (h.dx_size j).1) v
  rw [div_one] at hv1
  exact ⟨(norm_hor_le v).trans (hv1.trans hv), (h.dx_dir_z hv).trans (by tfast)⟩

lemma ok : b.OK where
  dx := h.dx
  da := h.da
  w_add := h.w_add
  ne := h.ne
  lift k := ⟨fun _ => univ, (fun _ _ => mem_iUnion.mpr ⟨0, trivial⟩),
    fun _ => ⟨.univ, h.lift_all _ _⟩⟩
  reg k := by rw [h.grad]; exact (grad_regular h.ready k).mono (subset_univ _)
  jet k := by
    rw [h.grad]
    exact ⟨_, fun x hx => (grad_jet h.ready k (h.radius x hx)).mono_set h.dirs_window⟩
  ell n := by rw [h.ell]; exact ell_pos n
  core := h.core
  toGates := h.gates

attribute [local trop_rule] Phrase.norm_ell

lemma fast (i P) (hp : p.B 803 ≤ P) : b.Fast 1 i P where
  nn := (p.B_pos _).le.trans hp
  own k j hk x hx := by
    rw [Banner.diag_one, h.ell, ← hk, h.slot]
    trop [h.grad_bound k j hx, h.da_bound k, lin% hp]

lemma slow {dx : AsymptoticVector3} (hscale : ∀ j, ‖dx j‖ ≤ exp (p.B 813))
    (i gap) (hg : 0 < gap) (hcap : gap ≤ if i = 0 then p.B 831 else p.B 824) :
    b.Slow dx 1 i gap where
  pos := hg
  label j := by
    have hg : gap ≤ p.B 831 := hcap.trans (by split; exact le_rfl; tfast)
    rw [Banner.diag_one, h.ell]
    trop [hscale j, lin% toll_low i.castSucc, lin% hg]
  earlier k j hk x hx := by
    rw [ite_eq_right ((Fin.zero_le _).trans_lt hk).ne'] at hcap
    rw [h.slot] at hk
    have ht := toll_lt (show (Master.slot k).castSucc < i.castSucc from hk)
    rw [Banner.diag_one, h.ell]
    trop [h.grad_bound k j hx, h.da_bound k, lin% ht, lin% hcap]

open SymbolAlgebra

/-- Write the geometric dual (Master.Reed.Works) to the room: depends only
on label and commutes with rendering the wave as a gradient. -/
lemma dual {w} (hw : b.Fits w) (i P) (hp : p.B 803 ≤ P) :
    (b.score w 1).Dual i P := by
  intro k hk
  obtain ⟨v, reg, jet, pair⟩ := (works h.ready).dual k
  let f (j : Fin 3) (z : Banner.Z (Fin 19)) := v z.1 j
  have nice j : b.Nice (f j) :=
    Banner.nice_label ((reg.apply j).mono (subset_univ _)) ⟨_, fun x hx =>
      ((jet x (h.radius x hx)).apply j).mono_set h.dirs_window⟩
  refine ⟨fun j => w.printZ (f j), ?_, ?_, ?_⟩
  · intro j k'
    have h0 : (b.score w 1).Early 0 (w.printZ (f j)) :=
      (hw.early 1 (nice j)).mpr fun _ _ _ _ _ => rfl
    exact h0 k' (Fin.zero_le _)
  · have hb : p.B 802 ≤ P := le_trans (by tfast) hp
    exact fun j => (hw.norm_printZ (nice j)).mpr fun z hz =>
      ((jet _ (h.radius _ hz.1)).apply j).norm.trans (Real.exp_le_exp.mpr hb)
  intro k' hk'
  apply hw.world.ext
  intro x hx
  rw [A.dotProduct_apply]
  have e : Master.slot k' = Master.slot k := by rw [← h.slot]; exact hk'.trans hk.symm
  refine Eq.trans ?_ ((pair k' e x.2.1).trans ?_)
  · congr 1
    · exact funext fun j => hw.printZ (nice j) hx
    · rw [hw.wave_one _ hx, h.slot, h.ell, h.grad]
  · split_ifs <;> rfl

end Surface

/-!
## Sloped pitch tests for K apertures

Two uses of the joint carrier estimates:

* Re-launch matching on a box that fits in the workspace. The
  longitude shear and slope stay within the depth cubed allowance.
* Slot filtering on a shorter deep solve. Within one slot frequencies
  can be much narrower than the wavelengths would suggest;
  `min_pitch` only asks a coarse lower bound.

In particular no lift ambiguity, cone variation or pair resonance
issues even through the last slot. Pricing holds on the whole roster,
not just gate-admitted frequencies.
-/

open IsUltrametricDist WaveMatch

variable [Separated p]

lemma axis_diff (hr : r.Ready) (z w) :
    ‖r.axis w - r.axis z‖ ≤ ‖w - z‖ * exp (p.B 800) := by
  refine (hr.reg.ni.mono (subset_univ _)).norm_sub_le (f' := dirDerivWithin univ 1 r.axis)
    (fun x _ => ?_) (fun x _ => (jet_axis_dirDerivWithin hr (fun _ => x)).norm)
  exact hasDerivAt_dirDerivWithin (hr.reg.diff.differentiableAt Filter.univ_mem)

lemma combo_freq {m : Fin 19 → 𝓡} (hne : m ≠ 0) (hm : ∀ k, m k ∈ cInt)
    (hc : ∀ k, ‖m k‖ ≤ ceiling k) :
    ‖m ⬝ᵥ freq‖ ∈ Icc (exp (p.B 835)) (exp (p.B 837)) := by
  constructor
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    trop [one_le_norm_int (hm k) hk, freq_low k, pair m hm hc k]
  · refine norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le (fun k _ => ?_)
    trop [hc k, ceiling_le k, freq_hi k]

lemma hor_combo_jet (hr : r.Ready) (m x) :
    JetBound window (hor ∘ r.combo m) x ‖m ⬝ᵥ freq‖ := by
  rw [show hor ∘ r.combo m = _ from funext (combo_h m)]
  exact ((JetBound.const _).smul (jet_axis hr x)).mono (mul_one _).le

lemma narrower {d H} (hd : exp (p.B 811) ≤ d) (hx : exp (0.97 * p.B 800) ≤ H) :
    widths d H ⊆ window :=
  fun _ hv => ⟨hv.1.trans (by trop [hx]), hv.2.trans (by trop [hd])⟩

lemma combo_slope (hr : r.Ready) {d H}
    (hd : exp (p.B 811) ≤ d) (hx : exp (0.97 * p.B 800) ≤ H) (hH : H ≤ exp (p.B 813))
    {S : Set AsymptoticVector3} (hS : ∀ x ∈ S, ‖x‖ ≤ exp (p.B 800))
    (m) (hm : ∀ k, m k ∈ cInt) (hc : ∀ k, ‖m k‖ ≤ ceiling k) :
    OkSlope d H (exp (p.B 837)) S (r.combo m) := by
  have horiz x := (hor_combo_jet hr m x).mono_set (narrower hd hx)
  have vert x hx' := ((combo_jet hr m hm hc x (hS x hx')).apply 2).mono_set (narrower hd hx)
  rcases eq_or_ne m 0 with rfl | hne
  · left
    simp only [zero_dotProduct, norm_zero, mul_zero] at horiz vert
    exact fun x hx' => ⟨(horiz x).mono ((Real.exp_pos _).le.trans hx),
      (vert x hx').mono (sq_nonneg d)⟩
  right
  obtain ⟨lo, hi⟩ := combo_freq hne hm hc
  refine ⟨_, ⟨?_, hi⟩, fun x hx' => ⟨horiz x, (vert x hx').mono ?_⟩, fun x _ => ?_⟩
  · trop [hH, lo]
  · trop [hd]
  · rw [combo_h, norm_smul, hr.axis_norm, mul_one]

lemma Surface.ticket (h : Surface r b) {d H}
    (hd : exp (p.B 811) ≤ d) (hx : exp (0.97 * p.B 800) ≤ H) (hH : H ≤ exp (p.B 813))
    (boxes : ∀ x ∈ b.W, box d H x ⊆ b.W) :
    SupplementaryPaths.Ticket b d H where
  boxes := boxes _
  lift _ _ _ := h.lift_all _ _
  pitch := by
    refine ⟨exp (p.B 837), fun x hx' m hm hc => ?_⟩
    rw [h.grad]
    exact combo_slope h.ready hd hx hH (fun y hy => h.radius y (boxes x hx' hy))
      m hm (fun k => (hc k).trans (h.da_size k).2)

/-! ## Single-slot controls -/

attribute [local trop_rule] Phrase.norm_freq Phrase.norm_ell

lemma slot_lower (hr : r.Ready) {c} (hc : p.B 803 ≤ c) {i} (m : Fin 19 → 𝓡)
    (hne : m ≠ 0) (hm : ∀ k, m k ∈ cInt) (hcap : ∀ k, ‖m k‖ ≤ ceiling k)
    (hslot : ∀ k, slot k ≠ i → m k = 0) (x) :
    ∃ j, j ≠ 2 ∧ exp (-c) ≤ ‖(ell i.castSucc • r.combo m x) j‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have e : slot k = i := by_contra fun h => hk (hslot k h)
  subst i
  let v := pitch k • r.combo m x
  have h : exp (-c) ≤ ‖hor v‖ := by
    unfold v
    rw [map_smul, combo_h, norm_smul, norm_smul, hr.axis_norm, mul_one]
    trop [one_le_norm_int (hm k) hk, pair m hm hcap k, gamma_lo k, lin% hc]
  rw [← not_lt, pi_norm_lt_iff (Real.exp_pos _)] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  rw [hor_cast] at hj
  exact ⟨j.castSucc, (show j.castSucc < 2 from j.isLt).ne, hj⟩

lemma horiz_diff (hr : r.Ready) (k) {x y : AsymptoticVector3} (h : ‖y 2 - x 2‖ ≤ exp (-p.B 811)) :
    ‖pitch k • hor (r.grad k y - r.grad k x)‖ ≤ exp (-p.B 810.95) := by
  rw [map_sub, grad_h, grad_h, ← smul_sub]
  trop [axis_diff hr (x 2) (y 2), h, gamma_hi k]

lemma Surface.crew (h : Surface r b)
    {D} (hD : exp (p.B 811) ≤ D) {c} (hc : p.B 803 ≤ c) (hc' : c ≤ p.B 810.9)
    (i) : LayerMatching.Crew b D i c where
  angle k _ := by trop [h.da_bound k, lin% hc]
  grad k hk x hx j := by
    rw [← hk, h.slot, h.ell]
    have hg := h.grad_bound k j hx
    unfold LayerMatching.load
    split <;> trop [hg, hD, lin% hc]
  variation k hk x hx y hy j := by
    rw [← hk, h.slot, h.ell]
    unfold LayerMatching.load
    split
    · have hy' : y ∈ b.W := by simpa using h.w_add hx hy
      trop [h.grad_bound k j hx, h.grad_bound k j hy', hD, lin% hc']
    next hj =>
      rw [h.grad]
      have haz := horiz_diff h.ready k (x := x) (y := y) (h.dx_dir_z hy.le)
      let j' : Fin 2 := ⟨j.1, by omega⟩
      have hav := (norm_le_pi_norm _ j').trans haz
      rw [Pi.smul_apply, hor_cast] at hav
      exact hav.trans (by trop [lin% hc'])
  min_pitch m hne hm hslot hcap x _ _ _ := by
    rw [h.slot] at hslot
    simp only [LayerMatching.pitch, h.ell, h.grad]
    exact slot_lower h.ready hc m hne hm (fun k => (hcap k).trans (h.da_size k).2) hslot x

lemma Surface.slow_target (h : Surface r b)
    {dx : AsymptoticVector3} (hdx : ∀ j, ‖dx j‖ ≤ exp (p.B 813)) (i) :
    b.Slow dx 1 i (target i.castSucc) :=
  h.slow hdx i _ (target_pos _) (target_cap _)

lemma Surface.warrant (h : Surface r b)
    (ho : OpenRep b.W) (hi : MovingDomain.Inset b.W b.core)
    {D} (hD : exp (p.B 811) ≤ D) {g P c} (hg : g ≤ c)
    (hc : p.B 803 ≤ c) (hc' : c ≤ p.B 810.9) (hp : 100000 * c ≤ P) :
    LayerMatching.Warrant b D g P where
  ok := h.ok
  open_W := ho
  inset := hi
  angles := by norm_num
  slots := by decide
  dx j := (h.dx_size j).1
  da k := (h.da_size k).1
  D_pos := lt_of_lt_of_le (Real.exp_pos _) hD
  ell i := by rw [h.ell]; trop [lin% toll_low i]
  terms := by
    refine ⟨terms, terms_ok, h.ell.symm, ?_, fun i => ?_⟩
    · exact h.slow_target (fun j => (h.dx_size j).2)
    exact ⟨c, hg, (mul_le_mul_of_nonneg_left hc' (by norm_num)).trans (by
      change _ ≤ p.B 812.7
      tfast), hp, h.crew hD hc hc' i⟩

end

/-! ## Certificates in the K solver room -/

variable [Room]

/-- Additional certificates (stronger width compatibility with solver Room). -/
structure RoomQuote (b : Banner (Fin 19) 16) : Prop where
  fits : Room.world.OK → b.Fits Room.world
  cost_room : Room.world.OK → ∀ i,
    (b.score Room.world 1).Cost i (p.B 805) (target i.castSucc)
  inset : MovingDomain.Inset b.W b.core
  ticket {d H} : exp (p.B 811) ≤ d → exp (0.97 * p.B 800) ≤ H → H ≤ exp (p.B 813) →
    SupplementaryPaths.Ticket b d H
  warrant {D g P} (c) : exp (p.B 811) ≤ D → g ≤ c →
    p.B 803 ≤ c → c ≤ p.B 810.9 → 100000 * c ≤ P →
    LayerMatching.Warrant b D g P

/-- Pitch-ready workspace. After fixing the room, contingent on
later presentation of admissible slope and gate choices. -/
class Strung : Prop where
  space : OpenRep Room.world.W
  ne : Room.world.W.Nonempty
  stable {x y} : x ∈ Room.world.W →
    ‖y - x‖ ≤ exp (-p.B 281) → ‖y 2 - x 2‖ < exp (-p.B 800) → y ∈ Room.world.W
  add {x y} : x ∈ Room.world.W → ‖Room.dxStatic * y‖ < 1 → x + y ∈ Room.world.W
  room {r : Master.Reed} {g} : r.Ready → (banner r g).Gates → RoomQuote (banner r g)

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
