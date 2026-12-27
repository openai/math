module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Baton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.VoicePerform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.TapeApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Low kernels are cheap; actual vanishing on a window
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open Tape.K10.Far

namespace Tape

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level}


lemma Echo.kernel_cost {T : Tape A} [T.Good] {p : Profile} (hp : T.Echo p)
    {w : ℝ} (hw : p.mu ≤ w) :
    -cutDeg (T.kernel w p) ≤ deg (T.slot w p) := by
  have := hp.mono_toSlot w
  rw [← deg_face]
  exact deg_le_of_mono (T.toSlot ..) ((hp.mass_face hw).trans (hp.mass_slot w).symm)

variable (I : Stripe F) {a w : ℝ}

lemma low_degree (ha : 0 ≤ a) (hw : a * I.κ ≤ w) :
    Tendsto (fun n => deg (T.slot w ((I.shift (F.resTime (low n))).packet a)))
      atTop (𝓝 0) := by
  have h := (((tendsto_low.mul_const I.ικ).const_mul a).mul_const
    (w + T.rates (some F) * a * I.len⁻¹))
  rw [zero_mul, mul_zero, zero_mul] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · refine (neg_nonneg.mpr (cutDeg_nonpos _)).trans
      ((T.spoken_packet _ ha).kernel_cost ?_)
    rwa [Stripe.mu_packet, Stripe.shift_κ]
  · simpa only [Stripe.nu_packet, Stripe.shift_len, Stripe.shift_ικ, Level.resTime_R] using
      T.degree_packet_le (I.shift (F.resTime (low n))) ha w

lemma low_K (ha : 0 ≤ a) (w) :
    Free (fun n => T.K w (I.shift (F.resTime (low n))) a) := by
  rcases le_total w (a * I.κ) with h|h
  · convert Free.const (clear_bot (T.obj w)) using 1
    funext n
    rw [← T.kernel_packet _ _ ha]
    apply (T.kernel_eq_bot_iff w (Stripe.packet_nonneg _ ha)).mpr
    rwa [Stripe.mu_packet, Stripe.shift_κ]
  · have l := (T.low_degree I ha h).neg
    rw [neg_zero] at l
    apply Free.of_lb (fun _ => T.K_rat _ _ ha) l
    intro n
    rw [← T.kernel_packet _ _ ha]
    exact neg_le.mp ((T.spoken_packet _ ha).kernel_cost (by rwa [Stripe.mu_packet, Stripe.shift_κ]))

lemma low_step {m : Mesh} (s : Step F m) (w) :
    Free (fun n => T.kernel w (s.prof.right (low n))) := by
  classical
  simp only [T.kernel_step_right s w _ (Finset.Subset.refl s.supp)]
  induction s.supp using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty]
    exact Free.const (clear_top _)
  | insert i _ _ ih =>
    simp only [Finset.inf_insert]
    exact (T.low_K _ (s.nn i) w).inf ih

variable {p : Profile}

lemma cheap_kernel (w) (hp : 0 ≤ p) :
    Cheap (fun n => T.kernel w (p.right (low n))) := by
  apply Cheap.close
  intro ε he
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨n,s,hs,-⟩ := (Profile.approx_step hp hF Mesh.tendsto_test he).exists
  refine ⟨_,(T.low_step s w).toCheap,fun i => ?_⟩
  rw [dist_comm]
  refine (T.dist_kernel_le w (by simpa using s.prof_nonneg) (by simpa using hp)).trans ?_
  rw [← Profile.dist_mass, Profile.dist_right]
  exact hs.le

lemma visible_kernel (w) (hp : 0 ≤ p) : Visible (T.kernel w p) := by
  have : low 0 = 1 := by ext <;> simp
  simpa only [this, Profile.right_one] using (T.cheap_kernel w hp).visible 0

omit [Shifts A] [H.Good A] [T.Good] in
lemma eval_down_iff (d : Depth A) (p w) (U : Cut (T.obj w)) :
    (sat U).push (T.eval w p) ≤ d.down _ ↔ d.spec U ≤ T.muted d w p := by
  change _ ↔ Subobject.push (d.π _) (sat U) ≤ _
  rw [Subobject.push_le_iff_le_pull, Subobject.push_le_iff_le_pull, muted,
    ← Subobject.pull_comp, Depth.π_redMap, Subobject.pull_comp, Subobject.pull_bot, Depth.kernel_π]

/-- Slice threshold in high coordinates for a one-jump match. -/
lemma slice_threshold (A : Arith) [Shifts A] (v : FPlace F) {b D : ℝ}
    (hb : b ≤ Real.exp I.x * D) :
    F.slice A v b ≤ A.shiftAt F (.finite v)
      (min (Real.exp I.x) (Real.exp (I.shift (F.jump v (-1))).x) * logPeriod v.p * D) := by
  apply (F.slice_mono A v hb).trans
  apply Shift.monotone
  simp only [Stripe.shift_x, Level.jump_t, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [min_eq_right (Real.exp_le_exp.mpr (by linarith only [logPeriod_pos v.p])),
      Real.exp_add, Real.exp_neg,
      show Real.exp (logPeriod v.p) = (v.p : ℝ) from
        Real.exp_log (by exact_mod_cast v.p.prop.pos)]
  unfold tick
  exact le_of_eq (by ring)

/-- Through a matching window, actual slot vanishing to the seam,
not just germ vanishing. -/
lemma eval_down_eventually (J W : Stripe F) (ha : 0 < a)
    (send : W.Sends J I) {t b} (ht : a ≤ t)
    (hb : b ≤ Real.exp I.x * (t-a)) (w) :
    ∀ᶠ n in atTop, (sat (T.K w (J.shift (F.resTime (low n))) t)).push
      (T.eval w ((I.box ha).pulse F I.g)) ≤ (W.depth A b n).down _ := by
  filter_upwards [W.cell.sectors_eventually (Chair.eventually_lower F A)] with n h
  rw [Stripe.depth, TimeCell.depth, Depth.down_finset_sum (W.cell.slice_pairwise ..)]
  apply Finset.le_inf
  intro s hs
  obtain ⟨v,-,hu,he,hd⟩ := h s hs
  have hw : F.θ n v ∈ W.atSet := by
    rw [← he, W.resTime_mem]
    exact (W.mem_sectors _ _).mp hs
  have incl : I.shift (F.jump v (-1)) ≤ J.shift (F.resTime (low n)) := by
    have h' := send _ hw
    rw [← Stripe.shift_le_shift_iff _ _ (F.resTime (low n)), Stripe.shift_shift] at h'
    simpa only [Level.jump_neg, Level.θ, mul_inv_rev, inv_mul_cancel_right] using h'
  have h0 := ha.le.trans ht
  rw [eval_down_iff, muted_pulse, ← T.kernel_packet _ _ h0]
  exact (T.spec_le_muted ..).trans
    (((T.spoken_packet _ h0).muted_anti (T.spoken_packet _ h0).toEcho
      (.of_forall (Stripe.packet_mono incl le_rfl h0))).trans
      (T.muted_cross I hu (-1) ha.le ht ((hd _).trans (slice_threshold I A v hb)) w))

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
