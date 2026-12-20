module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PinPair
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Core.CheapProduct
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation

/-!
# From fusion to kernel action; transporting kernels
-/

set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor.KernelProof
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Kernel Atlas Filter Topology

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G}

section Operations
variable {A B : W.C.Ob} {f : W.G.Arr}

lemma transform (h : T.Input R) {S : Kernel W G} {d : ℝ}
    (basic : S.Basic) (hw : S.width = T.width) (hr : S.ρ = T.ρ * d) (hd : 0 ≤ d)
    (reg : ∀ P, W.Reg T.obj (T.ker P) → W.Reg S.obj (S.ker P))
    (deg : ∀ P, W.Reg T.obj (T.ker P) → W.deg T.obj (T.ker P) * d ≤ W.deg S.obj (S.ker P))
    (cheap : ∀ P : Profile G, W.Cheap S.obj atTop (fun n => S.ker (P.rt (Z.tau (-n)))))
    (fusion : ∀ g P Q D L b, 0 < b → b ≤ L →
      R.Relay g L b T.obj (fun _ => T.ker P) (T.sweep g Q)
        (fun _ => T.ker D) (T.sweep g D) →
      R.Relay g L b S.obj (fun _ => S.ker P) (S.sweep g Q)
        (fun _ => S.ker D) (S.sweep g D)) :
    S.Input R where
  toBasic := basic
  interpolation := by
    intro g M hM
    obtain ⟨η, hη, interp⟩ := h.interpolation g M hM
    refine ⟨η,hη,?_⟩
    intro l u hlu he V hm hv a t r B b ha ht hr hb hl h1 h2
    rw [S.fusion_iff_relay]
    apply fusion _ _ _ _ _ _ hb hl
    rw [← T.fusion_iff_relay]
    exact interp l u hlu he V hm hv a t r B b ha ht hr hb hl h1 h2
  cheap := cheap
  dense := h.dense.mono (fun _ hm => ⟨hm.1, reg _ hm.2⟩)
  focus := by
    intro hw' z ε hε
    rw [hw] at hw'
    obtain ⟨F, hl, ht, hm, hk, hd'⟩ := h.focus hw' z ε hε
    refine ⟨F, hl, ht, hm, reg F hk, (neg_le_neg (deg F hk)).trans ?_⟩
    rw [← neg_mul, hr, hw, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hd' hd

variable [W.Strict] [R.Passage]

lemma map (h : T.Input R) (i : W.Integral T.obj B f) (iso : f.Iso) (bn : W.Neutral B) :
    (T.map B f).Input R := by
  refine transform h (d := 1) ?_ rfl (mul_one _).symm zero_le_one (fun _ => i.reg_map)
    (fun _ hp => by rw [mul_one]; exact h.neutral.le_deg_map hp i)
    (fun P => (h.cheap P).map i h.neutral bn) ?_
  · have e := iso.rk_eq
    rw [i.on.src, i.on.tgt] at e
    refine ⟨bn, h.width_nonneg, h.ρ_pos, e.symm.trans h.rank,
      fun P => i.visible_map (h.visible P), ?_, ?_⟩
    · intro P Q
      rw [map_ker, h.ker_sup, iso.mono.map_inf]
      rfl
    · intro P
      exact (iso.mono.len_map (by rw [i.on.src]; exact h.ker_le _)).trans (h.len_ker P)
  · intro g P Q D _ _ hb hl
    exact Passage.relay_map hb hl h.neutral bn i iso.mono
      (h.visible _).seq (h.visible_sweep g _) (h.visible _).seq (h.visible_sweep g _)

lemma tag (h : T.Input R) (r : ℝ) : (T.tag r).Input R :=
  map h (W.isom_enter h.neutral.bundle r).toIntegral (Ob.iso_enter ..)
    (h.neutral.of_iso (by wt) (T.obj.iso_enter r))

variable [W.Metric] [W.TensorCompat]

lemma amplifyRight (h : T.Input R) (a : W.Neutral A) (ha : 0 < W.r A) :
    (T.amplifyRight A).Input R := by
  refine transform h (d := W.r A) ?_ rfl rfl ha.le
    (fun _ hp => hp.mul a.bundle.reg_full) ?_
    (fun P => (h.cheap P).mul_full h.neutral a) ?_
  · refine ⟨h.neutral.mul a, h.width_nonneg, mul_pos h.ρ_pos ha, ?_,
      fun P => (h.visible P).mul a.bundle.visible_full, ?_, ?_⟩
    · rw [amplifyRight_obj, W.r_mul, h.rank, mul_right_comm]
      rfl
    · intro P Q
      have eq := Coh.cyl_inf_left (h.ker_le P) (h.ker_le Q) (B := A) bot_le
      simp only [Coh.cyl_bot_right] at eq
      rw [amplifyRight_ker, h.ker_sup]
      exact eq
    · intro P
      rw [amplifyRight_ker, Cut.len_mul (h.ker_le _) le_rfl, h.len_ker, mul_right_comm]
      rfl
  · intro P hp
    rw [amplifyRight_obj, amplifyRight_ker, hp.deg_mul_full a.bundle,
      a.eq, mul_zero, zero_add]
  · intro g P Q D _ _ hb hl hr
    have e := Passage.relay_cyl_right hb hl (h.visible _).seq (h.visible_sweep g _)
      (h.visible _).seq (h.visible_sweep g _) a.bundle.visible_bot.seq hr
    unfold cylSeq at e
    simp only [Coh.cyl_bot_right] at e
    exact e

lemma amplify (h : T.Input R) (a : W.Neutral A) (ha : 0 < W.r A) :
    (T.amplify A).Input R := by
  have e : (T.amplifyRight A).map (A * T.obj) ((W.η.ob T.obj).swap (W.η.ob A)) =
      T.amplify A :=
    Kernel.ext rfl (funext fun P => Ob.map_swap_mul (h.ker_le P) le_rfl) rfl (mul_comm ..)
  rw [← e]
  exact map (amplifyRight h a ha) (W.isom_swap h.neutral.bundle a.bundle).toIntegral
    (Ob.iso_swap ..) (a.mul h.neutral)

end Operations

/-! ## Shaving and leakage -/

lemma shaving (h : T.Input R) (P : Profile G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Z G) (b : ℝ), b ≤ δ * z.R →
      ∃ D : Profile G,
        (∀ u, 0 < D u → D u + b / u.R ≤ P.rt z u) ∧
        gap (T.ker D) (T.ker (P.rt z)) ≤ ε := by
  let Q : Profile G := (Profile.step P.support 1).weight (fun x => x.R⁻¹)
    (Z.continuous_R.inv₀ fun _ => (Z.R_pos _).ne') (fun x => inv_nonneg.mpr x.R_pos.le)
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (T.ρ * Q.mass)
  refine ⟨δ, hδ, ?_⟩
  intro z b hb
  refine ⟨(P - Q.scale δ).rt z, ?_, ?_⟩
  · intro u hu
    rw [Profile.rt_apply, Profile.sub_apply] at hu ⊢
    have hx := (lt_max_iff.mp hu).resolve_right (lt_irrefl _)
    have hp := (Q.scale δ).nonneg _ |>.trans_lt (sub_pos.mp hx)
    have eq : Q (u * z⁻¹) = z.R / u.R := by
      change (u * z⁻¹).R⁻¹ * Profile.step P.support 1 (u * z⁻¹) = _
      rw [Profile.step_apply_of_mem P.measurableSet_support P.isBounded_support
          zero_le_one (P.mem_support.mpr hp), mul_one, Z.R_mul, Z.R_inv,
          mul_inv_rev, inv_inv, div_eq_mul_inv]
    rw [max_eq_left hx.le, Profile.rt_apply, Q.scale_apply_of_nonneg hδ.le,
        eq, ← mul_div_assoc, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb u.R_pos.le)
  · refine (h.gap_ker_le ..).trans ?_
    rw [← Profile.rt_sub, Profile.mass_rt]
    refine (mul_le_mul_of_nonneg_left (Profile.mass_mono tsub_tsub_le) h.ρ_pos.le).trans ?_
    rw [Q.mass_scale_of_nonneg hδ.le, mul_comm δ, ← mul_assoc]
    exact small.le

variable [R.Atlas] [R.Audit] [R.Fuse]

lemma orbit (h : T.Input R) (P : Profile G) :
    R.action.Orbit T.obj (fun z => T.ker (P.rt z)) := by
  rw [orbit_iff]
  refine ⟨h.neutral, fun _ => h.visible _,
    h.continuous_ker.comp (Profile.continuous_rt continuous_const continuous_id'), ?_, ?_⟩
  · intro u
    simp only [← Profile.rt_rt]
    exact h.cheap _
  · intro ε hε
    obtain ⟨δ, hp, hd⟩ := shaving h P _ (half_pos hε)
    refine ⟨δ, hp, ?_⟩
    intro g z b hb hz
    have e : (fun n => T.ker (P.rt (z * g.z⁻¹ * Z.tau (-n)))) = T.sweep g (P.rt z) := by
      funext n
      rw [sweep, Profile.rt_rt, mul_assoc]
    rw [e, miss, ← gap_pin g hb (h.visible _).seq (h.visible_sweep g _),
        ← gap_pin g hb (h.visible_sweep g _) (h.visible _).seq]
    obtain ⟨D, hD, hd⟩ := hd z b hz
    refine (add_le_add (gap_mono_left (h.high_le_low g hb hD) (T.low g b (P.rt z)))
      (gap_mono_left (h.low_le_high g hb hD) (T.high g b (P.rt z)))).trans ?_
    rw [h.gap_low g hb, h.gap_high g hb, ← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right ((add_le_add hd hd).trans_eq (add_halves _)) hb.le

lemma collapse (h : T.Input R) (M P : Profile G) :
    R.Collapse T.obj (fun n => T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))) (T.ker (M + P)) := by
  let x (n : ℝ) := T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))
  have hx : W.VisibleSeq T.obj x := fun _ => (h.visible _).inf (h.visible _)
  refine ⟨hx, h.visible _, ?_⟩
  intro g hg
  have hs : x ≤ T.sweep g P := by
    intro n
    rw [sweep, hg, inv_one, one_mul]
    exact inf_le_right
  refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact ht.trans_le (div_nonneg (leak_nonneg g hb hx (h.visible _).seq) hb.le)
  · obtain ⟨δ, hp, hd⟩ := shaving h (M+P) _ (half_pos ht)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hp)] with b (hb : 0 < b) (hb' : b < δ)
    obtain ⟨D, hD, hd⟩ := hd 1 b (by simpa using hb'.le)
    simp only [Profile.rt_one, Profile.add_apply] at hD hd
    have hf := (h.fuse_seq g hb hD hx (fun _ => inf_le_left) hs).trans inf_le_left
    rw [← gap_pin g hb hx (h.visible _).seq, div_lt_iff₀ hb]
    refine (gap_mono_left hf (T.high g b (M+P))).trans_lt ?_
    rw [h.gap_high g hb, mul_comm]
    exact mul_lt_mul_of_pos_right (hd.trans_lt (half_lt_self ht)) hb

lemma core (h : T.Input R) (P : Profile G) :
    R.action.Core T.obj (T.ker P) :=
  ⟨_, orbit h P, by simp⟩

variable [R.ActionRules]

lemma tr (h : T.Input R) (P : Profile G) (z : Z G) :
    R.action.tr T.obj (T.ker P) z = T.ker (P.rt z) :=
  (orbit h P).tr_eq (by simp) z

lemma agree (h : T.Input R) {F P D Q : Profile G}
    (hd : ∀ (θ x y : Z G), 0 < P x → 0 < F (x * θ) → 0 < Q y →
      (x * θ).R * (F (x * θ) + P x) + (y * θ).R * Q y ≤ (y * θ).R * D (y * θ)) :
    R.Agree T.obj F P (T.ker D) (T.ker Q) 0 := by
  refine ⟨h.visible _, core h Q, le_rfl, ?_⟩
  intro g u b hp hf hb hl
  simp only [tr h]
  rw [← T.sweep_rt g Q, ← gap_pin g hb (h.visible _).seq (h.visible_sweep g _), mul_zero]
  refine (gap_of_le (h.high_le_low g hb ?_)).le
  intro z hz
  have e := hd _ _ (z * g.z⁻¹) hp hf hz
  rw [inv_mul_cancel_right] at e
  rw [Profile.rt_apply, ← mul_le_mul_iff_right₀ z.R_pos, mul_add, mul_div_cancel₀ _ z.R_pos.ne',
      add_comm]
  exact (add_le_add hl.le le_rfl).trans e

public theorem provide : C08.CoreTasks.Kernels := by
  intro W _ G R _ _ _ _ _ _
  exact ⟨amplify, amplifyRight, map, tag, core, tr, collapse, fun h => agree h⟩

end OAI.NumberTheory.BSD.RADCOM.Rotor.KernelProof
