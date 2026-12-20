module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Drip
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Drift
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PinPair
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.ST.Haar

set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM.Rotor.GainProof
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Atlas CoreAction

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {A : W.C.Ob}
variable {F f P Q : Profile G} {X Y : W.G.Cut} {D : ℝ}

lemma subagree (h : R.Agree A F Q X Y D) (hle : P ≤ Q) :
    R.Agree A F P X Y D where
  visible := h.visible
  core := h.core
  nonneg := h.nonneg
  bound g u b hp hf hb hd := h.bound g u b (hp.trans_le (hle u)) hf hb
    (hd.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hle u)) (u*g.z).R_pos.le))

variable [W.Core] [R.ActionRules] [R.KernelRules]
variable (t : T.Normal R)
include t

lemma drift_cyl (y : R.action.Core A Y) (g : R.rotation.Germ) (P : Profile G) :
    R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker P) Y) =
      cylSeq W T.obj A (T.sweep g (P.rt g.z)) (R.action.drift A Y) := by
  rw [T.sweep_rt]
  funext n
  rw [drift, (t.toInput.core P).tr_cyl y, t.toInput.tr_ker]
  rfl

variable [R.Atlas] [R.Passage]

omit [R.KernelRules] in
/-- Gap into a high-side buffer, by mismatch. -/
lemma gap_buffer (y : R.action.Core A Y) (g : R.rotation.Germ)
    (vx : W.Visible A X) {H : Profile G} (hle : H ≤ F)
    {B : ℝ} (hb : 0 < B)
    (hm : R.leak g B A (fun _ => X) (R.action.drift A Y) ≤ B * D) :
    gap (pin g B (T.obj * A) (fun _ => W.cyl T.obj A (T.ker F) X))
        (pin g B (T.obj * A) (cylSeq W T.obj A (fun _ => T.ker H) (R.action.drift A Y)))
      ≤ H.mass * B * D := by
  have f := (t.visible F).seq
  have p := (t.visible H).seq
  apply (gap_mono_left (pin_mono g hb (f.cyl vx.seq) (p.cyl vx.seq)
    (fun _ => Coh.cyl_mono _ _ (t.ker_anti hle) le_rfl)) _).trans
  rw [gap_pin g hb (p.cyl vx.seq) (p.cyl y.drift_visible),
    Passage.leak_cyl_left g hb p vx.seq y.drift_visible, mul_assoc,
    ulen_const, t.rank_eq, t.len_eq]
  exact mul_le_mul (sub_le_comm.mp (le_max_left ..)) hm
    (leak_nonneg g hb vx.seq y.drift_visible) H.mass_nonneg

variable [R.Fuse]

/-- Transition of tests against buffer, by fusion. -/
lemma transition (y : R.action.Core A Y) (g : R.rotation.Germ)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B)
    {H : Profile G}
    (hf : ∀ z, 0 < Q.rt g.z z →
      Q.rt g.z z + b / z.R ≤ min (H z + P.rt g.z z) (B / z.R)) :
    shorter b
        (pin g B (T.obj * A) (cylSeq W T.obj A (fun _ => T.ker H) (R.action.drift A Y)) ⊓
        pin g B (T.obj * A) (R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker P) Y))) ≤
      pin g b (T.obj * A) (R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker Q) Y)) := by
  rw [drift_cyl t y g P, drift_cyl t y g Q]
  have h := Fuse.fusion g _ _ _ t.toInput hb hB hf
  rw [T.fusion_iff_relay] at h
  have vh := (t.visible H).seq
  have vq := (t.visible (Q.rt g.z)).seq
  have v1 := t.visible_sweep g (P.rt g.z)
  have v2 := t.visible_sweep g (Q.rt g.z)
  have v := y.drift_visible
  have h' := Passage.relay_cyl_right hb hB vh v1 vq v2 v h
  rw [relay_iff g hb hB (vh.cyl v) (v1.cyl v) (vq.cyl v) (v2.cyl v)] at h'
  exact h'.trans inf_le_right

lemma channel (h : R.Agree A F Q X Y D)
    {u : Z G} {N : ℕ} {q : ℕ → Profile G} (d : F.Drip f Q u N q) :
    R.Channel (T.obj * A) (W.cyl T.obj A (T.ker F) X) N
      (fun i => R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker (q i)) Y))
      (f.dripRate u) ((F.dripRate u).scale (D * F.dripLoad Q)) where
  base := ((t.visible F).seq.cyl h.visible.seq) 0
  visible _ := ((t.toInput.core _).cyl h.core).drift_visible
  cheap _ := ((t.toInput.core _).cyl h.core).drift_cheap
  start := by
    rw [d.start, t.ker_zero, Coh.cyl_full_left _ h.core.le]
    exact drift_full _ (t.neutral.mul h.core.neutral)
  down i := ((t.toInput.core _).cyl h.core).drift_mono ((t.toInput.core _).cyl h.core)
    (Coh.cyl_mono _ _ (t.ker_anti (d.grow i)) le_rfl)
  flow g hb := by
    obtain ⟨hv,B,H,hB,hlt,hle,area,step⟩ := d.buffer g.z hb
    have hg := gap_buffer t h.core g h.visible hle (hb.trans_le hB)
      (h.bound g u B d.pos hv (hb.trans_le hB) hlt)
    refine ⟨B,hB,_,hg.trans ?_, fun i hi => transition t h.core g hb hB (step i hi)⟩
    rw [Profile.scale_apply_of_nonneg _ (mul_nonneg h.nonneg (F.dripLoad_nonneg Q))]
    exact (mul_le_mul_of_nonneg_right area h.nonneg).trans_eq (by ring)

variable [R.Audit]
open scoped Profile

lemma inner (hf : f ≪ₚ F) (hl : F.Lsc) (P : Profile G) :
    R.Agree A F P X Y D →
      R.action.DriftCredit (T.obj * A) (W.cyl T.obj A (T.ker F) X) f.comass
        (W.cyl T.obj A (T.ker P) Y) (F.comass * (D * F.dripLoad P)) := by
  revert P
  refine Profile.drip_induction hf hl _ ?_ ?_ ?_
  · intro h
    rw [t.ker_zero, Coh.cyl_full_left _ h.core.le, Profile.dripLoad_zero, mul_zero, mul_zero]
    exact .full (t.neutral.mul h.core.neutral) _ _
  · intro P Q hd kp kq h
    rw [t.ker_sup, Coh.cyl_inf_left (t.ker_le _) (t.ker_le _) h.core.le,
      Profile.dripLoad_sup F hd, mul_add, mul_add]
    exact (kp (subagree h le_sup_left)).inf (kq (subagree h le_sup_right))
  · intro Q u N q d h
    refine ⟨(t.toInput.core Q).cyl h.core, ?_⟩
    have c := (channel t h d).credit (t.neutral.mul h.core.neutral)
    rwa [d.finish, Profile.mass_dripRate,
      Profile.mass_scale_of_nonneg _ (mul_nonneg h.nonneg (F.dripLoad_nonneg Q)),
      Profile.mass_dripRate, mul_comm] at c

lemma gain (h : R.Agree A F P X Y D) (hl : F.Lsc) :
    R.Gain T A F X (W.cyl T.obj A (T.ker P) Y) (D * F.dripLoad P) := by
  rw [gain_iff]
  obtain ⟨p,hp⟩ := hl.exhaust
  apply DriftCredit.of_tendsto (m := atTop) (fun i => inner t (hp.below i) hl P h)
  exact (Profile.continuousOn_comass F.isBounded_support (x := F) (Set.Subset.refl _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp.tendsto, .of_forall fun i =>
      Profile.support_mono (hp.below i).le⟩)

lemma nonpos (hl : F.Lsc) (hy : W.Reg T.obj Y) (hle : Y ≤ T.ker F) :
    W.deg T.obj Y + F.comass * len Y ≤ 0 := by
  obtain ⟨P,-,hm⟩ := ST.exists_profile_mass G t.width_nonneg
  have d := gain_iff.mp (gain t
    ((W.neutral_one.core_bot R.action).agree_len W.neutral_one.bundle.visible_bot F P) hl)
  simp only [mul_one, Coh.cyl_bot_right, W.η.ob_one, Ob.full_one, (t.ker_eq_bot P).mpr hm.ge,
    Cut.len_bot, zero_mul, mul_zero] at d
  simpa using d.bound F.comass_nonneg hy hle

omit t

public theorem provide : C08.CoreTasks.Gain := by
  intro W _ G R _ _ _ _ _ _ _
  exact {
    gain h t := gain t h
    gain_full t a _ _ := by
      rw [gain_iff, mul_zero]
      exact .full (t.neutral.mul a) _ _
    inf h k := by
      rw [gain_iff, mul_add]
      exact (gain_iff.mp h).inf (gain_iff.mp k)
    gain_closed _ _ _ _ _ := by
      simp only [gain_iff]
      exact DriftCredit.closed ..
    bound {T A F _ _ _ _} h hy e := by
      rw [mul_add]
      exact (gain_iff.mp h).bound F.comass_nonneg hy e
    clip h hy e c := by
      rw [mul_add, ← add_assoc]
      exact (gain_iff.mp h).clip hy e c
    nonpos t := nonpos t
  }

end OAI.NumberTheory.BSD.RADCOM.Rotor.GainProof
