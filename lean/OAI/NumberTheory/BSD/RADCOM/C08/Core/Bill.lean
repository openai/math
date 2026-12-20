module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PinPair
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.ST.Haar

/-!
# Billing rectangles against a focus

Discrepancy lower bound for any mask/focus pair related by a rectangle.
Integrated, this bounds surplus from below by rectangle comass times gap.
Two applications:
* using an auxiliary mask/kernel with very small rank: degree ceiling
  on cuts containing the focus;
* for a given mask, surplus lower bound uniform over subcuts.
-/

set_option maxHeartbeats 80000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory Rotor

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {F P Q : Profile G} {z : Z G}
variable {M Y : W.G.Cut} {ε : ℝ}

/-- Mask sequence. -/
@[expose] public def curtain (T : Kernel W G) (P : Profile G) (n : ℝ) : W.G.Cut :=
  T.ker (P.rt (Z.tau (-n)))

namespace Normal

variable (t : T.Normal R)
include t

public lemma curtain_len (hp : P.mass ≤ T.width) (n : ℝ) :
    len (T.curtain P n) = T.width - P.mass := by
  rw [curtain, t.len_eq, Profile.mass_rt, max_eq_left (sub_nonneg.mpr hp)]

public lemma curtain_sup (hm : P.mass + F.mass ≤ T.width) :
    ∀ᶠ n in atTop, T.curtain P n ⊔ T.ker F = (W.η.ob T.obj).full := by
  filter_upwards [Z.tendsto_tau_neg_early.eventually (F.eventually_disjoint_early P)] with n hn
  rw [curtain, sup_comm, ← t.ker_inf, hn.eq_bot]
  · exact t.ker_zero
  · let Q := P.rt (Z.tau (-n))
    have h : F ⊔ Q ≤ Q + F := fun x =>
      max_le (le_add_of_nonneg_left (Q.nonneg x)) (le_add_of_nonneg_right (F.nonneg x))
    refine (Profile.mass_mono h).trans ?_
    unfold Q
    rwa [Profile.mass_add, Profile.mass_rt]

variable {x x' : ℝ → W.G.Cut} [R.Atlas] [R.Fuse]
open Rotor.Atlas

private lemma rect_disc (g : R.rotation.Germ) (hr : P.Rect Q F)
    (hy : W.Visible T.obj Y) (hyle : T.ker F ≤ Y)
    (hx : W.VisibleSeq T.obj x) (hxle : x ≤ T.curtain P)
    {L : ℝ} (hL : Q.rev.height < L) :
    g.z.R * Q g.z * ugap g.U x (fun _ => Y) ≤ R.disc g L T.obj x (fun _ => Y) := by
  rcases (Q.nonneg g.z).eq_or_lt with hz | hz
  · rw [← hz, mul_zero, zero_mul]
    exact disc_nonneg g (Q.rev.height_nonneg.trans_lt hL) hx hy.seq
  let b := g.z.R * Q g.z
  have hb : 0 < b := mul_pos g.z.R_pos hz
  have hbL : b ≤ L := by
    rw [show b = Q.rev g.z⁻¹ from (Q.rev_inv g.z).symm]
    exact (Q.rev.le_height _).trans hL.le
  refine le_trans ?_ (disc_mono g hb hx hy.seq hbL)
  have cross : T.low g b (P.rt g.z) ≤ T.high g b F := by
    apply t.low_le_high g hb
    intro y hy'
    apply le_of_mul_le_mul_left _ y.R_pos
    rw [mul_add, mul_div_cancel₀ _ y.R_pos.ne', add_comm]
    exact hr hz hy'
  have heart : pin g b T.obj x ≤ pin g b T.obj (fun _ => Y) := by
    refine le_trans (pin_mono g hb hx (t.visible_sweep g (P.rt g.z)) ?_) (cross.trans ?_)
    · intro n
      rw [sweep, Profile.rt_rt, mul_inv_cancel_left]
      exact hxle n
    · exact pin_mono g hb (t.visible _).seq hy.seq (fun _ => hyle)
  rw [disc, ← gap_pin g hb hx hy.seq, gap_of_le heart, sub_zero]

variable [R.Audit]

private lemma rect_surplus (hr : P.Rect Q F) (hy : W.Reg T.obj Y) (hyle : T.ker F ≤ Y)
    (hx : W.VisibleSeq T.obj x) (hxle : x ≤ T.curtain P)
    (hx' : ∀ n, W.Reg T.obj (x' n))
    (hc : Tendsto (fun n => dist (x n) (x' n)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, Q.comass * gap (x n) Y - ε ≤ surplus W T.obj (x' n) Y := by
  obtain ⟨L,hL⟩ := exists_gt Q.rev.height
  have hL' := Q.rev.height_nonneg.trans_lt hL
  have vx' : W.VisibleSeq T.obj x' := fun n => (hx' n).visible
  have vy := hy.visible
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let c := ugap u x (fun _ => Y)
  let f := fun z : Z G => z.R * Q z * c
  have lower (g : R.rotation.Germ) (hg : g.U = u) :
      f g.z ≤ R.disc g L T.obj x' (fun _ => Y) := by
    rw [← disc_eq_of_close g hL' hx vy.seq vx' vy.seq (hc.mono_left g.U_le) (by simp)]
    unfold f c
    rw [← hg]
    exact t.rect_disc g hr vy hyle hx hxle hL
  obtain ⟨s,hs,hs'⟩ := exists_between (sub_lt_self (Q.comass * c) he)
  have hs'' : s < ∫ z, f z ∂kappa G := by
    unfold f
    rw [integral_mul_const]
    exact hs'
  have lo : ∀ᶠ n in u.toFilter, s < surplus W T.obj (x' n) Y := by
    simpa using Audit.lower (R := R) 1 (fun _ => x') (fun _ _ => Y) hL' hu
      (fun _ _ => hx') (fun _ _ _ => hy)
      f (Q.integrable_R.mul_const c) (by simpa) s hs''
  have up := ((hx.tendsto_ugap vy.seq u).const_mul Q.comass |>.sub_const ε).eventually
    (gt_mem_nhds hs)
  exact (up.and lo).mono fun _ ⟨a,b⟩ => (lt_trans a b).le

private lemma upper_deg_rect [W.Metric] (hr : P.Rect Q F)
    (hm : P.mass + F.mass ≤ T.width)
    (hy : W.Reg T.obj Y) (hyle : T.ker F ≤ Y) :
    Q.comass * (T.width - len Y) + W.deg T.obj Y ≤ 0 := by
  have cheap : W.Cheap T.obj atTop (T.curtain P) := t.cheap P
  have vc : W.VisibleSeq T.obj (T.curtain P) := fun _ => t.visible _
  obtain ⟨x,hx,hc,hd⟩ := cheap.approx t.neutral
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hb := t.rect_surplus hr hy hyle vc le_rfl hx hc (half_pos hδ)
  have ha : ∀ᶠ n in atTop, -(δ/2) < W.deg T.obj (x n) :=
    hd.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))
  obtain ⟨n,a,b,s⟩ := (ha.and (hb.and (t.curtain_sup hm))).exists
  have s' : T.curtain P n ⊔ Y = (W.η.ob T.obj).full :=
    le_antisymm (sup_le (vc.le n) hy.le) (s.symm.trans_le (sup_le_sup_left hyle _))
  have r : len (W.η.ob T.obj).full = T.width := t.rank_eq
  rw [gap_eq_sup, s', r, surplus] at b
  linear_combination b + t.neutral.le ((hx n).inf hy) + t.neutral.le ((hx n).sup hy) + a.le

omit t [R.Atlas] [R.Fuse] [R.Audit] in
private lemma uniform {X : Type*} {A B : ℝ → X → Prop}
    (ha : ∀ n, ∃ x, A n x)
    (hb : ∀ x : ℝ → X, (∀ n, A n (x n)) → ∀ᶠ n in atTop, B n (x n)) :
    ∀ᶠ n in atTop, ∀ x, A n x → B n x := by
  have h n : ∃ x, A n x ∧ (B n x → ∀ y, A n y → B n y) := by
    by_cases hh : ∀ y, A n y → B n y
    · obtain ⟨x,hx⟩ := ha n
      exact ⟨x,hx,fun _ => hh⟩
    · push Not at hh
      obtain ⟨x,hx,hx'⟩ := hh
      exact ⟨x,hx,fun h => False.elim (hx' h)⟩
  choose x hx hx' using h
  exact (hb x hx).mono hx'

private lemma all_rect (hr : P.Rect Q F) (hy : W.Reg T.obj Y)
    (hyle : T.ker F ≤ Y) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X, (W.Reg T.obj X ∧ X ≤ T.curtain P n) →
      Q.comass * gap X Y - ε ≤ surplus W T.obj X Y := by
  apply uniform (fun _ => ⟨⊥, t.neutral.bundle.reg_bot, bot_le⟩)
  exact fun x hx => t.rect_surplus hr hy hyle (fun n => (hx n).1.visible)
    (fun n => (hx n).2) (fun n => (hx n).1) (by simp) he

omit t [R.Atlas] [R.Fuse] [R.Audit] in
private lemma proxy (hp : P.Lsc) {s : ℝ} (hs : s < P.mass) (z : Z G) :
    ∃ Q : Profile G, z.R * s ≤ Q.comass ∧
      ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → P.Rect Q F := by
  obtain ⟨p,h⟩ := hp.exhaust
  obtain ⟨n,hn⟩ := ((Profile.continuous_mass.continuousAt.tendsto.comp h.tendsto).eventually
    (lt_mem_nhds hs)).exists
  refine ⟨(p n).rev.rt z, ?_, ?_⟩
  · rw [Profile.comass_rt, Profile.comass_rev]
    exact mul_le_mul_of_nonneg_left (show s < (p n).mass from hn).le z.R_pos.le
  · obtain ⟨δ,hd,r⟩ := (h.below n).rev.thin_rect hp.rev
    refine ⟨δ,hd,fun F hF => ?_⟩
    simpa only [Profile.rev_rev] using (r hF).rev

omit [R.Atlas] [R.Fuse] [R.Audit] in
private lemma smaller_mass {X : W.G.Cut} (hx : X ≤ (W.η.ob T.obj).full)
    (hy : T.ker F ≤ Y) :
    gap X Y ≤ F.mass := by
  refine (gap_mono hx hy).trans ?_
  simpa only [t.unit, one_mul] using t.gap_full_ker_le F

/-- Unmasked degree ceiling from an auxiliary profile nearly filling
the tape. -/
public lemma ceiling [W.Metric] (hw : 0 < T.width) (z : Z G) (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → F.mass ≤ δ →
      ∀ ⦃Y⦄, W.Reg T.obj Y → T.ker F ≤ Y →
        z.R * T.width * (T.width - len Y) + W.deg T.obj Y ≤ ε * z.R * F.mass := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hw (sub_lt_self T.width he))
  obtain ⟨P,hp,rfl⟩ := ST.exists_profile_mass G (le_of_max_le_left ha.le)
  obtain ⟨Q,hq,δ,hd,r⟩ := proxy (P := P) hp.lowerSemicontinuous (max_lt_iff.mp ha).2 z
  refine ⟨min δ (T.width - P.mass), lt_min hd (sub_pos.mpr ha'),
    fun F hF hm Y hy hyle => ?_⟩
  have rect := r (hF.mono (min_le_left ..))
  have small := hm.trans (min_le_right ..)
  have ceiling := t.upper_deg_rect rect (by linarith only [small]) hy hyle
  have eq : gap (W.η.ob T.obj).full Y = T.width - len Y := by
    rw [gap_of_ge hy.le, ← t.rank_eq]
    rfl
  have hg : 0 ≤ T.width - len Y := eq ▸ gap_nonneg _ _
  have hm' := t.smaller_mass le_rfl hyle
  rw [eq] at hm'
  have hz := z.R_pos
  linear_combination ceiling + (T.width - len Y) * hq + (ε * z.R) * hm'

/-- Surplus bill for a given mask profile. -/
public lemma billing (hp : P.Lsc) (z : Z G) (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → 0 < F.mass →
      W.Reg T.obj (T.ker F) →
        ∀ᶠ n in atTop, ∀ ⦃X⦄, W.Reg T.obj X → X ≤ T.curtain P n →
          z.R * P.mass * gap X (T.ker F) ≤
            surplus W T.obj X (T.ker F) + ε * z.R * F.mass := by
  obtain ⟨Q,hq,δ,hd,r⟩ := proxy hp (sub_lt_self _ (half_pos he)) z
  refine ⟨δ,hd,fun F hF hm hy => ?_⟩
  have hz := z.R_pos
  have fee : 0 < (ε / 2) * z.R * F.mass := by positivity
  filter_upwards [t.all_rect (r hF) hy le_rfl fee] with n hn X hx hxle
  have h := hn X ⟨hx,hxle⟩
  have hg := gap_nonneg X (T.ker F)
  have small := t.smaller_mass (F := F) hx.le le_rfl
  linear_combination h + gap X (T.ker F) * hq + (ε / 2 * z.R) * small

end Normal
end OAI.NumberTheory.BSD.RADCOM.Kernel
