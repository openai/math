module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polar
public import OAI.NumberTheory.Langlands.BlochKato.Spectral
import OAI.NumberTheory.Langlands.BlochKato.Centering
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Abstract continuity lemma

Supermodularity and exact covariance along principals yield a midpoint
bound by shrinking a divisor box by factors of two. This leads to continuity
along `Score.Converges`.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

private lemma shiftThin (B : Surface G) (w : Width) :
    ∃ p : B.D.pr, B.D.deg p = w ∧ B.age p = 0 := by
  obtain ⟨x, _, _, hx⟩ := B.fresh_axis (x := 0) le_rfl zero_le_one
  let a := B.axis false (w false • x)
  let b := B.axis true (w true • x)
  refine ⟨⟨a+b, B.D.pr.add_mem (B.axis_mem_pr ..) (B.axis_mem_pr ..)⟩, ?_, ?_⟩
  · change B.D.deg (a+b) = w
    ext i
    cases i <;> simp [a,b,hx,wp]
  · change B.age (a+b) = 0
    simp [a,b]

structure Shrink (k : B.D → ℝ) (r : ℝ) (u : Width) : Prop where
  nonneg : 0 ≤ r
  cross (d e) : k d + k e ≤ k (d ⊓ e) + k (d ⊔ e)
  shift (d) (p : B.D.pr) :
    k (p.val + d) = k d +
      (r * quad (B.D.deg p) + polar (B.D.deg p) (u + r • B.D.deg d))
  lower (s : ℝ) : ∃ c, ∀ d, B.D.deg d = 0 → B.spread d ≤ s → c ≤ k d
  upper (a) {p : B.D.pr} (hp : 0 ≤ p) {b} (hb : k a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| ≤ δ • p.val → k (a+t) ≤ b

namespace Shrink

open Analysis.Langlands

variable {k : B.D → ℝ} {r : ℝ} {u : Width}
variable (hk : Shrink k r u) (a : B.D)
include hk

/-- Reflect in a principal box. -/
private lemma reflect (p : B.D.pr) (t t' : B.D) (h : t' = t ⊓ (p.val - t)) :
    k (a+t) + k (a-t) - r * polar (B.D.deg p) (B.D.deg t) ≤
    k (a+t') + k (a-t') - r * polar (B.D.deg p) (B.D.deg t') := by
  have g := hk.cross (a+t) (a+(p.val - t))
  have h' : t ⊔ (p.val - t) = p.val - t' := by
    rw [h, sub_inf, sub_sub_cancel, sup_comm]
  have shift (d) : a + (p.val - d) = p.val + (a - d) := by abel
  rw [← add_inf, ← add_sup, ← h, h', shift, shift, hk.shift, hk.shift] at g
  simp only [map_sub, polar_add, polar_smul, polar_sub] at g
  linarith only [g]

private lemma shrink (b : ℝ) (n : ℕ) (p : B.D.pr)
    (h : ∀ t, |t| ≤ ((2:ℝ)⁻¹)^n • p.val → k (a+t) ≤ b)
    {t} (ht : 0 ≤ t) (ht' : t ≤ p.val) :
    k (a+t) + k (a-t) - r * polar (B.D.deg p) (B.D.deg t) ≤ b + b := by
  induction n generalizing p t with
  | zero =>
    refine (sub_le_self _ (mul_nonneg hk.nonneg
      (polar_nonneg (B.D.deg_nonneg (ht.trans ht')) (B.D.deg_nonneg ht)))).trans ?_
    rw [sub_eq_add_neg]
    exact add_le_add (h _ (by simpa [abs_of_nonneg ht])) (h _ (by simpa [abs_of_nonneg ht]))
  | succ n ih =>
    let e := t ⊓ (p.val - t)
    have he : 0 ≤ e := le_inf ht (sub_nonneg.mpr ht')
    have he' : e ≤ (2:ℝ)⁻¹ • p.val := by
      have le : (2:ℝ) • e ≤ p.val := by
        rw [two_smul]
        exact (add_le_add inf_le_left inf_le_right).trans_eq (add_sub_cancel ..)
      exact (inv_smul_smul₀ (two_ne_zero' ℝ) e).symm.trans_le
        (smul_le_smul_of_nonneg_left le (by norm_num))
    have le : (2:ℝ)⁻¹ • p.val ≤ p.val := by
      simpa using smul_le_smul_of_nonneg_right
        (by norm_num : (2:ℝ)⁻¹ ≤ 1) (ht.trans ht')
    refine (hk.reflect a p t e rfl).trans ?_
    refine le_trans ?_ (ih ((2:ℝ)⁻¹ • p) ?_ he he')
    · exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
        (polar_mono_left (B.D.deg_nonneg he) (B.D.deg_mono le)) hk.nonneg)
    · simpa only [pow_succ, mul_smul, Submodule.coe_smul_of_tower] using h

private lemma cross_abs (t : B.D) :
    k (a+t) + k (a-t) ≤ k (a+|t|) + k (a-|t|) := by
  have h : -|t| = t ⊓ -t := by rw [abs, neg_sup, neg_neg, inf_comm]
  rw [sub_eq_add_neg, add_comm (k (a+|t|)), sub_eq_add_neg, h, abs, add_inf, add_sup]
  exact hk.cross ..

/-- Midpoint bound. -/
lemma midpoint (p : B.D.pr) {t} (ht : |t| ≤ p.val) :
    k (a+t) + k (a-t) ≤ k a + k a + r * polar (B.D.deg p) (B.D.deg |t|) := by
  refine (hk.cross_abs a t).trans ?_
  rw [← sub_le_iff_le_add]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hk.upper a (p := p) ((abs_nonneg _).trans ht)
    (show k a < k a + ε / 2 from lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2:ℝ)⁻¹ < 1)
  refine (hk.shrink a _ n p (fun d hd => h d (hd.trans
    (smul_le_smul_of_nonneg_right hn.le ((abs_nonneg _).trans ht)))) (abs_nonneg _) ht).trans_eq ?_
  ring

lemma lower_all (s : ℝ) : ∃ c : ℝ, ∀ d, B.spread d ≤ s →
    c + (r * quad (B.D.deg d) + polar (B.D.deg d) u) ≤ k d := by
  obtain ⟨c,hc⟩ := hk.lower s
  refine ⟨c, fun d hd => ?_⟩
  obtain ⟨p,hp,hq⟩ := shiftThin B (B.D.deg d)
  have h := hk.shift (d - p.val) p
  have hz : B.D.deg (d-p.val) = 0 := by rw [map_sub, hp, sub_self]
  rw [hz, hp, add_sub_cancel, smul_zero, add_zero] at h
  rw [h]
  exact add_le_add (hc _ hz (by simpa [Surface.spread,hq])) le_rfl

variable {f : ℕ → Age G}

private lemma step (hf : B.score.Converges f 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : B.D, k (d + B.rel (f n)) + k (d - B.rel (f n)) <
      k d + k d + ε := by
  obtain ⟨g,hg⟩ := hf.bounded
  obtain ⟨p,hp⟩ := B.D.exists_ge (B.rel g)
  have e (n) : |B.rel (f n)| = B.rel |f n| := by rw [abs, abs, SupHomClass.map_sup, map_neg]
  have lim : Tendsto (fun n => B.D.deg |B.rel (f n)|) atTop (𝓝 0) := by
    simp only [e, B.deg_rel]
    refine tendsto_pi_nhds.mpr ?_
    rintro (_|_)
    · simpa using hf.horiz
    · simpa using hf.vert
  have h := (tendsto_polar (u := B.D.deg p) tendsto_const_nhds lim).const_mul r
  rw [polar_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn d
  exact (hk.midpoint d p ((e n).trans_le ((B.rel.monotone (hg n)).trans hp))).trans_lt
    (add_lt_add_right hn _)

private lemma initial :
    ∃ c : ℝ, ∀ f, B.score.Converges f 0 →
      ∀ᶠ n in atTop, c < k (a + B.rel (f n)) := by
  obtain ⟨c,hc⟩ := hk.lower_all (B.spread a + 1)
  refine ⟨c + (r * quad (B.D.deg a) + polar (B.D.deg a) u - 1), fun f hf => ?_⟩
  have hv : Tendsto (fun n => B.spread (B.rel (f n))) atTop (𝓝 0) := by
    simpa [Surface.spread] using (hf.vec.norm.add hf.horiz).add hf.vert
  have hd : Tendsto (fun n => B.D.deg (a + B.rel (f n))) atTop (𝓝 (B.D.deg a)) := by
    refine tendsto_pi_nhds.mpr ?_
    rintro (_|_)
    · simpa using hf.tendsto_H.const_add (B.D.deg a false)
    · simpa using hf.tendsto_V.const_add (B.D.deg a true)
  have h := ((tendsto_quad hd).const_mul r).add (tendsto_polar hd (v := u) tendsto_const_nhds)
  filter_upwards [h.eventually (lt_mem_nhds (sub_one_lt _)),
    hv.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  exact (add_lt_add_right hn _).trans_le (hc _ ((B.spread_add ..).trans (add_le_add le_rfl hn'.le)))

private lemma eventually_low (hf : B.score.Converges f 0) {c} (hc : c < k a) :
    ∀ᶠ n in atTop, c < k (a + B.rel (f n)) := by
  let S := {x | ∀ f, B.score.Converges f 0 →
    ∀ᶠ n in atTop, x < k (a + B.rel (f n))}
  have hn : S.Nonempty := hk.initial a
  have hb : BddAbove S := by
    refine ⟨k a, fun x hx => le_of_lt ?_⟩
    obtain ⟨_,h⟩ := (hx _ (B.score.converges_const 0)).exists
    simpa using h
  suffices k a ≤ sSup S by
    obtain ⟨x,hx,h⟩ := exists_lt_of_lt_csSup hn (hc.trans_le this)
    exact (hx f hf).mono fun _ => lt_trans h
  by_contra! h
  let ε := (k a - sSup S) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith only [h]
  apply not_lt.mpr (le_csSup hb (a := sSup S + ε) ?_) (lt_add_of_pos_right _ hε)
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hε)
  intro g hg
  have hgg := hg.add hg
  rw [add_zero] at hgg
  filter_upwards [hx _ hgg, hk.step hg hε] with n hn hn'
  specialize hn' (a + B.rel (g n))
  rw [add_sub_cancel_right] at hn'
  rw [map_add, ← add_assoc] at hn
  dsimp [ε] at *
  linarith only [hx', hn, hn']

lemma tendsto_center (hf : B.score.Converges f 0) :
    Tendsto (fun n => k (a + B.rel (f n))) atTop (𝓝 (k a)) := by
  refine tendsto_order.mpr ⟨fun _ => hk.eventually_low a hf, fun b hb => ?_⟩
  have h := hf.neg
  rw [neg_zero] at h
  have hε := half_pos (sub_pos.mpr hb)
  filter_upwards [hk.step hf hε, hk.eventually_low a h (sub_lt_self _ hε)] with n hn hn'
  rw [map_neg, ← sub_eq_add_neg] at hn'
  linarith only [hn a, hn']

lemma tendsto {g} (hf : B.score.Converges f g) :
    Tendsto (fun n => k (B.rel (f n))) atTop (𝓝 (k (B.rel g))) := by
  have h := hf.sub (B.score.converges_const g)
  rw [sub_self] at h
  simpa only [map_sub, add_sub_cancel] using hk.tendsto_center (B.rel g) h

end Shrink

end OAI.NumberTheory.Langlands.BlochKato.Transverse
