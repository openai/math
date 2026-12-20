module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Loss
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Existence

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky
open Filter Real
open scoped Topology

lemma pigeon (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : f N - f 0 ≤ b) :
    ∃ i < N, f (i+1) - f i ≤ b / N := by
  by_contra! hn
  have h := Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.mpr hN.ne') (fun i hi => hn i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)] at h
  exact hb.not_gt h

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet)

lemma width_tel {u v k l : ι → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {N : ℕ} (hN : 0 < N) (hkl : k + (N:ℝ) • v ≤ l) :
    ∃ w, k ≤ w ∧ w ≤ l ∧
      S.v B w - S.v B (w-u) - S.v B (w-v) + S.v B (w-u-v) ≤
        ((∑ i, u i) * (budget l * exp 1)) / N := by
  let w (j : ℕ) := k + (j:ℝ) • v
  let f j := S.v B (w j) - S.v B (w j - u)
  have hw : Monotone w := fun _ _ h => add_le_add_right
    (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr h) hv) _
  have hf : f N - f 0 ≤ (∑ i, u i) * (budget l * exp 1) := by
    have h₀ : 0 ≤ f 0 := sub_nonneg.mpr (S.v_mono B (sub_le_self _ hu))
    refine (sub_le_self _ h₀).trans ?_
    simpa [f] using ((S.widthFn_v B).box (sub_le_self (w N) hu) hkl).2
  obtain ⟨j,hj,h⟩ := pigeon f hN hf
  refine ⟨w (j+1), ?_, (hw hj).trans hkl, ?_⟩
  · simpa [w] using hw (Nat.zero_le (j+1))
  · rw [sub_right_comm (w (j+1)) u v, show w (j+1) - v = w j from by
      simp [w, add_smul, ← add_assoc]]
    unfold f at h; linarith only [h]

section
variable (p' p'' : ι → Packet)
    (hd : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hm' : (∑ i, (p' i).mass) ≤ t) (hm'' : (∑ i, (p'' i).mass) ≤ t)
    {N : ℕ} (hN : 0 < N)
include hd ht hT hm' hm'' hN

lemma raw_tel {k l : ι → ℝ} (hkl : k + (N:ℝ) • (fun i => (p'' i).comass) ≤ l)
    (p : ι → Packet) :
    S.probeLoss B k p T - S.probeLoss B l p t ≤ budget l * exp 1 *
      ((∑ i, S.p ((p+p') i))^2 + (∑ i, S.p ((p+p'') i))^2 +
       T * (∑ i, (p' i).comass) / N) := by
  have hu : 0 ≤ fun i => (p' i).comass := fun i => Packet.comass_nonneg _
  have hv : 0 ≤ fun i => (p'' i).comass := fun i => Packet.comass_nonneg _
  obtain ⟨w,hkw,hwl,h⟩ := S.width_tel B hu hv hN hkl
  refine (sub_le_sub (S.probeLoss_width B hkw p (ht.trans hT))
    (S.probeLoss_width B hwl p ht)).trans ?_
  refine (Laws.probeSplit B w p p' p'' hd hm' hm'' hT).trans ?_
  rw [mul_add (budget l * exp 1), mul_add (budget l * exp 1)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hτ := sub_nonneg.mpr (hm'.trans hT)
    exact (S.probeLoss_width B ((sub_le_self w hu).trans hwl) _ hτ).trans
      (S.probeLoss_bound _ _ _ hτ)
  · have hτ := sub_nonneg.mpr (hm''.trans hT)
    exact (S.probeLoss_width B ((sub_le_self w hv).trans hwl) _ hτ).trans
      (S.probeLoss_bound _ _ _ hτ)
  · have hsum : 0 ≤ ∑ i, (p' i).comass := Finset.sum_nonneg fun i _ => hu i
    have := budget_pos l
    refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hT)).trans ?_
    exact (mul_le_mul_of_nonneg_right (sub_le_self T ht) (by positivity)).trans (le_of_eq (by ring))

lemma center_tel (D : HMat ι) (x : QCol ι)
    {k l : ι → ℝ} (hkl : k + (N:ℝ) • (fun i => (p'' i).comass) ≤ l) :
    S.loss B (D + wdiag a k) x T - S.loss B (D + wdiag a l) x t ≤
      budget (widths a D + l) * exp 1 *
        (S.charge (-x) p' ^ 2 + S.charge (-x) p'' ^ 2 + T * (∑ i, (p' i).comass) / N) := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  refine le_of_tendsto_of_tendsto'
    ((S.tendsto_probeLoss B (h.shift_const k) hp T).sub
      (S.tendsto_probeLoss B (h.shift_const l) hp t))
    (((((S.tendsto_p_add hp p').pow 2).add ((S.tendsto_p_add hp p'').pow 2)).add_const _).const_mul _)
    fun n => ?_
  refine S.raw_tel _ _ _ hd ht hT hm' hm'' hN ?_ _
  rw [add_assoc]
  exact add_le_add_right hkl _

end

open scoped Quaternion

public lemma packetWindow (G : QGroup) (x : ℍ) (u v : ℝ) {s : ℝ} (hs : 1 < s)
    (h : v-u=s) :
    ∃ p : Packet, star p.q = x ∧ p.b = 8 * ‖x‖ ∧ p.δ = 8 * ‖x‖ / √s ∧
      p.mass ≤ exp (-u/2) * (16/s) * ‖x‖ ∧
      p.comass ≤ exp (v/2) * (16/s) * ‖x‖ ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Set.Ioo u v := by
  let w : Wave := ⟨star x,8 * ‖x‖,u,v,by simp,by linarith⟩
  have hw : w.L = s := h
  have hs' : 0 < s := by linarith
  have aux (a b : ℝ) :
      2 * (exp a - exp b) * w.b / s ≤ exp a * (16/s) * ‖x‖ :=
    calc
      _ ≤ 2 * exp a * (8 * ‖x‖) / s := by
        dsimp [w]
        gcongr; exact sub_le_self _ (exp_pos _).le
      _ = _ := by ring
  refine ⟨w.packet, by simp [w], by simp [w], ?_, ?_, ?_, ?_⟩
  · rw [Packet.δ_packet, Wave.δ, hw]
  · rw [Packet.mass_packet, Wave.mass, hw]; exact aux _ _
  · rw [Packet.comass_packet, Wave.comass_eq, hw]; exact aux _ _
  · rw [Packet.profile_packet]; exact w.support_profile_subset G

variable (x : QCol ι) {b : ℝ} (hx : (∑ i, ‖x i ()‖) ≤ b)
include hx

lemma wave_list {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s)
    (u v : ℝ) (hu : -8*s ≤ u) (hv : v ≤ -6*s) (huv : v-u=s) :
    ∃ p : ι → Packet,
      S.charge (-x) p ^ 2 ≤ S.C * (8*b)^2 / s ∧
      (∑ i, (p i).mass) ≤ exp (4*s) ∧
      (∀ i, (p i).comass ≤ exp (-(3*s)) * (16/s) * ‖x i ()‖) ∧
      ∀ i, ((p i).profile G).support ⊆ Z.t ⁻¹' Set.Ioo u v := by
  have hs' : 0 < s := by linarith
  choose p hq _ he hm hco hsupp using fun i => packetWindow G (-(x i ())) u v hs huv
  simp only [norm_neg] at he hm hco
  have hx0 : 0 ≤ ∑ i, ‖x i ()‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨p, ?_, ?_, ?_, hsupp⟩
  · unfold charge
    simp [hq, he, ← Finset.mul_sum, ← Finset.sum_div,
      mul_pow, div_pow, Real.sq_sqrt S.C_nonneg, Real.sq_sqrt hs'.le]
    have := S.C_nonneg
    rw [← mul_div_assoc]
    gcongr
  · refine (Finset.sum_le_sum fun i _ => hm i).trans ?_
    rw [← Finset.mul_sum,mul_assoc,div_mul_eq_mul_div]
    conv_rhs => rw [← mul_one (exp _)]
    gcongr
    · linarith
    · rw [div_le_iff₀ hs']; linarith
  · intro i
    refine (hco i).trans ?_
    gcongr; linarith

def shiftAtt (s : ℝ) (i : ι) := 96/s * ‖x i ()‖

lemma co_est (p : ι → Packet) {s : ℝ} (hs : 0 < s)
    (hc : ∀ i, (p i).comass ≤ exp (-(3*s)) * (16/s) * ‖x i ()‖) :
    let N := ⌈exp (3*s)⌉₊
    shiftAtt x (3/2*s) + (N:ℝ) • (fun i => (p i).comass) ≤ shiftAtt x s ∧
      exp (4*(3/2*s)) * (∑ i, (p i).comass) / N ≤ 16*b/s := by
  intro N
  have h₁ : exp (3*s) ≤ (N:ℝ) := Nat.le_ceil _
  have h₂ : (N:ℝ) ≤ 2 * exp (3*s) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      (by linarith [Real.add_one_le_exp (3*s)])
  have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
  constructor
  · intro i
    simp only [Pi.add_apply, shiftAtt, Pi.smul_apply, smul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul h₂ (hc i) (p i).comass_nonneg (by positivity))).trans ?_
    apply le_of_eq
    rw [Real.exp_neg]
    field_simp
    ring
  · rw [div_le_iff₀ ((exp_pos _).trans_le h₁)]
    calc
      _ ≤ exp (4*(3/2*s)) * (exp (-(3*s)) * (16/s) * b) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
        rw [← Finset.mul_sum]
        gcongr
      _ = 16*b/s * exp (3*s) := by
        rw [← mul_assoc, ← mul_assoc, ← exp_add, show 4*(3/2*s)+-(3*s) = 3*s from by ring]
        ring
      _ ≤ _ := by gcongr

def K (b : ℝ) := exp 1 * exp 1 * (S.C * (8*b)^2 + S.C * (8*b)^2 + 16*b)

def test (D : HMat ι) (s : ℝ) :=
  S.loss B (D + wdiag a (shiftAtt x s)) x (exp (4*s))

lemma step (D : HMat ι) {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s) :
    S.test B x D (3/2*s) - S.test B x D s ≤ budget (widths a D) * (S.K b / s) := by
  have hs' : 0 < s := by linarith
  obtain ⟨p,hc,hm,hco,hp⟩ := S.wave_list x hx hs hsb (-8*s) (-7*s) le_rfl
    (by linarith) (by ring)
  obtain ⟨p',hc',hm',hco',hp'⟩ := S.wave_list x hx hs hsb (-7*s) (-6*s)
    (by linarith) le_rfl (by ring)
  have hd i : Disjoint ((p i).profile G).support ((p' i).profile G).support :=
    Set.disjoint_left.mpr fun _ h h' => (hp i h).2.not_gt (hp' i h').1
  have hn : 0 < ⌈exp (3*s)⌉₊ := by positivity
  have hT : exp (4*s) ≤ exp (4*(3/2*s)) := by gcongr; linarith
  refine (S.center_tel B p p' hd (exp_pos _).le hT hm hm' hn D x
    (co_est x hx p' hs' hco').1).trans ?_
  rw [budget_add]
  have hV := budget_pos (widths a D)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc hc')
    (co_est x hx p hs' hco).2) (by positivity)).trans ?_
  have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
  have hC := S.C_nonneg
  have hsh : (∑ i, shiftAtt x s i) ≤ 1 := by
    unfold shiftAtt
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hs']; linarith
  unfold K
  rw [← add_div, ← add_div, mul_div_assoc (exp 1 * _), ← mul_assoc,
    ← mul_assoc (budget _)]
  gcongr

lemma iteration (D : HMat ι) {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s) :
    S.rate B D x ≤ S.test B x D s + (3 * S.K b / s) * budget (widths a D) := by
  let r (n : ℕ) := (3/2)^n * s
  have hs' : 0 < s := by linarith
  have hr n : s ≤ r n := le_mul_of_one_le_left hs'.le (one_le_pow₀ (by norm_num))
  have hseq : Antitone (fun n =>
      S.test B x D (r n) + (3 * S.K b / r n) * budget (widths a D)) := by
    apply antitone_nat_of_succ_le; intro n
    rw [show r (n+1) = 3/2 * r n from by unfold r; ring,
        show 3*S.K b / (3/2 * r n) = 2 * (S.K b / r n) from by
          rw [← div_div]; ring,
        mul_div_assoc 3]
    linarith only [S.step B x hx D (hs.trans_le (hr n)) (hsb.trans (hr n))]
  have ht : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hs'
  apply le_of_tendsto' ((S.loss_limit B D x).comp (tendsto_exp_atTop.comp
    (ht.const_mul_atTop (show (0:ℝ) < 4 by norm_num))))
  intro n
  have hm := hseq (Nat.zero_le n)
  dsimp only at hm
  rw [show r 0 = s from by simp [r]] at hm
  have hnr := hs'.trans_le (hr n)
  have hsh : 0 ≤ shiftAtt x (r n) := fun i => by
    change 0 ≤ 96 / r n * ‖x i ()‖
    positivity
  have hK : 0 ≤ S.K b := by
    have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
    have := S.C_nonneg; unfold K; positivity
  refine le_trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (budget_nonneg _))) hm
  simpa [test] using S.loss_width B D x hsh (exp_pos (4*r n)).le

omit hx

public lemma attainment (b : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ι : Type} [Fintype ι]
      (B : Edges ι Packet) (D) (x : QCol ι), (∑ i, ‖x i ()‖) ≤ b →
      S.rate B D x ≤
        S.loss B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x t +
        η * budget (widths a D) := by
  have ha : (0:ℝ) < a := by exact_mod_cast S.pos
  obtain ⟨s, hs, hsb, h₁, h₂⟩ : ∃ s : ℝ, 1 < s ∧ 96*b ≤ s ∧ 96/s < δ*a ∧ 3*S.K b/s < η :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and
      (((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
          (mul_pos hδ ha)).and
       ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hη)))).exists
  refine ⟨exp (4*s),exp_pos _, ?_⟩
  intro ι _ B D x hx
  refine (S.iteration B x hx D hs hsb).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_right h₂.le (budget_nonneg _)))
  have he : HMat.diag (fun i => ‖x i ()‖) = wdiag a (fun i => a * ‖x i ()‖) := by
    unfold wdiag
    simp [mul_div_cancel_left₀ _ ha.ne']
  rw [he, ← wdiag_smul]
  refine S.loss_width B D x (fun i => ?_) (exp_pos _).le
  simp only [Pi.smul_apply, smul_eq_mul, shiftAtt, ← mul_assoc]
  gcongr

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
