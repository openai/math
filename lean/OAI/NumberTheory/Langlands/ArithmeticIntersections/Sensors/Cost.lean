module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Savings
import OAI.NumberTheory.Langlands.EN.Clear
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ

/-!
# Height estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} {d : Seed W} {t : ℝ}

open WorldLaw

/-- Split Mertens lower bound with constant M. -/
def SmallPrimes (F : GField) (M : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ s : Finset (FinPlace F),
    (∀ w ∈ s, w.Split ∧ log w.q ≤ t) ∧ t - M ≤ ∑ w ∈ s, fee w

/-- Arbitrarily large split primes. -/
def LargePrimes (F : GField) : Prop :=
  ∀ n : ℕ, ∃ (q : ℕ) (s : Finset (FinPlace F)),
    n < q ∧ q.Prime ∧ s.card = F.d ∧ ∀ w ∈ s, w.Split ∧ w.q = q

def Broad (y : A → 𝓞 F) (I : Band) : Prop :=
  ∀ w : FinPlace F, w.Split → log w.q ≤ I.len → ∃ b, Witness w y I b

lemma Broad.shorten (h : Broad y I) (hj : 0 ≤ J.len) (e : J.len ≤ I.len) :
    Broad y J := by
  intro w sp le
  obtain ⟨_,h⟩ := h w sp (le.trans e)
  exact ⟨_,h.shorten hj e⟩

def target (F : GField) (M D : ℝ) (I : Band) : ℝ :=
  I.volume * (D - I.len / F.d) + M * exp I.hi

lemma Band.vol_nonneg (hi : 0 ≤ I.len) : 0 ≤ I.volume :=
  sub_nonneg.mpr (exp_le_exp.mpr (sub_nonneg.mp hi))

lemma Band.vol_le (I : Band) : I.volume ≤ exp I.hi :=
  sub_le_self _ (exp_pos _).le

private lemma log_two : log 2 ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

private lemma sum_target {K : Band} (e : Stitch I J K) (len : J.len = log 2)
    (F : GField) (D : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    target F (202 + M) D I + (J.volume * D + 100 * exp J.hi) -
      (I.len - M) * (J.volume / F.d) ≤
      target F (202 + M) D K := by
  have ev : I.volume + J.volume = K.volume := by
    unfold Band.volume; rw [e.left,e.mid,e.right]; ring
  have el : I.len + J.len = K.len := by
    unfold Band.len; rw [e.left,e.mid,e.right]; ring
  have j2 : exp J.hi = 2 * exp J.lo := by
    rw [sub_eq_iff_eq_add.mp len, exp_add, exp_log]; norm_num
  have jv : 2 * J.volume = exp J.hi := by rw [Band.volume, j2]; ring
  have fd : (1 : ℝ) ≤ F.d := by exact_mod_cast F.d_pos
  have l : J.len / F.d ≤ 1 :=
    (div_le_self e.hj fd).trans (by rw [len]; exact log_two)
  have le : (I.volume + J.volume) * (J.len / F.d) ≤ exp J.hi * 1 :=
    mul_le_mul (by rw [ev, ← e.right]; exact K.vol_le) l
      (div_nonneg e.hj (by positivity)) (exp_pos _).le
  have m : M * (J.volume / F.d) ≤ M * J.volume :=
    mul_le_mul_of_nonneg_left (div_le_self (Band.vol_nonneg e.hj) fd) hM
  unfold target
  rw [← ev, ← el, e.mid, e.right]
  simp only [div_eq_mul_inv] at le m ⊢
  linarith [show M * exp J.hi = M * (2 * exp J.lo) from congrArg _ j2,
    show M * (2 * J.volume) = M * exp J.hi from congrArg _ jv]

namespace Installed

variable [Standard W] [Recognizable W] [EchoKit] [Seed.Good d]
  {Q : Query W} (k : Installed d Q) {D : (F →+* ℂ) → ℝ}
include k

section
variable [Seed.Localized d] [Narrow]

lemma short_cost (bi : Bit y) (hy : Moment y D) (l : Lit y I)
    (len : I.len ≤ log 2) :
    W.height (Q.q y I) ≤ ↑(I.volume * arch D + 100 * exp I.hi) := by
  rcases l.len.eq_or_lt with e|e
  · rw [k.zero l e.symm, height_zero, Band.volume, sub_eq_zero.mp e.symm,
      sub_self, zero_mul, zero_add, EReal.coe_nonneg]
    positivity
  have h : Active y I := ⟨e,len,bi⟩
  obtain ⟨_,hx,height⟩ := Seed.Localized.exists_shows (d := d) h
  obtain ⟨_,hc,le⟩ := h.coarse hy
  rw [(k l).eq hx l]
  exact (height _ hc).trans (EReal.coe_le_coe_iff.mpr le)

lemma broad_cost {M : ℝ} (hM : 0 ≤ M) (pr : SmallPrimes F M)
    (bi : Bit y) (hy : Moment y D) (l : Lit y I) (br : Broad y I) :
    W.height (Q.q y I) ≤ ↑(target F (202 + M) (arch D) I) := by
  have fd : (1 : ℝ) ≤ F.d := by exact_mod_cast F.d_pos
  refine band_induction (fun I => Lit y I → Broad y I → W.height (Q.q y I) ≤
    ↑(target F (202 + M) (arch D) I)) ?_ ?_ I l.len l br
  · intro I hi len l _
    apply (k.short_cost bi hy l len).trans
    rw [EReal.coe_le_coe_iff, target, mul_sub]
    have f : I.len / F.d ≤ 1 := (div_le_self hi fd).trans (len.trans log_two)
    linarith [I.vol_le, mul_nonneg hM (exp_pos I.hi).le,
      exp_pos I.hi, mul_le_mul_of_nonneg_left f (Band.vol_nonneg hi)]
  intro I J K e len ih l br
  have le := Band.len_mono e.le_left
  have hi := ih (e.lit_left l) (br.shorten e.hi le)
  have hj := k.short_cost bi hy (e.lit_right l) len.le
  obtain ⟨s,hs,sum⟩ := pr _ e.hi
  refine le_trans (saving (k.merge e l) hi hj s (fun w => fee w * (J.volume / F.d)) ?_) ?_
  · intro w hw
    obtain ⟨σ,low⟩ := hs w hw
    obtain ⟨_,h⟩ := br w σ (low.trans le)
    have lj : J.len ≤ log w.q := len.le.trans (log_le_log (by norm_num)
      (by exact_mod_cast w.one_lt_q))
    obtain ⟨u,hu⟩ := k.charge_small e h lj low
    use u
    rw [Standard.wt W σ, mul_div_assoc', one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hu (by positivity)
  · rw [EReal.coe_le_coe_iff, ← Finset.sum_mul]
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right sum
      (div_nonneg (Band.vol_nonneg e.hj) (by positivity))) _)
      (sum_target e len F _ hM)

end

variable [PredictionResults]

lemma unpad_cost (h : Witness w y I b) {q : ℕ} (unit : ‖emb h.split q‖ = 1)
    {z : C → 𝓞 F} (s : Finset (FinPlace F)) (card : s.card = F.d)
    (hs : ∀ v ∈ s, v.q = q ∧ Witness v z I 1)
    {a : ℝ} (height : W.height (Q.q (pad (fun i => q * y i) z) I) ≤ ↑a) :
    W.height (Q.q y I) ≤ ↑(a - log q * I.volume) := by
  have fd : 0 < (F.d : ℝ) := by exact_mod_cast F.d_pos
  have u : ‖emb h.split (q : 𝓞 F)‖ = 1 := by simpa using unit
  have free : W.height ((0 : State W.gen A) ⊗ₑ anchor W.gen C 1) ≤ ↑(0 : ℝ) := by
    simp [height_tens,height_anchor,height_zero]
  have e := (k.pad_rule (h.mul u).lit z).symm
  rw [k.unscale h u] at e
  have bill := saving e height free s (fun _ => 1 / F.d * (log q * I.volume)) (by
    intro v hv
    obtain ⟨vq,hz⟩ := hs v hv
    obtain ⟨r,hr⟩ := k.charge_large y hz
    refine ⟨0 ⊗ₑ r, ?_⟩
    rw [Solar.J_tens, Solar.J_tens, Solar.J_zero_right, Solar.J_zero_right,
      add_sub_cancel_right, Standard.wt W hz.split, ← vq]
    exact mul_le_mul_of_nonneg_left hr (by positivity))
  rwa [height_tens,height_anchor,add_zero,add_zero, Finset.sum_const,card,nsmul_eq_mul,
    ← mul_assoc, mul_one_div_cancel fd.ne',one_mul] at bill

end Installed

private lemma small_plan (F : GField) (I : Band) :
    ∃ (s : Finset (FinPlace F)) (m : FinPlace F → ℕ), ∀ v : FinPlace F,
      log v.q ≤ I.len → v ∈ s ∧ I.len ≤ m v * log v.q := by
  use (FinPlace.finite_q_le ⌈exp I.len⌉₊).toFinset, fun v => ⌈I.len / log v.q⌉₊
  intro v h
  refine ⟨(Set.Finite.mem_toFinset _).mpr ?_, (div_le_iff₀ (clock_pos v)).mp (Nat.le_ceil _)⟩
  have e : (v.q : ℝ) ≤ exp I.len :=
    (log_le_iff_le_exp (by exact_mod_cast (one_pos.trans v.one_lt_q))).mp h
  show v.q ≤ _
  exact_mod_cast e.trans (Nat.le_ceil _)

theorem economic [EchoKit] [PredictionResults] [Narrow]
    {M : ℝ} (hM : 0 ≤ M) (pr : SmallPrimes F M) (lg : LargePrimes F) :
    ∃ K, ∀ (W : WorldF F) [Standard W] [Recognizable W]
      (d : Seed W) [d.Good] [d.Localized], ∃ Q : Query W, Q.Good K := by
  obtain ⟨C,hC,plan⟩ := noise F
  use 202 + M + log (1+C)
  intro W _ _ d _ _
  obtain ⟨Q,k⟩ := d.install
  refine ⟨Q, Seed.queryLaws k, ?_⟩
  rintro A I y D ⟨w,b,h⟩ hd hy
  obtain ⟨s₀,m,sm⟩ := small_plan F I
  obtain ⟨n,f⟩ := eventually_atTop.mp (plan s₀ m D hd)
  obtain ⟨q,s,large,hq,card,hs⟩ := lg (max n (max w.p.val ⌈exp I.len⌉₊))
  obtain ⟨qn,pq,cq⟩ := (show n < q ∧ w.p.val < q ∧ ⌈exp I.len⌉₊ < q from
    by simpa [max_lt_iff] using large)
  obtain ⟨_,z,bit,smz,lgz,bound⟩ := f q qn.le s card.le (fun v hv => (hs v hv).2)
  have len : I.len ≤ log q := by
    apply (le_log_iff_exp_le (by exact_mod_cast hq.pos)).mpr
    exact (Nat.le_ceil _).trans (by exact_mod_cast cq.le)
  have u : ‖emb h.split q‖ = 1 := by
    rw [map_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes w.p.property hq).mpr pq.ne
  have l := ((h.mul (u := q) (by simpa using u)).pad z).lit
  let yp := fun i => q * y i
  have br : Broad (pad yp z) I := by
    intro v σ le
    obtain ⟨hv,cover⟩ := sm v le
    exact ⟨m v,σ,h.len,cover,(smz v hv).add' yp⟩
  have a := k.broad_cost hM pr (bit.add yp) (hy.pad hq.pos hC bound) l br
  refine (k.unpad_cost h u s card ?_ a).trans ?_
  · intro v hv
    obtain ⟨σ,vq⟩ := hs v hv
    exact ⟨vq,σ,h.len,by simpa [vq],lgz v hv⟩
  · rw [target, arch_add, arch_add, EReal.coe_le_coe_iff]
    linarith only [mul_le_mul_of_nonneg_right I.vol_le (log_nonneg (le_add_of_nonneg_right hC))]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
