module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Filling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Assembling a patch for one horizontal test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

def panel (I : Window) := gap I (constant 0) (constant 1)

variable {P D δ : ℝ} {N k B : ℕ}

private lemma drop_flat (I : Window) {l u : ℝ} (hle : l ≤ u) :
    Patch (gap I (constant l) (constant u)) 0 0 (I.len*(u-l)) :=
  Patch.drop I _ _ _ (sub_nonneg.mpr hle) (fun _ _ => ⟨hle,le_rfl⟩)

private lemma tile (hd : 0 < δ) (hd' : δ ≤ 1/2) (hD : 1 ≤ D)
    (hN : 2^40 * D^2 ≤ δ * N)
    (hk : contraction^k ≤ δ)
    (hk' : 128^k ≤ δ*D)
    (bp : 0 < B)
    (hb : k * (32*D) ≤ B*δ)
    (I : Window) :
    Patch (panel I) (B*cost N k) (2*I.len) (6*δ) := by
  rcases le_total I.len δ with it|it
  · have cp : 0 ≤ cost N k := le_trans zero_le_one (cost_lb ..)
    refine (drop_flat I zero_le_one).mono (by positivity)
      (mul_nonneg (by norm_num) I.len_nn) ?_
    linarith
  let W := (1-2*δ)/B
  have hw : 0 ≤ W := div_nonneg (by linarith) (by positivity)
  have hw' : (B:ℝ)*W = 1-2*δ := by unfold W; field
  have border : k*(32*D*W) ≤ δ := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hb hw).trans
    nlinarith [sq_nonneg δ, congrArg (fun x => x*δ) hw']
  let p (i : ℕ) := constant (δ + i*W)
  have pc (i) (hi : i < B) :
      Paid (cost N k) (rate δ k) (I.len*W) (gap I (p i) (p (i+1))) := by
    have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hw
    rw [hw'] at hi'
    rw [show I.len*W = area I (p i) (p (i+1)) by
      simp only [p,area,constant_apply,Nat.cast_add,Nat.cast_one]
      ring]
    refine fill hd hD hN hw (hk'.trans (by gcongr)) ?_ ?_
    · intro z _
      simp only [p,constant_apply]
      constructor
      · exact border.trans (le_add_of_nonneg_right (by positivity))
      · linarith only [hi',border]
    · intro z _
      simp only [p,constant_apply,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith only [hw]
  have t := Paid.sum pc
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul,mul_left_comm (B:ℝ) I.len, hw'] at t
  simp only [gap] at t
  rw [Finset.sum_range_sub (fun i => curtain I (p i))] at t
  have low := drop_flat I hd.le
  have high := drop_flat I (show 1-δ ≤ 1 by linarith)
  apply ((low.add t.patch).add high).transfer
  · rw [show p B = constant (1-δ) by unfold p; rw [hw']; congr 1; ring,
        show p 0 = constant δ by simp [p]]
    unfold panel gap
    abel
  · simp
  · linarith only [mul_nonneg I.len_nn hd.le]
  · have mid : I.len * (1-2*δ)*rate δ k ≤ 4*δ := by
      have := pow_pos contraction_pos k
      rw [rate]
      apply (mul_le_of_le_one_left (by positivity) _).trans (by linarith)
      nlinarith [I.len_nn,I.len_le]
    linarith only [mid,mul_le_mul_of_nonneg_right I.len_le hd.le]

private lemma whole_panel : Patch (panel whole) 1 1 0 := by
  have s : Spray whole 1 (fun _ => constant 0) 1 0 :=
    ⟨zero_le_one, by simp, le_rfl, fun _ hz h => False.elim (h hz)⟩
  have : constant 0 + constant 1 = constant 1 := by ext; simp
  simpa [panel,this,whole,Window.len_all] using Patch.place s

private lemma complement {Q : ℝ} (f : ∀ I : Window, Patch (panel I) Q (2*I.len) (6*δ))
    (I : Window) (hi : 0 < I.len) :
    Patch (panel I) (1+2*Q) (1/I.len^2) (12*δ) := by
  let L : Window := ⟨0,I.a,le_rfl,I.left,I.order.trans I.right⟩
  let R : Window := ⟨I.b,1,I.left.trans I.order,I.right,le_rfl⟩
  have s : Split whole L I R := ⟨rfl,rfl,rfl,rfl⟩
  apply ((whole_panel.add (f L).neg).add (f R).neg).transfer
  · unfold panel
    rw [← s.gap_add]
    abel
  · linarith only
  · have : L.len + R.len = 1 - I.len := by simp [L,R,Window.len]; ring
    rw [le_div_iff₀ (by positivity)]
    rw [add_assoc, ← mul_add, this]
    linarith only [mul_nonneg (sq_nonneg (1-I.len)) (show 0 ≤ 2*I.len+1 by linarith)]
  · linarith only

def tiny (P : ℝ) := (P^12)⁻¹

private lemma rounds :
    ∃ c : ℕ, ∀ P : ℝ, 2 ≤ P → ∃ k : ℕ,
      contraction^k ≤ tiny P ∧ (128:ℝ)^k ≤ P^c := by
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/128) contraction_lt
  refine ⟨13*b, fun P hP => ?_⟩
  have hp : 0 < P := by linarith
  have ex := exists_pow_lt_of_lt_one (by unfold tiny; positivity : 0 < tiny P) contraction_lt
  let k := Nat.find ex
  refine ⟨k,(Nat.find_spec ex).le,?_⟩
  have low : (P^13)⁻¹ ≤ contraction^k := by
    rcases eq_or_ne k 0 with h|h
    · rw [h,pow_zero]
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (by linarith)
    have key : tiny P ≤ contraction^(k-1) := le_of_not_gt
      (Nat.find_min ex (show k-1 < k by omega))
    have cp : P⁻¹ ≤ contraction := (inv_le_inv₀ hp (by norm_num : (0:ℝ)<2)).mpr hP |>.trans
      (by norm_num [contraction,σ])
    rw [← show k-1+1=k by omega]
    rw [show 13=12+1 from rfl, pow_succ, mul_inv, pow_succ contraction]
    exact mul_le_mul key cp (by positivity) (pow_nonneg contraction_pos.le _)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mp
  rw [pow_mul, ← inv_pow, ← inv_pow (128:ℝ)]
  apply (pow_le_pow_left₀ (by positivity) low _).trans
  rw [pow_right_comm, ← one_div]
  exact pow_le_pow_left₀ (pow_nonneg contraction_pos.le _) hb.le _

open Real Fan

private lemma log_cost (N k : ℕ) :
    log (cost N k) ≤ k * (12+4*N) := by
  have : (0:ℝ) < size N := by exact_mod_cast size_pos N
  rw [cost,log_pow, log_mul (by norm_num) this.ne',size,depth,Nat.cast_pow,log_pow]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private lemma budget {N k : ℕ} {S : ℝ} (s : 100 ≤ S) (kk : (k:ℝ) ≤ S)
    (hp : 0 < N) (n : N ≤ S^4+1) :
    1 + 2*((N:ℝ) * cost N k) ≤ exp (S^6) := by
  have np : (0:ℝ) < N := by positivity
  have cp := cost_lb N k
  have c0 : 0 < cost N k := zero_lt_one.trans_le cp
  have : (1:ℝ) ≤ N * cost N k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp) cp
  apply le_trans (b := 3*(N*cost N k)) (by linarith)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
    log_mul np.ne' c0.ne']
  have s4 := one_le_pow₀ (n:=4) (by linarith : 1 ≤ S)
  have l : log 3 + log N ≤ 4*S^4 := by
    linarith only [log_le_sub_one_of_pos np, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      n,s4]
  have m : log (cost N k) ≤ S*(20*S^4) :=
    (log_cost N k).trans (mul_le_mul kk (by linarith) (by positivity) (by linarith))
  linarith only [l,m,mul_le_mul_of_nonneg_right (show 4+20*S ≤ S^2 by nlinarith)
    (show 0 ≤ S^4 by positivity)]

theorem one_test :
    ∃ C : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ I : Window, 0 < I.len →
      Patch (panel I) (exp (P^C)) (1/I.len^2) (12*tiny P) := by
  obtain ⟨c,r⟩ := rounds
  refine ⟨(c+40)*6, fun P hp I hi => ?_⟩
  obtain ⟨k,hk,kb⟩ := r P hp
  have po : 1 ≤ P := by linarith
  have pp : 0 < P := by linarith
  let S := P^(c+40)
  have s40 : 2^40 ≤ S :=
    (pow_le_pow_left₀ (by norm_num) hp 40).trans (pow_le_pow_right₀ po (by omega))
  have s100 : 100 ≤ S := (by norm_num : (100:ℝ) ≤ 2^40).trans s40
  have sp : 0 < S := by linarith only [s100]
  have sk : (k:ℝ) ≤ S := by
    calc
      _ ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ 128^k := by gcongr; norm_num
      _ ≤ S := kb.trans (pow_le_pow_right₀ po (by omega))
  have dt : 0 < tiny P := by unfold tiny; positivity
  have dl : tiny P ≤ 1/2 := by
    rw [tiny,one_div]
    exact inv_anti₀ (by norm_num)
      (hp.trans (by simpa using pow_le_pow_right₀ po (by decide : 1 ≤ 12)))
  have start : (128:ℝ)^k ≤ tiny P*S := by
    rw [tiny, le_inv_mul_iff₀ (by positivity : 0 < P^12)]
    apply (mul_le_mul_of_nonneg_left kb (by positivity : 0 ≤ P^12)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ po (by omega)
  let N := ⌈S^4⌉₊
  have np : 0 < N := by unfold N; positivity
  have n3 : S^3 ≤ tiny P*N :=
    calc
      _ ≤ S^3 * (tiny P*S) :=
        le_mul_of_one_le_right (by positivity) ((one_le_pow₀ (by norm_num)).trans start)
      _ = tiny P*S^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) dt.le
  have hn : 2^40 * S^2 ≤ tiny P*N :=
    (show _ ≤ S^3 by linarith only [mul_le_mul_of_nonneg_right s40 (sq_nonneg S)]).trans n3
  have hb : k*(32*S) ≤ N*tiny P := by
    rw [mul_comm _ (tiny P)]
    apply le_trans _ n3
    calc
      _ ≤ S*(S*S) := by gcongr; linarith only [s100]
      _ = _ := by ring
  exact (complement (tile dt dl (by linarith only [s100]) hn hk start np hb) I hi).mono
    (by rw [pow_mul]; exact budget s100 sk np (Nat.ceil_lt_add_one (by positivity)).le)
    le_rfl le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
