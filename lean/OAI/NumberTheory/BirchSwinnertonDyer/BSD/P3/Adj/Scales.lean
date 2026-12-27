module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Impulse

/-!
# Scales for grid recovery
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

open Real

/-- A common duration, covers both stamp windows (including propagation),
and ensures enough funding depth. -/
def cover (B : ℝ) (s : ℝ≥0) : ℝ := 4*B*exp B * (1+s)

variable {B : ℝ}

lemma cover_depth (hb : 1 ≤ B) (s : ℝ≥0) : 4*B*exp B ≤ cover B s := by
  unfold cover
  have : 0 < B := by linarith
  rw [mul_add,mul_one]; exact le_add_of_nonneg_right (by positivity)

lemma cover_pair (hb : 1 ≤ B) (s : ℝ≥0) :
    exp B * (s + 2*B) ≤ cover B s := by
  rw [cover,mul_right_comm, mul_comm _ (exp B)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  nlinarith [s.coe_nonneg]

lemma cover_single (hb : 1 ≤ B) (s : ℝ≥0) : s ≤ cover B s :=
  le_trans (by nlinarith [s.coe_nonneg,one_le_exp (show 0 ≤ B by linarith)])
    (cover_pair hb s)

lemma one_le_cover (hb : 1 ≤ B) (s : ℝ≥0) : 1 ≤ cover B s :=
  le_trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by linarith)))
    (cover_depth hb s)

variable (p : Nat.Primes)

/-- Scale surcharge per tile in the diagonal count J. -/
def toll (B : ℝ) : ℕ := ⌊4 * (1 + exp B) * exp B⌋₊ + 1

lemma toll_pos (B : ℝ) : 0 < toll B := Nat.succ_pos _

lemma toll_funding {d : ℝ} (hd : 0 < d) (h : 4 * B * exp B ≤ d)
    {m : ℕ} (hm : 0 < m) :
    Funding B d (m * (4*d)) (toll B * m) := by
  refine ⟨h, le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm), ?_⟩
  rw [Nat.cast_mul, ← mul_div_assoc, lt_div_iff₀ (exp_pos _)]
  have ht : 4 * (1 + exp B) * exp B < toll B := by
    simpa [toll] using Nat.lt_floor_add_one (4 * (1 + exp B) * exp B)
  exact (lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right ht (by positivity)) hd))

/-- Grid size in each dimension. Linear in p^|i|. -/
def count (B : ℝ) (i : ℤ) : ℕ := 128 * toll B * p.val ^ (i.natAbs + 1)

lemma count_pos (B : ℝ) (i : ℤ) : 0 < count p B i := by
  have := toll_pos B; have := p.prop.pos
  unfold count; positivity

/-- Constant for exponential decay. -/
def rate (B : ℝ) (i : ℤ) : ℝ :=
  max 2 (4 * B * exp B * (p.val : ℝ) ^ (i.natAbs + 2) * count p B i / log 2)

lemma rate_ge (B : ℝ) (i : ℤ) : 2 ≤ rate p B i := le_max_left ..

/-- Plan at the first usable scale. -/
structure JumpPlan (B : ℝ) (i : ℤ) (s : ℝ≥0) extends Plan B (count p B i) where
  l : ℤ
  runway_x : Runway p (cover B s) (l-i) d width (2 * count p B i)
  runway_y : Runway p (cover B s) l d width (2 * count p B i)
  bound : (p.val : ℝ)^l * count p B i ≤ log 2 * (rate p B i * (1 + s))

lemma JumpPlan.exists (hb : 1 ≤ B) (i : ℤ) (s : ℝ≥0) : Nonempty (JumpPlan p B i s) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp' : 0 < (p.val : ℝ) := by linarith
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (one_le_cover hb s) hp
  let d := (p.val : ℝ) ^ (n+1)
  have hd : 0 < d := by unfold d; positivity
  let k := count p B i
  have hk : 0 < k := count_pos ..
  let m := k * p.val ^ (i.natAbs+1)
  have hm : 0 < m := Nat.mul_pos hk (pow_pos p.prop.pos _)
  let w := m * (4 * (p.val : ℚ) ^ (n+1))
  have hw : (w : ℝ) = m * (4*d) := by unfold w d; push_cast; rfl
  have upper (j : ℤ) (hj : j ≤ n+1 + (i.natAbs+1)) :
      (p.val : ℝ)^j ≤ d * (p.val : ℝ)^(i.natAbs+1) := by
    apply (zpow_le_zpow_right₀ hp.le hj).trans
    rw [zpow_add₀ hp'.ne']
    simp only [d,zpow_add₀ hp'.ne',zpow_one,zpow_natCast,pow_succ,le_refl]
  have runway (j : ℤ) (hj : n+1+1 ≤ j) (hj' : j ≤ n+1+(i.natAbs+1)) :
      Runway p (cover B s) j d w (2*k) := by
    refine ⟨hd,hi.le, (le_div_iff₀ hp').mpr ?_,?_⟩
    · apply le_trans _ (zpow_le_zpow_right₀ hp.le hj)
      simp [d, zpow_add₀ hp'.ne',pow_succ]
    · have bound : ↑(2*k) * (p.val : ℝ)^j ≤ 2 * m * d := by
        apply (mul_le_mul_of_nonneg_left (upper j hj') (Nat.cast_nonneg _)).trans
        apply le_of_eq; unfold m; push_cast; ring
      rw [hw]
      nlinarith [show 1 ≤ (m : ℝ) by exact_mod_cast hm]
  let l : ℤ := n+1 + (i.toNat+1)
  refine ⟨⟨⟨d,w,m,toll B * m,hd,hm,hk,hw.symm,?_,?_⟩,l,
    runway _ (by unfold l; omega) (by unfold l; omega),
    runway _ (by unfold l; omega) (by unfold l; omega),?_⟩⟩
  · rw [hw]; exact toll_funding hd ((cover_depth hb s).trans hi.le) hm
  · apply le_of_eq; unfold m k count; push_cast; ring
  · have pos : 0 < log 2 := log_pos (by norm_num)
    have hrate : 4*B*exp B * (p.val : ℝ)^(i.natAbs+2)*k ≤ log 2 * rate p B i :=
      (div_le_iff₀' pos).mp (le_max_right ..)
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hrate (by positivity))
    apply (mul_le_mul_of_nonneg_right (upper l (by unfold l; omega)) (Nat.cast_nonneg _)).trans
    unfold d; rw [pow_succ]
    apply le_trans (b := cover B s * p.val * (p.val : ℝ)^(i.natAbs+1)*k)
    · gcongr
    · apply le_of_eq; unfold cover; ring

def decay (B : ℝ) (i : ℤ) (s : ℝ≥0) (j : ℤ) : ℝ :=
  rate p B i * exp (-((p.val : ℝ)^j) / (rate p B i * (1 + s)))

variable {p} {i : ℤ} {s : ℝ≥0}

namespace JumpPlan
variable (pl : JumpPlan p B i s)

private lemma gains (j : ℤ) (n : ℕ)
    (h : (p.val : ℝ)^j ≤ (p.val : ℝ)^pl.l * count p B i * (n + 1)) :
    (1/2 : ℝ)^n ≤ decay p B i s j := by
  have pos : 0 < rate p B i := lt_of_lt_of_le (by norm_num) (rate_ge ..)
  have h' := h.trans (mul_le_mul_of_nonneg_right pl.bound (by positivity))
  unfold decay
  rw [show (1/2 : ℝ) = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div],
    ← exp_nat_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate_ge ..) (exp_pos _).le)
  conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_add,exp_le_exp, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

lemma shallow {j} (h : j ≤ pl.l) : 1 ≤ decay p B i s j := by
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [← pow_zero (1/2 : ℝ)]
  apply pl.gains
  simp only [Nat.cast_zero,zero_add,mul_one]
  exact (zpow_le_zpow_right₀ hp h).trans (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast pl.k_pos))

lemma deep (n : ℕ) : (1/2 : ℝ)^(p.val^n / count p B i) ≤ decay p B i s (pl.l+n) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  apply pl.gains
  rw [zpow_add₀ hp.ne', zpow_natCast,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : p.val^n ≤ count p B i * (p.val^n / count p B i + 1) := by
    apply le_of_lt
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul pl.k_pos]
    omega
  exact_mod_cast this

end JumpPlan

variable (p)
open Filter Topology

lemma tendsto_decay (B : ℝ) (i : ℤ) (s : ℝ≥0) :
    Tendsto (decay p B i s) atTop (𝓝 0) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have : 0 < rate p B i := lt_of_lt_of_le (by norm_num) (rate_ge ..)
  rw [← mul_zero (rate p B i)]
  refine tendsto_const_nhds.mul (tendsto_exp_atBot.comp ?_)
  have hz : Tendsto (fun j : ℤ => (p.val : ℝ)^j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b hp
    filter_upwards [eventually_ge_atTop (n : ℤ)] with j hj
    exact hn.le.trans (by simpa using zpow_le_zpow_right₀ hp.le hj)
  exact (tendsto_neg_atTop_atBot.comp hz).atBot_div_const (by positivity)

variable {p} {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}
variable {L H : WindowActions p (End V)} {F : Profile} {e : End V}

/-- Grid contraction as an exponential rate uniform in window length. -/
lemma Pressure.decays (P : Pressure L H F B e) (pl : JumpPlan p B i s)
    (δ : ℤ → End V)
    (power : ∀ n : ℕ, δ (pl.l+n) = δ pl.l ^ (p.val^n))
    (hd : Inert L H (δ pl.l))
    (comm : Commute e (δ pl.l))
    {G : Grid (count p B i) (δ pl.l)}
    (hx : ∀ t, Inert L H (G.x t)) (hy : ∀ t, Inert L H (G.y t))
    (rows : ∀ t, ∃ u : Pair F,
      Fires L e (cover B s) (pl.l-i) u.a (G.x t) ∧
      Fires H e (cover B s) pl.l u.b (G.y t))
    (j : ℤ) :
    rk (End.coeHom (δ j * e)) ≤ decay p B i s j * rk (End.coeHom e) := by
  rcases le_total j pl.l with hj | hj
  · apply le_trans _ (le_mul_of_one_le_left (rk_nonneg _) (pl.shallow hj))
    exact rk_comp_le_left ..
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = pl.l+n := ⟨(j-pl.l).toNat, by omega⟩
  choose u fx fy using rows
  rw [power]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pl.deep n) (rk_nonneg _))
  exact P.contraction pl.toPlan hd comm (fun o ho =>
    impulses_of_fires P.joint P.inert (by rw [ho]; exact pl.runway_x)
      (by rw [ho]; exact pl.runway_y) hx hy fx fy) _

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
