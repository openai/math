module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Playlist

/-! # Bookkeeping for rich playlists -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Prob Geo P2 SharedCat
open scoped BigOperators

attribute [local instance_reducible] Stage.race

set_option maxHeartbeats 20000

namespace Geo.Game
variable {k : ℕ} (g : Game k)

def tally (b : Fin k) : ℝ := ∑ t, (g.count ⟨b,t⟩ : ℝ)
def block (c : g.Candidate) : Fin k := c.1.1

private lemma sum_lex {I : Type} {α : I → Type} [Fintype I] [∀ i, Fintype (α i)]
    (f : Lex (Σ i, α i) → ℝ) :
    ∑ x, f x = ∑ i, ∑ a, f ⟨i,a⟩ := by
  rw [← Equiv.sum_comp toLex f, Fintype.sum_sigma]
  rfl

lemma sum_block (f : Fin k → ℝ) :
    ∑ c, f (g.block c) = ∑ b, g.tally b * f b := by
  rw [sum_lex,sum_lex]
  simp [block,Bid,tally,Finset.sum_mul]

lemma count_block (b : Fin k) :
    ∑ c, (if g.block c = b then (1:ℝ) else 0) = g.tally b := by
  simpa using g.sum_block (fun x => if x = b then 1 else 0)

lemma candidates :
    (Fintype.card g.Candidate : ℝ) = ∑ b, g.tally b := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using g.sum_block (fun _ => 1)

end Geo.Game

variable {ι : Type} [Fintype ι] {r : Round ι} {s : Stage r}

lemma Round.D_eq_card_axes (r : Round ι) : r.D = Fintype.card (WithBot ι) := by
  change _ = Fintype.card (Option ι)
  simp [D,Nat.card_eq_fintype_card]

variable [LinearOrder ι] {X : Type} [CompleteLattice X]

namespace Geo.Issue

variable (u : Issue s.race X)

def groups (m : u.Field) : WithBot ι → r.Bin := fun i => (u.g i).block (m i)

private lemma sum_groups (f : (WithBot ι → r.Bin) → ℝ) :
    ∑ m : u.Field, f (u.groups m) =
      ∑ b, (∏ i, (u.g i).tally (b i)) * f b := by
  have count b : ∑ m : u.Field, (if u.groups m = b then (1:ℝ) else 0) =
      ∏ i, (u.g i).tally (b i) := by
    simp_rw [← Game.count_block]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_boole]
    simp [groups,funext_iff]
  simp_rw [← count,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] {u}

lemma Active.tag_bound (h : u.Active) (hr : r.Ok) (hs : r.slack ≤ 1/2) :
    s.q * (Fintype.card u.Tag : ℝ) ≤ r.M * (2 * (r.k:ℝ))^r.D * s.advance := by
  obtain ⟨_,_,h⟩ := h
  have cand (i : WithBot ι) :
      (Fintype.card (u.g i).Candidate : ℝ) ≤ 2 * r.k * s.K i := by
    rw [Game.candidates]
    calc
      _ ≤ ∑ _b : Fin s.race.k, 2 * s.K i := Finset.sum_le_sum fun b _ => by
        have hh : (u.g i).tally b - s.K i ≤ r.slack * s.K i :=
          (abs_le.mp ((h.ready i).block_rate b)).2
        nlinarith only [hh,hs,hr.K_pos s i]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [show s.race.k = r.k from rfl]
        ring
  have pool : (Fintype.card u.Field : ℝ) ≤ (2*r.k)^r.D * ∏ i, s.K i := by
    rw [Fintype.card_pi,Nat.cast_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => cand i)) ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,r.D_eq_card_axes]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_mul,Stage.advance]
  rw [← mul_assoc]
  have k : s.q * r.k ≤ s.prize := by
    rw [Stage.prize,mul_comm]
    exact mul_le_mul_of_nonneg_left (hr.q_le_purse s) (by positivity)
  exact le_trans (mul_le_mul k (mul_le_mul_of_nonneg_left pool (by positivity)) (by positivity)
    (hr.prize_pos s).le) (le_of_eq (by ring))

private lemma groups_lb (h : u.Active) (hr : r.Ok) (hs : r.slack ≤ 1/2)
    (f : (WithBot ι → r.Bin) → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ((1-r.slack)^r.D * ∏ i, s.K i) * (𝔼 b, f b) ≤
      r.ε^r.D * ∑ m : u.Field, f (u.groups m) := by
  obtain ⟨_,_,h⟩ := h
  have low (b : WithBot ι → r.Bin) :
      (1-r.slack)^r.D * (∏ i, s.K i) ≤ ∏ i, (u.g i).tally (b i) := by
    have hd : 0 ≤ 1-r.slack := by linarith only [hs]
    rw [r.D_eq_card_axes, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg hd (hr.K_pos s i).le) (fun i _ => ?_)
    have hh : -(r.slack * s.K i) ≤ (u.g i).tally (b i) - s.K i :=
      (abs_le.mp ((h.ready i).block_rate (b i))).1
    linarith only [hh]
  rw [u.sum_groups,Finset.expect_eq_sum_div_card, Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, ← r.D_eq_card_axes,
    div_eq_inv_mul, ← inv_pow, ← one_div (r.k:ℝ), ← Round.ε,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.ε_pos.le _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (low b) (hf b))

private lemma tags_lb (h : u.Active) (hr : r.Ok) (hs : r.slack ≤ 1/2)
    (f : r.Bin → (WithBot ι → r.Bin) → ℝ) (hf : ∀ j b, 0 ≤ f j b) :
    (1-r.slack)^(2*r.D+1) * s.advance * (𝔼 j, 𝔼 b, f j b) ≤
      ∑ t : u.Tag, ((1-r.slack)*r.ε)^r.D * s.net t.2.1 * f t.1 (u.groups t.2.2) := by
  let d := 1-r.slack
  have hd : 0 ≤ d := by unfold d; linarith only [hs]
  let A := d^r.D * ∏ i, s.K i
  let Z := d^r.D * ((d * s.purse) * A)
  have eq : d^(2*r.D+1) * s.advance = Z * Fintype.card r.Bin := by
    rw [Stage.advance,Stage.prize,Fintype.card_fin]
    unfold Z A
    ring
  rw [eq,mul_assoc,Fintype.card_mul_expect,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Fintype.sum_prod_type,← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  let S := ∑ m : u.Field, f j (u.groups m)
  calc
    _ = d^r.D * ((d * s.purse) * (A * (𝔼 b, f j b))) := by unfold Z; ring
    _ ≤ d^r.D * ((∑ c, s.net c) * (r.ε^r.D * S)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd _)
      refine mul_le_mul (s.sum_net hr) (groups_lb h hr hs (f j) (hf j)) ?_
        (Finset.sum_nonneg (fun _ _ => s.net_nonneg _))
      exact mul_nonneg
        (mul_nonneg (pow_nonneg hd _) (Finset.prod_nonneg (fun i _ => (hr.K_pos s i).le)))
        (Finset.expect_nonneg (fun b _ => hf j b))
    _ = (d*r.ε)^r.D * (∑ c, s.net c) * S := by rw [mul_pow]; ring

end Geo.Issue

namespace Prob.Playlist

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] {u : Issue s.race X}
  {n : ℕ} {L : Type} [Fintype L] {p : Playlist u n L}

lemma Rich.lower (hp : p.Rich) (h : u.Active) (hr : r.Ok) (hs : r.slack ≤ 1/2)
    (f : r.Bin → (WithBot ι → r.Bin) → ℝ) (hf : ∀ j b, 0 ≤ f j b) :
    (1-r.slack)^(2*r.D+1) * s.advance * (𝔼 j, 𝔼 b, f j b) ≤
      ∑ l, p.price l * f (p.queue l).bin (u.groups (p.queue l).won) := by
  classical
  refine (Issue.tags_lb h hr hs f hf).trans ?_
  rw [← Finset.sum_fiberwise _ (fun l => (p.queue l).tag)
    (fun l => p.price l * f (p.queue l).bin (u.groups (p.queue l).won))]
  refine Finset.sum_le_sum fun t _ => ?_
  refine (mul_le_mul_of_nonneg_right (hp t) (hf _ _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [← (Finset.mem_filter.mp hl).2]

private lemma ration {A : Type} [Fintype A] [Nonempty A]
    {price : L → ℝ} {B : ℝ} (hp : ∀ l, 0 ≤ price l) (hb : 0 < B)
    (group : L → A)
    (enough : ∀ f : A → ℝ, (∀ a, 0 ≤ f a) → B * (𝔼 a, f a) ≤ ∑ l, price l * f (group l)) :
    ∃ w : L → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, B * w l ≤ price l) ∧
      ∀ f : A → ℝ, ∑ l, w l * f (group l) = 𝔼 a, f a := by
  classical
  let bank a := (∑ l with group l = a, price l) * Fintype.card A
  have cp : (0:ℝ) < Fintype.card A := by positivity
  have low a : B ≤ bank a := by
    have h := enough (fun x => if x = a then 1 else 0) (by intro; split <;> norm_num)
    rw [Finset.expect_eq_sum_div_card,Finset.card_univ,mul_div_assoc',div_le_iff₀ cp] at h
    simpa [bank,Finset.sum_filter] using h
  have pos a : 0 < bank a := hb.trans_le (low a)
  refine ⟨fun l => price l / bank (group l), fun l => div_nonneg (hp _) (pos _).le,
    fun l => ?_, fun f => ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (pos _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (low _) (hp _)
  · rw [← Finset.sum_fiberwise _ group, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ l with group l = a, price l / bank a * f a
    · exact Finset.sum_congr rfl fun l hl => by simp only [(Finset.mem_filter.mp hl).2]
    · rw [← Finset.sum_mul, ← Finset.sum_div]
      have := pos a
      field_simp
      unfold bank
      ring

/-- Success submass of known size, normalized to a probability.
Bin and block tuple uniform, affordable prices. With the right
choice of seed we have the desired average Q bound for the test. -/
lemma Rich.balance [NeZero n] (hp : p.Rich) (h : u.Active) (hr : r.Ok) (hs : r.slack ≤ 1/2)
    {z : Score X} {credit : r.Bin → (WithBot ι → r.Bin) → ℝ} (hc : u.Credit z credit) :
    ∃ (w : L → ℝ) (e : u.Seed),
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      (∀ l, (1-r.slack)^(2*r.D+1) * s.advance * w l ≤ p.price l) ∧
      (∀ f : r.Bin → (WithBot ι → r.Bin) → ℝ,
        ∑ l, w l * f (p.queue l).bin (u.groups (p.queue l).won) = 𝔼 j, 𝔼 b, f j b) ∧
      ∑ l, w l * (p.queue l).Q e z ≤ 𝔼 j, 𝔼 b, credit j b := by
  have pos : 0 < (1-r.slack)^(2*r.D+1) * s.advance :=
    mul_pos (pow_pos (by linarith only [hs]) _) (hr.advance_pos s)
  obtain ⟨w,nn,cost,law⟩ := ration p.nonneg pos
    (fun l => ((p.queue l).bin, u.groups (p.queue l).won)) (fun f hf => by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      exact hp.lower h hr hs (fun j b => f (j,b)) (fun _ _ => hf _))
  have flat (f : r.Bin → (WithBot ι → r.Bin) → ℝ) :
      ∑ l, w l * f (p.queue l).bin (u.groups (p.queue l).won) = 𝔼 j, 𝔼 b, f j b := by
    rw [← Finset.expect_product',Finset.univ_product_univ]
    exact law (fun i => f i.1 i.2)
  have avg : (𝔼 e, ∑ l, w l * (p.queue l).Q e z) ≤ 𝔼 j, 𝔼 b, credit j b := by
    rw [← flat,Finset.expect_sum_comm]
    simp only [← Finset.mul_expect]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((p.queue l).Q_credit hc) (nn l)
  obtain ⟨e,_,he⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty avg
  refine ⟨w,e,nn,?_,cost,flat,he⟩
  simpa only [mul_one,Fintype.expect_const] using law (fun _ => 1)

end Prob.Playlist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
