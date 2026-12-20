module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Play
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Budget
import OAI.NumberTheory.HeckeWeil.Money

/-! Averaging transcript budget to derive finite search bound from a book. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

variable {g n k : ℕ} {j : Scale g}

variable [FlagTheory.{1}] {L R : Type 1} [RankLat L] [RankLat R]

namespace Stage
variable (S : Stage L R n k j) (B : Book L g n k)
  {a : Assign n k j}

/-- Mean tax given bin and blocks. -/
def mean (w : Bin n × Blocks g k) : ℝ :=
  𝔼 σ, tax n j S.rent (B.central (Frame.canonical w.1 w.2 σ))

lemma mean_nonneg (ok : B.Ok j S.f) (w) : 0 ≤ S.mean B w :=
  Finset.expect_nonneg (fun _ _ =>
    S.pays.tax_nonneg S.pos (ok.valid (S.env.valid _ _ _)))

lemma earn_perm (u : Log a) (l : Labels n k j) :
    𝔼 σ, (u.leaf (l.perm σ) B).earn j S.rent = S.mean B u.1.1 := by
  unfold Leaf.earn
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Fintype.expect_const _)
  intro x _
  exact S.env.relabel (u.valid l x) (fun r => tax n j S.rent (B.central r))

lemma charge_leaf (u : Log a) (l : Labels n k j) :
    (u.leaf l B).charge S.price = u.1.prob a B u.time * fee g k S.price := rfl

lemma log_budget (ok : B.Ok j S.f) (cap : a.Cap B) :
    ∑ u : Log a,
      u.1.prob a B u.time * fee g k S.price * (S.mean B u.1.1 - η k)
    ≤ S.value + η k * S.W := by
  obtain ⟨l⟩ := S.env.labels
  have h := Finset.expect_le Finset.univ_nonempty fun σ _ =>
    S.budget (r := fun u : Log a => u.leaf (l.perm σ) B)
      (ok.tree a (l.perm σ)) (fun u => u.good _ ok cap)
  rw [Finset.expect_sum_comm] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro u _
  simp only [S.charge_leaf B, ← Finset.mul_expect, Finset.expect_sub_distrib, S.earn_perm B,
    Fintype.expect_const]

lemma select_budget (ok : B.Ok j S.f) :
    ∑ s : Select n k j, fee g k S.price * ((1 - η k) * S.mean B s.1 - η k)
      ≤ S.value + η k * S.W := by
  obtain ⟨a, cap⟩ := ok.assign S.env
  refine le_trans ?_ (S.log_budget B ok cap)
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := s.total_prob a B ok cap S.env
  dsimp only [Log.time]
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ (fee ..), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.env.fee_nonneg S.price_nonneg)
  rw [mul_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h.1 (S.mean_nonneg B ok _))
    (mul_le_of_le_one_left S.env.ηpos.le h.2)

/-- Selection weight. -/
def paid : ℝ := Fintype.card (Select n k j) * fee g k S.price

lemma mean_expect : 𝔼 s : Select n k j, S.mean B s.1 = B.yield j S.rent := by
  have : ∀ i, NeZero (pop n k j i) := fun i => ⟨(S.env.pop_pos i).ne'⟩
  unfold Select Book.yield Draw
  rw [← Finset.univ_product_univ, Finset.expect_product]
  conv => rhs; rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun w _ => Fintype.expect_const (S.mean B w)

lemma paid_budget (ok : B.Ok j S.f) :
    S.paid * ((1 - η k) * B.yield j S.rent - η k) ≤ S.value + η k * S.W := by
  have h := S.select_budget B ok
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.card_mul_expect, S.mean_expect, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  exact le_trans (by unfold paid; exact le_of_eq (by ring)) h

lemma paid_eq :
    S.paid = (1 - δ k 0.9) ^ (g + 1) * ((1 - η k) * (n * S.price *
      ∏ i, (pop n k j i : ℝ))) := by
  unfold paid Select Bin Blocks OAI.NumberTheory.BSD.RADCOM.Find.Axis fee
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  have e : (1 - δ k 0.9) = k * pay k := by
    unfold pay η
    have := S.env.kpos
    field_simp
  rw [e, mul_pow]
  ring

lemma paid_nonneg : 0 ≤ S.paid :=
  mul_nonneg (by positivity) (S.env.fee_nonneg S.price_nonneg)

lemma paid_le : S.paid ≤ S.W := by
  rw [paid_eq]
  apply (mul_le_of_le_one_left _ (pow_le_one₀ (by money only [S.env.big])
    (by money only [S.env.big]))).trans
  · apply (mul_le_of_le_one_left _ (sub_le_self _ S.env.ηpos.le)).trans
    · exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => S.env.pop_hi i))
        (mul_nonneg (by positivity) S.price_nonneg)
    · have := S.price_nonneg; positivity
  · have := S.price_nonneg
    have := sub_nonneg.mpr S.env.ηlt.le
    positivity

lemma paid_ge : (1 - δ k 0.5) * S.W ≤ S.paid * (1 - η k) := by
  rw [paid_eq]
  let x := 1 - δ k 0.6
  have nn : 0 ≤ x := by money only [S.env.big]
  have np := mul_nonneg (show (0:ℝ) ≤ n by positivity) S.price_nonneg
  have u : x ≤ 1 - δ k 0.9 := by money only [S.env.big]
  have v : x ≤ 1 - η k := by money only [S.env.big]
  calc
    _ ≤ x ^ (g + 1 + (g + 1) + 2) * S.W := by
      apply mul_le_mul_of_nonneg_right _ S.W_nonneg
      unfold x
      rw [sub_eq_add_neg 1 (δ k 0.6)]
      apply le_trans _ (one_add_mul_le_pow (by money only [S.env.big]) _)
      money only [S.env.big, S.env.axes]
    _ = x ^ (g + 1) * (x * (n * S.price * ∏ i, (x * K n j i))) * x := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      unfold W weight OAI.NumberTheory.BSD.RADCOM.Find.Axis
      rw [Fintype.card_fin]
      ring
    _ ≤ _ := by
      have nn' i := mul_nonneg nn (K_pos S.pos j i).le
      have := Finset.prod_nonneg (s := Finset.univ) (fun i _ => nn' i)
      have := nn.trans u
      have := nn.trans v
      gcongr
      · exact fun i _ => nn' i
      · exact S.env.pop_lo _

/-- A high-yield book suffices. -/
lemma return_of_yield (ok : B.Ok j S.f)
    (high : S.root - δ k 0.1 ≤ B.yield j S.rent) :
    S.W * (S.root - δ k 0.05) ≤ S.value := by
  have slack : δ k 0.5 * S.root + δ k 0.1 + 2 * η k ≤ δ k 0.05 := by
    money only [S.env.big, S.root_le.trans S.width]
  have d : 0 ≤ δ k 0.1 := by money only [S.env.big]
  have p : 0 ≤ S.paid * (1 - η k) :=
    mul_nonneg S.paid_nonneg (sub_nonneg.mpr S.env.ηlt.le)
  have le : S.paid * (1 - η k) ≤ S.W :=
    (mul_le_of_le_one_right S.paid_nonneg (sub_le_self _ S.env.ηpos.le)).trans S.paid_le
  have := S.root_nonneg
  have := S.env.ηpos
  have := S.W_nonneg
  linear_combination S.paid_budget B ok + (S.paid * (1 - η k)) * high +
    S.root * S.paid_ge + δ k 0.1 * le + η k * S.paid_le + S.W * slack

def Funded : Prop :=
  ∃ B : Book L g n k, B.Ok j S.f ∧ S.root - δ k 0.1 ≤ B.yield j S.rent

end Stage

open Real Filter

/-- Remaining goal: construct high-yield books, along ordered scale choices.
Stage can be arbitrary with prescribed atlas and rent depending only on n. -/
def HighYield : Prop :=
  ∀ {g k : ℕ}, Fine g k →
    ∀ {L R : ℕ → Type 1} [∀ n, RankLat (L n)] [∀ n, RankLat (R n)]
      (A : ∀ n, Atlas g n (L n)) (rent : ∀ n, L n → ℝ),
      ∀ᶠ i in searches g, ∀ S : Stage (L i.2) (R i.2) i.2 k i.1,
        S.A = A i.2 → S.rent = rent i.2 → S.Funded

lemma statement_of_yield (books : HighYield) : Statement := by
  intro g L R _ _ A G z price P setup f₁ f₂ a t b ha hb h₁ h₂ ε hε
  obtain ⟨k,fine,z_le,lo,hi,err⟩ :
      ∃ k, Fine g k ∧ |z| ≤ log k ∧ -log k ≤ a ∧ b ≤ log k ∧ δ k 0.05 ≤ ε := by
    have up : Tendsto (fun k : ℕ => log k) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have down : Tendsto (fun k => δ k 0.05) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.05)).comp tendsto_natCast_atTop_atTop
    apply Eventually.exists (f := atTop)
    filter_upwards [fine_eventually g, up.eventually (eventually_ge_atTop |z|),
      up.eventually (eventually_ge_atTop (-a)), up.eventually (eventually_ge_atTop b),
      down.eventually (ge_mem_nhds hε)] with k f p q r s
    exact ⟨f, p, neg_le.mp q, r, s⟩
  have ev : ∀ᶠ i in searches g, EnvJ i.2 k i.1 := eventually_findUF_of_forall fine.eventually
  filter_upwards [setup, h₁, h₂, ev,
    books fine (R := R) A (fun n => saving (f₁ n ⊔ f₂ n) b)]
    with i targets cap₁ cap₂ env funded
  obtain ⟨f, input⟩ := targets
  let S : Stage (L i.2) (R i.2) i.2 k i.1 :=
    ⟨A i.2, G i.2, z, price i, P i, f, input, f₁ i.2, f₂ i.2,
     a, t, b, ha, hb, cap₁, cap₂, env, z_le, lo, hi⟩
  obtain ⟨B,ok,high⟩ := funded S rfl rfl
  refine le_trans ?_ (S.return_of_yield B ok high)
  rw [S.root_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl err) S.W_nonneg

end OAI.NumberTheory.BSD.RADCOM.Find.Search
