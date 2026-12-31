module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane.LaneBills
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLimit

/-!
# Positive interpolation in a lane by successive residual correction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Lane

open Filter
open scoped Topology

local notation "w" => cone (1/4)

def Holds (f : ℝ → ℝ) (r : ℕ → ℝ) := ∀ j, JetBound w j f (r j)
def Here (E : Set ℝ) (c : ℕ → ℝ) (q : ℝ → ℝ) :=
  0 ≤ q ∧ (∀ x, q x ≠ 0 → x ∈ E) ∧ ∀ j, JetBound (cone 4) j q (c j)

def Steps (X E : Set ℝ) (A : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ n r, Good r → ∃ d : ℝ → ℂ, (∀ t ∈ X, t ≠ 0 → d t = 0) ∧
    ∀ f, Holds f r → ∃ q g, Here E (cost A n r) q ∧ Holds g (carry A K n r) ∧
      ∀ t ∈ X, pick q t + pick g t = pick f t + d t

variable {X E : Set ℝ} {A b : ℕ → ℝ} {K : ℕ}

private def Stage (X E : Set ℝ) (A : ℕ → ℝ) (K : ℕ) (b : ℕ → ℝ) (n : ℕ)
    (d : ℝ → ℂ) (c : ℕ → ℝ) : Prop :=
  ∀ f, Holds f b → ∃ q g, Here E c q ∧ Holds g (bill A K b n) ∧
    ∀ t ∈ X, pick q t + pick g t = pick f t + d t

private theorem stage (st : Steps X E A K) (ha : Good A) (hb : Good b) (n : ℕ) :
    ∃ d, (∀ t ∈ X, t ≠ 0 → d t = 0) ∧ Stage X E A K b n d
      (fun j => ∑ m ∈ Finset.range n, cost A m (bill A K b m) j) := by
  induction n with
  | zero =>
    exact ⟨0, by simp, fun f hf => ⟨0, f, ⟨le_rfl, by simp,
      fun _ => JetBound.zero.weaken (by simp)⟩, hf, by simp⟩⟩
  | succ n ih =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨e, he, step⟩ := st n _ (good_bill ha hb K n)
    refine ⟨d+e, fun t ht nz => by simp [hd t ht nz, he t ht nz], fun f hf => ?_⟩
    obtain ⟨q,g,⟨pq,sq,bq⟩,hg,eq⟩ := h f hf
    obtain ⟨v,w',⟨pv,sv,bv⟩,hw,ev⟩ := step g hg
    refine ⟨q+v,w',⟨add_nonneg pq pv, fun x hx => ?_, fun j => ?_⟩, hw, fun t ht => ?_⟩
    · by_cases hq : q x = 0
      · exact sv x (by simpa [hq] using hx)
      exact sq x hq
    · beta_reduce; rw [Finset.sum_range_succ]; exact (bq j).add (bv j)
    rw [Rapid.pick_add (fun j => ⟨_, bq j⟩) (fun j => ⟨_, bv j⟩) (by norm_num),
      add_assoc, ev t ht, ← add_assoc, eq t ht, add_assoc]
    rfl

theorem Steps.interpolate (st : Steps X E A K) (ha : Good A) (hb : Good b) :
    ∃ d : ℝ → ℂ, (∀ t ∈ X, t ≠ 0 → d t = 0) ∧
      ∀ f, Holds f b → ∃ q, Here E (fun j => pool A K j * b (j+K)) q ∧
        ∀ t ∈ X, pick q t = pick f t + d t := by
  choose d zd step using stage st ha hb
  let c j := pool A K j * b (j+K)
  have extract (f) (hf : Holds f b) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
      ∃ q, Here E c q ∧ ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
        ∀ t ∈ X, Tendsto (fun n => d (φ (ψ n)) t) atTop (𝓝 (pick q t - pick f t)) := by
    choose q g here holds eq using fun n => step (φ n) f hf
    have bd (j n) : JetBound (cone 4) j (q n) (c j) :=
      ((here n).2.2 j).weaken (pool_bound ha hb K j _)
    obtain ⟨q',bq,ψ,hψ,h⟩ := JetBound.subseq
      (fun x => mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg x)) bd
    refine ⟨q', ⟨fun x => ge_of_tendsto' (h x) (fun n => (here _).1 x),
      fun x hx => ?_, bq⟩, ψ, hψ.tendsto_atTop, fun t ht => ?_⟩
    · obtain ⟨n, hn⟩ := ((h x).eventually (eventually_ne_nhds hx)).exists
      exact (here (ψ n)).2.1 x hn
    have tg : Tendsto (fun n => pick (g (ψ n)) t) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => (holds (ψ n) 0).pick_le (by norm_num) t)
      simpa only [mul_zero] using!
        (((limit ha hb K 0).comp (hφ.comp hψ.tendsto_atTop)).const_mul ((2:ℝ)/(1/4)))
    have tq := pick_limit (by norm_num) (fun n => bd 0 (ψ n)) h t
    have tt := (tq.add tg).sub_const (pick f t)
    rw [add_zero] at tt
    exact tt.congr (fun n => by rw [eq _ t ht, add_sub_cancel_left])
  obtain ⟨q, -, φ, hφ, lim⟩ := extract 0
    (fun j => JetBound.zero.weaken (hb.nonneg j)) id tendsto_id
  simp only [id_eq, pick_zero, sub_zero] at lim
  refine ⟨pick q, fun t ht nz =>
    tendsto_nhds_unique (lim t ht) (tendsto_const_nhds.congr (fun n => (zd _ t ht nz).symm)),
    fun f hf => ?_⟩
  obtain ⟨v,hv,ψ,hψ,tv⟩ := extract f hf φ hφ
  exact ⟨v,hv,fun t ht => by
    rw [tendsto_nhds_unique ((lim t ht).comp hψ) (tv t ht), add_sub_cancel]⟩

end Lane
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
