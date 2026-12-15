module
public import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Transcendence.Arith.Place.Value

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

/-- Zoomed valuation of a sequence lifted from the labs (depending on outer index). -/
def Val (x : ∀ j, Z.R j) (d : ℝ) : Prop :=
  ∃ c : Z.I → Z.B,
    (∀ᶠ i in Z.u, c i ∈ (Z.lab i).O ∧ c i ≠ 0) ∧
    (∀ᶠ j in Z.U, Z.red j (c j.1) = x j) ∧
    Tendsto (fun i => Z.b i * (- Real.log ((Z.lab i).av (c i)))) Z.u (𝓝 d)

lemma val_glob {a : 𝓞 K} (ha : a ≠ 0) :
    Z.Val (fun j => Z.glob j a) (κ * (- Real.log (v.abv a))) := by
  have ha' : (a : K) ≠ 0 := by simpa
  refine ⟨fun _ => Z.emb a, Eventually.of_forall fun i => ?_,
    Eventually.of_forall fun j => Z.red_emb j a, ?_⟩
  · obtain ⟨k, _⟩ := (LocalModel.U Z.B).toFilter.nonempty_of_mem univ_mem
    exact ⟨(Z.lab i).S_le_O k (Z.emb_mem a i k), (map_ne_zero _).mpr ha'⟩
  · apply (Z.tendsto_bt.mul_const _).congr
    intro i
    rw [Z.av_emb, Real.log_rpow (v.abv.pos ha'), mul_assoc, mul_neg]

lemma val_p : Z.Val (fun _ => v.resPrime.val) (κ * Real.log v.resPrime.val) := by
  simpa [v.abv_resPrime] using Z.val_glob
    (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)

lemma val_one : Z.Val (fun _ => 1) 0 := by simpa using Z.val_glob one_ne_zero

variable {Z} {x y : ∀ j, Z.R j} {d e : ℝ}

lemma Val.nonneg (hx : Z.Val x d) : 0 ≤ d := by
  obtain ⟨c, hc, _, ht⟩ := hx
  exact ge_of_tendsto ht (hc.mono fun i hi => mul_nonneg (Z.b_pos i).le <|
    neg_nonneg.mpr <| Real.log_nonpos ((Z.lab i).av.nonneg _) ((Z.lab i).av_le_one hi.1))

lemma Val.congr (hx : Z.Val x d) (h : ∀ᶠ j in Z.U, x j = y j) : Z.Val y d := by
  obtain ⟨c, hc, hx, ht⟩ := hx
  exact ⟨c, hc, (hx.and h).mono fun _ hj => hj.1.trans hj.2, ht⟩

lemma Val.mul (hx : Z.Val x d) (hy : Z.Val y e) :
    Z.Val (fun j => x j * y j) (d + e) := by
  obtain ⟨a, ha, hx, ht⟩ := hx
  obtain ⟨b, hb, hy, ht'⟩ := hy
  refine ⟨fun i => a i * b i, ?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with i ha hb
    exact ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
  · rw [Z.eventually_iff] at hx hy ⊢
    filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
    filter_upwards [hx, hy, (Z.lab i).eventually_mem_S ha.1, (Z.lab i).eventually_mem_S hb.1]
      with j hx hy ha hb
    rw [← hx, ← hy]
    exact (Z.lab i).red_mul ha hb
  · apply (ht.add ht').congr'
    filter_upwards [ha, hb] with i ha hb
    rw [map_mul, Real.log_mul ((Z.lab i).av.pos ha.2).ne' ((Z.lab i).av.pos hb.2).ne',
      neg_add, mul_add]

lemma Val.pow (hx : Z.Val x d) (n : ℕ) :
    Z.Val (fun j => x j ^ n) (n * d) := by
  induction n with
  | zero => simpa using Z.val_one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hx

end OAI.NumberTheory.Beal.ScaledModel
