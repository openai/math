module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Halls
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Breath
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic

/-!
Tune noises on small cube and track common active keys in pair slots
(`Hall.Suits` permutation matches actives identically on both sides
and they all pay success).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording Pivot Var

variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N]
variable [Abel C] [Tensor C]
variable {M : ModeAlg} {S : Stage M N C} {O : Oracle S}

namespace Oracle

def prob (O : Oracle S) (x y) := (len N).sb (O.pair x y)

def p (O : Oracle S) := O.prob center center

def rate (O : Oracle S) (x y : Noise) : Bool → ℝ
  | false => O.prob x y
  | true => 1 - O.prob x y

/-- Dynamics stays uniformly accurate in all variables. -/
structure Tune (O : Oracle S) (D : Drive) (ε : ℝ) : Prop where
  valid : D.Valid
  pos (t s : ℝ) (b) : 0 < O.rate (D.time t) (D.time s) b
  close (t s : ℝ) : |O.prob (D.time t) (D.time s) - O.p| ≤ ε
  u (t s : ℝ) : |u (D.time t) (D.time s)| ≤ ε
  v (t s : ℝ) : |v (D.time t) (D.time s)-1| ≤ ε

omit [Measured N] in
lemma layer_valid (O : Oracle S) (x y) : (O.layer x y).Valid :=
  Layers.valid_two (Sb.short _)

namespace Valid

variable [Measured C]

lemma chance (h : O.Valid) : ∃ c, 0 < c ∧ O.prob = chance M c :=
  let ⟨_,hc,e⟩ := h.len_pair
  ⟨_,hc, funext fun x => funext (e x)⟩

lemma rate_cont (h : O.Valid) (b : Bool) : Continuous (fun a : Noise × Noise => O.rate a.1 a.2 b) := by
  have hc : Continuous (fun a : Noise × Noise => O.prob a.1 a.2) := by
    obtain ⟨_,_,e⟩ := h.chance
    rw [e]
    exact cont_chance _ _ continuous_fst continuous_snd
  cases b
  · exact hc
  · exact continuous_const.sub hc

variable [TensorMeasured N]

lemma total (h : O.Valid) (x y) : len N (O.slot x ⊗ₒ O.slot y) = 1 := by simp [h.len_slot]

lemma rate (h : O.Valid) (x y b) : len N ((O.layer x y).obj b) = O.rate x y b := by
  cases b
  · rfl
  · exact (eq_sub_iff_add_eq' ..).mpr (((len N).sb_add_quot _).trans (h.total x y))

lemma interior (h : O.Valid) : 0 < O.p ∧ O.p < 1 := by
  obtain ⟨_,hc,e⟩ := h.chance
  rw [p, e]
  refine ⟨chance_pos _ hc .., center_lt M hc (fun x y => ?_)⟩
  rw [← e]
  exact ((len N).sb_le _).trans_eq (h.total x y)

lemma tune (h : O.Valid) {ε : ℝ} (he : 0 < ε) : ∃ D, O.Tune D ε := by
  obtain ⟨c,hc,e⟩ := h.chance
  obtain ⟨D,hD,g⟩ := drive M c (by rw [← e]; exact h.interior.2) he
  simp_rw [← e] at g
  refine ⟨D,hD,?_,fun t s => (g t s).2.1, fun t s => (g t s).2.2.1, fun t s => (g t s).2.2.2⟩
  intro t s b
  cases b
  · rw [Oracle.rate, e]
    exact chance_pos _ hc ..
  · exact sub_pos.mpr (g t s).1

end Valid
end Oracle

variable {I : Type}

namespace Hall

/-- Active keys align with a permutation, only using successes. -/
structure Suits (W : Finset (I ⊕ I)) (π : Equiv.Perm I) (b : I → Bool) : Prop where
  iff (i) : .inl i ∈ W ↔ .inr (π i) ∈ W
  ok (i) : .inl i ∈ W → b i = false

open scoped Classical

variable {W : Finset (I ⊕ I)} {π : Equiv.Perm I} {b : I → Bool}

lemma Suits.aligned (h : Suits W π b) (s) : (window W s).Aligned π b := by
  intro i
  by_cases hi : .inl i ∈ W
  · simpa [L,R,window,hi,(h.iff i).mp hi,Pin.Aligned] using h.ok i hi
  · simp [L,R,window,hi,mt (h.iff i).mpr hi,Pin.Aligned]

variable [Fintype I]

lemma Suits.fee (h : Suits W π b) (s) (x z) :
    (window W s).fee π x z =
      ∑ i, if .inl i ∈ W then price (x (.inl i)) (x (.inr (π i))) (z (.inl i)) (z (.inr (π i)))
        else 0 := by
  rw [Hall.fee, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : .inl i ∈ W
  · simp only [L,R,window,ite_eq_left hi,ite_eq_left ((h.iff i).mp hi)]
    rfl
  · simp only [L,R,window,ite_eq_right hi,ite_eq_right (mt (h.iff i).mpr hi)]
    rfl

lemma Suits.sum {A : Type*} [AddCommMonoid A] (h : Suits W π b) (f : I ⊕ I → A) :
    ∑ k ∈ W, f k = ∑ i, if .inl i ∈ W then f (.inl i) + f (.inr (π i)) else 0 := by
  have he : ∑ k ∈ W, f k = ∑ k, if k ∈ W then f k else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [he, Fintype.sum_sum_type, ← Equiv.sum_comp π (fun i => if .inr i ∈ W then _ else (0:A)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : .inl i ∈ W <;> simp only [← h.iff, hi] <;> simp

variable [Measured C] {D : Drive} {ε : ℝ}

lemma Suits.breath (h : Suits W π b) (ho : O.Valid) (ht : O.Tune D ε) :
    Breath (wind W) (D.loc M W) (fun x =>
      ∏ i, O.rate (D.echo x (.inl i)) (D.echo x (.inr (π i))) (b i)) := by
  unfold Drive.loc
  simp_rw [h.sum]
  apply Breath.prod
  intro i
  by_cases hi : .inl i ∈ W
  · obtain ⟨_,hc,e⟩ := ho.chance
    simp_rw [ite_eq_left hi, h.ok i hi, Oracle.rate, e]
    exact ht.valid.active _ hc hi ((h.iff i).mp hi)
  simp_rw [ite_eq_right hi]
  exact ht.valid.passive (fun x y => O.rate x y (b i)) (ho.rate_cont _)
    (fun t s => ht.pos t s _) hi (mt (h.iff i).mpr hi)

end Hall

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
