module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Deck.Noise
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Interlacing and the trim
-/

@[expose] public noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Deck

open Matrix Finset
open scoped BigOperators

variable {n : ℕ}

variable {A B : Sq n}

def energy (x : Fin n → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma energy_pos {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

lemma energy_unit (U : Uni n) (x : Fin n → ℂ) : energy ((U : Sq n) *ᵥ x) = energy x := by
  have e (y : Fin n → ℂ) : energy y = (star y ⬝ᵥ y).re := by
    rw [dotProduct_comm]
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, energy, -Complex.ofReal_pow]
  rw [e, e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_val_mul, one_mulVec]

lemma energy_diag (s : Fin n → ℝ) (x : Fin n → ℂ) :
    energy (diagR s *ᵥ x) = ∑ i, s i ^ 2 * ‖x i‖ ^ 2 := by
  simp [energy, diagR, mulVec_diagonal, mul_pow]

lemma ker_test (hr : A.rank < B.rank) :
    ∃ x, B *ᵥ x ≠ 0 ∧ A *ᵥ x = 0 := by
  by_contra! h
  have hc : A.mulVecLin.ker ≤ B.mulVecLin.ker :=
    fun x hx => by_contra fun hn => h x hn hx
  have := Submodule.finrank_mono hc
  have e (C : Sq n) : C.rank + Module.finrank ℂ C.mulVecLin.ker =
      Module.finrank ℂ (Fin n → ℂ) :=
    C.mulVecLin.finrank_range_add_finrank_ker
  exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le hr this) ((e A).trans (e B).symm)

lemma kernel (q : Fin n) (hr : A.rank ≤ q.val) :
    ∃ x ≠ 0, A *ᵥ x = 0 ∧ ∀ i, q < i → x i = 0 := by
  let B : Sq n := diagonal (fun i => if i ≤ q then 1 else 0)
  have hb : B.rank = q.val + 1 := by
    simp [B, rank_diagonal, Fintype.card_subtype, ← Fin.card_Iic]
    congr 1
    ext
    simp
  have h : (A*B).rank < B.rank := by
    rw [hb]
    exact Nat.lt_succ_of_le ((rank_mul_le_left ..).trans hr)
  obtain ⟨x,hx,he⟩ := ker_test h
  exact ⟨_, hx, by rwa [mulVec_mulVec], fun i hi => by simp [B, mulVec_diagonal, hi.not_ge]⟩

def tail (d : SVD A) (k : ℕ) : Sq n :=
  withDiag d.U d.V (retain d.s k)

/-- Number of entries strictly before k. -/
lemma prefix_count (k : ℕ) : #{i : Fin n | i.val < k} ≤ k := by
  rcases le_or_gt n k with h | h
  · exact le_trans (card_filter_le ..) (by simpa)
  · let q : Fin n := ⟨k,h⟩
    rw [show ({i : Fin n | i.val < k} : Finset _) = Iio q by ext; simp; rfl, Fin.card_Iio]

lemma rank_head (d : SVD A) (k : ℕ) : (A - tail d k).rank ≤ k := by
  calc
    _ = (withDiag d.U d.V d.s - tail d k).rank := by rw [d.eqn]
    _ ≤ _ := by
      rw [tail, frame_sub, rank_frame]
      refine (card_le_card (monotone_filter_right _ ?_)).trans (prefix_count k)
      intro i _ hi
      by_contra! he
      exact hi (by simp [retain, he])

lemma energy_tail (d : SVD A) (p : Fin n) (x : Fin n → ℂ) :
    energy (tail d p *ᵥ x) ≤ d.s p ^ 2 * energy x := by
  rw [tail, frame, ← mulVec_mulVec, ← mulVec_mulVec, energy_unit]
  let y := (d.V : Sq n)ᴴ *ᵥ x
  have e : energy y = energy x := energy_unit d.V⁻¹ x
  rw [← e, energy_diag, energy, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold retain
  split
  · next h => exact pow_le_pow_left₀ (d.nonneg _) (d.sorted h) _
  simp [sq_nonneg]

lemma energy_top (d : SVD A) (q : Fin n) {x : Fin n → ℂ} (hx : ∀ i, q < i → x i = 0) :
    d.s q ^ 2 * energy x ≤ energy (A *ᵥ ((d.V : Sq n) *ᵥ x)) := by
  have em : A * (d.V : Sq n) = (d.U : Sq n) * diagR d.s := by
    rw [← frame_push d.U d.V d.s, d.eqn]
  rw [mulVec_mulVec, em, ← mulVec_mulVec, energy_unit, energy_diag, energy, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases le_or_gt i q with h | h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.nonneg _) (d.sorted h) _) (sq_nonneg _)
  simp [hx i h]

lemma interlace (d : SVD A) (e : SVD B) {p q : Fin n}
    (h : (A-B).rank + p.val ≤ q.val) :
    d.s q ≤ e.s p := by
  have hr : (A - tail e p).rank ≤ q.val := by
    rw [← sub_add_sub_cancel A B (tail e p)]
    exact (rank_add_le ..).trans ((Nat.add_le_add le_rfl (rank_head e _)).trans h)
  obtain ⟨x,hx,he,hq⟩ := kernel q ((rank_mul_le_left _ (d.V : Sq n)).trans hr)
  rw [← mulVec_mulVec, sub_mulVec, sub_eq_zero] at he
  apply le_of_sq_le_sq _ (e.nonneg _)
  apply le_of_mul_le_mul_right _ (energy_pos hx)
  refine (energy_top d q hq).trans ?_
  rw [he]
  exact (energy_tail e p _).trans_eq (by rw [energy_unit])

lemma sv_unique (d e : SVD A) : d.s = e.s :=
  funext fun _ => le_antisymm (interlace d e (by simp)) (interlace e d (by simp))

/-! ### Length of the cut and reading -/

def cut (C : ℝ) (s : Fin n → ℝ) : ℕ :=
  sInf {k | Pass C (retain s k)}

lemma cut_min (C : ℝ) (s : Fin n → ℝ) :
    IsLeast {k | Pass C (retain s k)} (cut C s) := by
  apply isLeast_csInf
  refine ⟨n, ?_⟩
  have h (i) : retain s n i = 0 := _root_.ite_eq_right i.isLt.not_ge
  simp [Pass, h]

def keep (C : ℝ) (d : SVD A) : Sq n :=
  tail d (cut C d.s)

lemma trim_keep (C : ℝ) (d : SVD A) : Sonar.Trim C A (keep C d) :=
  ⟨d,_,cut_min C _,rfl⟩

lemma exists_trim (A : Sq n) (C : ℝ) : ∃ T, Sonar.Trim C A T := by
  obtain ⟨d⟩ := svd A
  exact ⟨_,trim_keep C d⟩

variable {C : ℝ}

lemma trim_eq_keep (h : Sonar.Trim C A B) : ∃ d, B = keep C (A:=A) d := by
  obtain ⟨d,k,hk,rfl⟩ := h
  obtain rfl := hk.unique (cut_min ..)
  exact ⟨d,rfl⟩

lemma reading_eq (h : Sonar.Trim C A B) : reading C A = hs B := by
  unfold reading
  suffices {r | ∃ T, Sonar.Trim C A T ∧ r = hs T} = {hs B} by rw [this, csSup_singleton]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨B,h,rfl⟩, ?_⟩
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨d,rfl⟩ := trim_eq_keep h
  obtain ⟨e,rfl⟩ := trim_eq_keep hT
  rw [← sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)]
  unfold keep tail
  rw [hs_frame, hs_frame, sv_unique d e]

lemma pass_iff (hC : 0 ≤ C) (d : SVD A) (k : ℕ) :
    Pass C (retain d.s k) ↔ fourth (tail d k) ≤ 4*C * hs (tail d k) := by
  have hn : 0 ≤ 4*C * hs (tail d k) := mul_nonneg (by positivity) (hs_nonneg _)
  rw [← pow_le_pow_iff_left₀ (fourth_nonneg _) hn (show (4:ℕ) ≠ 0 by decide)]
  rw [mul_pow, tail, fourth_frame,
    show hs _ ^ 4 = (hs (withDiag d.U d.V (retain d.s k)) ^ 2)^2 from pow_mul _ 2 2, hs_frame,
    expec, expec]
  rfl

lemma fourth_keep (hC : 0 ≤ C) (d : SVD A) :
    fourth (keep C d) ≤ 4*C * hs (keep C d) :=
  (pass_iff hC d _).mp (cut_min _ _).1

lemma tail_zero (d : SVD A) : tail d 0 = A := by
  have e : retain d.s 0 = d.s := by ext; simp [retain]
  rw [tail, e, d.eqn]

lemma reading_zero (hC : 1 ≤ C) : reading C (0 : Sq n) = 0 := by
  obtain ⟨d⟩ := svd (0 : Sq n)
  have h : cut C d.s = 0 := Nat.eq_zero_of_le_zero
    ((cut_min C d.s).2 ((pass_iff (zero_le_one.trans hC) d 0).mpr
      (by simp [tail_zero, fourth_zero, hs_zero])))
  rw [reading_eq (trim_keep C d), keep, h, tail_zero, hs_zero]

/-! ### Interlacing moment bounds -/

lemma interlace_moment (d : SVD A) (e : SVD B) {a b : ℕ}
    (h : (A-B).rank + b ≤ a) (p : ℕ) (hp : p ≠ 0) :
    (𝔼 i, retain d.s a i ^ p) ≤ 𝔼 i, retain e.s b i ^ p := by
  rw [expec, expec]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [retain, apply_ite (· ^ p), zero_pow hp, ← sum_filter]
  let φ (i : Fin n) : Fin n := ⟨i.val - (A-B).rank, by omega⟩
  let s := univ.filter (fun i : Fin n => a ≤ i.val)
  have hi : Set.InjOn φ s := by
    intro i h₁ j h₂ he
    have : a ≤ i.val := (mem_filter.mp h₁).2
    have : a ≤ j.val := (mem_filter.mp h₂).2
    simp [φ] at he
    omega
  calc
    _ ≤ ∑ i ∈ s, e.s (φ i) ^ p := by
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (d.nonneg _)
      apply interlace d e
      have := (mem_filter.mp hi).2
      simp only [φ]
      omega
    _ = ∑ j ∈ s.image φ, e.s j ^ p := by rw [sum_image hi]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (e.nonneg _) _)
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have := (mem_filter.mp hi).2
      simp only [φ]
      omega

lemma interlace_hs (d : SVD A) (e : SVD B) {a b : ℕ} (h : (A-B).rank + b ≤ a) :
    hs (tail d a) ≤ hs (tail e b) := by
  refine le_of_sq_le_sq ?_ (hs_nonneg _)
  rw [tail, tail, hs_frame, hs_frame]
  exact interlace_moment d e h 2 (by decide)

lemma interlace_fourth (d : SVD A) (e : SVD B) {a b : ℕ} (h : (A-B).rank + b ≤ a) :
    fourth (tail d a) ≤ fourth (tail e b) := by
  rw [← pow_le_pow_iff_left₀ (fourth_nonneg _) (fourth_nonneg _)
    (show (4:ℕ) ≠ 0 by decide), tail, tail, fourth_frame, fourth_frame]
  exact interlace_moment d e h 4 (by decide)

lemma loss (d : SVD A) (k j : ℕ) :
    hs (tail d k)^2 ≤ hs (tail d j)^2 + Real.sqrt (j / (n:ℝ)) * fourth (tail d k)^2 := by
  have h : (𝔼 i, (retain d.s k i ^ 2)^2) = (fourth (tail d k)^2)^2 := by
    rw [← pow_mul, tail, show 2 * 2 = 4 from rfl, fourth_frame]
    simp only [← pow_mul]
  rw [tail, tail, hs_frame, hs_frame]
  have hcs := cs_on (fun i : Fin n => i.val < j) (fun i => retain d.s k i ^ 2) (a:=j/(n:ℝ))
    (div_le_div_of_nonneg_right (by exact_mod_cast prefix_count j) (by positivity)) (sq_nonneg _) h.le
  refine le_trans ?_ (add_le_add le_rfl hcs)
  rw [← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  rcases lt_or_ge i.val j with h | h
  · rw [_root_.ite_eq_left h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [_root_.ite_eq_right (not_lt.mpr h), add_zero, retain, retain, _root_.ite_eq_left h]
  split <;> simp [sq_nonneg]

lemma rank_loss (A : Sq n) :
    hs A^2 ≤ Real.sqrt (A.rank / (n:ℝ)) * fourth A^2 := by
  obtain ⟨d⟩ := svd A
  obtain ⟨e⟩ := svd (0 : Sq n)
  have hz : hs (tail d A.rank) = 0 := by
    apply le_antisymm _ (hs_nonneg _)
    simpa only [tail_zero, hs_zero] using
      interlace_hs d e (a:=A.rank) (b:=0) (by simp)
  simpa [hz,tail_zero] using loss d 0 A.rank

end BSDSpec.Sonar.Trim.Deck

/-!
## Borel selection of the trim

Lexicographic maximization of unitary matrix entries. Compactness gives the
closed projections needed at each step.
-/

namespace BSDSpec.Sonar.Trim.Deck

open Matrix Finset
open scoped BigOperators

variable {n : ℕ}

section Lex

variable {I K X Z : Type}

def Wins (score : I → K → ℝ) : List I → K → K → Prop
  | [], _, _ => True
  | i::l, u, v => score i v ≤ score i u ∧
      (score i v = score i u → Wins score l u v)

lemma lex_selector [TopologicalSpace K] [CompactSpace K] [MeasurableSpace Z]
    (score : I → K → ℝ) (hc : ∀ i, Continuous (score i))
    (l : List I)
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (R : Set (X × K)) (hR : IsClosed R)
    (g : Z → X) (hg : Measurable g) (hne : ∀ z, ∃ u, (g z, u) ∈ R) :
    ∃ f : Z → K,
      (∀ z, (g z, f z) ∈ R) ∧
      (∀ i ∈ l, Measurable (fun z => score i (f z))) ∧
      (∀ z u, (g z, u) ∈ R → Wins score l (f z) u) := by
  induction l generalizing X with
  | nil =>
    choose f hf using hne
    exact ⟨f,hf,by simp,by simp [Wins]⟩
  | cons i l ih =>
    have hex z : ∃ u, (g z, u) ∈ R ∧ ∀ v, (g z, v) ∈ R → score i v ≤ score i u := by
      have hc' : IsClosed {u | (g z, u) ∈ R} :=
        hR.preimage (continuous_const.prodMk continuous_id')
      obtain ⟨u,hu,h⟩ := hc'.isCompact.exists_isMaxOn (hne z) (hc i).continuousOn
      exact ⟨u,hu,fun _ hv => h hv⟩
    choose u hu hu' using hex
    let m z := score i (u z)
    have hm : Measurable m := by
      refine measurable_of_Ici fun t => ?_
      let T := R ∩ {p | t ≤ score i p.2}
      have ht : IsClosed T := hR.inter (isClosed_le continuous_const ((hc i).comp continuous_snd))
      have hproj : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace T ht
      suffices m ⁻¹' Set.Ici t = g ⁻¹' (Prod.fst '' T) by rw [this]; exact hg hproj.measurableSet
      ext z
      refine ⟨fun hz => ⟨(g z,u z),⟨hu z,hz⟩,rfl⟩, ?_⟩
      rintro ⟨⟨x,v⟩,⟨hv,h⟩,hx⟩
      change x = g z at hx
      subst x
      exact le_trans h (hu' z v hv)
    let S : Set ((X × ℝ) × K) :=
      {p | (p.1.1,p.2) ∈ R} ∩ {p | score i p.2 = p.1.2}
    have hs : IsClosed S :=
      (hR.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq ((hc i).comp continuous_snd) continuous_fst.snd)
    obtain ⟨f,hf,hme,hwin⟩ := ih S hs _ (hg.prodMk hm) (fun z => ⟨u z,hu z,rfl⟩)
    have hreal z : score i (f z) = m z := (hf z).2
    refine ⟨f,fun z => (hf z).1, fun j hj => ?_, fun z v hv => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · simpa only [hreal]
      · exact hme j hj
    · rw [Wins, hreal]
      exact ⟨hu' z v hv, fun h => hwin z v ⟨hv,h⟩⟩

end Lex

open scoped Matrix.Norms.Elementwise

local instance : MeasurableSpace (Sq n) := borel _
local instance : BorelSpace (Sq n) := ⟨rfl⟩
local instance : SecondCountableTopology (Sq n) := by
  exact inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

local instance : CompactSpace (Uni n) := by
  have hc : IsClosed (unitaryGroup (Fin n) ℂ : Set (Sq n)) := by
    have h : IsClosed {A : Sq n | star A * A = 1} :=
      isClosed_eq (continuous_id'.star.mul continuous_id') continuous_const
    simpa only [← mem_unitaryGroup_iff'] using! h
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_closedBall (0 : Sq n) 1).of_isClosed_subset hc fun x hx =>
    mem_closedBall_zero_iff.mpr (entrywise_sup_norm_bound_of_unitary hx)

local instance : SecondCountableTopology (Uni n) :=
  (Topology.IsInducing.subtypeVal (t := (unitaryGroup (Fin n) ℂ : Set (Sq n)))).secondCountableTopology

abbrev Pair (n : ℕ) := Uni n × Uni n

def values (A : Sq n) (u : Pair n) (i : Fin n) : ℝ :=
  ((u.1 : Sq n)ᴴ * (A * (u.2 : Sq n))) i i |>.re

def good (n : ℕ) : Set (Sq n × Pair n) :=
  {p | (∀ i, 0 ≤ values p.1 p.2 i) ∧
    (∀ i j, i ≤ j → values p.1 p.2 j ≤ values p.1 p.2 i) ∧
    withDiag p.2.1 p.2.2 (values p.1 p.2) = p.1}

lemma values_cont : Continuous (fun p : Sq n × Pair n => values p.1 p.2) := by
  unfold values
  fun_prop

lemma form_cont {X : Type} [TopologicalSpace X] {u : X → Pair n} {s : X → Fin n → ℝ}
    (hu : Continuous u) (hs : Continuous s) :
    Continuous (fun x => withDiag (u x).1 (u x).2 (s x)) := by
  unfold withDiag
  fun_prop

lemma good_closed : IsClosed (good n) := by
  unfold good
  simp only [_root_.Set.ofPred_and, _root_.Set.ofPred_forall]
  have h (i) : Continuous (fun p : Sq n × Pair n => values p.1 p.2 i) :=
    (continuous_apply i).comp values_cont
  refine (isClosed_iInter fun i => isClosed_le continuous_const (h i)).inter
    ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (h j) (h i)).inter ?_)
  exact isClosed_eq (form_cont continuous_snd values_cont) continuous_fst

lemma values_eq {A : Sq n} (d : SVD A) :
    values A (d.U,d.V) = d.s := by
  have eu := unframe d.U d.V d.s
  rw [d.eqn] at eu
  funext i
  simp [values, eu, diagR]

lemma mem_good {A : Sq n} (d : SVD A) :
    (A,(d.U,d.V)) ∈ good n := by
  simp only [good, _root_.Set.mem_ofPred_eq, values_eq]
  exact ⟨d.nonneg, fun _ _ h => d.sorted h, d.eqn⟩

/-- Coordinates: V then U; re then im; column (in reverse order); row. -/
abbrev Coord (n : ℕ) := Bool × Bool × Fin n × Fin n

def coords (n : ℕ) : List (Coord n) :=
  [false,true].flatMap fun a =>
  [false,true].flatMap fun b =>
  (List.ofFn (fun c : Fin n => c)).reverse.flatMap fun c =>
  List.ofFn (fun i => (a,b,c,i))

lemma mem_coords (k : Coord n) : k ∈ coords n := by
  rcases k with ⟨a,b,c,i⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ?_⟩
  refine ⟨b, by cases b <;> simp, List.mem_flatMap.mpr ?_⟩
  exact ⟨c, by simp, by simp⟩

def score (k : Coord n) (u : Pair n) : ℝ :=
  (if k.2.1 then Complex.im else Complex.re)
    (((if k.1 then u.1 else u.2 : Uni n) : Sq n) k.2.2.2 k.2.2.1)

lemma score_cont (k : Coord n) : Continuous (score k) := by
  unfold score
  have hm : Continuous (fun u : Pair n => ((if k.1 then u.1 else u.2 : Uni n) : Sq n)) := by
    split_ifs <;> fun_prop
  have he := hm.matrix_elem k.2.2.2 k.2.2.1
  cases hb : k.2.1
  · exact Complex.continuous_re.comp he
  · exact Complex.continuous_im.comp he

lemma score_embedding :
    MeasurableEmbedding (fun u : Pair n => fun k => score k u) := by
  refine ((continuous_pi score_cont).isClosedEmbedding ?_).measurableEmbedding
  intro u v he
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    apply Complex.ext
    · exact congrFun he (true,false,j,i)
    · exact congrFun he (true,true,j,i)
  · apply Subtype.ext
    ext i j
    apply Complex.ext
    · exact congrFun he (false,false,j,i)
    · exact congrFun he (false,true,j,i)

lemma choose_pair :
    ∃ f : Sq n → Pair n, Measurable f ∧ (∀ A, (A,f A) ∈ good n) ∧
      (∀ A (d : SVD A), Wins score (coords n) (f A) (d.U,d.V)) := by
  have hne (A : Sq n) : ∃ u, (id A,u) ∈ good n := by
    obtain ⟨d⟩ := svd A
    exact ⟨_,mem_good d⟩
  obtain ⟨f,hg,hm,h⟩ := lex_selector score score_cont (coords n) _ good_closed id measurable_id hne
  exact ⟨f, score_embedding.measurable_comp_iff.mp (_root_.Measurable.of_eval (fun k =>
    hm k (mem_coords k))), hg, fun A d => h A _ (mem_good d)⟩

lemma continuous_sv {d : ∀ A : Sq n, SVD A} :
    Continuous (fun A => (d A).s) := by
  refine continuous_iff_isClosed.mpr fun S hS => ?_
  let T := good n ∩ {p | values p.1 p.2 ∈ S}
  have hc : IsClosed T := good_closed.inter (hS.preimage values_cont)
  suffices (fun A => (d A).s) ⁻¹' S = Prod.fst '' T by
    rw [this]; exact isClosedMap_fst_of_compactSpace T hc
  ext A
  constructor
  · intro h
    exact ⟨_, ⟨mem_good (d A), show values _ _ ∈ S by rw [values_eq]; exact h⟩, rfl⟩
  · rintro ⟨⟨B,u⟩,⟨⟨hn,hs,he⟩,h⟩,rfl⟩
    let e : SVD B := ⟨u.1,u.2,_,hn,fun {i j} => hs i j,he⟩
    change (d B).s ∈ S
    rwa [sv_unique _ e]

lemma measurable_cut (C : ℝ) : Measurable (cut C (n:=n)) := by
  refine measurable_of_Iic fun k => ?_
  have hc : IsClosed {t : Fin n → ℝ | Pass C t} := by
    unfold Pass
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hr j : Continuous (fun s : Fin n → ℝ => retain s j) :=
    continuous_pi fun i => Continuous.if_const (j ≤ i.val) (continuous_apply _) continuous_const
  have e : cut C ⁻¹' Set.Iic k = ⋃ j ≤ k, {s : Fin n → ℝ | Pass C (retain s j)} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, _root_.Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_,h,(cut_min C s).1⟩, fun ⟨_,h,hj⟩ => ((cut_min C s).2 hj).trans h⟩
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hc.preimage (hr j)).measurableSet

lemma measurable_keep (C : ℝ) (d : ∀ A : Sq n, SVD A)
    (mg : Measurable (fun A => ((d A).U,(d A).V))) :
    Measurable (fun A => keep C (d A)) := by
  have ms : Measurable (fun A => (d A).s) := continuous_sv.measurable
  have mk : Measurable (fun A => cut C (d A).s) := (measurable_cut C).comp ms
  have mr : Measurable (fun A => retain (d A).s (cut C (d A).s)) :=
    _root_.Measurable.of_eval fun i => Measurable.ite (measurableSet_le mk measurable_const)
      ((measurable_pi_apply i).comp ms) measurable_const
  have hh := (form_cont (n:=n) continuous_fst continuous_snd).measurable.fun_comp (mg.prodMk mr)
  exact hh

lemma measurable_trim (C : ℝ) :
    ∃ f : Sq n → Sq n, Measurable f ∧ ∀ A, Sonar.Trim C A (f A) := by
  obtain ⟨g,mg,hg,-⟩ := choose_pair (n:=n)
  let d (A : Sq n) : SVD A := ⟨(g A).1,(g A).2,_,(hg A).1,fun {i j} => (hg A).2.1 i j,
    (hg A).2.2⟩
  exact ⟨_, measurable_keep C d mg, fun A => trim_keep ..⟩

lemma trimming : Trimming where
  exists_measurable _ := measurable_trim _
  reading_eq := by intros; exact reading_eq ‹_›
  measurable_reading {n C} _ := by
    obtain ⟨f,mf,hf⟩ := measurable_trim (n:=n) C
    rw [show reading C = hs ∘ f from funext fun A => reading_eq (hf A)]
    exact continuous_hs.measurable.comp mf

end BSDSpec.Sonar.Trim.Deck

end OAI.NumberTheory.BirchSwinnertonDyer
