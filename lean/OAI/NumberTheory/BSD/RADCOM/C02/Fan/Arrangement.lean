module
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Shell
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Small fans and chamber weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Fan

open Set MeasureTheory Filter ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open scoped RealInnerProductSpace

local notation "c₀" => Real.sqrt (2*Real.pi)
local notation "γ" => stdGaussian Base

/-- Same definition as RC DeskTheory.chamber. -/
def chamber (N : Finset Base) : Set Base :=
  {q | 0 < q.fst ∧ ∀ n ∈ N, ⟪n,q⟫ < 0}

def weight (N : Finset Base) : ℝ :=
  c₀ * ∫ q in chamber N, q.fst ∂γ

lemma isOpen_chamber (N : Finset Base) : IsOpen (chamber N) := by
  simp only [chamber, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt (by fun_prop) continuous_const)

lemma smul_mem_chamber {t : ℝ} (ht : 0 < t) (N : Finset Base) (q : Base) :
    t • q ∈ chamber N ↔ q ∈ chamber N := by
  change (0 < t*q.fst ∧ ∀ n ∈ N, ⟪n,t • q⟫ < 0) ↔ (_ ∧ _)
  have e (x : ℝ) : t*x < 0 ↔ x < 0 := by simpa using mul_lt_mul_iff_right₀ (b := x) (c := 0) ht
  simp only [real_inner_smul_right, e, mul_pos_iff_of_pos_left ht]

lemma chamber_disjoint {N N' : Finset Base} (h : ∃ n ∈ N, -n ∈ N') :
    Disjoint (chamber N) (chamber N') := by
  obtain ⟨n, hn, hn'⟩ := h
  refine disjoint_left.mpr fun q hq hq' => ?_
  have e := hq'.2 _ hn'
  rw [inner_neg_left, neg_lt_zero] at e
  exact e.not_gt (hq.2 _ hn)

lemma weight_nonneg (N : Finset Base) : 0 ≤ weight N :=
  mul_nonneg (by positivity) (setIntegral_nonneg (isOpen_chamber N).measurableSet
    fun _ h => h.1.le)

private lemma weightTotal_half : c₀ * ∫ q in {q : Base | 0 < q.fst}, q.fst ∂γ = 1 := by
  rw [← norm_core, ← gauss_posPart_inner,
    ← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [inner_core]
  by_cases h : 0 < q.fst
  · rw [posPart_of_nonneg h.le]; apply indicator_of_mem; exact h
  · rw [posPart_eq_zero.mpr (not_lt.mp h)]; apply indicator_of_notMem; exact h

private lemma weightTotal {I : Type} (N : I → Finset Base)
    (hsep : Pairwise fun j k => ∃ n ∈ N j, -n ∈ N k)
    (s : Finset I) (U : Set Base) (hU : ∀ᵐ q ∂γ, (∃ j ∈ s, q ∈ chamber (N j)) ↔ q ∈ U) :
    ∑ j ∈ s, weight (N j) = c₀ * ∫ q in U, q.fst ∂γ := by
  have hi : Integrable (fun q : Base => q.fst) γ := by
    simpa only [inner_core] using Gaussian.integ core
  unfold weight
  rw [← Finset.mul_sum, ← integral_biUnion_finset s
    (fun _ _ => (isOpen_chamber _).measurableSet)
    (fun _ _ _ _ h => chamber_disjoint (hsep h))
    (fun _ _ => hi.integrableOn)]
  congr 1
  apply setIntegral_congr_set
  filter_upwards [hU] with q h
  change (q ∈ ⋃ i ∈ s, chamber (N i)) = (q ∈ U)
  simpa using h

lemma finrank_Base : Module.finrank ℝ Base = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq]
  simp [E, Module.finrank_prod]

section Pattern

variable {I : Type} [Fintype I] [DecidableEq I] (n : I → Base)
open scoped Classical in
private def sides (s : Finset I) : Finset Base :=
  Finset.univ.image fun i => if i ∈ s then n i else -n i

private lemma mem_chamber_sides (s : Finset I) (q : Base) :
    q ∈ chamber (sides n s) ↔ 0 < q.fst ∧ ∀ i,
      (i ∈ s → ⟪n i,q⟫ < 0) ∧ (i ∉ s → 0 < ⟪n i,q⟫) := by
  simp only [chamber, mem_ofPred_eq, sides, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  apply and_congr_right
  intro
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ s
  · rw [ite_eq_left h]; tauto
  · rw [ite_eq_right h, inner_neg_left, neg_lt_zero]; tauto

open scoped Classical in
private def patterns : Finset (Finset I) :=
  Finset.univ.filter fun s => (chamber (sides n s)).Nonempty

private lemma mem_patterns (s : Finset I) :
    s ∈ patterns n ↔ (chamber (sides n s)).Nonempty := by simp [patterns]

private lemma pattern_separation {s t : Finset I} (hne : s ≠ t) :
    ∃ m ∈ sides n s, -m ∈ sides n t := by
  obtain ⟨i,h⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) :=
    not_forall.mp (fun e => hne (Finset.ext e))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i),
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
  split_ifs <;> first | tauto | simp

private lemma vc_bound : (patterns n).vcDim ≤ 4 := by
  rw [Finset.vcDim, Finset.sup_le_iff]
  intro s hs
  suffices h : LinearIndependent ℝ (fun i : s => n i) by
    simpa only [Fintype.card_coe, finrank_Base] using h.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
  let t := s.filter fun i => ∀ h : i ∈ s, a ⟨i,h⟩ < 0
  obtain ⟨u,hu,eu⟩ := Finset.mem_shatterer.mp hs (show t ⊆ s from Finset.filter_subset _ _)
  obtain ⟨q,hq⟩ := (mem_patterns n u).mp hu
  have signs (i : s) : a i = 0 ∨ 0 < a i * ⟪n i,q⟫ := by
    have e : i.1 ∈ u ↔ a i < 0 := by
      calc
        _ ↔ i.1 ∈ s ∩ u := by simp [i.2]
        _ ↔ _ := by rw [eu]; simp [t, i.2]
    obtain ⟨hl,hr⟩ := ((mem_chamber_sides n u q).mp hq).2 i
    rcases lt_trichotomy (a i) 0 with hi|hi|hi
    · exact .inr (mul_pos_of_neg_of_neg hi (hl (e.mpr hi)))
    · exact .inl hi
    · exact .inr (mul_pos hi (hr (mt e.mp hi.not_gt)))
  intro i
  by_contra hi
  have h : 0 < ∑ j : s, a j * ⟪n j,q⟫ :=
    Finset.sum_pos' (fun j _ => (signs j).elim (by intro hj; simp [hj]) le_of_lt)
      ⟨i, Finset.mem_univ _, (signs i).resolve_left hi⟩
  simp only [← real_inner_smul_left, ← sum_inner, ha, inner_zero_left, lt_self_iff_false] at h

private lemma card_patterns [Nonempty I] :
    (patterns n).card ≤ (2 * Fintype.card I)^4 := by
  apply (patterns n).card_le_card_shatterer.trans
  apply Finset.card_shatterer_le_sum_vcDim.trans
  calc
    _ ≤ ∑ _k ∈ Finset.Iic (patterns n).vcDim, (Fintype.card I)^4 :=
      Finset.sum_le_sum fun _ hk => (Nat.choose_le_pow ..).trans
        (Nat.pow_le_pow_right Fintype.card_pos ((Finset.mem_Iic.mp hk).trans (vc_bound n)))
    _ ≤ _ := by
      rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul, mul_pow]
      exact Nat.mul_le_mul_right _ (by have := vc_bound n; omega)

private lemma patterns_cover (hn : ∀ i, n i ≠ 0) :
    ∀ᵐ q ∂γ, 0 < q.fst → ∃ s : patterns n, q ∈ chamber (sides n s.val) := by
  filter_upwards [ae_all_iff.mpr fun i => Gaussian.projection_ae (hn i)] with q hq
  intro hx
  let s := Finset.univ.filter fun i => ⟪n i,q⟫ < 0
  have h : q ∈ chamber (sides n s) := by
    refine (mem_chamber_sides n s q).mpr ⟨hx, fun i => ?_⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨id, fun h => lt_of_le_of_ne (not_lt.mp h) (hq i).symm⟩
  exact ⟨⟨s, (mem_patterns n s).mpr ⟨q,h⟩⟩, h⟩

end Pattern

structure Arrangement (A : Ap) (g : Grid) where
  J : ℕ
  J_pos : 0 < J
  J_le : J ≤ (4*g.n)^4
  walls : Fin J → Finset Base
  marks : Fin g.n → Finset (Fin J)
  alive (j) : (chamber (walls j)).Nonempty
  separated {j k} : j ≠ k → ∃ n ∈ walls j, -n ∈ walls k
  align {j q} : q ∈ chamber (walls j) → ∀ i, j ∈ marks i ↔ q ∈ A.wedge (g.tilt i)
  total : ∑ j, weight (walls j) = 1
  subtotal (i) : ∑ j ∈ marks i, weight (walls j) = A.mass (g.tilt i)

variable {A : Ap} {g : Grid}

instance (R : Arrangement A g) : NeZero R.J := ⟨R.J_pos.ne'⟩

lemma Arrangement.not_zero (R : Arrangement A g) (j) : 0 ∉ R.walls j := by
  obtain ⟨q,hq⟩ := R.alive j
  intro h
  simpa only [inner_zero_left, lt_self_iff_false] using hq.2 _ h

lemma Arrangement.sum_marks_le (R : Arrangement A g) {C : ℝ} (h : g.Fits C A)
    (f : Fin R.J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i, ∑ j ∈ R.marks i, f j ≤ (g.n * (C * A.v)) * ∑ j, f j := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter fun i =>
    j ∈ R.marks i) (by simp), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf j)
  obtain ⟨q,hq⟩ := R.alive j
  have := h q
  simp only [← R.align hq, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  exact this

private def normal (A : Ap) (ι : Tilt) : Bool → Base
  | false => A.left • r ι - z ι
  | true => z ι - A.right • r ι

private lemma normal_ne (A : Ap) (ι : Tilt) (b : Bool) : normal A ι b ≠ 0 := by
  intro h
  have e : ⟪normal A ι b, z ι⟫ = 0 := by rw [h, inner_zero_left]
  cases b <;>
    rw [normal, inner_sub_left, real_inner_smul_left, inner_r_z,
      real_inner_self_eq_norm_sq, norm_z] at e <;> norm_num at e

private lemma wedge_iff (A : Ap) (ι : Tilt) (q : Base) :
    q ∈ A.wedge ι ↔ ∀ b, ⟪normal A ι b,q⟫ < 0 := by
  rw [Bool.forall_bool, normal, normal, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, sub_neg, sub_neg]
  rfl

theorem nonempty_arrangement (A : Ap) (g : Grid) : Nonempty (Arrangement A g) := by
  let n : Fin g.n × Bool → Base := fun ib => normal A (g.tilt ib.1) ib.2
  let J := Fintype.card (patterns n)
  let e : Fin J ≃ patterns n := (Fintype.equivFin _).symm
  let N := fun j => sides n (e j).val
  let M := fun i => Finset.univ.filter fun j => ∀ b, (i,b) ∈ (e j).val
  have sep : Pairwise fun j k => ∃ v ∈ N j, -v ∈ N k :=
    fun _ _ h => pattern_separation n (mt (fun he => e.injective (Subtype.ext he)) h)
  have align : ∀ {j q}, q ∈ chamber (N j) → ∀ i, j ∈ M i ↔ q ∈ A.wedge (g.tilt i) := by
    intro j q h i
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, wedge_iff]
    refine forall_congr' fun b => ?_
    obtain ⟨h1,h2⟩ := ((mem_chamber_sides n _ _).mp h).2 (i,b)
    exact ⟨h1, fun hh => of_not_not (fun hn => (h2 hn).not_gt hh)⟩
  have cover : ∀ᵐ q ∂γ, 0 < q.fst → ∃ j, q ∈ chamber (N j) := by
    filter_upwards [patterns_cover n (fun _ => normal_ne _ _ _)] with q hq
    intro hx
    obtain ⟨s,hs⟩ := hq hx
    obtain ⟨j,rfl⟩ := e.surjective s
    exact ⟨j,hs⟩
  have total : ∑ j, weight (N j) = 1 := by
    rw [← weightTotal_half]
    apply weightTotal N sep
    filter_upwards [cover] with q hq
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun ⟨_,h⟩ => h.1, hq⟩
  refine ⟨⟨J, ?_, ?_, N, M, ?_, (fun h => sep h), align, total, ?_⟩⟩
  · by_contra! h
    have : IsEmpty (Fin J) := ⟨fun j => Nat.not_lt_zero _ (j.isLt.trans_le h)⟩
    simp at total
  · have h := card_patterns n
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      show 2 * (g.n * 2) = 4 * g.n by ring] at h
    simpa only [J, Fintype.card_coe] using h
  · exact fun j => (mem_patterns n _).mp (e j).property
  intro i
  simp only [Ap.mass, Ap.content, inner_core]
  apply weightTotal N sep
  filter_upwards [cover] with q hq
  constructor
  · rintro ⟨j,hj,h⟩; exact (align h i).mp hj
  · intro hw
    obtain ⟨j,h⟩ := hq (A.fst_pos (g.slanted i) hw)
    exact ⟨j,(align h i).mpr hw,h⟩

def arrange (A : Ap) (g : Grid) : Arrangement A g :=
  (nonempty_arrangement A g).some

end OAI.NumberTheory.BSD.RADCOM.Fan
