module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.BlochKato.Doubling
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Replicated interaction

Diagonal doubling is exact by comparison with one further stage.
Off-diagonal surplus cannot decrease on replacing one register by
two independent copies (halving their generator); but the surplus
is bounded in terms of that generator's norm.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Interaction.Law

open EN Lab _root_.Filter Topology

variable {K : LabelKit} {G H : Geo K} {A B : Lab K}
variable {J : Interaction G H} (h : J.Law)

include h

theorem lip_both (x y : State G A) (z w) :
    dist (J x z) (J y w) ≤ dist z 0 * dist x y + dist z w * dist y 0 :=
  (dist_triangle _ (J y z) _).trans (add_le_add (h.lip_left ..) (h.lip_right ..))

theorem tendsto_J {ι} {l : Filter ι} {f : ι → State G A} {g : ι → State H A} {x z}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => J (f i) (g i)) l (𝓝 (J x z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => h.lip_both ..) ?_
  simpa using ((hg.dist (tendsto_const_nhds (x := 0))).mul (hf.dist (tendsto_const_nhds (x := x)))).add
    ((hg.dist (tendsto_const_nhds (x := z))).mul_const (dist x 0))

section

variable [ReplicaAPI] {d : PosReal}

theorem lim_realizer (x : State (replica d G) A) (z : State (replica d H) A) :
    Tendsto (fun n => repScale d n ^ 2 * J (repRealizer x n) (repRealizer z n))
      UFrame.omega.f (𝓝 ((J.repl d) x z)) := by
  let c := dist z 0 * dist x 0 + 1
  have he := (((repTo_realizer z).dist (repTo_zero ..)).mul
      ((repTo_realizer x).dist (repTo_zero ..))).eventually
    (gt_mem_nhds (show dist z 0 * dist x 0 < c from lt_add_one _))
  apply tendsto_nhds_limUnder

  let u n := repScale d n ^ 2 * J (repRealizer x n) (repRealizer z n)
  have hu : ∀ᶠ n in UFrame.omega.f, u n ∈ Set.Icc (-c) c := by
    filter_upwards [he] with n hn
    refine abs_le.mp ?_
    unfold u
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h.bound ..) (sq_nonneg _)).trans
      ((le_of_eq (by ring)).trans (le_of_lt hn))
  obtain ⟨_, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (UFrame.omega.ultra.map u) hu
  exact ⟨_, h⟩

theorem lim {u : RepSeq G A} {v : RepSeq H A} {x z}
    (hx : RepTo u x) (hz : RepTo v z) :
    Tendsto (fun n => repScale d n ^ 2 * J (u n) (v n)) UFrame.omega.f (𝓝 ((J.repl d) x z)) := by
  apply (h.lim_realizer x z).congr_dist
  have hs := (((repTo_realizer z).dist (repTo_zero ..)).mul ((repTo_realizer x).dist hx)).add
    (((repTo_realizer z).dist hz).mul (hx.dist (repTo_zero ..)))
  rw [dist_self, dist_self, mul_zero, zero_mul, add_zero] at hs
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h.lip_both ..) (sq_nonneg _)).trans (le_of_eq (by ring))

omit [ReplicaAPI] in
theorem rep_sector {n} {C : Lab K} (x : State G (rep n A)) (y : State G (rep n B))
    (u : State G (rep n C)) (z : State H (rep n ((A.prod B).prod C))) :
    J (repTens (repTens x (0 : State G (rep n B))) u) z +
      J (repTens (repTens (0 : State G (rep n A)) y) u) z ≤
        J (repTens (repTens x y) (dilate 2 u)) z := by
  let g := (((rep n).mul A B).prod (.refl (rep n C))).trans ((rep n).mul (A.prod B) C)
  obtain ⟨z, rfl⟩ := push_surjective g z
  have e (x : State G (rep n A)) (y : State G (rep n B)) (u : State G (rep n C)) :
      repTens (repTens x y) u = push g ((x ⊗ₑ y) ⊗ₑ u) := by
    unfold g
    rw [push_trans, push_prod, push_refl]
    rfl
  simp only [e, h.push_both]
  exact h.sector ..

local notation "L" => repTo_realizer

theorem law [IsCone G] : (J.repl d).Law where
  zero_left z := by
    apply tendsto_nhds_unique (h.lim (repTo_zero ..) (L z))
    simp only [h.zero_left, mul_zero]
    exact tendsto_const_nhds
  zero_right x := by
    apply tendsto_nhds_unique (h.lim (L x) (repTo_zero ..))
    simp only [h.zero_right, mul_zero]
    exact tendsto_const_nhds

  lip x y z w := by
    refine le_of_tendsto_of_tendsto'
      (((h.lim (L x) (L z)).sub (h.lim (L x) (L w))).sub
        ((h.lim (L y) (L z)).sub (h.lim (L y) (L w))))
      (((L z).dist (L w)).mul ((L x).dist (L y))) (fun n => ?_)
    simp only [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (h.lip ..) (sq_nonneg _)).trans (le_of_eq (by ring))
  dilate_left x z t ht := by
    refine tendsto_nhds_unique (h.lim ((L x).dilate tendsto_const_nhds) (L z))
      (((h.lim (L x) (L z)).const_mul _).congr fun n => ?_)
    rw [h.dilate_left _ _ ht]
    ring
  push_both e x z := by
    apply tendsto_nhds_unique (h.lim ((L x).push e) ((L z).push e))
    simp only [h.push_both]
    exact h.lim (L x) (L z)
  warm_left x z t := by
    refine tendsto_nhds_unique (h.lim ((L x).warm tendsto_const_nhds) (L z))
      (((h.lim (L x) (L z)).add ((L z).lon.const_mul _)).congr fun n => ?_)
    rw [h.warm_left]
    ring
  warm_right x z t := by
    refine tendsto_nhds_unique (h.lim (L x) ((L z).warm tendsto_const_nhds))
      (((h.lim (L x) (L z)).add ((L x).lon.const_mul _)).congr fun n => ?_)
    rw [h.warm_right]
    ring

  passive_left x y z := by
    apply tendsto_nhds_unique (h.lim ((L x).tens (L y)) ((L z).tens (repTo_zero ..)))
    simp only [repTens, h.push_both, h.passive_left]
    exact h.lim (L x) (L z)
  passive_right x z w := by
    apply tendsto_nhds_unique (h.lim ((L x).tens (repTo_zero ..)) ((L z).tens (L w)))
    simp only [repTens, h.push_both, h.passive_right]
    exact h.lim (L x) (L z)
  sector x y u z := by
    refine le_of_tendsto_of_tendsto'
      ((h.lim (((L x).tens (repTo_zero ..)).tens (L u)) (L z)).add
        (h.lim (((repTo_zero ..).tens (L y)).tens (L u)) (L z)))
      (h.lim (((L x).tens (L y)).tens ((L u).dilate tendsto_const_nhds)) (L z)) fun n => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.rep_sector ..) (sq_nonneg _)
  concave x := by
    constructor
    · exact fun _ _ _ _ _ _ _ => trivial
    · intro z _ w _ t lo hi
      refine le_of_tendsto_of_tendsto'
        (((h.lim (L x) (L z)).const_mul _).add ((h.lim (L x) (L w)).const_mul _))
        (h.lim (L x) ((L z).interp (L w) tendsto_const_nhds)) fun n => ?_
      rw [mul_left_comm, mul_left_comm t, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((h.concave _).2 (Set.mem_univ _) (Set.mem_univ _) lo hi) (sq_nonneg _)

end

theorem swapJ (x : State G A) (y : State G B) (z w) :
    J (x ⊗ₑ y) (z ⊗ₑ w) = J (y ⊗ₑ x) (w ⊗ₑ z) := by
  rw [← h.push_both (.swap _ _), push_swap, push_swap]

public theorem superadd (x : State G A) (y : State G B) (z w) :
    J x z + J y w ≤ J (x ⊗ₑ y) (z ⊗ₑ w) := by
  have h' := h.sector x y (0 : State G B) ((z ⊗ₑ w) ⊗ₑ 0)
  rwa [h.passive_left, h.passive_left, h.passive_left, h.passive_right,
    h.swapJ 0, h.passive_right] at h'

theorem upper (x : State G A) (y : State G B) (z w) :
    J (x ⊗ₑ y) (z ⊗ₑ w) - (J x z + J y w) ≤ dist w 0 * dist x 0 := by
  have h' := h.lip (x ⊗ₑ y) (0 ⊗ₑ y) (z ⊗ₑ w) (z ⊗ₑ 0)
  rw [h.passive_left, h.passive_left, h.swapJ 0, h.passive_right, h.zero_left,
    dist_tens_tens_left, dist_tens_tens_right] at h'
  linarith

variable [IsCone G]

theorem step (x : State G A) (y : State G B) (z w) :
    J (x ⊗ₑ y) (z ⊗ₑ w) ≤
      J (dilate (1/2) (x ⊗ₑ x) ⊗ₑ y) ((z ⊗ₑ z) ⊗ₑ w) := by
  have k : J ((0 ⊗ₑ x) ⊗ₑ y) ((z ⊗ₑ z) ⊗ₑ w) = J (x ⊗ₑ y) (z ⊗ₑ w) := by
    rw [← h.push_both (.assoc _ _ _), push_assoc, push_assoc, h.swapJ, h.passive_right]
  have k' : J ((x ⊗ₑ 0) ⊗ₑ y) ((z ⊗ₑ z) ⊗ₑ w) = J (x ⊗ₑ y) (z ⊗ₑ w) := by
    rw [← h.push_both ((Gate.swap _ _).prod (.refl _)), push_prod, push_prod,
      push_swap, push_swap, push_refl, push_refl, k]
  have h' := h.sector x x y ((z ⊗ₑ z) ⊗ₑ w)
  rw [k', k] at h'
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)

  rw [two_mul, ← h.dilate_left _ _ (by norm_num : (0 : ℝ) ≤ 2), dilate_tens,
    dilate_dilate _ (by norm_num) (by norm_num),
    show 2*(1/2 : ℝ) = 1 by norm_num, one_dilate]
  exact h'

theorem adds_of_diag
    (hd : ∀ {A} (x : State G A) z, J (x ⊗ₑ x) (z ⊗ₑ z) = 2 * J x z) : J.Adds := by
  intro A B x y z w
  have hull (n : ℕ) : J (x ⊗ₑ y) (z ⊗ₑ w) - (J x z + J y w) ≤
      (3/4 : ℝ)^n * (dist w 0 * dist x 0) := by
    induction n generalizing A with
    | zero => simpa using h.upper x y z w
    | succ n ih =>
      specialize ih (dilate (1/2) (x ⊗ₑ x)) (z ⊗ₑ z)
      rw [h.dilate_left _ _ (by norm_num), hd, ← mul_assoc (1/2),
        show (1/2 : ℝ)*2 = 1 by norm_num, one_mul, dist_dilate_zero _ (by norm_num)] at ih
      have s : (1/2 : ℝ) * dist (x ⊗ₑ x) 0 ≤ 3/4 * dist x 0 := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, dist_tens_zero_sq, mul_pow]
        nlinarith

      rw [pow_succ]
      linear_combination h.step x y z w + ih + (3/4 : ℝ)^n * dist w 0 * s
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num)).mul_const (dist w 0 * dist x 0)
  rw [zero_mul] at hl
  exact le_antisymm (sub_nonpos.mp (ge_of_tendsto' hl hull)) (h.superadd ..)

variable [ReplicaAPI] (d : PosReal)

omit [IsCone G] in
public theorem repl_lower {k} (x : State G (rep k A)) (z : State H (rep k A)) :
    repScale d k ^ 2 * J x z ≤ J.repl d (repEmbed d x) (repEmbed d z) := by
  apply ge_of_tendsto (h.lim (repTo_further d x) (repTo_further d z))
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop k)] with n hn
  induction n, hn using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_self]
  | succ n hn ih =>
    rw [repFurther_succ _ hn, repFurther_succ _ hn, repScale_succ_sq]
    have s : J (repFurther x n) (repFurther z n) + J (repFurther x n) (repFurther z n) ≤
        J (repNext (repFurther x n)) (repNext (repFurther z n)) :=
      h.superadd ..
    linear_combination ih + (repScale d n ^ 2 / 2) * s

theorem adds : (J.repl d).Adds := by
  apply h.law.adds_of_diag
  intro A x z
  refine le_antisymm ?_ (by rw [two_mul]; exact h.law.superadd ..)
  have hx := repTo_realizer x
  have hz := repTo_realizer z
  apply le_of_tendsto_of_tendsto' (h.lim (hx.tens hx) (hz.tens hz))
    ((h.law.tendsto_J hx.tendsto hz.tendsto).const_mul 2)
  intro n
  rw [repTens, repTens, h.push_both, ← repEmbed_next d (repRealizer x n),
    ← repEmbed_next d (repRealizer z n)]

  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (h.repl_lower d _ _) (by norm_num))
  rw [repScale_succ_sq]
  change repScale d n ^ 2 * J (repNext _) (repNext _) = _
  ring

end OAI.NumberTheory.Langlands.BlochKato.Interaction.Law

namespace OAI.NumberTheory.Langlands.BlochKato

public theorem interaction_pf [ReplicaAPI] : ReplicaInteractionAPI where
  repl_tendsto h _ _ _ _ _ hx hz := h.lim hx hz
  repl_law h := h.law
  repl_adds h := h.adds _

end OAI.NumberTheory.Langlands.BlochKato
