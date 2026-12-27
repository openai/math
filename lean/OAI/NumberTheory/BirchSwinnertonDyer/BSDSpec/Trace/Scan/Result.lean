module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Recognition
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Edges
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Class
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame

/-!
# Rounding
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Abelian Moment Recognition Sums Sonar BSD Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {A B : Points K}

/-! ### Error of the point-count estimate -/

section
open Real

local notation "N" => Abelian.q

private def signal (A : Points K) (v : FinitePrime K) (j : ℕ) : ℂ :=
  (N v : ℂ)^j * (1 - (A.normalized v j : ℂ))

private lemma control (hA : A.IsAV) :
    ∃ a > (0:ℝ), ∀ v, ‖signal A v 1 - tones A.euler v 1‖ ≤ a ∧
      ‖tones A.euler v 1‖ ≤ a * √(N v) ∧ ‖signal A v 1‖ ≤ a * √(N v) := by
  obtain ⟨C,e⟩ := hA.count_error
  let d := ((2*A.dim : ℕ) : ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨d+(|C|+1),by positivity, fun v => ?_⟩
  have l : 1 ≤ √(N v) := one_le_sqrt.mpr (by linarith [q_two (goodQ_q K) v])
  have t : ‖tones A.euler v 1‖ ≤ d * √(N v) :=
    (hA.wellTuned v).norm_jet 1 |>.trans (by rw [pow_one])
  have s : ‖signal A v 1 - tones A.euler v 1‖ ≤ |C|+1 :=
    (e v 1 Nat.one_pos).trans (by linarith [le_abs_self C])
  rw [add_mul]
  refine ⟨s.trans (le_add_of_nonneg_left hd),
    t.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  linarith [norm_le_norm_sub_add (signal A v 1) (tones A.euler v 1),
    le_mul_of_one_le_right (show 0 ≤ |C|+1 by positivity) l]

private lemma tensor_error (hA : A.IsAV) (hB : B.IsAV) :
    ∃ a > (0:ℝ), ∀ v, ‖(mixedCount A B v : ℂ) - mixed A B v‖ ≤ a / √(N v) := by
  obtain ⟨a,ha,cA⟩ := control hA
  obtain ⟨b,hb,cB⟩ := control hB
  refine ⟨2*a*b, by positivity, fun v => ?_⟩
  have pv := q_pos (goodQ_q K) v
  have nv : (N v : ℂ) ≠ 0 := by exact_mod_cast pv.ne'
  rw [show (mixedCount A B v : ℂ) = signal A v 1 * signal B v 1 / N v by
      unfold mixedCount signal; push_cast; field_simp,
    mixed, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ pv]
  rw [show 2*a*b / √(N v) * (N v : ℝ) =
      a * (b * √(N v)) + (a * √(N v)) * b by
        field_simp; rw [sq_sqrt pv.le]; ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tones A.euler v 1 * signal B v 1) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  exact add_le_add (mul_le_mul (cA v).1 (cB v).2.2 (norm_nonneg _) ha.le)
    (mul_le_mul (cA v).2.1 (cB v).1 (norm_nonneg _) (by positivity))

private lemma twice_error (hA : A.IsAV) :
    ∃ a > (0:ℝ), ∀ v, ‖(twiceCount A v : ℂ) - twice A v‖ ≤ a / (N v : ℝ) := by
  obtain ⟨C,e⟩ := hA.count_error
  refine ⟨|C|+1, by positivity, fun v => ?_⟩
  have pv := q_pos (goodQ_q K) v
  have nv : (N v : ℂ) ≠ 0 := by exact_mod_cast pv.ne'
  rw [show (twiceCount A v : ℂ) = signal A v 2 / N v by
      unfold twiceCount signal; push_cast; field_simp,
    twice, ← sub_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((e v 2 (by decide)).trans (by linarith [le_abs_self C])) pv.le

private lemma combine_bound (r : Row) (x x' y y' z z' : ℂ) :
    ‖combine r x y z - combine r x' y' z'‖ ≤ ‖x-x'‖ + (‖y-y'‖ + ‖z-z'‖) := by
  cases r <;> simp only [combine]
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← sub_div, add_sub_add_comm, norm_div]
    refine (div_le_self (by positivity) (by norm_num)).trans ?_
    exact (norm_add_le ..).trans (le_add_of_nonneg_left (by positivity))
  · rw [← sub_div, sub_sub_sub_comm, norm_div]
    refine (div_le_self (by positivity) (by norm_num)).trans ?_
    exact (norm_sub_le ..).trans (le_add_of_nonneg_left (by positivity))
  · rw [← add_assoc]
    exact le_add_of_nonneg_left (by positivity)

private lemma count_error (hA : A.IsAV) (hB : B.IsAV) (r : Row) :
    ∃ C > (0 : ℝ), ∀ v, ‖countTerm A B r v - term r A B v‖ ≤ C * (N v : ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨a,ha,h⟩ := tensor_error hA hB
  obtain ⟨b,hb,i⟩ := tensor_error hA hA
  obtain ⟨c,hc,j⟩ := twice_error hA
  refine ⟨a+(b+c), by positivity, fun v => ?_⟩
  have pv := q_pos (goodQ_q K) v
  rw [Real.rpow_neg pv.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, add_div, add_div]
  apply (combine_bound ..).trans
  refine add_le_add (h v) (add_le_add (i v) ((j v).trans ?_))
  gcongr
  rw [sqrt_le_left pv.le]; nlinarith [q_two (goodQ_q K) v]

end

/-! ### Recovery -/

variable {d : ℕ}

private lemma gain_half {m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    gain K d m ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [cost_lower K hd hm])

private lemma via_counts {F : Frame K} {p : Set F.V} {γ : ℝ} {r : Row} {z : ℂ}
    (hA : A.IsAV) (hB : B.IsAV) (hc : γ ≤ 1/2)
    (t : OnTarget F.q p γ (fun v => term r A B (F.index v)) z) :
    OnTarget F.q p γ (fun v => countTerm A B r (F.index v)) z := by
  obtain ⟨C,hC,e⟩ := count_error hA hB r
  refine t.close hc hC (fun v => ?_)
  rw [F.q_eq]
  exact e _

variable [Places K] {s : Set (FPlace K)}
local notation "fr" => (standard K)

section Bounds
variable (hA : A.IsAV) (hB : B.IsAV)
  (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d) (hs : s ∈ cofinite)
include hA hB hd ha hb hs

private lemma whole_hit (r : Row) :
    OnTarget (fr).q s (gain K d 1) (fun v => term r A B ((fr).index v)) (target r A B) := by
  rw [gain, ← saving_cost K hd Nat.one_pos]
  apply whole_target hs
  let L := law A B hA hB
  obtain ⟨δ,hδ⟩ := L.dagger
  obtain ⟨π,hπ,ho⟩ := terminal (G := Galois K)
  have t := L.rate δ hδ r d hd ha hb π hπ ho (fun _ => 1) (fun _ _ => rfl)
    (fun v => term r A B ((fr).index v)) (.of_forall fun _ => (one_mul _).symm)
  rw [← L.character_mean δ hδ r]
  simpa only [one_mul,Fintype.card_unit] using t

private lemma whole (r : Row) :
    Recovers fr A B r s (gain K d 1) (target r A B) := by
  have t := whole_hit hA hB hd ha hb hs r
  have z := (law A B hA hB).target_int r
  exact ⟨t.score z, (via_counts hA hB (gain_half hd Nat.one_pos) t).score z⟩

private lemma tensor_counts :
    OnTarget (fr).q s (gain K d 1)
      (fun v => mixedCount A B ((fr).index v)) (A.homDim B) :=
  via_counts hA hB (gain_half hd Nat.one_pos) (whole_hit hA hB hd ha hb hs .tensor)

private lemma distance_score :
    Score (fr).q s (gain K d 1) (fun v => distanceCount A B ((fr).index v)) (distSq A B) := by
  refine OnTarget.score ?_ ⟨_,rfl⟩
  have aa := tensor_counts hA hA hd ha ha hs
  have bb := tensor_counts hB hB hd hb hb hs
  have ab := tensor_counts hA hB hd ha hb hs
  convert! (aa.add bb).add (ab.add ab).neg using 1
  · ext1
    unfold mixedCount distanceCount
    push_cast
    ring
  · unfold distSq
    push_cast
    ring

end Bounds

variable {D : Type} [Group D]

omit [Places K] in
private lemma mean_label [Fintype D] (π : Galois K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (χ : Galois K → ℂ) (hc : Central χ) (hf : Factors π χ)
    (g : Galois K) :
    mean (fun u => label (π g) (π u) * χ u) = χ g * (𝔼 x, label (π g) x) := by
  have point (u) : label (π g) (π u) * χ u = χ g * label (π g) (π u) := by
    by_cases h : IsConj (π u) (π g)
    · obtain ⟨x,hx⟩ := isConj_iff.mp h
      obtain ⟨y,rfl⟩ := hπ x
      rw [mul_comm, ← hc y u, hf _ g (by simpa only [map_mul,map_inv] using hx)]
    · have : label (π g) (π u) = 0 := Set.indicator_of_notMem (s := {y | IsConj y (π g)}) h _
      rw [this,zero_mul,mul_zero]
  rw [← mean_finite π hπ ho]
  simp_rw [point]
  exact MeasureTheory.integral_const_mul _ _

private lemma via_class [Fintype D] (hA : A.IsAV) (hB : B.IsAV)
    (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d) (hs : s ∈ cofinite)
    (π : Galois K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (δ) (hδ : A.IsDagger δ) (r) (hf : Factors π (character r A B δ))
    (g : Galois K) :
    Recovers fr A B r (inClass fr s π (π g)) (gain K d (Fintype.card D))
      (character r A B δ g) := by
  let L := law A B hA hB
  have hm : 0 < Fintype.card D := Fintype.card_pos
  suffices t : OnTarget (fr).q (inClass fr s π (π g)) (gain K d (Fintype.card D))
      (fun v => term r A B ((fr).index v)) (character r A B δ g) by
    have z := L.character_int δ hδ r g
    exact ⟨t.score z, (via_counts hA hB (gain_half hd hm) t).score z⟩
  obtain ⟨a,pa,eq⟩ := label_mass (π g)
  rw [gain, ← saving_cost K hd hm]
  apply OnTarget.of_rate (standard_goodQ K) pa
  · rw [← eq]
    exact class_rate hs (by linarith [cost_lower K hd hm]) π hπ ho _
  · rw [← eq, ← mean_label π hπ ho _ (L.character_central δ hδ r) hf g]
    exact L.rate δ hδ r d hd ha hb π hπ ho _ (label_central _) _ (label_eval hs π _ _)

omit [Places K] in
private lemma factors3 {F : Frame K} (L : Law F A B) (M : Law F A A)
    (π : Galois K →* D)
    (h : ∀ g, π g = 1 → Fixes3 A g ∧ Fixes3 B g)
    (δ : DaggerOp A) (r : Row) :
    Factors π (character r A B δ) := by
  intro g g' he
  let u := g * g'⁻¹
  obtain ⟨a,b⟩ := h u (by rw [show u = g * g'⁻¹ from rfl, map_mul, map_inv, he, mul_inv_cancel])
  rw [show g = u * g' by unfold u; group]
  unfold character schar chi
  rw [L.action.2, M.action.2, L.three u a b, M.three u a a, one_mul, one_mul]

theorem recognizes : Recognition.Goal canonical := by
  intro k _ _ A B hA hB d hd ha hb s hs
  let := choices k
  change Accuracy (standard k) A B d s
  exact ⟨whole hA hB hd ha hb hs, distance_score hA hB hd ha hb hs,
    fun π => via_class hA hB hd ha hb hs π,
    fun π h δ _ => factors3 (law A B hA hB) (law A A hA hA) π h δ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
