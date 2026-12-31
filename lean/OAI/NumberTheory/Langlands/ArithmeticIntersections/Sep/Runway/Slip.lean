module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Tandem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.CostDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.PageOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Siegel
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Archimedean cost covers the volume gap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep


open Tensor MeasureTheory Filter
open scoped Classical Topology

namespace Runway

variable {S : Type} [PseudoMetricSpace S] {F : Type} [Field F] [NumberField F]

namespace Tandem

variable [ScoreAPI] [ScoreBudgetAPI] {R T C : Type} [Fintype R] [Fintype T] [Fintype C]


variable {r : Runway S} {g : Price S F} {μ : ProbabilityMeasure (Price S F)}
  {v : FinPlace F} {c : ℝ} (h : r.Tandem g μ v c)

include h

variable [Nonempty T] [Nonempty C] (D : Format S T) {x : Tri F R T C}

private lemma adjust (hx : x.Sound) {M : Matrix R R F}
    (hm : Wide M) (mi : ∀ i j, IsIntegral ℤ (M i j))
    (integ : ∀ i, IsIntegral ℤ ((x.row M).entries i))
    (b : ℝ) (l : R → ℝ)
    (arch : ∀ (σ : F →+* ℂ) i, ‖σ ((x.row M).entries i)‖ ≤ Real.exp (b + l i.1)) :
    (r.ofPrice g).val D x ≤ (r.mean μ).val D x + c / v.toPlace.weight *
      (b + Real.log (Fintype.card (R × T × C)) + (∑ i, l i) / Fintype.card R) := by
  have := hx.1
  obtain ⟨N,e⟩ := hm.split
  have hy := hx.row e
  have eq : (x.row M).row N = x := by
    refine Tri.ext ?_ rfl
    ext ⟨i,t⟩ j
    simp only [Tri.row,Matrix.of_apply]
    trans ∑ k, (N * M) i k * x.mat (k,t) j
    · simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    · simp [mul_eq_one_comm.mp e,Matrix.one_apply]
  have a := h.geo.rules.row_le D hy N (by rwa [eq]) 0 (by
    intro i j
    by_cases z : N i j = 0 <;> [simp [z]; simp [Tariff.charge_trivial z]])
  rw [eq,add_zero] at a
  have a' := h.ready.rules.row_le D hx M hy 0 (by
    intro i j; rw [WithBot.coe_zero]; exact h.charge (mi ..))
  rw [add_zero] at a'
  exact a.trans ((h.transfer D hy integ b l arch).trans (add_le_add_left a' _))

private lemma projected (hx : x.Sound)
    {A : Type} [Fintype A] [Nonempty A]
    {P : Matrix R A F} (hp : Wide P) (t : A → T → C → F)
    (eq : ∀ i j k, x.mat (i,j) k = ∑ a, P i a * t a j k)
    (d e : ℕ+) (pi : ∀ i a, IsIntegral ℤ (e.val * P i a))
    (ti : ∀ a j k, IsIntegral ℤ (d.val * t a j k))
    (b : ℝ)
    (arch : ∀ (σ : F →+* ℂ) a j k, ‖σ (t a j k)‖ ≤ Real.exp b) :
    (r.ofPrice g).val D x ≤ (r.mean μ).val D x + c / v.toPlace.weight *
      ((Real.log 4 + Stretch.logBasis F + Real.log d.val + Real.log e.val) +
        b + Real.log (Fintype.card A) + Real.log (Fintype.card R) +
        Real.log (Fintype.card (R × T × C)) + archGram P / Fintype.card R) := by
  have := hx.1
  obtain ⟨Z,u,hz,zi,hu,he,sum⟩ :=
    siegel_rows (hp.smul (Nat.cast_ne_zero.mpr e.2.ne')) pi
  rw [archGram_smul_natCast hp _ e.2.ne', Real.log_mul (by norm_num) (by positivity)] at sum
  let M := (d.val * (e.val : F)) • Z
  have wm : Wide M := hz.smul (mul_ne_zero (Nat.cast_ne_zero.mpr d.2.ne')
    (Nat.cast_ne_zero.mpr e.2.ne'))
  let Q := Z * ((e.val : F) • P)
  have qi (i a) : IsIntegral ℤ (Q i a) := IsIntegral.sum _ (fun j _ => (zi i j).mul (pi j a))
  have entry (i j k) : (x.row M).entries (i,j,k) = ∑ a, Q i a * (d.val * t a j k) := by
    simp only [Tri.entries,Tri.row,Matrix.of_apply,Q,M,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,eq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intros
    apply Finset.sum_congr rfl; intros; ring
  refine (h.adjust D hx wm ?_ ?_
    (Real.log (Fintype.card A) + Real.log d.val + b) (fun i => Real.log (u i)) ?_).trans ?_
  · intro i j
    have f (k : ℕ) : IsIntegral ℤ (k : F) := by
      simpa using (isIntegral_algebraMap (A:=F) (x:=(k:ℤ)))
    exact ((f d.val).mul (f e.val)).mul (zi ..)
  · rintro ⟨i,j,k⟩
    rw [entry]
    exact IsIntegral.sum _ fun a _ => (qi ..).mul (ti ..)
  · rintro σ ⟨i,j,k⟩
    simp only [entry,map_sum,map_mul,map_natCast,Real.exp_add,Real.exp_log (by positivity :
      (0 : ℝ) < d.val)]
    rw [Real.exp_log (by positivity),Real.exp_log (zero_lt_one.trans_le (hu i))]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => u i * (d.val * Real.exp b)) ?_).trans
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact le_of_eq (by ring)
    intro a _
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    gcongr
    · exact zero_le_one.trans (hu i)
    · exact he ..
    exact arch ..
  · have := div_le_div_of_nonneg_right sum (by positivity : (0 : ℝ) ≤ Fintype.card R)
    simp only [add_div,mul_div_cancel_left₀ _ (by positivity : (Fintype.card R : ℝ) ≠ 0)] at this
    gcongr 2
    · exact div_nonneg h.pos.le v.toPlace.weight_pos.le
    · exact (add_le_add_right this _).trans (le_of_eq (by ring!))

end Tandem

/-- Comparison data for sequences of multisite volumes. -/
structure Slip (r : Runway S) (U : Ultrafilter ℕ+)
    (g : ℕ+ → Price S F) (μ : ℕ+ → ProbabilityMeasure (Price S F))
    (v : FinPlace F) (z : ℝ) : Prop where
  top : U.toFilter ≤ atTop
  atK (K) : r.Tandem (g K) (μ K) v (z / K.val)

namespace Slip

variable [ScoreAPI]
  {r : Runway S} {U : Ultrafilter ℕ+}
  {g : ℕ+ → Price S F} {μ : ℕ+ → ProbabilityMeasure (Price S F)}
  {v : FinPlace F} {z : ℝ}
  (h : r.Slip U g μ v z)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A E : Row s.C} {a b : ℝ}

include h

lemma lower (x : s.Page p A) (D : Format S (s.Tape p A.grade))
    (hg : Tendsto (fun K => (r.ofPrice (g K)).val D (x.tri K)) U (𝓝 a))
    (hl : Tendsto (fun K => (r.mean (μ K)).val D (x.tri K)) U (𝓝 b)) :
    b ≤ a := by
  obtain ⟨d,hd⟩ := x.prepared.bd.denom
  simpa using le_of_tendsto_of_tendsto' hl (hg.sub
    (((tendsto_const_nhds (x:=z)).div_atTop (tendsto_pnat.mono_left h.top)).mul_const _))
    (fun K => (h.atK K).majorize D (x.sound K) (Nat.cast_ne_zero.mpr d.2.ne')
      (fun _ => hd ..))

lemma upper [ScoreBudgetAPI] (x : s.Page p A) (f : A.Proj E) (hx : x.Small)
    (D : Format S (s.Tape p E.grade))
    (hg : Tendsto (fun K => (r.ofPrice (g K)).val D ((x.proj f).tri K)) U (𝓝 a))
    (hl : Tendsto (fun K => (r.mean (μ K)).val D ((x.proj f).tri K)) U (𝓝 b)) :
    a ≤ b + z / v.toPlace.weight * s.unitCost U f := by
  obtain ⟨d,hd⟩ := hx.denom
  obtain ⟨q,hq,ha⟩ := hx.arch
  obtain ⟨e,he⟩ := (s.bd f.hom).denom
  let c := Real.log 4 + Stretch.logBasis F + Real.log d.val + Real.log e.val
  have t1 := (tendsto_const_nhds (x:=c)).div_atTop (tendsto_pnat.mono_left h.top)
  have t2 := (hq.tendsto rfl).mono_left h.top
  have t3 := (s.size A.obj).tendsto_log_card h.top
  have t4 := (s.size E.obj).tendsto_log_card h.top
  have : ∀ K, Nonempty (x.code.col K) := fun K => (x.sound K).col_nonempty
  have t5 := ((s.size E.obj).prod ((SizeBD.const (s.Tape p E.grade)).prod
    x.prepared.size)).tendsto_log_card h.top
  have t6 : Tendsto (fun K => archGram (s.ev f.hom K) / Fintype.card (s.I E.obj K) / K.val)
      U (𝓝 (s.unitCost U f)) := by
    refine ((s.tendsto_cost h.top f).div_const E.dim).congr ?_
    intro K
    rw [s.costAt_eq_dim,mul_div_cancel_left₀ _ E.dim_pos.ne']
  have t := ((((t1.add t2).add t3).add t4).add t5).add t6
  simp only [zero_add] at t
  refine le_of_tendsto_of_tendsto' hg (hl.add (t.const_mul (z / v.toPlace.weight))) ?_
  intro K
  have hp := s.wide_ev f K
  let m i j k := (x.tri K).mat (i,(Assay.tapeCast p f.same).symm j) k
  have : Nonempty ((x.proj f).code.col K) := by change Nonempty (x.code.col K); infer_instance
  refine ((h.atK K).projected D ((x.proj f).sound K) hp m (fun _ _ _ => rfl)
    d e (he K) (fun _ _ _ => hd ..) (q K) (fun _ _ _ _ => ha ..)).trans ?_
  apply add_le_add_right
  apply le_of_eq
  ring!

end Slip
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
