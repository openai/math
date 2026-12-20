module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialize
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Shrink
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Amp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Building a germ

Choosing levels and padded conditionals at shrinking balls around
the support point.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}
  {κ : Type*} {H : Ultrafilter κ} {p : c.S.Fine}

open Set Filter Topology
open scoped Classical

private structure Plan (g : Gauges c.S Z) (H : Ultrafilter κ) (p : c.S.Fine) where
  n : κ → ℕ
  pos (k) : 0 < n k
  level (m : ℕ) : 0 < m → ∀ᶠ k in H, m ∣ n k
  J : κ → Set c.S.Fine
  thick (k) : g.Thick (J k)
  shrink : Tendsto J H (𝓝 p).smallSets
  A : κ → D.C.Ob
  neutral (k) : D.Neutral (A k)
  rank (k) : g.weight (J k) * D.r (A k) = 1

namespace Plan

variable (q : Plan g H p)

private theorem pos' (k) : 0 < (q.n k : ℝ) := Nat.cast_pos.mpr (q.pos k)

private def rescale (k : κ) (u : ℍˣ) : ℍˣ :=
  Units.mk0 ((q.n k : ℝ)⁻¹ • (u : ℍ))
    (smul_ne_zero (inv_ne_zero (q.pos' k).ne') u.ne_zero)

private def row (k : κ) (ρ : Setting Z) : Setting Z := ρ.remap (q.rescale k) id

private theorem row_val (k) (ρ : Setting Z) (s : Z → ℍ) :
    (q.n k : ℝ) • (q.row k ρ).val s = ρ.val s := by
  cases ρ with
  | hor u => exact smul_inv_smul₀ (q.pos' k).ne' (u : ℍ)
  | vert u z =>
    change _ • (((q.n k : ℝ)⁻¹ • (u : ℍ)) * s z) = (u : ℍ) * s z
    rw [smul_mul_assoc, smul_inv_smul₀ (q.pos' k).ne']

private def germ (d : c.Condition) : c.Germ κ where
  v i := (c.S.frame p).vec (Pi.single i 1)
  n := q.n
  unary k ρ := (d.unary (q.row k ρ) (q.J k)).amp (q.A k)
  pair k ρ τ := (d.rect (q.row k ρ) (q.row k τ) (q.J k) (q.J k)).amp (q.A k * q.A k)

private theorem basis (d : c.Condition) :
    Function.Bijective (fun x : I → ℝ => ∑ i, x i • (q.germ d).v i) := by
  convert c.S.bijective_frame p using 1
  ext x : 1
  simp only [germ, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem cast_test (d : c.Condition) (k i) :
    (fun j => ((q.germ d).basisTest k i j : ℝ)) =
      (q.n k : ℝ) • (Pi.single i 1 : I → ℝ) := by
  ext j
  by_cases j = i <;> simp [Germ.basisTest, germ, *]

variable {Z' : Type*} {s' : Z' → ℍ} {r : κ → Z' → Z}
  (hr : ∀ z, Tendsto (fun k => s (r k z)) H (𝓝 (s' z)))
  (h' : ∀ z, s' z ≠ 0)

private def sample (r : κ → Z' → Z) (ρ : Setting Z') (k : κ) : Setting Z :=
  q.row k (ρ.remap id (r k))

include hr in
private theorem sample_val (ρ : Setting Z') :
    Tendsto (fun k => (q.n k : ℝ) • (q.sample r ρ k).val s) H (𝓝 (ρ.val s')) := by
  simp only [sample, q.row_val]
  cases ρ with
  | hor _ => exact tendsto_const_nhds
  | vert _ z => exact tendsto_const_nhds.mul (hr z)

variable [D.Core] [D.C.Linear KB] {R : ℝ}
  (hd : d.Good L) (hg : Calibrated L d g s R p)

include hg

omit [D.C.Linear KB] in
private theorem pair_rank (k) :
    g.mass (q.J k ×ˢ q.J k) * D.r (q.A k * q.A k) = 1 := by
  rw [hg.sound.mass_rect (q.thick k).meas (q.thick k).meas, D.r_mul,
    mul_mul_mul_comm, q.rank, mul_one]

omit hg [D.C.Linear KB] in
private theorem pad_d {A B : D.C.Ob} (h : D.Bundle A) (n : D.Neutral B)
    {w t : ℝ} (e : w * D.r B = 1) (d : D.d A = w * t) :
    D.d (A*B) = t := by
  rw [D.d_mul h, n.eq, mul_zero, zero_add, d, mul_right_comm, e, one_mul]

include hr hd

private theorem unary_limit (ρ : Setting Z') (i : I) :
    Tendsto (fun k => D.d (((q.germ d).unaryRow r ρ k).obj
      (c.unaryLine ((q.germ d).basisTest k i))))
      H (𝓝 (‖(q.germ d).reading s' ρ i‖ ^ 2)) := by
  have t := Gauges.tendsto_unary q.thick q.shrink (q.sample_val hr ρ)
    hg.score (Pi.single i 1)
  refine (t.pow 2).congr' (Eventually.of_forall fun k => ?_)
  rw [← q.cast_test d]
  exact (pad_d ((hd.unary (q.sample r ρ k) (q.J k)).ex.bundle _) (q.neutral k)
    (q.rank k) (hg.accounts.unary ..)).symm

include h' in
private theorem pair_limit (ρ τ : Setting Z') (i j : I) :
    Tendsto (fun k => D.d (((q.germ d).pairRow r ρ τ k).obj
      (c.pairLine ((q.germ d).basisTest k i) ((q.germ d).basisTest k j))))
      H (𝓝 (‖(q.germ d).reading s' ρ i + (q.germ d).reading s' τ j‖ ^ 2)) := by
  have t := Gauges.tendsto_pair q.thick q.shrink (q.sample_val hr ρ) hg.score
    (q.sample_val hr τ) (ρ.val_ne h') hg.fine hg.sound (Pi.single i 1) (Pi.single j 1)
  refine (t.pow 2).congr' (Eventually.of_forall fun k => ?_)
  rw [← q.cast_test d, ← q.cast_test d]
  have m := (q.thick k).meas
  exact (pad_d ((hd.rect _ _ m m).ex.bundle _) ((q.neutral k).mul (q.neutral k))
    (q.pair_rank hg k) (hg.accounts.rect hd _ _ m m _ _)).symm

omit hr in
private theorem slope_step (ρ : Setting Z) (x : I → ℤ) (k : κ) (b : ℝ)
    (h : ∀ l ∈ q.J k, ‖c.reading s ρ x l‖ ^ 2 ≤ b) :
    let F := (d.unary ρ (q.J k)).amp (q.A k)
    (D.slope (F.obj (c.unaryLine x))).call b = 0 ∧
    (D.slope (F.obj (-c.unaryLine x))).put (-b) = 0 := by
  have u := hg.rigid.call ρ x (Or.inl rfl) (q.thick k).meas b
    (by simpa only [Int.cast_one, one_mul])
  have v := hg.rigid.put ρ x (Or.inr rfl) (q.thick k).meas (-b)
    (by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_le_neg_iff])
  have f := (hd.unary ρ (q.J k)).ex
  dsimp only
  constructor
  · rw [one_smul, ← SLaw.upper_iff] at u
    rw [LineAction.amp_obj, D.slope_mul (f.bundle _) (q.neutral k).bundle]
    have u' := u.mul (q.neutral k).upper
    rw [add_zero] at u'
    exact u'.call
  · rw [neg_smul, one_smul, ← SLaw.lower_iff] at v
    rw [LineAction.amp_obj, D.slope_mul (f.bundle _) (q.neutral k).bundle]
    have v' := v.mul (q.neutral k).lower
    rw [add_zero] at v'
    exact v'.put

include h'
variable [D.C.Compatible KB]

private theorem good : (q.germ d).Good r H s' where
  basis := q.basis d
  pos := q.pos
  level := q.level
  ex k _ := (hd.unary ..).ex.amp (q.neutral k).bundle
  lin _ _ := (hd.unary ..).lin.amp _
  neutral k _ := (hd.unary ..).neutral.mul (q.neutral k)
  rank k ρ l := by
    change D.r (((d.unary (q.row k ρ) (q.J k)).amp _).obj l) = 1
    rw [LineAction.amp_obj, D.r_mul, hg.accounts.rank hd, q.rank]
  ex_pair k _ _ :=
    (hd.rect _ _ (q.thick k).meas (q.thick k).meas).ex.amp
      ((q.neutral k).bundle.mul (q.neutral k).bundle)
  lin_pair k _ _ :=
    (hd.rect _ _ (q.thick k).meas (q.thick k).meas).lin.amp _
  rank_pair k ρ τ l := by
    dsimp only [germ]
    rw [LineAction.amp_obj, D.r_mul, hg.accounts.rect_rank hd _ _ (q.thick k).meas (q.thick k).meas]
    exact q.pair_rank hg k
  product k ρ τ := by
    obtain ⟨_,h⟩ := hd.product (q.row k ρ) (q.row k τ) (q.thick k).meas (q.thick k).meas
    exact h.amp _ _
  unary := q.unary_limit hr hd hg
  pair := q.pair_limit hr h' hd hg
  slopes ρ i m := by
    let x : I → ℝ := (m:ℝ) • Pi.single i 1
    let v := c.S.read (ρ.val s') p x
    refine ⟨(1 + ‖v‖)^2, ?_⟩
    filter_upwards [Gauges.near q.shrink (q.sample_val hr ρ) x zero_lt_one] with k hk
    refine q.slope_step hd hg (q.sample r ρ k) _ k _ (fun l hl => ?_)
    have cast : (fun j => (((m • (q.germ d).basisTest k i) j : ℤ) : ℝ)) =
        (q.n k : ℝ) • x := by
      unfold x
      rw [smul_comm, ← q.cast_test d]
      ext; simp
    rw [reading, cast]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_norm_sub_add _ v).trans (add_le_add (hk l hl) le_rfl)) _

end Plan

private theorem plan [FreeUl H] {Vis} (hP : CanPad d g Vis)
    (hp : ∀ {r : ℝ}, 0 < r → g.Thick (Metric.ball p r)) :
    ∃ q : Plan g H p, ∀ k, Vis ((q.germ d).unary k) := by
  obtain ⟨m,t⟩ := FreeUl.exists_tendsto (U := H)
  let r := fun k => 1 / ((m k : ℝ) + 1)
  let J := fun k => Metric.ball p (r k)
  have thick (k) : g.Thick (J k) := hp (by unfold r; positivity)
  have shrink : Tendsto J H (𝓝 p).smallSets := by
    refine tendsto_smallSets_iff.mpr fun V hv => ?_
    obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp hv
    have rt : Tendsto r H (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp t
    filter_upwards [rt.eventually (ge_mem_nhds hε)] with k hk
    exact (Metric.ball_subset_ball hk).trans u
  choose A hn hr vis using fun k => hP (J k) (thick k)
  refine ⟨⟨fun k => (m k).factorial, fun _ => Nat.factorial_pos _, ?_,
    J,thick,shrink,A,hn,hr⟩, fun k => vis k _⟩
  intro n npos
  filter_upwards [t.eventually (eventually_ge_atTop n)] with k hk
  exact Nat.dvd_factorial npos hk

public theorem specialization : SpecializeThm where
  specialize hd hg hP _ H _ _ hr h' := by
    obtain ⟨q,hq⟩ := plan (H:=H) hP hg.ball
    exact ⟨_, q.good hr h' hd hg, hq⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
