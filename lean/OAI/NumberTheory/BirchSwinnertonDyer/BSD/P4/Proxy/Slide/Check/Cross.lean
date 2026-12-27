module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Loom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coupled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot
import Mathlib.Analysis.Complex.Schwarz

/-!
# Pay both jets on a small disk

Once the marker side has been handled, yielding suppression
at the rounded marker jet on a small path disk, use Cauchy
and the deep correction estimate to conclude joint suppression.

Uses a pivot basis like the frame projection of Masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check

open Masks Interp Interp.Propagation BSD.Common Filter
open CategoryTheory
open scoped BSD.Common.Analytic

open BSD.P2
open Real (exp)

/-- Correction via a pivot, commuting with readings in the other factor. -/
private lemma pivot_residual {D B : Type} [Fintype B]
    (W : Submodule ℂ (B → ℂ)) (V : Submodule ℂ (D → ℂ))
    (x : D × B → ℂ) (hx : x ∈ cols B V) :
    ∃ y : D × B → ℂ, (∀ d, (fun j => y (d, j)) ∈ W) ∧ (∀ j, col j (x-y) ∈ V) ∧
      ∀ (f : (D → ℂ) →ₗ[ℂ] ℂ) (v : B → ℂ), (fun j => f (col j x) - v j) ∈ W →
        ∀ j, ‖f (col j (x-y))‖ ≤ (1 + Fintype.card B) * ‖v‖ := by
  let p := BSD.Linear.pivot W
  let u i j := (p.basis i).val j
  let y (ij : D × B) := ∑ i, u i ij.2 * x (ij.1, p.key i)
  have yc (j : B) : col j (x-y) = col j x - ∑ i, u i j • col (p.key i) x := by
    ext d
    simp [col, y, Finset.sum_apply]
  refine ⟨y, fun d => ?_, fun j => ?_, fun f v h j => ?_⟩
  · exact p.cols_mulVec_mem (fun i => x (d, p.key i))
  · rw [yc]
    exact V.sub_mem (col_mem hx j) (V.sum_mem (fun i _ => V.smul_mem _ (col_mem hx (p.key i))))
  · have hh := congrFun (p.cols_mulVec_pick _ h) j
    change ∑ i, u i j * (f (col (p.key i) x) - v (p.key i)) = f (col j x) - v j at hh
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hh
    rw [yc, map_sub, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hh' := sub_eq_sub_iff_sub_eq_sub.mp hh.symm
    rw [hh', add_mul, one_mul]
    refine (norm_sub_le ..).trans (add_le_add (norm_le_pi_norm _ _) ?_)
    have hle (i) : ‖u i j * v (p.key i)‖ ≤ ‖v‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (p.norm_le i j)).trans (norm_le_pi_norm _ _)
    refine (norm_sum_le_of_le _ (fun i _ => hle i)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast Fintype.card_le_of_injective _ p.key_injective) (norm_nonneg _)

def smallDisk (p : Param) : Set ℂ := Metric.closedBall 0 (exp (-3*p.q))

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  {p : Param} {P : Package S U u} {σ : Emb} {n : ℕ+} {k : ℕ}

local notation "Scol" => S.Col n p.w k
local notation "C" => Backdrop.scene (P.back σ)

lemma small_radius (hp : p.Valid P.K) (i : ι) :
    exp (-3*p.q) ≤ ((P.back σ).dest i).r / 2 :=
  (Real.exp_le_exp.mpr (by linarith only [hp.log, hp.q] : -3*p.q ≤ -P.K)).trans
    (P.price σ i).large

lemma small_sub (hp : p.Valid P.K) (i : ι) :
    smallDisk p ⊆ ((P.back σ).dest i).disk :=
  Metric.closedBall_subset_closedBall (small_radius hp i)

lemma Calibrated.close (hp : p.Valid P.K)
    {bad : Set (S.Index n)} {g f c} (h : Calibrated p P σ bad c g f)
    (i : ι) (a : (U i).I) {z} (hz : z ∈ smallDisk p) :
    let d := ((P.back σ).dest i).d a
    ‖f (d z)‖ ≤ p.ρ ∧ ‖f (d z) - f (d 0)‖ ≤ exp (-p.q) := by
  let N := (P.back σ).dest i
  let F := f ∘ N.d a
  have hz' : z ∈ Metric.ball 0 N.r := disk_sub N (small_sub hp i hz)
  have hK := one_pos.trans_le P.ge
  have cheap : ∀ w ∈ Metric.ball 0 N.r, ‖F w‖ ≤ p.ρ :=
    fun w hw => h.bound _ ((C).core_mem (N.core a hw) (by positivity))
  refine ⟨cheap z hz', ?_⟩
  change ‖F z - F 0‖ ≤ _
  rw [← dist_eq_norm]
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2)
    (h.hol _ _ (N.plot a)).differentiableOn ?_ hz').trans ?_
  · intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le ..).trans ((add_le_add (cheap w hw)
      (cheap 0 (Metric.mem_ball_self N.pos))).trans (by linarith only [hp.ρ1]))
  · have low : 2 / N.r ≤ exp P.K := by
      rw [div_le_iff₀ N.pos, ← inv_mul_le_iff₀ (Real.exp_pos P.K), ← Real.exp_neg,
        ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact (P.price σ i).large
    refine (mul_le_mul low (Metric.mem_closedBall.mp hz) dist_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hp.log, hp.q]

/-- Subspace suitable for paying path correction. -/
def Funded (p : Param) (P : Package S U u) (σ : Emb) (i : ι)
    (V : Submodule ℂ (S.Col n p.w k → ℂ)) : Prop :=
  ∀ x ∈ V, ∀ a : (U i).Index n,
    (∀ z ∈ smallDisk p, ‖(P.dst σ i).view a x z‖ ≤ e k (-10*p.L)) →
    ∃ y, ‖y‖ ≤ e k (-p.L) ∧ JetZero (S.pencil n) (S.width n p.w) σ k
      (S.point n a.pt) ((U i).depth p.w a * p.r) (x-y)

lemma funded (hp : p.Valid P.K) (n : ℕ+) (i : ι) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ V : Submodule ℂ (S.Col n p.w m.factorial → ℂ),
      DimGE V (1-δ) ∧ Funded p P σ i V := by
  have hk := one_pos.trans_le P.ge
  have hr := one_pos.trans_le hp.r
  have hq : 0 < p.q := by linarith only [hp.q]
  have hw : (0:ℝ) < p.w := by exact_mod_cast hp.w
  have cost : p.r * (3*p.q*P.K) * p.w ≤ 1 := by
    rw [mul_comm p.r]
    refine hp.cost.trans' ?_
    have : p.r ≤ p.r^2 := by nlinarith only [hp.r]
    gcongr
    norm_num
  filter_upwards [P.deep σ i n hp.w hp.r δ hδ] with m h
  obtain ⟨V, hV, h⟩ := h
  refine ⟨V, hV, fun x hx a cheap => ?_⟩
  obtain ⟨y, hy, jet⟩ := h x hx a
  have cauchy := Package.cauchy (P.price σ i) a x hp.w hr.le (Real.exp_pos _)
    (small_radius hp i) (show 0 ≤ 3*p.q*P.K by positivity) (by
      rw [Real.log_exp, neg_mul 3, neg_neg]
      gcongr
      exact (P.price σ i).mult a) cheap
  refine ⟨y, hy.trans ((mul_le_mul_of_nonneg_left cauchy (Real.exp_pos _).le).trans ?_), jet⟩
  rw [← Real.exp_add, ← mul_add]
  exact e_mono (by linarith only [hp.L, hp.cost₁ P.ge, cost])

lemma Funded.pair {i : ι} {V : Submodule ℂ (Scol → ℂ)} (hV : Funded p P σ i V)
    (hp : p.Valid P.K)
    (a : (U i).Index n)
    {Q : Pencil} {b : ℚ} {τ : Emb} (pt : Q.Point) (depth : ℝ)
    (few : (1 + Fintype.card (Col Q b k) : ℝ) ≤ e k 1)
    (x : Scol × Col Q b k → ℂ) (hx : x ∈ cols (Col Q b k) V)
    (tiny : ∀ z ∈ smallDisk p, ∃ v, ‖v‖ ≤ e k (-20*p.L) ∧
      JetZero Q b τ k pt depth (views (P.dst σ i) a z x - v))
    {ε : ℝ} (hε : 0 < ε) :
    NearPair σ τ k (S.point n a.pt) pt ((U i).depth p.w a * p.r) depth p.L ε x := by
  let W := LinearMap.ker (Matrix.mulVecLin
    ((Q.taylor pt (Q.power b k) ⌊k * depth⌋₊).map τ))
  obtain ⟨y, jet, fund, residual⟩ := pivot_residual W V x hx
  have cheap (j) : ∀ z ∈ smallDisk p,
      ‖(P.dst σ i).view a (col j (x-y)) z‖ ≤ e k (-10*p.L) := by
    intro z hz
    obtain ⟨v, hv, h⟩ := tiny z hz
    exact (residual ((LinearMap.proj z).comp ((P.dst σ i).view a)) v h j).trans
      ((mul_le_mul few hv (norm_nonneg _) e_pos.le).trans (by
        rw [e_mul]
        exact e_mono (by linarith only [hp.L])))
  choose d hd hd' using fun j => hV _ (fund j) a (cheap j)
  let D := fun ij : Scol × Col Q b k => d ij.2 ij.1
  refine ⟨x-y-D, y, ?_, hd', jet⟩
  have : x - (x-y-D) - y = D := by abel
  rw [this]
  exact e_pi fun ij => (norm_le_pi_norm (d ij.2) ij.1).trans
    ((hd ij.2).trans (e_mono (by linarith only [hε])))

variable
  {α J : Type} {Q : Pencil} {b : ℚ} {τ : Emb}
  {z : α → ℂ} {E : α → Table Q b J} {s : α → Set J}
  {bad : Set (S.Index n)}
  {c : S.Index n → (P.back σ).scene.D → ℂ}

/-- From the holomorphic matrix conclusion at a point, obtain
joint suppression. Here the beam is for e.g. marker bit 1. -/
lemma Funded.pair_beam {i : ι} {V : Submodule ℂ (Scol → ℂ)} (hV : Funded p P σ i V)
    (hp : p.Valid P.K) (hk : 1 ≤ k)
    (a : (U i).Index n)
    (F : Beam τ k p.ρ p.η p.q p.L z E s)
    (few : (1 + Fintype.card (Col Q b k) : ℝ) ≤ e k 1)
    (x : Scol × Col Q b k → ℂ) (hx : x ∈ cols (Col Q b k) V)
    {g f} (h : Calibrated p P σ bad c g f) (i' : α)
    (hc : z i' = f (((P.back σ).dest i).d a.base 0))
    (approx : ∀ w ∈ ((P.back σ).dest i).disk, ∃ u, ‖u‖ ≤ e k 7 ∧
      ‖views (P.dst σ i) a w x -
        F.mat (f (((P.back σ).dest i).d a.base w)) u‖ ≤ e k (-40*p.L))
    {ε : ℝ} (hε : 0 < ε) (j : J) (hj : j ∈ s i') :
    NearPair σ τ k (S.point n a.pt) ((E i').pt j)
      ((U i).depth p.w a * p.r) ((E i').dep j * (1+p.η)) p.L ε x := by
  refine hV.pair hp a _ _ few x hx (fun w hw => ?_) hε
  let y := f (((P.back σ).dest i).d a.base w)
  obtain ⟨v, hv, error⟩ := approx w (small_sub hp i hw)
  obtain ⟨bound, close⟩ := h.close hp i a.base hw
  obtain ⟨t, ht, jet⟩ := F.tiny y bound v i' (by rw [hc]; exact close) j hj
  refine ⟨views (P.dst σ i) a w x - F.mat y v + t, ?_, ?_⟩
  · have ht' : ‖t‖ ≤ e k (-40*p.L) :=
      ht.trans ((mul_le_mul_of_nonneg_left hv e_pos.le).trans
        (e_mul.le.trans (e_mono (by linarith only [hp.L]))))
    exact (norm_add_le ..).trans ((add_le_add error ht').trans
      ((e_add hk _).trans (e_mono (by linarith only [hp.L]))))
  · simpa only [← sub_sub, sub_sub_cancel] using jet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
