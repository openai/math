module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Request
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Choose
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Payoff
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.StageA

open OAI.NumberTheory.HeckeWeil.AR Sheet Variation C10
open scoped RealInnerProductSpace

variable {r n : ℕ} {D δ η K γ : ℝ} {β : Beta}

section Upper
open PermCharge
open scoped BigOperators

theorem quad_avg {ι σ : Type} [Fintype ι] [DecidableEq ι]
    (G : HMat σ) (x : ι → QCol σ) :
    𝔼 q, G.quad (∑ i, signVec q i • x i) = ∑ i, G.quad (x i) := by
  simp_rw [HMat.quad_eq_inner, QMat.mul_sum, sum_inner, inner_sum,
    QMat.mul_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Finset.expect_sum_comm]
  simp_rw [← Finset.expect_mul, expect_signVec_mul]
  simp

theorem tr_select_le (G : HMat (Unit × Slots r)) (B : ℝ)
    (h : ∀ (x : QCol (Unit × Slots r)) (b : Bool),
      (∀ i, ‖x ((), i, b) ()‖ = 1) →
      (∀ i, x ((), i, !b) () = 0) →
      G.quad x ≤ B) :
    (G.select (Prod.mk ())).tr ≤ 2 * B := by
  have half (b : Bool) : ∑ i, G.diagonal ((), i, b) ≤ B := by
    simp_rw [← HMat.quad_unitCol]
    rw [← quad_avg]
    apply le_trans (b := 𝔼 _ : Fin r → ZMod 2, B) _ (by simp)
    refine Finset.expect_le_expect fun q _ => h _ b (fun i => ?_) (fun i => ?_)
    · simp [QMat.unitCol_apply, norm_smul]
    · simp [QMat.unitCol_apply]
  rw [HMat.tr_fintype, Fintype.sum_prod_type_right]
  simp only [HMat.diagonal_select, Fintype.sum_bool]
  rw [two_mul]
  exact add_le_add (half _) (half _)

/-- Upper bound before probe scaling, for a cell as on a unary word.
`d` here changes coordinates by dropping the redundant Unit index;
we record the needed regularity data along with the bound. -/
theorem upper_cell {L : Type*} [RankLat L] {c : Cell L (Unit × Slots r)}
    (base : c.Base) (fit : c.Fit β) (hδ : 0 ≤ δ)
    (hm : ∀ (x : QCol (Unit × Slots r)) (b : Bool),
      (∀ i, ‖x ((), i, b) ()‖ = 1) →
      (∀ i, x ((), i, !b) () = 0) →
      (∫ z, z^2 ∂(c.h x).slope.μ) ≤ δ * r) :
    let d := c.d.map (HMat.selectL (Prod.mk ()))
    d.EBase ∧ d.deg ⊤ = 0 ∧
      ∀ F, d.FinReg F → (d.fd F).tr ≤ 2 * (Real.sqrt δ * Real.sqrt r * size F) := by
  dsimp only
  refine ⟨base.ebase.map _ (map_zero _) (map_add _) (HMat.select_mono _), ?_, ?_⟩
  · change HMat.selectL (Prod.mk ()) (c.d.deg ⊤) = 0
    rw [fit.top, map_zero]
  intro F hr
  have ha := base.ebase.adm (show c.d.FinReg F from hr)
  rw [ha.fd_map, HMat.selectL_apply]
  refine tr_select_le _ _ fun x b hu hv => ?_
  rw [← base.fd_h ha x]
  have g := base.good_h fit x
  refine (g.fd_le (base.adm_h ha x)).trans
    (mul_le_mul_of_nonneg_right ?_ (size_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [g.sigma_sq, ← g.slope_ms, mul_pow, Real.sq_sqrt hδ, Real.sq_sqrt (by positivity)]
  exact hm x b hu hv

end Upper

section Lower
open MeasureTheory Set OAI.NumberTheory.ShaFiniteness

/-- Integrate a lower bound by cut distance to a decoy, with a square-root modulus.
The factor `√η` on both sides before integrating avoids division. -/
theorem integrate {L : Type*} [RankLat L] {d : Deg L ℝ} {x R Z : F L}
    (one : total L = 1) (adm : d.Adm x) (top : d.deg ⊤ = 0)
    {p a : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hη : 0 < η)
    (hR : InCap (-a) a R) (hZ : InCap (-a) a Z)
    (hl : ∀ t, -d.deg (cut x t) ≤ p * Real.sqrt (dist (cut R t) (cut Z t))) :
    Real.sqrt η * -d.fd x ≤ p * ((2*a)*η + dist R Z) := by
  let g := (Ioc (-a) a).indicator fun _ => η
  let f t := dist (cut R t) (cut Z t)
  have pt (t) : Real.sqrt η * -d.slab x t ≤ p * (g t + f t) := by
    have : d.slab x t = d.deg (cut x t) := by simp [Deg.slab, top]
    rw [this]
    refine (mul_le_mul_of_nonneg_left (hl t) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp
    change Real.sqrt η * Real.sqrt (f t) ≤ _
    by_cases ht : t ∈ Ioc (-a) a
    · rw [show g t = η from indicator_of_mem ht _]
      have : 0 ≤ f t := dist_nonneg
      linarith only [this, hη, Real.sq_sqrt hη.le, Real.sq_sqrt this,
        sq_nonneg (Real.sqrt η - Real.sqrt (f t))]
    · have : f t = 0 := by
        rcases le_or_gt t (-a) with ht'|ht'
        · simp [f, hR.cut_top ht', hZ.cut_top ht']
        · have : a < t := lt_of_not_ge fun h => ht ⟨ht', h⟩
          simp [f, hR.cut_bot this, hZ.cut_bot this]
      simp [this, g, ht]
  have ig : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have int : (∫ t, g t) = 2*a*η := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith only [ha])]
    rw [smul_eq_mul]; ring
  have jf : Integrable f := integrable_dist_cut _ _
  have sum := integral_mono (adm.integrable.neg.const_mul _)
    ((ig.add jf).const_mul _) pt
  simp only [Pi.neg_apply, Pi.add_apply] at sum
  rw [integral_const_mul, integral_neg, integral_const_mul,
    integral_add ig jf, int, show (∫ t, f t) = d1 R Z from integral_dist_cut R Z] at sum
  have bound : d1 R Z ≤ dist R Z := by simpa [rate_F, one] using d1_le R Z
  exact sum.trans (by gcongr)

/-- Numerical version with chosen cap and decoy accuracy. -/
theorem integrate_decoy {L : Type*} [RankLat L] {d : Deg L ℝ} {x R Z : F L}
    (one : total L = 1) (adm : d.Adm x) (top : d.deg ⊤ = 0)
    {p : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hη : 0 < η)
    (close : dist R Z ^ 2 ≤ η ^ 2 * n)
    (hR : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) R)
    (hZ : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) Z)
    (hl : ∀ t, -d.deg (cut x t) ≤ p * Real.sqrt (dist (cut R t) (cut Z t))) :
    -(p * Real.sqrt η * (2*K+1) * Real.sqrt n) ≤ d.fd x := by
  have le : dist R Z ≤ η * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  rw [neg_le]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hη)
  refine (integrate one adm top (by positivity) hp hη hR hZ hl).trans ?_
  calc
    _ ≤ p * ((2 * (K * Real.sqrt n)) * η + η * Real.sqrt n) := by gcongr
    _ = _ := by
      rw [← Real.sq_sqrt hη.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring

/-- Via the meet cut, extend payoff modulus to incomparable cuts. -/
theorem via_meet {L : Type*} [RankLat L] (f : L → ℝ) (x y : L)
    {p : ℝ} (hp : 0 ≤ p)
    (hx : |f x - f (x ⊓ y)| ≤ p * Real.sqrt (len x - len (x ⊓ y)))
    (hy : |f y - f (x ⊓ y)| ≤ p * Real.sqrt (len y - len (x ⊓ y))) :
    f y - f x ≤ 2 * p * Real.sqrt (dist x y) := by
  have h₁ : len x - len (x ⊓ y) ≤ dist x y := by
    rw [dist_eq_d1]
    exact gap_le_d1 _ _
  have h₂ : len y - len (x ⊓ y) ≤ dist x y := by
    rw [inf_comm, dist_comm, dist_eq_d1]
    exact gap_le_d1 _ _
  calc
    f y - f x = -(f x - f (x ⊓ y)) + (f y - f (x ⊓ y)) := by ring
    _ ≤ _ := by
      rw [two_mul, add_mul]
      apply add_le_add
      · exact ((neg_le_abs _).trans hx).trans (by gcongr)
      · exact ((le_abs_self _).trans hy).trans (by gcongr)

end Lower

variable {C N : Sheet} {Φ : N.Map C} {J Λ : Type}
  [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear KB]
  [N.Tensor] [Φ.PP] [Φ.Sym] [Fintype J] [Fintype Λ] [Nonempty (Fin r)]
  {P : PairData β.val} {B : Backdrop C} {A : Arena Φ J (Fin r) Λ}
  {w : Raw A.lane.total (Slots r)} {F : A.lane.total.Flag}

theorem Response.upper_data (hr : Response P D δ B A w) (hδ : 0 ≤ δ) :
    let d := w.letter.single
    d.EBase ∧ d.deg ⊤ = 0 ∧
      ∀ F, d.FinReg F → (d.fd F).tr ≤ 2 * (Real.sqrt δ * Real.sqrt r * size F) := by
  obtain ⟨d, -, h, -, hm⟩ := hr.display
  let Col := A.lane.total.oneCol.asWord
  refine upper_cell (h.base Col) (h.fit Col) hδ ?_
  rw [show Col = _ from Ob.Col.asWord_oneCol _]
  exact hm

/-- Trace bounds for any valid response and quality arena. -/
public theorem Response.bounds (hr : Response P D δ B A w)
    (hq : Choose.Quality B A K γ η n F)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hη : 0 < η) :
    let d := w.letter.single
    d.FinReg F ∧
      (∀ F', d.FinReg F' →
        (d.fd F').tr ≤ 2 * (Real.sqrt δ * Real.sqrt r * size F')) ∧
      -(2 * (D * Real.sqrt r) * Real.sqrt η * (2*K+1) * Real.sqrt n)
        ≤ (d.fd F).tr := by
  obtain ⟨base, top, upper⟩ := hr.upper_data hδ
  intro d
  have reg : d.FinReg F := ⟨hq.width.simple, fun t => hr.local_reg (hq.flag t)⟩
  refine ⟨reg, upper, ?_⟩
  obtain ⟨R, Z, close, hR, hZ, hrl, hzl, pair⟩ := hq.decoy
  obtain ⟨f, hf, below⟩ := hr.lower
  obtain ⟨fr, fz⟩ := pair D f hf
  let tr : HMat (Slots r) →L[ℝ] ℝ := (innerSL ℝ).flip 1
  have adm : d.Adm F := base.adm reg
  rw [← HMat.inner_one]
  change _ ≤ tr (d.fd F)
  rw [← adm.fd_map]
  have z : (d.map tr).deg ⊤ = 0 := by
    change tr (w.letter.single.deg ⊤) = 0
    rw [top, map_zero]
  have one : total A.lane.total.Lat = 1 := hq.valid.rk
  refine integrate_decoy one (adm.map _) z hK (by positivity) hη close hR hZ fun t => ?_
  rw [show (d.map tr).deg (cut F t) = (w.letter.row.deg (F.atCut t)).tr
    from HMat.inner_one _]
  refine (neg_le_neg (below _ (hq.flag t))).trans ?_
  rw [← fr t, ← zero_sub, ← fz t]
  have loc := hq.valid.local_inf (hrl t) (hzl t)
  refine via_meet (fun u : A.lane.total.Lat => f u) (cut R t) (cut Z t) (by positivity) ?_ ?_
  · simpa only [Fintype.card_fin] using! hf.bound loc (hrl t) inf_le_left
  · simpa only [Fintype.card_fin] using! hf.bound loc (hzl t) inf_le_right

end OAI.NumberTheory.BSD.RADCOM.C11.StageA
