module

public import OAI.NumberTheory.BSD.C02.Fixed.Graded
public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Extremal.Amplify
import OAI.NumberTheory.BSD.C02.Extremal.Excess
import OAI.NumberTheory.BSD.C02.PriceSpace.More
import OAI.NumberTheory.HeckeWeil.AR.Escape

public noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02

open Filter Topology HeckeWeil.AR

/-! ## Amplification -/

namespace Coda

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable {cv : Canvas I K} [cv.toAtmos.Air] {D : Catalog Arena2}
variable (c : Coda cv D) (R : Rack D) {A : Slot}

@[expose] def switchCall (x y : CT A R.slot) (t : ℝ) : ℝ :=
  len (c.pt R (x.switch (y.shift (-t)))) - len (c.pt R x)

private lemma switchCall_eq (x y : CT A R.slot) :
    c.switchCall R x y = c.B.paint.call₀ (c.rawCard R x) (c.rawCard R y) := by
  funext t
  rw [switchCall, len_pt, len_pt, rawCard_switch, rawCard_shift]
  rfl

/-- Dyadic squared distance estimator. -/
def depth (n : ℕ) (x y : CT A R.slot) : ℝ :=
  c.B.paint.diagSq n (c.rawCard R x) (c.rawCard R y)

lemma depth_zero (x y : CT A R.slot) :
    c.depth R 0 x y =
      2 * ((∫ t in Set.Ioi 0, c.switchCall R x y t) +
        ∫ t in Set.Ioi 0, c.switchCall R y x t) := by
  rw [switchCall_eq, switchCall_eq, depth, Paint.diagSq]
  rfl

lemma switchCall_sq_le (x y : CT A R.slot) :
    c.switchCall R x y 0 ^ 2 ≤ c.depth R 0 x y := by
  rw [switchCall_eq, depth, Paint.diagSq]
  exact c.recov.call₀_sq_le (c.gen_card R x) (c.gen_card R y)

lemma depth_succ (n : ℕ) (x y : CT A R.slot) :
    c.depth R (n+1) x y = (c.depth (R*R) n (x.prod x) (y.prod y) +
      c.depth (R*R) n (x.prod y) (y.prod x)) / 4 := by
  unfold depth
  rw [Paint.diagSq, rawCard_prod, rawCard_prod, rawCard_prod, rawCard_prod]

lemma tendsto_depth [PairAPI] (x y : CT A R.slot) :
    Tendsto (fun n => c.depth R n x y) atTop (𝓝 (dist (c.pt R x) (c.pt R y) ^ 2)) := by
  rw [pt_def, pt_def]
  exact c.recov.tendsto_diagSq (c.gen_card R x) (c.gen_card R y)

end Coda

namespace Shoe

open scoped RankCircuits

variable {b : Bench} {run : Run b} {cat : Catalog Arena2} {s : Shoe run cat}
variable {R : Rack cat} {A B C : Slot}

namespace LenBase

variable (h : s.LenBase)
include h

lemma switchCall (x y : CT A R.slot) (i j : s.mesh.Ω) :
    (s.coda i).switchCall R x y = (s.coda j).switchCall R x y :=
  funext fun _ => congrArg₂ (· - ·) (h ..) (h ..)

lemma depth (n : ℕ) (x y : CT A R.slot) (i j : s.mesh.Ω) :
    (s.coda i).depth R n x y = (s.coda j).depth R n x y := by
  induction n generalizing R A with
  | zero =>
    rw [Coda.depth_zero, Coda.depth_zero, h.switchCall _ _ i j, h.switchCall y x i j]
  | succ n ih =>
    rw [Coda.depth_succ, Coda.depth_succ, ih, ih]

lemma base_dist [PairAPI] {x y : s.Profile R A} (hx : s.base x) (hy : s.base y)
    (i j : s.mesh.Ω) :
    dist (x i) (y i) = dist (x j) (y j) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (tendsto_nhds_unique_of_eventuallyEq
      ((s.coda i).tendsto_depth R u v)
      ((s.coda j).tendsto_depth R u v)
      (.of_forall fun _ => h.depth _ u v i j))

end LenBase

/-! ## First-grade lengths -/

/-- Proportion of first block. -/
@[expose] def ratio (A B : Slot) : ℝ :=
  Fintype.card A / (Fintype.card A + Fintype.card B : ℝ)

lemma ratio_pos (A B : Slot) : 0 < ratio A B :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))

lemma prop_ratio {I : Type*} (U : Ultrafilter I) (A B : Slot) :
    Row.prop U A.row B.row = ratio A B := by
  rw [Row.prop, (Row.Match.const A B).wt_add, Row.wt_const, Row.wt_const]
  rfl

lemma len_grade (x : s.Profile R (A+B)) (i : s.mesh.Ω) :
    len (x i) =
      ratio A B * len (s.pr A B x i) + ratio B A * len (s.res A B x i) := by
  rw [← prop_ratio (s.trial i).cv.U, ← prop_ratio (s.trial i).cv.U]
  exact WCore.len_grade (.const A B) _

private lemma by_slope {p a b c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t →
      p*t^2 + 2*p*t*a ≤ p*t^2 + 2*p*t*b + c) :
    a ≤ b := by
  by_contra! hab
  have k := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hp) (sub_pos.mpr hab)
  obtain ⟨t,ht⟩ := exists_gt (c / (2*p*(a-b)))
  have g := h t ((div_nonneg hc k.le).trans ht.le)
  exact ((div_lt_iff₀ k).mp ht).not_ge (by linarith only [g])

namespace LenBase
variable [PairAPI] (h : s.LenBase)
include h

private lemma pr_len_le {x : s.Profile R (A+B)} (hx : s.base x) (i j : s.mesh.Ω) :
    len (s.pr A B x i) ≤ len (s.pr A B x j) := by
  refine by_slope (ratio_pos A B) (sq_nonneg (dist (x j) 0)) ?_
  intro t ht
  let y : s.Profile R (A+B) := s.sum (s.up (0 : s.Profile R A) (-t)) 0
  have hy : s.base y := ((s.base_zero ..).up _).sum (s.base_zero ..)
  calc
    _ ≤ dist (x i) (y i) ^ 2 := by
      rw [← prop_ratio (s.trial i).cv.U]
      exact (s.coda i).W.axis_lower (.const A B) _ _
    _ = dist (x j) (y j) ^ 2 := by rw [h.base_dist hx hy i j]
    _ ≤ _ := by
      rw [← prop_ratio (s.trial j).cv.U]
      exact (s.coda j).W.axis_upper (.const A B) _ ht

lemma pr_len {x : s.Profile R (A+B)} (hx : s.base x) (i j : s.mesh.Ω) :
    len (s.pr A B x i) = len (s.pr A B x j) :=
  (h.pr_len_le hx i j).antisymm (h.pr_len_le hx j i)

private lemma middle {x : s.Profile R (A+B+C)} (hx : s.base x) (i j : s.mesh.Ω) :
    len (s.res A B (s.pr (A+B) C x) i) =
      len (s.res A B (s.pr (A+B) C x) j) := by
  have k := h.pr_len hx i j
  rw [len_grade _ i, len_grade _ j, pr_pr,
    h.pr_len (hx.perm (A+(B+C)) (Equiv.sumAssoc ..)) i j] at k
  exact mul_left_cancel₀ (ratio_pos B A).ne' (add_left_cancel k)

lemma graded_len {x : s.Profile R B} (hx : s.graded x) (i j : s.mesh.Ω) :
    len (x i) = len (x j) := by
  obtain ⟨A,C,x,rfl⟩ := hx
  rw [← s.perm_symm (A:=A+B+C) (Equiv.sumAssoc ..) (s.pt R x), ← res_pr]
  exact h.middle ((s.base_pt R x).perm ..) _ _

lemma graded_call {x y : s.Profile R A} (hx : s.graded x) (hy : s.graded y)
    (i j : s.mesh.Ω) :
    call (x i) (y i) = call (x j) (y j) :=
  funext fun t => congrArg₂ (· - ·) (h.graded_len hy i j) (h.graded_len (hy.inf (hx.up t)) i j)

lemma graded_dist {x y : s.Profile R A} (hx : s.graded x) (hy : s.graded y)
    (i j : s.mesh.Ω) :
    dist (x i) (y i) = dist (x j) (y j) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [(BT.areaMetric _).dist_sq, (BT.areaMetric _).dist_sq,
    h.graded_call hx hy i j, h.graded_call hy hx i j]

end LenBase

/-! ## Closure and the resulting common laws -/

variable {T U : Rack cat} {x : s.Profile R A}

lemma common_pt (s : Shoe run cat) (R : Rack cat) (x : CT A R.slot) :
    s.common (s.pt R x) :=
  s.common_of_graded (s.base_pt ..).graded

lemma common_zero (s : Shoe run cat) (R : Rack cat) (A : Slot) :
    s.common (0 : s.Profile R A) :=
  s.common_of_graded (s.base_zero ..).graded

lemma common_closed
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, s.common y ∧ ∀ i, dist (x i) (y i) ≤ ε) :
    s.common x := by
  intro ε he
  obtain ⟨y, hy, k⟩ := h _ (half_pos he)
  obtain ⟨z, hz, l⟩ := hy _ (half_pos he)
  exact ⟨_,hz,fun i =>
    (dist_triangle _ (y i) _).trans ((add_le_add (k i) (l i)).trans_eq (add_halves _))⟩

namespace common

private lemma iso (hx : s.common x) (f : s.Profile R A → s.Profile T B)
    (g : ∀ {x}, s.graded x → s.graded (f x))
    (d : ∀ x y i, dist (f x i) (f y i) = dist (x i) (y i)) :
    s.common (f x) := by
  intro ε he
  obtain ⟨y,hy,k⟩ := hx ε he
  exact ⟨_,g hy,fun i => (d ..).trans_le (k i)⟩

lemma perm (hx : s.common x) (B : Slot) (e : A ≃ B) : s.common (s.perm B e x) :=
  hx.iso _ (fun h => h.perm ..) (fun x y i => (s.coda i).W.dist_perm _ (x i) (y i))

lemma via (hx : s.common x) (f : R.Iso T) : s.common (s.via f x) :=
  hx.iso _ (fun h => h.via _) (fun x y i => WCore.dist_via f (x i) (y i))

lemma act (hx : s.common x) (g : s.Switch A B) : s.common (s.act g x) :=
  hx.iso _ (fun h => h.act _) (fun x y i => WCore.dist_act (g.g i) (x i) (y i))

lemma up (hx : s.common x) (a : ℝ) : s.common (s.up x a) :=
  hx.iso (fun x => s.up x a) (fun h => h.up _) (fun _ _ _ => dist_shift ..)

private lemma pair {y : s.Profile T B} (hx : s.common x) (hy : s.common y)
    (f : s.Profile R A → s.Profile T B → s.Profile U C)
    (g : ∀ {x y}, s.graded x → s.graded y → s.graded (f x y))
    (d : ∀ x y z w i, dist (f x y i) (f z w i) ≤ dist (x i) (z i) + dist (y i) (w i)) :
    s.common (f x y) := by
  intro ε he
  obtain ⟨z,hz,k⟩ := hx _ (half_pos he)
  obtain ⟨w,hw,l⟩ := hy _ (half_pos he)
  exact ⟨_,g hz hw,fun i =>
    (d ..).trans ((add_le_add (k i) (l i)).trans_eq (add_halves _))⟩

lemma ten {y : s.Profile T B} (hx : s.common x) (hy : s.common y) : s.common (s.ten x y) :=
  hx.pair hy _ (fun h k => h.ten k) (fun _ _ _ _ i => (s.coda i).W.dist_ten_le ..)

lemma sum {y : s.Profile R B} (hx : s.common x) (hy : s.common y) : s.common (s.sum x y) :=
  hx.pair hy _ (fun h k => h.sum k) (fun _ _ _ _ i =>
    ((s.coda i).W.dist_sum_le ..).trans (max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)))

lemma sup {y : s.Profile R A} (hx : s.common x) (hy : s.common y) : s.common (x ⊔ y) :=
  hx.pair hy _ (fun h k => h.sup k) (fun _ _ _ _ _ => dist_sup_le ..)

lemma inf {y : s.Profile R A} (hx : s.common x) (hy : s.common y) : s.common (x ⊓ y) :=
  hx.pair hy _ (fun h k => h.inf k) (fun _ _ _ _ _ => dist_inf_le ..)

lemma pr {x : s.Profile R (A+B)} (hx : s.common x) : s.common (s.pr A B x) := by
  intro ε he
  have p := Real.sqrt_pos.mpr (ratio_pos A B)
  obtain ⟨z,hz,k⟩ := hx _ (mul_pos p he)
  refine ⟨_,hz.pr,fun i => ((s.coda i).W.dist_pr_le (.const A B) (x i) (z i)).trans ?_⟩
  rw [prop_ratio]
  exact (inv_mul_le_iff₀ p).mpr (k i)

lemma res {x : s.Profile R (A+B)} (hx : s.common x) : s.common (s.res A B x) := by
  intro ε he
  have p := Real.sqrt_pos.mpr (ratio_pos B A)
  obtain ⟨z,hz,k⟩ := hx _ (mul_pos p he)
  refine ⟨_,hz.res,fun i => ((s.coda i).W.dist_res_le (.const A B) (x i) (z i)).trans ?_⟩
  rw [prop_ratio]
  exact (inv_mul_le_iff₀ p).mpr (k i)

private lemma limits (hx : s.common x) :
    ∃ p : ℕ → s.Profile R A, (∀ n, s.graded (p n)) ∧
      ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (x i)) := by
  obtain ⟨u,_,hu,h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp k using fun n => hx _ (hu n)
  refine ⟨_,hp,fun i => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  exact (h.eventually (gt_mem_nhds he)).mono (fun n hn =>
    (dist_comm ..).trans_lt ((k n i).trans_lt hn))

end common

private lemma stackTree (B : Slot) (t : B.Tree) (x : B → s.Profile R A)
    (hx : ∀ i, s.common (x i)) :
    s.common (A := B*A) (fun i => (s.coda i).W.stackTree B t (fun k => x k i)) := by
  induction t with
  | one =>
    simp only [WOps.stackTree]
    exact (hx ()).perm (1*A) (Equiv.punitProd _).symm
  | @add L M t u iht ihu =>
    simp only [WOps.stackTree]
    exact ((iht _ (fun i => hx (.inl i))).sum (ihu _ (fun i => hx (.inr i)))).perm ((L+M)*A)
      (Equiv.sumProdDistrib ..).symm
  | @via L M p t ih =>
    simp only [WOps.stackTree]
    exact (ih _ (fun i => hx (p i))).perm (M*A) (Equiv.prodCongr p (.refl _))

theorem common_laws [PairAPI] (h : s.LenBase) : Assign.CommonLaws s.web s.common where
  zero := s.common_zero
  move f _ _ e _ hx := (hx.perm _ e).via f
  ten hx hy := hx.ten hy
  stack B _ x hx := stackTree B B.tree x hx
  len_eq hx i j := by
    obtain ⟨p,hp,k⟩ := hx.limits
    exact tendsto_nhds_unique_of_eventuallyEq (k i).len (k j).len
      (.of_forall fun n => h.graded_len (hp n) i j)
  dist_eq hx hy i j := by
    obtain ⟨p,hp,k⟩ := hx.limits
    obtain ⟨q,hq,l⟩ := hy.limits
    exact tendsto_nhds_unique_of_eventuallyEq ((k i).dist (l i)) ((k j).dist (l j))
      (.of_forall fun n => h.graded_dist (hp n) (hq n) i j)

end Shoe

theorem fixedAPI [PairAPI] : FixedAPI where
  graded_of_base _ _ _ _ hx := hx.graded
  graded_pr _ _ _ _ _ hx := hx.pr
  graded_res _ _ _ _ _ hx := hx.res
  common_laws _ h := Shoe.common_laws h

end OAI.NumberTheory.BSD.C02
