module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Bidegree
import Mathlib.Analysis.Calculus.MeanValue

/-! # Growth and complex differentials of triangular gauges -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
open BSD.Common.TruncPath BSD.Plate TopologicalSpace

abbrev domain (D : Opens ℂ) := (Room ℂ).cut D

variable {D : Opens ℂ}

private lemma extend {f : D → ℂ} (hf : (domain D).Smooth (Room ℂ) f) :
    ∃ g : ℂ → ℂ, (∀ z : D, g z = f z) ∧
      ∀ z : D, DifferentiableAt ℝ g z ∧
        (domain D).df f z = Blade.of (fderiv ℝ g z).toLinearMap := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ z : D, g z = f z :=
    ⟨_, Subtype.val_injective.extend_apply f 0⟩
  obtain rfl : f = fun z : D => g z := (funext hg).symm
  refine ⟨g, hg, fun z => ⟨((Stage.smoothAt_fromCut_iff _ D _).mp (hf z)).differentiableAt, ?_⟩⟩
  rw [(hf z).df_apply]
  exact congrArg Blade.of ((Room ℂ).D_fromCut D (Room ℂ) g z)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Tag ι}
variable {W : Wire t (domain D)} {x : D}

private lemma blue (a : (domain D).dR) (da : (domain D).dR.Deg 0 a)
    (hi : (Turn.std ℂ).High 1 (((domain D).dR.d a).val x)) :
    (fun y => eval (domain D) y a) ∈ Chart.dot x D := by
  have sm : (domain D).Smooth (Room ℂ) (fun y => eval (domain D) y a) :=
    fun y => ((domain D).dR_good a y).scalar
  obtain ⟨g, hg, e⟩ := extend sm
  refine ⟨g, ?_, hg⟩
  let J := Turn.std ℂ
  have d : J.High 1 (Blade.of (fderiv ℝ g x).toLinearMap) := by
    rw [← (e x).2, Stage.df, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      scalarize _ da, ← Stage.dR_d_val]
    exact hi
  have b : J.Blue (fderiv ℝ g x).toLinearMap := (J.blue_iff_right).mpr
    ((J.both_iff).mp (J.bi.both_inter d (Tint.high_of_nonpos _ le_rfl _) (Blade.deg_of _))).2
  obtain ⟨L, hL⟩ := Turn.respects_std_iff.mp b
  exact (differentiableAt_iff_restrictScalars ℝ (e x).1).mpr
    ⟨L.toContinuousLinearMap, ContinuousLinearMap.ext (LinearMap.congr_fun hL.symm)⟩

namespace Tag

def rev (t : Tag ι) : Tag ι :=
  ⟨fun i => Finset.univ.sup t.level - t.level i, fun i => Finset.univ.sup t.fuel - t.fuel i⟩

omit [DecidableEq ι] in
private lemma rev_level (i j) : t.rev.level i ≤ t.rev.level j ↔ t.level j ≤ t.level i :=
  have := Finset.le_sup (f:=t.level) (Finset.mem_univ i)
  have := Finset.le_sup (f:=t.level) (Finset.mem_univ j)
  by simp only [rev]; omega

omit [DecidableEq ι] in
private lemma rev_fuel (i j) : t.rev.fuel i < t.rev.fuel j ↔ t.fuel j < t.fuel i :=
  have := Finset.le_sup (f:=t.fuel) (Finset.mem_univ i)
  have := Finset.le_sup (f:=t.fuel) (Finset.mem_univ j)
  by simp only [rev]; omega

end Tag

namespace Wire

def dual (W : Wire t (domain D)) : Wire t.rev (domain D) where
  w i j := -W.w j i
  deg i j := (W.deg ..).neg
  low i j h := by rw [W.low _ _ ((Tag.rev_level ..).mp h), neg_zero]
  dip i j h := by rw [W.dip _ _ ((Tag.rev_fuel ..).mp h), neg_zero]
  mc i j := by
    rw [map_neg, W.mc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(domain D).dR_mul_comm (W.deg ..) (W.deg ..)]
    simp

variable (G : W.Harp x) (H : W.dual.Harp x)

private def cut (i j : ι) (u : (domain D).dR) :=
  if t.fuel i = t.fuel j then u else 0

private def trim (i j) := cut (t:=t) i j (H.g j i)

private lemma trim_deg (i j) : (domain D).dR.Deg 0 (trim H i j) := by
  unfold trim cut; split; exact H.deg ..; simp

private lemma dual_eqn (i j) :
    (domain D).dR.d (H.g j i) = ∑ k, W.w i k * H.g j k := by
  rw [H.bend, bend, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(H.deg ..).odd, (domain D).dR_mul_comm (W.deg ..) (H.deg ..)]
  simp [dual]

private lemma trim_d (i j) :
    (domain D).dR.d (trim H i j) =
      ∑ k, cut (t:=t) i k (W.w i k) * trim H k j := by
  unfold trim cut
  split
  · rename_i e
    rw [dual_eqn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (t.fuel i) (t.fuel k) with l|r|l
    · rw [W.dip _ _ l, _root_.ite_eq_right l.ne, zero_mul, zero_mul]
    · rw [_root_.ite_eq_left r, _root_.ite_eq_left (r.symm.trans e)]
    · rw [H.dip j k ((Tag.rev_fuel ..).mpr (by omega)), _root_.ite_eq_right (by omega), zero_mul, mul_zero]
  rw [map_zero]
  symm
  refine Finset.sum_eq_zero fun k _ => ?_
  split
  · rw [_root_.ite_eq_right (by omega), mul_zero]
  exact zero_mul _

private lemma corr_d (i j) :
    (domain D).dR.d (∑ k, G.g i k * trim H k j) =
      ∑ k, ∑ l, G.g i k * (cut (t:=t) k l (W.w k l) - W.w k l) * trim H l j := by
  rw [map_sum]
  simp_rw [Stage.dR_d_mul, G.bend, bend, trim_d, (G.deg ..).odd]
  simp only [tw_zero_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc]
  rw [Finset.sum_comm, add_comm, sub_eq_add_neg]

private def mat (y : D) : Matrix ι ι ℂ :=
  Matrix.of fun i j => eval (domain D) y (trim H i j)

private lemma mat_low (y) : Chart.Low t (mat H y) := by
  intro i j l
  simp only [mat, Matrix.of_apply, trim, cut]
  split
  · rw [H.low _ _ _ ((Tag.rev_level ..).mpr l)]
    simp [Matrix.one_apply, eq_comm]
  rw [map_zero, Matrix.one_apply_ne (by rintro rfl; contradiction)]

private lemma mat_sep (y i j) (hi : t.high i) (hj : ¬ t.high j) : mat H y i j = 0 := by
  unfold Tag.high at *
  simp [mat, trim, cut, show t.fuel i ≠ t.fuel j by omega]

private lemma corr_hol (z : D)
    (high : ∀ i j, t.fuel j < t.fuel i → (Turn.std ℂ).High 1 ((W.w i j).val z))
    (i j) : (fun y => (G.mat y * mat H y) i j) ∈ Chart.dot z D := by
  simp only [Matrix.mul_apply, Harp.mat, mat, Matrix.of_apply, ← map_mul, ← map_sum]
  apply blue _ (DG.deg_sum fun k _ => Stage.dR_deg_mul _ (G.deg ..) (trim_deg ..))
  rw [corr_d]
  simp only [Stage.dR_sum_val, Stage.dR_mul_val, Finset.sum_apply, Pi.mul_apply]
  refine Tint.high_sum _ (fun k _ => Tint.high_sum _ fun l _ =>
    Tint.High.mul_right (Tint.High.mul_left ?_ _) _)
  rcases lt_trichotomy (t.fuel k) (t.fuel l) with d|d|d
  · simp [W.dip _ _ d, cut, Tint.high_zero]
  · simp [cut, d, Tint.high_zero]
  rw [cut, _root_.ite_eq_right d.ne', zero_sub]
  exact (high k l d).neg

end Wire

variable {S : Set ℂ}

/-- Polynomial growth of the differential suffices, on a convex subdomain. -/
lemma modest_of_df {f : D → ℂ} (hf : (domain D).Smooth (Room ℂ) f)
    (c : Convex ℝ S) (z : 0 ∈ S) (h : S ⊆ D)
    (slow : Slow (fun y : S => ‖(y : ℂ)‖)
      (fun y => ‖show Blade ℂ from (domain D).df f (Set.inclusion h y)‖)) :
    (fun y => f (Set.inclusion h y)) ∈ moderate (fun y : S => ‖(y : ℂ)‖) := by
  obtain ⟨g, hg, e⟩ := extend hf
  let r (y : S) := ‖(y : ℂ)‖
  obtain ⟨n, hn⟩ : Slow r (fun y => ‖fderiv ℝ g y‖) := by
    let L : Blade ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (Blade.read.restrictScalars ℝ))
    refine ((Slow.const ‖L‖).mul slow (fun _ => norm_nonneg _)).mono fun y => ?_
    rw [(e _).2]
    have F : fderiv ℝ g y = L (Blade.of (fderiv ℝ g y).toLinearMap) := by
      ext v
      change _ = Blade.read (Blade.of _) _
      rw [Blade.read_of]
      rfl
    nth_rw 1 [F]
    exact L.le_opNorm _
  have bound (y : S) :
      ‖g y - g 0‖ ≤ max 2 (r y)^n * r y := by
    have ball := c.inter (convex_closedBall (0:ℂ) (r y))
    simpa [r] using ball.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (e ⟨x, h hx.1⟩).1)
      (C:=max 2 (r y)^n)
      (fun x hx => (hn ⟨x, hx.1⟩).trans (pow_le_pow_left₀ (by positivity)
        (max_le_max le_rfl (by simpa [r] using Metric.mem_closedBall.mp hx.2)) n))
      ⟨z, by simp [Metric.mem_closedBall, r]⟩
      ⟨y.2, by simp [Metric.mem_closedBall, r]⟩
  exact (((Slow.height.pow (r:=r) (fun _ => by positivity) n).mul
    Slow.self (fun _ => norm_nonneg _)).add
    (Slow.const ‖g 0‖)).mono fun y => by
      beta_reduce
      rw [← hg]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (bound y) le_rfl)

private lemma slow_sum {I J : Type} {s : Finset J} {r : I → ℝ} {f : J → I → ℝ}
    (h : ∀ j ∈ s, Slow r (f j)) : Slow r (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Slow.const (r:=r) 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Wire.Harp.modest (H : W.Harp x)
    (c : Convex ℝ S) (z : 0 ∈ S) (h : S ⊆ D)
    (slow : ∀ i j, Slow (fun y : S => ‖(y : ℂ)‖)
      (fun y => ‖show Blade ℂ from (W.w i j).val (Set.inclusion h y)‖)) (i j) :
    (fun y => H.mat (Set.inclusion h y) i j) ∈ moderate (fun y : S => ‖(y : ℂ)‖) := by
  induction j using (Finite.wellFounded_of_trans_of_irrefl
      (InvImage (· > ·) t.level)).induction with
  | h j ih =>
    refine modest_of_df (H.smooth i j) c z h ?_
    simp only [H.df, norm_neg]
    refine (slow_sum ?_).mono fun y => norm_sum_le _ _
    intro k _
    rcases le_or_gt (t.level k) (t.level j) with l|l
    · simp [W.low k j l]
      exact Slow.const 0
    simp only [norm_smul]
    exact Slow.mul (ih k l) (slow k j) (fun _ => norm_nonneg _)

def left : Set ℂ := {z | z.re ≤ 0}

lemma convex_left : Convex ℝ left := convex_halfSpace_le Complex.reLm.isLinear _

/-- Upgrade a cusp estimate deep on the exponential sheet to the
entire left half-plane. -/
lemma slow_left {X : Type} [TopologicalSpace X] (M : Stage X)
    (h : left ⊆ D) {p} (hp : (domain D).Smooth M p)
    {u} (e : ∀ z : D, p z = u (Complex.exp z))
    (hu : ∀ z : D, (Room ℂ).SmoothAt M u (Complex.exp z))
    (v : M.dR)
    (deep : ∃ C : ℝ, ∀ z : ℂ, z.re ≤ -C →
      ‖show Blade ℂ from (Room ℂ).pull M (u ∘ Complex.exp) v.val z‖ ≤ C) :
    Slow (fun y : left => ‖(y : ℂ)‖)
      (fun y => ‖show Blade ℂ from ((domain D).dRPull M hp v).val (Set.inclusion h y)‖) := by
  let α : ℂ → Blade ℂ := (Room ℂ).pull M (u ∘ Complex.exp) v.val
  have eq (z : D) : ((domain D).dRPull M hp v).val z = α z := by
    rw [Stage.dRPull_val, funext e]
    exact congrFun ((Room ℂ).pull_fromCut M D (u ∘ Complex.exp) v.val) z
  have ex z : (Room ℂ).SmoothAt (Room ℂ) Complex.exp z :=
    Stage.smoothAt_room_iff.mpr (Filter.Eventually.of_forall fun _ =>
      Complex.contDiff_exp.contDiffAt)
  have periodic (z w : D) (r : Complex.exp z = Complex.exp w) : α z = α w := by
    have dv z := ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).fderiv
    dsimp [α, Function.comp_def]
    rw [← (ex _).pull_pull (hu z), ← (ex _).pull_pull (hu w)]
    conv_lhs => rw [Stage.pull_apply, Stage.D_room, dv]
    conv_rhs => rw [Stage.pull_apply, Stage.D_room, dv]
    rw [r]
    rfl
  obtain ⟨C, hC⟩ := deep
  have compact := (isCompact_closedBall (0:ℂ) (C+Real.pi)).inter_right
    (show IsClosed left from isClosed_le Complex.continuous_re continuous_const)
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn (f:=α) fun z hz =>
    ((M.dR_good v _).pull ((ex z).trans (hu ⟨z, h hz.2⟩))).continuousAt.continuousWithinAt
  refine (Slow.const (max C B)).mono ?_
  rintro ⟨z, hz⟩
  rw [eq]
  change z.re ≤ 0 at hz
  rcases le_or_gt z.re (-C) with t|t
  · exact le_max_of_le_left (hC z t)
  let w := Complex.log (Complex.exp z)
  have rw' : w.re = z.re := by simp [w, Complex.log_re, Complex.norm_exp]
  have hw : w ∈ left := rw'.trans_le hz
  rw [periodic _ ⟨w, h hw⟩ (Complex.exp_log (Complex.exp_ne_zero z)).symm]
  refine le_max_of_le_right (hB w ⟨?_, hw⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add
    (by rw [rw', abs_of_nonpos hz]; linarith)
    (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Frames satisfying the connection equation, in flat coordinates. -/
def Echo (W : Wire t (domain D)) (g : D → Capture V ι) : Prop :=
  ∀ x (H : W.Harp x) y, Chart.Link t (g x) (g y) (H.mat y)

lemma Wire.Song.echo {A : DG} {r : ((domain D).dR).Pair A A} {e}
    (s : W.Song r e) (mul : ∀ u v a, r (u*v) a = r u (r v a))
    (g : D → Capture V ι) (L : D → A →+ Module.Dual ℂ V)
    (flat : ∀ a, A.Deg 0 a → A.Cycle a → ∀ x y, L x a = L y a)
    (more : ∀ z i u, (domain D).dR.Deg 0 u → ∀ v,
      L z (r u (e i)) v = eval (domain D) z u * g z v i) :
    Echo W g := by
  intro x H y
  refine ⟨H.low y, fun v => ?_⟩
  funext i
  have k := flat _ (DG.deg_sum fun j _ => r.deg (H.deg i j) (s.deg j))
    (s.cycle W mul (H.bend i)) x y
  have e' z : L z (∑ j, r (H.g i j) (e j)) v = (H.mat z).mulVec (g z v) i := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => more z j _ (H.deg ..) v
  rw [← e', ← k, e', H.mat_base, Matrix.one_mulVec]

variable {N : ℕ} {F : D → Submodule ℂ V} {K : Submodule ℂ V} {w : ℕ → Submodule ℂ V}
variable {g : D → Capture V ι} (echo : Echo W g) (charts : ∀ z, Chart t w (F z) (g z))
variable (p : Primitives (domain D)) (fin : FinFil w N) (k : ∀ z, Split w K (F z))
include echo charts p fin k

lemma Echo.hol (x : D)
    (high : ∀ i j, t.fuel j < t.fuel i → (Turn.std ℂ).High 1 ((W.w i j).val x)) :
    Reg (Chart.dot x D) (fun z => Split.pr K (F z)) := by
  obtain ⟨G⟩ := W.exists_harp p x
  obtain ⟨H⟩ := W.dual.exists_harp p x
  exact (charts x).regAux fin (k x) _ charts k (echo x G)
    (Wire.mat H) (Wire.mat_low H) (Wire.mat_sep H) (Wire.corr_hol G H x high)

lemma Echo.growth (h : left ⊆ D)
    (slow : ∀ i j, Slow (fun y : left => ‖(y : ℂ)‖)
      (fun y => ‖show Blade ℂ from (W.w i j).val (Set.inclusion h y)‖)) :
    Modest (fun y : left => ‖(y : ℂ)‖) (fun y => Split.pr K (F (Set.inclusion h y))) := by
  let z : D := ⟨0, h (show Complex.re 0 ≤ 0 from le_rfl)⟩
  obtain ⟨H⟩ := W.exists_harp p z
  exact (charts z).reg fin (k z) _ (fun _ => charts _) (fun _ => k _)
    (fun _ => echo z H _) (H.modest convex_left (show Complex.re 0 ≤ 0 from le_rfl) h slow)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
