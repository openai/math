module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CoreZoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry

/-!
# Midpoint recovery
-/

@[expose] public section
noncomputable section

/-!
No hidden energy on ultralimits of normal pairs. For points with no hidden
energy, volume gaps against shifts determine squared distances by integration.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open CAT H2 ProbabilityTheory MeasureTheory
open scoped BoundedContinuousFunction

namespace NormalPair
variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] {x y : X}

lemma near (h : NormalPair x y) : Near x y := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := (dist x y ^ 2).toNNReal)
  rw [variance_eq_integral (by fun_prop)] at hv
  unfold NormalPair at h
  rw [near_iff_disp_sq,h]
  simpa [Real.coe_toNNReal _ (sq_nonneg _)] using hv

lemma map (h : NormalPair x y)
    {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y] {a b : Y}
    {c : ℝ} (hc : 0 < c)
    (hd : dist a b = c * dist x y)
    (hg : ∀ t, gap b (shift (c*t) a) = c * gap y (shift t x)) :
    NormalPair a b := by
  unfold NormalPair at *
  rw [disp_covariant hc hg,h,gaussianReal_map_const_mul,mul_zero,hd,mul_pow,
    Real.toNNReal_mul (sq_nonneg _)]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm

lemma gauss_cont (f : ℝ →ᵇ ℝ) :
    Continuous fun t : ℝ => ∫ z, f z ∂gaussianReal 0 (t^2).toNNReal := by
  have eq (t : ℝ) : gaussianReal 0 (t^2).toNNReal =
      (gaussianReal 0 1).map (fun x => t*x) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  have sc (t : ℝ) : ∫ z, f z ∂gaussianReal 0 (t^2).toNNReal =
      ∫ z, f (t*z) ∂gaussianReal 0 1 := by
    rw [eq]
    exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [sc]
  refine continuous_of_dominated (fun _ => by fun_prop)
    (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const ‖f‖) (Eventually.of_forall fun _ => by fun_prop)

lemma ul {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [∀ i, Shifted (X i)]
    [∀ i, MetricSpace (X i)] [∀ i, Loose (X i)]
    {l : Ultrafilter ι} [MassConv l X] {o x y : ∀ i, X i} {a b : UL l o}
    (hx : a.Rep x) (hy : b.Rep y) (h : ∀ᶠ i in l, NormalPair (x i) (y i)) :
    NormalPair a b := by
  refine hx.disp_eq_of_weak hy fun f => ?_
  apply ((gauss_cont f).continuousAt.tendsto.comp (hx.dist_lim hy)).congr'
  filter_upwards [h] with i hi
  unfold NormalPair at hi
  rw [hi]
  rfl

end NormalPair
end BSD.Ad.Sample

/-!
## Recover a midpoint distance from tests, on an ultralimit

Term bills recover volumes, and volumes recover distances between term
evaluations. Approximate the two midpoints by terms to recover the distance
between them.
-/

namespace BSD.Ad.Sample

open H2 CAT _root_.Filter Filter Topology
open scoped Classical

namespace Term

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X]

/-- Centered distance of midpoints (for unit mass). -/
def score [CAT0 X] (x : Corner → X) :=
  let a := mid (x .sl) (x .sr)
  let b := mid (x .tl) (x .tr)
  √(dist a b ^ 2 - (vol a - vol b)^2)

variable [Loose X] [Zero X]

/-- Close to an order-bounded point with Gaussian displacement. -/
def Regular (x : X) (C : ℝ) : Prop :=
  ∃ y, shift (-C) 0 ≤ y ∧ y ≤ shift C 0 ∧
    dist y x ≤ C ∧ NormalPair y x

/-- Functional dependence of the score on all test bills. -/
def predict (b : Term → ℝ) :=
  Classical.epsilon fun z => ∀ {X : Type 1} [Lattice X] [Shifted X] [MetricSpace X]
    [Loose X] [CAT0 X] (x : Corner → X), (∀ i j, Near (x i) (x j)) →
      bill x 1 = b → score x = z

lemma score_eq {X : Type 1} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [CAT0 X]
    (x : Corner → X) (hx : ∀ i j, Near (x i) (x j)) :
    score x = predict (bill x 1) := by
  let P (z : ℝ) := ∀ {Y : Type 1} [Lattice Y] [Shifted Y] [MetricSpace Y]
    [Loose Y] [CAT0 Y] (y : Corner → Y), (∀ i j, Near (y i) (y j)) →
      bill y 1 = bill x 1 → score y = z
  have h : ∃ z, P z := by
    refine ⟨score x, fun y hy h => ?_⟩
    have hp : Pair y x := ⟨hy,hx, congrFun h⟩
    simp only [score,hp.dist_mid,hp.vol_mid]
  exact Classical.epsilon_spec h x hx rfl

variable {Y : ℕ → Type 1} [∀ i, Lattice (Y i)] [∀ i, Shifted (Y i)]
  [∀ i, MetricSpace (Y i)] [∀ i, Loose (Y i)] [∀ i, Zero (Y i)]
  {l : Ultrafilter ℕ} [MassConv l Y]

lemma near_ul {z : ∀ i, Y i} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in l, Regular (z i) C) :
    ∃ a : UL l (0 : ∀ i, Y i), a.Rep z ∧ Near 0 a := by
  have ex : ∃ y : ∀ i, Y i, ∀ᶠ i in l, shift (-C) 0 ≤ y i ∧ y i ≤ shift C 0 ∧
      dist (y i) (z i) ≤ C ∧ NormalPair (y i) (z i) := by
    refine ⟨fun i => if h : Regular (z i) C then h.choose else 0, ?_⟩
    filter_upwards [h] with i hi
    rw [_root_.dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨y,hy⟩ := ex
  have h0 := UL.rep_zero (l:=l) (o:= (0 : ∀ i, Y i))
  have byy : UL.Bd l 0 y := by
    have b := (h0.shift (-C)).bd
    apply b.trans
    obtain ⟨M,hM⟩ := b.symm.trans (h0.shift C).bd
    refine ⟨M,?_⟩
    filter_upwards [hM,hy] with i hi hr
    rw [dist_comm]
    exact (dist_le_of_le hr.1 hr.2.1).trans ((dist_comm ..).le.trans hi)
  have bz := byy.trans (show UL.Bd l y z from
    ⟨C,hy.mono fun _ hi => (dist_comm ..).le.trans hi.2.2.1⟩)
  refine ⟨_,bz.rep, Near.trans (Bound.near ?_) (NormalPair.ul byy.rep bz.rep
    (hy.mono fun _ hi => hi.2.2.2)).near⟩
  exact ⟨C,hc,(h0.shift (-C)).le byy.rep (hy.mono fun _ hi => hi.1),
    byy.rep.le (h0.shift C) (hy.mono fun _ hi => hi.2.1)⟩

variable [∀ i, Based (Y i)] [∀ i, CAT0 (Y i)]

theorem predict_ul {x : ∀ i, Corner → Y i} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k, ∀ᶠ i in l, Regular (x i k) C) :
    ∃ b : Term → ℝ, (∀ t, Tendsto (fun i => t.bill (x i) 1) l (𝓝 (b t))) ∧
      Tendsto (fun i => score (x i)) l (𝓝 (predict b)) := by
  choose a ha hn using fun k => near_ul hc (h k)
  have he (t : Term) : (t.eval a 1).Rep (fun i => t.eval (x i) 1) := by
    induction t with
    | atom k _ => simp only [eval]; exact (ha k).shift _
    | join _ _ hu hv => simp only [eval]; exact hu.sup hv
    | meet _ _ hu hv => simp only [eval]; exact hu.inf hv
  have ht (t : Term) : Tendsto (fun i => t.total (x i) 1) l (𝓝 (t.total a 1)) := by
    induction t with
    | atom => simp only [total]; exact (he _).vol_lim_based
    | join _ _ hu hv => simp only [total]; exact (hu.add hv).sub (he _).vol_lim_based
    | meet _ _ hu hv => simp only [total]; exact hu.add hv
  refine ⟨bill a 1, fun t => (ht t).div_const _,?_⟩
  rw [← score_eq a (fun i j => (hn i).symm.trans (hn j))]
  have s := (ha .sl).mid (ha .sr)
  have t := (ha .tl).mid (ha .tr)
  exact (((s.dist_lim t).pow 2).sub ((s.vol_sub_lim t).pow 2)).sqrt

end Term
end BSD.Ad.Sample

/-!
## Panel geometry

In the ultralimit, regularity holds for the four panel points:
distance bounded, no energy hidden in tails. Apply `predict_ul`.
-/

namespace BSD.Ad.Sample

open H2 CAT _root_.Filter Filter Topology
open scoped Classical

namespace Term

variable {X : Type*} [Lattice X] [Shifted X] {R : ℝ}

lemma bill_scale (h : 0 < R) (x : Corner → Zoom R⁻¹ X) (t : Term) :
    t.bill x 1 = t.bill (fun k => (x k).val) R / R := by
  have hf := Zoom.factor_of_pos (inv_pos.mpr h)
  have e (t : Term) : (t.eval x 1).val = t.eval (fun k => (x k).val) R := by
    induction t <;> simp [eval, *,div_eq_mul_inv]
  have d (t : Term) :
      t.total x 1 = R⁻¹ * t.total (fun k => (x k).val) R := by
    induction t <;> simp only [total, *,Zoom.vol_def,mul_add,mul_sub]
  rw [bill,d,bill]
  ring

variable [MetricSpace X]

lemma score_scale [CAT0 X] (h : 0 < R) (x : Corner → Zoom R⁻¹ X) :
    score x = score (fun k => (x k).val) / R := by
  have hi := inv_pos.mpr h
  simp only [score, Zoom.dist_def, Zoom.vol_def, Zoom.factor_of_pos hi,
    mid,Zoom.val_mix]
  rw [← mul_sub,mul_pow,mul_pow,← mul_sub,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hi.le,← div_eq_inv_mul]

lemma regular_scale [Zero X] [Loose X] (h : 0 < R)
    {C : ℝ} {x : Zoom R⁻¹ X} (hx : Regular x.val (C*R)) :
    Regular x C := by
  obtain ⟨y,hl,hr,hd,hN⟩ := hx
  have hi := inv_pos.mpr h
  have hf := Zoom.factor_of_pos hi
  refine ⟨⟨y⟩,?_,?_,?_,hN.map hi (Zoom.dist_of_pos hi _ _) ?_⟩
  · change shift (-C / Zoom.factor R⁻¹) 0 ≤ y
    rwa [hf, div_inv_eq_mul, neg_mul]
  · change y ≤ shift (C / Zoom.factor R⁻¹) 0
    rwa [hf, div_inv_eq_mul]
  · rw [Zoom.dist_of_pos hi, ← div_eq_inv_mul]
    exact (div_le_iff₀ h).mpr hd
  · intro t
    simp only [gap, Zoom.vol_def,hf,Zoom.val_sup,Zoom.val_shift,
      mul_div_cancel_left₀ _ hi.ne',mul_sub]

end Term

variable {p : Place}

lemma Panel.Realizes.regular {P : Panel p} {d : Draw p} {r}
    (h : P.Realizes d r) (k) :
    Term.Regular (P.point d k) r := by
  unfold Panel.point
  have u := (P.u d k).ready
  refine ⟨Cloud.act (P.u d k).change 0, ?_, ?_, ?_, h.normal.map zero_lt_one ?_ ?_⟩
  · rw [← Cloud.act_le u.symm, Cloud.act_shift u.symm, Cloud.act_symm_act u,
      shift_le_iff, neg_neg]
    exact (Cloud.carry_act_iff u.symm).mp (.cost .refl (h.inverse k))
  · exact (Cloud.carry_act_iff u).mp (.cost .refl (h.cost k))
  · rw [Cloud.dist_act u]; exact h.dist_le
  · rw [Cloud.dist_act u,one_mul]
  · intro
    rw [one_mul,← Cloud.act_shift u, Cloud.gap_act u, one_mul]

lemma Panel.charge_eq (P : Panel p) (d) : P.charge d = Term.score (P.point d) := by
  simp only [Term.score,← Cloud.dist_core_sq,Real.sqrt_sq dist_nonneg]
  rfl

/-- Any draw on a panel sequence: scaled queries converge, and
so does the charge, its limit determined by the query limits. -/
lemma Scene.InBudget.predict {ι : Type*} {S : Scene ι}
    {P : ℕ → Panel p} (h : S.InBudget P) {d : ℕ → Draw p} {i} (hd : S.On d i) :
    ∃ b : Term → ℝ, (∀ t, S.Goes (fun n => S.query P t n (d n)) (b t)) ∧
      S.Goes (fun n => (P n).charge (d n)) (Term.predict b) := by
  obtain ⟨C,hC,h⟩ := h
  let Y n := Zoom (S.R n)⁻¹ (Cloud (d n).ambient.env (P n).A)
  let x (n) (k) : Y n := ⟨(P n).point (d n) k⟩
  have : MassConv S.U Y := ⟨1,tendsto_const_nhds.congr'
    (Eventually.of_forall fun _ => Cloud.mass_eq.symm)⟩
  have hn k : ∀ᶠ n in S.U, Term.Regular (x n k) C := by
    filter_upwards [h] with n hn
    exact Term.regular_scale (S.frame n).scale ((hn.realizes _ _ (hd n)).regular k)
  obtain ⟨b,hb,hq⟩ := Term.predict_ul hC.le hn
  refine ⟨b, fun t => (hb t).congr' (Eventually.of_forall fun n =>
    Term.bill_scale (S.frame n).scale (x n) t), hq.congr' (Eventually.of_forall fun n => ?_)⟩
  simp only [Panel.charge_eq]
  exact Term.score_scale (S.frame n).scale (x n)

end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
