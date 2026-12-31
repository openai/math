module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SafeListen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Render
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Boundedness and measurability on sensor batches
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes}

open Wide _root_.MeasureTheory

/-- A local-family price is l.s.c.; also uniformly bounded above. -/
structure Regular (x : Cloud X p L) : Prop where
  net : Net x
  bounded : ∃ u, ∃ r : ℝ, ∀ i, x i ≤ (issue X u i).shift r

variable {x y : Cloud X p L}

theorem Regular.lsc (h : Regular x) : LowerSemicontinuous (fun i => (x i).price) := h.net.lsc

theorem Regular.bound (h : Regular x) : ∃ r : ℝ, ∀ i, (x i).price ≤ r := by
  obtain ⟨u,r,h⟩ := h.bounded
  obtain ⟨m,hm⟩ := bounded_issue (X := X) u
  refine ⟨m+r, fun i => (Probe.price_mono (h i)).trans ?_⟩
  rw [Probe.price_shift,EReal.coe_add]
  exact add_le_add (hm i) le_rfl

theorem regular_issue (X : Roster B N) (u : Slip B p N L) : Regular (issue X u) :=
  ⟨net_issue X u, u,0,by simp⟩

theorem Regular.mul (hx : Regular x) (hy : Regular y) :
    Regular (fun i => x i * y i) := by
  obtain ⟨u,a,h⟩ := hx.bounded
  obtain ⟨v,b,k⟩ := hy.bounded
  refine ⟨hx.net.mul hy.net,u.mul v,a+b,fun i => ?_⟩
  erw [issue,Scene.ofTrial_mul,EReal.coe_add]
  exact Probe.le_shift_mul (h i) (k i)

variable {M : Type} [Finite M]

theorem Regular.pull (h : Regular x) (f : M → L) : Regular (fun i => (x i).pull f) := by
  obtain ⟨u,r,k⟩ := h.bounded
  refine ⟨h.net.pull f,u.pull f,r,fun i => ?_⟩
  erw [issue,Scene.ofTrial_pull,← Probe.pull_shift]
  exact Probe.pull_mono _ (k i)

theorem Regular.vert (h : Regular x) (t : ℝ) :
    Regular (fun i => (X.localD p i).vert t (x i)) := by
  obtain ⟨u,r,k⟩ := h.bounded
  refine ⟨h.net.vert t,u.vert t,r,fun i => ?_⟩
  erw [issue,← Scene.vert_ofTrial,← Scene.vert_shift]
  exact Scene.vert_mono _ _ (k i)

set_option backward.isDefEq.respectTransparency.types false in
theorem regular_prod {ι : Type} [Fintype ι]
    (x : ι → Cloud X p L) (hx : ∀ j, Regular (x j)) :
    Regular (fun i => ∏ j, x j i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    have h := regular_issue (p := p) (L := L) X .one
    unfold issue at h
    simpa only [Scene.ofTrial_one,Finset.prod_empty] using h
  | @insert j s h ih =>
    simp only [Finset.prod_insert h]
    exact (hx j).mul ih

variable (S : Station X)

set_option backward.isDefEq.respectTransparency.types false in
theorem regular_render (x : Play B N L) :
    Regular (X := X) (p := p) (L := L) (S.render x p) := by
  unfold Station.render
  simp_rw [Scene.token_eq _ (specialize_play x p)]
  exact regular_issue X ⟨_,_,_,_,_,specialize_play x p⟩

theorem regular_payment {r : Account} (d : Settlement X r L) (hp : p ∈ r.E) :
    Regular (X := X) (p := p) (L := L) (d.payment S p) := by
  unfold Settlement.payment
  have h := d.measured p hp
  have g : Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      (d.A.retime (d.x p).tin) (d.C.retime (d.x p).tout) ((d.x p).format d.F d.a) (d.x p).score
      (fun l i => atPlace (post B p) (d.f l i)) := { h with scores := h.scores.map _ }
  simp_rw [Scene.token_eq _ g]
  exact regular_issue X ⟨_,_,_,_,_,g⟩

theorem regular_score (b : Book N) (f : L → M) (s : M → ℝ) :
    Regular (X := X) (p := p) (L := L) (S.samples.score b f s p) := by
  rw [← S.render_ticket]
  exact regular_render ..

private theorem reg_prod {ι : Type} [Fintype ι]
    (x : ι → S.samples.Pack L)
    (hx : ∀ j, Regular (X := X) (p := p) (L := L) (x j p)) :
    Regular (X := X) (p := p) (L := L) ((∏ j, x j) p) := by
  rw [show (∏ j, x j) p = (fun i => ∏ j, x j p i) by ext1; rw [Finset.prod_apply,Finset.prod_apply]]
  exact regular_prod _ hx

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

theorem locally_constant (y : AlgClosure ℚ) (i : X.world p) :
    ∀ᶠ j in 𝓝 i, S.samples.emb p j y = S.samples.emb p i y := by
  obtain ⟨n,f,hf⟩ := PlaceTower.Path.emb_finite X.T p y
  filter_upwards [((X.world p).continuous_eval.tendsto i).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp (B.isLocallyConstant_sector p (X.T.K n).toLField) _)]
    with j hj
  change (X.path p _).emb y = (X.path p _).emb y
  rw [hf,hf]
  refine congrArg f (Subtype.ext ?_)
  rwa [← B.sector_eq_iff.mpr (X.picks p _ n), ← B.sector_eq_iff.mpr (X.picks p _ n)]

variable [VerticalSystem] [Nontrivial N] [Mask.API] [TestAPI]
open scoped ENNReal

theorem regular_listen {I J W : Type} [Fintype I] [Fintype J] [Nonempty J]
    [Fintype W] [Nonempty W] (a : Apt N) {K : GField}
    {m : Model I J W} {y : I → L → K} (hm : m.Valid)
    (hy : ∀ i l, IsIntegral ℤ (y i l)) {t : ℝ} (ht : 0 ≤ t) :
    Regular (X := X) (p := p) (L := L) (listen S.samples a (includeY K y) m t 0 p) := by
  obtain ht' | rfl := ht.lt_or_eq
  swap
  · rw [listen_zero]
    exact regular_score S 0 id 0
  constructor
  · refine net_of_local fun i => ⟨_,net_test S a ((S.samples.emb p i).comp K.emb) hm hy ht',?_⟩
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr fun l =>
      locally_constant S (K.emb (y k l)) i] with j hj
    unfold listen
    simp only [includeY, hj]
    rfl
  -- As for SafeListen: dominated by a shifted record pack.
  let u := fun j => t • m.w j
  have hu : 0 ∈ Set.range u := by
    obtain ⟨k,hk⟩ := hm.zero_mem
    exact ⟨k, by simp [u,hk]⟩
  have recs := regular_prod _ (fun j => regular_score (L := L) (p := p) S (a.site (u j)) id 0)
  obtain ⟨v,r,hv⟩ := recs.bounded
  let c := ∑ i, ENNReal.ofReal t * ∫⁻ q, ENNReal.ofReal (m.f i q - m.g q) ∂Λ Plane
  have hc : c < ⊤ := ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.excess_lt i)
  refine ⟨v,c.toReal + r,fun k => ?_⟩
  let z i l := S.samples.emb p k (K.emb (y i l))
  have hz : (sense (S.samples.loc p k) a z u 0).val ≤ (issue X v k).shift r := by
    rw [sense_zero _ _ _ hu, State.val_iSup_fintype]
    exact hv k
  rw [EReal.coe_add]
  refine Probe.le_shift_trans ?_ hz
  rw [← Probe.gap_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]
  refine (sense_gap hm _ a z ht (f := 0) (fun _ => IsDepth.zero)
    (fun i => m.isDepth t 0 i)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  simp only [Pi.zero_apply,add_zero,max_eq_right (mul_nonneg ht (hm.g_nonneg q)),
    ← mul_sub,ENNReal.ofReal_mul ht,le_rfl]

theorem regular_readAt (c : Cluster N L) (h : c.Valid)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (s : c.X → ℝ) :
    Regular (X := X) (p := p) (L := L) (c.readAt S.samples t r s 0 p) :=
  (((regular_listen S c.apt h.model h.integral ht).mul (regular_score S 0 id s)).vert r).pull _

theorem regular_here (b : Batch N L) (h : b.Valid) (x : Play B N L) :
    Regular (X := X) (p := p) (L := L) (b.here S x p) :=
  (regular_render S x).mul (reg_prod S (fun j => (b.r j).support S.samples 0)
    (fun j => regular_readAt S _ (h j) zero_le_one _ _))

theorem regular_measured (b : Batch N L) (h : b.Valid)
    {r : Account} (d : Settlement X r L) (hp : p ∈ r.E) (v : b.Moves)
    (hv : ∀ j, 0 ≤ (v j).γ p) :
    Regular (X := X) (p := p) (L := L) (b.measure S.samples (d.payment S) v p) :=
  (regular_payment S d hp).mul (reg_prod S (fun j => (b.r j).measure S.samples (v j))
    (fun j => regular_readAt S _ (h j) (hv j) _ _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
