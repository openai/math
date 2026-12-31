module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Base
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Green coordinates

The scalar Banach space `Box` is bounded continuous functions on the line.
Use pack/unpack with weight exponent k to represent functions decaying (or
growing) at a prescribed rate. At a linearly confining potential W,
the shifted scalar Schrödinger operator is invertible with a gain of one
power. We represent solutions via the resulting Green map; modulo compact
operators the unshifted operator then acts as identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

open scoped BoundedContinuousFunction

abbrev Box := ℝ →ᵇ ℝ

/-- Decode at weight k. -/
def see (k : ℤ) (u : Box) (x : ℝ) := u x / w x ^ k

theorem see_add (k) (u v) (x) : see k (u+v) x = see k u x + see k v x :=
  add_div ..

theorem see_sub (k) (u v) (x) : see k (u-v) x = see k u x - see k v x :=
  sub_div ..

theorem see_smul (k) (r : ℝ) (u) (x) : see k (r • u) x = r * see k u x :=
  mul_div_assoc ..

theorem see_mul (k j) (u v) (x) : see (k+j) (u*v) x = see k u x * see j v x := by
  rw [see,zpow_add₀ (wp x).ne',see,see,div_mul_div_comm]
  rfl

theorem see_zero (k x) : see k 0 x = 0 := zero_div _

def unpack (k : ℤ) : Box →ₗ[ℝ] Line where
  toFun := see k
  map_add' u v := funext (see_add k u v)
  map_smul' r u := funext (see_smul k r u)

def eye (k : ℤ) (x : ℝ) : Box →L[ℝ] ℝ :=
  (w x ^ k)⁻¹ • BoundedContinuousFunction.evalCLM ℝ x

theorem eye_apply (k x u) : eye k x u = see k u x :=
  (div_eq_inv_mul ..).symm

variable {u v : Box} {k : ℤ} {B : ℝ} {y : Line}

theorem see_ext (k) (h : ∀ x, see k u x = see k v x) : u = v :=
  DFunLike.ext _ _ fun x => div_left_inj' (wk_pos k x).ne' |>.mp (h x)

theorem see_injective (k) : Function.Injective (see k) := fun _ _ h =>
  see_ext k (congrFun h)

theorem cost_see : Cost k (see k u) B ↔ ‖u‖ ≤ B := by
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  simp only [Cost, see, Real.norm_eq_abs, abs_div,
    abs_of_pos (wk_pos _ _), div_mul_cancel₀ _ (wk_pos _ _).ne']

theorem see_cost (k u) : Cost k (see k u) ‖u‖ := cost_see.mpr le_rfl

theorem see_tame (k u) : Tame k (see k u) :=
  (see_cost k u).tame (u.continuous.div (continuous_wk k) fun _ => (wk_pos _ _).ne')

def pack (k : ℤ) : Line →ₗ[ℝ] Box :=
  ((unpack k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (see_injective k))).choose

theorem pack_see (k u) : pack k (see k u) = u :=
  DFunLike.congr_fun ((unpack k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (see_injective k))).choose_spec u

theorem Tame.see_pack (h : Tame k y) : see k (pack k y) = y := by
  obtain ⟨B,b⟩ := h.bound
  let u : Box := .ofNormedAddCommGroup (fun x => y x * w x ^ k)
    (h.ct.mul (continuous_wk k)) B fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (wk_pos _ _)]
      exact b x
  have e : see k u = y := funext fun x => mul_div_cancel_right₀ _ (wk_pos k x).ne'
  rw [← e,pack_see]

theorem Cost.pack (h : Cost k y B) (ct : Continuous y) : ‖pack k y‖ ≤ B :=
  cost_see.mp (by rwa [(h.tame ct).see_pack])

def total (k : ℤ) (e : 2 ≤ k := by decide) : Box →L[ℝ] ℝ :=
  (money_ex.choose.comp (unpack k)).mkContinuous bulk fun u =>
    ((see_cost k u).cash (see_tame k u).ct e).trans_eq (mul_comm ..)

def X : Box := pack (-1) (fun x => x)

def ember : Box := pack (-1) (fun _ => 1)

theorem see_X : see (-1) X = fun x => x := Tame.arg.see_pack

theorem see_ember : see (-1) ember = fun _ => 1 :=
  ((Tame.const _).mono (by decide)).see_pack

def moment : Box →L[ℝ] ℝ :=
  (total 3).comp (ContinuousLinearMap.mul ℝ Box X)

abbrev cash := total 4

theorem cash_apply (u) : cash u = money (see 4 u) := rfl

theorem moment_apply (u) : moment u = money (fun x => x * see 4 u x) :=
  money_congr fun x => by
    show see (-1+4) (X*u) x = _
    rw [see_mul,see_X]

def pitMap : Box →L[ℝ] Box :=
  let p : Line →ₗ[ℝ] Line :=
    ⟨⟨pit, fun y z => funext (pit_add y z)⟩,fun r y => funext (pit_scale y r)⟩
  ((pack (-1)).comp (p.comp (unpack 4))).mkContinuous bulk fun u =>
    (((see_cost 4 u).pit_cost (see_tame 4 u).ct).pack (see_tame 4 u).pit_tame.ct).trans_eq
      (mul_comm ..)

theorem see_pit (u) : see (-1) (pitMap u) = pit (see 4 u) :=
  (see_tame 4 u).pit_tame.see_pack

def cumulMap : Box →L[ℝ] Box :=
  let c : Box →ₗ[ℝ] Line := {
    toFun := fun u => cumul (see 4 u)
    map_add' u v := by
      rw [funext (see_add 4 u v)]
      exact funext (cumul_add (see_tame 4 u).integrable (see_tame 4 v).integrable)
    map_smul' r u := by
      rw [funext (see_smul 4 r u)]
      exact funext (cumul_scale _ _)
  }
  ((pack 0).comp c).mkContinuous bulk fun u =>
    ((Cost.of_bounded fun x => (see_cost 4 u).cumul_le x).pack
      (see_tame 4 u).cumul_tame.ct).trans_eq (mul_comm ..)

theorem see_cumul (u) : see 0 (cumulMap u) = cumul (see 4 u) :=
  (see_tame 4 u).cumul_tame.see_pack

theorem see_one (x) : see 0 1 x = 1 := by simp [see]

theorem compact_pack (L : NNReal) (B : ℝ) :
    IsCompact (pack 2 '' ({y | Cost 3 y B} ∩ {y | LipschitzWith L y})) := by
  have j : IsClosed {y | Cost 3 y B} := by
    simp only [Cost,ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      ((continuous_apply x).abs.mul continuous_const) continuous_const
  have k : IsCompact {y | Cost 3 y B} := by
    refine (isCompact_univ_pi (fun _ => isCompact_Icc (a := -B) (b := B))).of_isClosed_subset j ?_
    exact fun y (h : Cost 3 y B) x _ => abs_le.mp ((h.mono (by decide)).bounded x)
  apply (k.inter_right (isClosed_setOfPred_lipschitzWith L)).image_of_continuousOn
  rintro y ⟨hy : Cost 3 y B, ly : LipschitzWith L y⟩
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let R := (B+B)/(ε/2)
  have core : ∀ᶠ z : Line in 𝓝 y, ∀ t ∈ Icc (-R) R, LipschitzWith L z →
      |z t-y t| * w t ^ (2:ℤ) ≤ ε/2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have c : Continuous (fun p : Line × ℝ =>
        (L * dist p.2 x + dist (p.1 x) (y p.2)) * w p.2^(2:ℤ)) :=
      ((continuous_const.mul (continuous_snd.dist continuous_const)).add
        (((continuous_apply x).comp continuous_fst).dist (ly.continuous.comp continuous_snd))).mul
      ((continuous_wk _).comp continuous_snd)
    filter_upwards [c.continuousAt (x := (y,x)) |>.eventually
      (eventually_le_nhds (show _ < ε/2 by simpa using half_pos e))]
    rintro ⟨z,t⟩ h l
    rw [← Real.dist_eq]
    exact (mul_le_mul_of_nonneg_right
      ((dist_triangle ..).trans (add_le_add_left (l.dist_le_mul t x) _))
      (wk_pos _ _).le).trans h
  filter_upwards [eventually_mem_nhdsWithin, core.filter_mono nhdsWithin_le_nhds]
  rintro z ⟨hz : Cost 3 z B, lz : LipschitzWith L z⟩ j
  rw [dist_eq_norm, ← map_sub]
  refine lt_of_le_of_lt (Cost.pack ?_ (lz.continuous.sub ly.continuous)) (half_lt_self e)
  intro x
  rcases le_total |x| R with hx|hx
  · exact j x (abs_le.mp hx) lz
  · apply le_of_mul_le_mul_right _ (wp x)
    rw [mul_assoc, ← zpow_add_one₀ (wp x).ne']
    exact ((hz.sub hy) x).trans ((div_le_iff₀' (half_pos e)).mp (hx.trans (abs_le_w x)))

/-! ## A chart identifying the weighted C² space (`Dom`) with Box -/

structure Lens where
  q : ℝ
  V : Line
  pos : 0 < q
  tame : Tame (-1) V
  grows : Grows V

namespace Lens

variable (l : Lens)

theorem shiftable : ∃ m, ∀ x, 1 ≤ l.q * (l.V x + m) := by
  obtain ⟨a,p,b,g⟩ := l.grows
  refine ⟨1/l.q + b,fun x => (div_le_iff₀' l.pos).mp ?_⟩
  linarith [g x,mul_pos p (wp x)]

def m := l.shiftable.choose

def plus (x) := l.V x + l.m
def co (x) := l.q * l.plus x

theorem one (x) : 1 ≤ l.co x := l.shiftable.choose_spec x

theorem plus_tame : Tame (-1) l.plus := l.tame.add ((Tame.const _).mono (by decide))

theorem co_tame : Tame (-1) l.co := l.plus_tame.scale _

theorem co_grows : Grows l.co :=
  let ⟨a,p,b,g⟩ := l.grows
  Grows.scale (W := l.plus)
    ⟨a,p,b-l.m,fun x => by unfold plus; linarith [g x]⟩ l.pos

def src (u : Box) (x : ℝ) := l.q * see 2 u x

theorem src_cost (u) : Cost 2 (l.src u) (l.q*‖u‖) := by
  simpa [abs_of_pos l.pos] using! (see_cost 2 u).scale l.q

theorem can (u) : ∃ y, Sol l.co y (l.src u) ∧ Cost 0 y (l.q*‖u‖) := by
  obtain ⟨y,h,t⟩ := positive_inverse l.co_tame.ct
    ((see_tame 2 u).scale l.q).ct l.one ((l.src_cost u).mono (by decide)).bounded
  exact ⟨_,h,Cost.of_bounded t⟩

def run (u) := (l.can u).choose

theorem sol (u) : Sol l.co (l.run u) (l.src u) := (l.can u).choose_spec.1

theorem value (u) : Cost 0 (l.run u) (l.q*‖u‖) := (l.can u).choose_spec.2

theorem lift (u) : Tame 3 (l.run u) :=
  l.co_grows.tame 2 (l.sol u) ((see_tame 2 u).scale _)
    ((l.value u).tame (l.sol u).ct)

theorem uniform : ∃ B, ∀ u, ‖u‖ ≤ 1 → Cost 3 (l.run u) B := by
  obtain ⟨B,g⟩ := l.co_grows.advance 2 l.q
  refine ⟨B,fun u e => ?_⟩
  have j := mul_le_of_le_one_right l.pos.le e
  exact g (l.sol u) ((l.src_cost u).le j) ((l.value u).le j)

theorem dom (u) : Dom (l.run u) :=
  (l.sol u).dom (l.lift u) ((l.co_tame.mul (l.lift u)).sub ((see_tame 2 u).scale _))

theorem eqn (u) : ham l.q l.plus (l.run u) = see 2 u := by
  funext x
  rw [ham,(l.sol u).dd]
  unfold src co
  field_simp [l.pos.ne']
  ring

theorem uniq (h : Sol l.co y (l.src u)) (a : Tame 3 y) : l.run u = y :=
  positive_unique (fun x => zero_lt_one.trans_le (l.one x)) (l.sol u) h
    ((l.lift u).mono (by decide)) (a.mono (by decide))

def line : Box →ₗ[ℝ] Line where
  toFun := l.run
  map_add' u v := by
    refine l.uniq (((l.sol u).add (l.sol v)).change ?_) ((l.lift u).add (l.lift v))
    intro x
    simp only [src,see_add,Pi.add_apply]; ring
  map_smul' r u := by
    refine l.uniq (((l.sol u).mul r).change ?_) ((l.lift u).scale r)
    intro x
    simp [src,see_smul,Pi.smul_apply]; ring

theorem inj : Function.Injective l.run := by
  intro u v e
  exact see_injective 2 (by rw [← l.eqn,← l.eqn,e])

theorem rep (h : Dom y) : ∃ u, l.run u = y := by
  refine ⟨pack 2 (ham l.q l.plus y), l.uniq (h.bend.change fun x => ?_) h.tame⟩
  rw [src,(h.tame_ham _ l.plus_tame).see_pack]
  unfold co ham
  field_simp [l.pos.ne']
  ring

def gain : Box →L[ℝ] Box :=
  ((pack 3).comp l.line).mkContinuousOfExistsBound (by
    obtain ⟨B,b⟩ := l.uniform
    refine ⟨B,fun u => ?_⟩
    rcases eq_or_ne u 0 with rfl|ne
    · simp
    have p := norm_pos_iff.mpr ne
    have e : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
    have j : ‖((pack 3).comp l.line) (‖u‖⁻¹ • u)‖ ≤ B :=
      (b _ e).pack (l.lift _).ct
    rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      ← div_eq_inv_mul,div_le_iff₀ p] at j)

theorem see_gain (u) : see 3 (l.gain u) = l.run u :=
  (l.lift u).see_pack

/-- The multiplication part of a Schrödinger operator. -/
def mult (A : Box) : Box →L[ℝ] Box :=
  (ContinuousLinearMap.mul ℝ Box A).comp l.gain

theorem see_mult (A u x) :
    see 2 (l.mult A u) x = see (-1) A x * l.run u x := by
  change see (-1+3) (A * l.gain u) x = _
  rw [see_mul,l.see_gain]

def low : Box →L[ℝ] Box := l.mult ember

theorem see_low (u) : see 2 (l.low u) = l.run u := by
  funext x; rw [low,l.see_mult,see_ember,one_mul]

/-- The second derivative of a solution. -/
def accel : Box →L[ℝ] Box :=
  l.mult (pack (-1) l.co) - l.q • ContinuousLinearMap.id ℝ Box

theorem see_accel (u) : see 2 (l.accel u) = DD (l.run u) := by
  funext x
  simp [accel, see_sub,see_smul,l.see_mult,l.co_tame.see_pack,(l.sol u).dd,src]

theorem compact : IsCompactOperator l.low := by
  obtain ⟨B,b⟩ := l.uniform
  have n := (b 0 (by simp)).nonneg
  let L : NNReal := ⟨2*B + ‖l.accel‖, by positivity⟩
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨_,Metric.closedBall_mem_nhds _ zero_lt_one,_,compact_pack L B,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  refine ⟨l.run u,⟨b u hu,?_⟩, by rw [← l.see_low, pack_see]⟩
  have j : Cost 2 (DD (l.run u)) ‖l.accel‖ := by
    rw [← l.see_accel,cost_see]
    exact (l.accel.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  exact lipschitzWith_of_nnnorm_deriv_le (l.dom u).bend.diff fun x =>
    (l.dom u).bend.d_bound (fun _ _ => ((b u hu).mono (by decide)).bounded _)
      (fun _ _ => (j.mono (by decide)).bounded _)

def op (b : ℝ) (A : Box) : Box →L[ℝ] Box :=
  -(b⁻¹) • l.accel + l.mult A

theorem see_op (b A u) :
    see 2 (l.op b A u) = ham b (see (-1) A) (l.run u) := by
  funext x
  simp [op,see_add,see_smul,l.see_accel,l.see_mult,ham, div_eq_inv_mul]

theorem base {A} (h : see (-1) A = l.V) (u) :
    l.op l.q A u = u - l.m • l.low u := by
  refine see_ext 2 fun x => ?_
  rw [l.see_op,h, see_sub,see_smul,l.see_low, ← l.eqn]
  unfold ham plus
  ring

end Lens

/-! ## Fredholm helpers -/

section

variable {E F G : Type} [TopologicalSpace E] [AddCommMonoid E] [TopologicalSpace F] [TopologicalSpace G]

theorem compact_of_finite [LocallyCompactSpace F] {f : E → F} (ct : Continuous f) :
    IsCompactOperator f := by
  obtain ⟨K,k,v⟩ := exists_compact_mem_nhds (f 0)
  exact (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨_,ct.continuousAt.preimage_mem_nhds v,K,k,image_preimage_subset ..⟩

theorem compact_prod {f : E → F × G}
    (a : IsCompactOperator fun x => (f x).1) (b : IsCompactOperator fun x => (f x).2) :
    IsCompactOperator f := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at *
  obtain ⟨U,u,K,k,m⟩ := a
  obtain ⟨V,v,L,l,n⟩ := b
  refine ⟨_,inter_mem u v,_,k.prod l, ?_⟩
  rintro _ ⟨x,⟨i,j⟩,rfl⟩
  exact ⟨m ⟨_,i,rfl⟩,n ⟨_,j,rfl⟩⟩

theorem compact_pi {ι : Type} [Finite ι] {f : E → ι → F}
    (h : ∀ i, IsCompactOperator fun x => f x i) : IsCompactOperator f := by
  simp only [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at h ⊢
  choose U u K k m using h
  refine ⟨_,iInter_mem.mpr u,_,isCompact_univ_pi k, ?_⟩
  rintro _ ⟨x,t,rfl⟩ i _
  exact m i ⟨_,mem_iInter.mp t i,rfl⟩

end

theorem fredholm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (c : IsCompactOperator fun x => x - T x)
    (inj : ∀ x, T x = 0 → x = 0) : IsUnit T := by
  change IsCompactOperator ⇑((1:E →L[ℝ] E) - T) at c
  rcases c.hasEigenvalue_or_mem_resolventSet one_ne_zero with eig|unit
  · obtain ⟨x,h⟩ := eig.exists_hasEigenvector
    have e : x - T x = (1:ℝ) • x := h.apply_eq_smul
    exact (h.2 (inj _ (by simpa using e))).elim
  · change IsUnit (algebraMap ℝ _ 1 - (1 - T)) at unit
    simpa using unit

/-! ## Scalar resolvent -/

def Resonates (q : ℝ) (V : Line) : Prop :=
  ∃ y, Dom y ∧ ham q V y = 0 ∧ y ≠ 0

theorem dom_zero : Dom 0 :=
  (Bend.const 0).dom (.zero _) (.zero _)

theorem ham_zero (q V) : ham q V 0 = 0 := by
  ext x; simp [ham,DD]

theorem undo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (h : IsUnit T) (u) : T (Ring.inverse T u) = u :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) u

namespace Lens

variable (l : Lens)

/-- A probe spans the decaying kernel, if any. -/
structure Probe (y : Line) : Prop where
  dom : Dom y
  kernel : ham l.q l.V y = 0
  live : Resonates l.q l.V → y ≠ 0

theorem probe_zero (h : ¬Resonates l.q l.V) : l.Probe 0 :=
  ⟨dom_zero,ham_zero ..,fun e => (h e).elim⟩

theorem probe : ∃ y, l.Probe y := by
  by_cases h : Resonates l.q l.V
  · obtain ⟨y,d,k,n⟩ := h
    exact ⟨y,d,k,fun _ => n⟩
  · exact ⟨_,l.probe_zero h⟩

def test (y : Line) : Box →L[ℝ] ℝ :=
  cash.comp ((ContinuousLinearMap.mul ℝ Box (pack 2 y)).comp l.low)

def patch (y : Line) (b : ℝ) (A : Box) : Box →L[ℝ] Box :=
  l.op b A + (l.test y).smulRight (pack 2 y)

def root : Box := pack (-1) l.V

theorem see_root : see (-1) l.root = l.V := l.tame.see_pack

def resolver (y) := Ring.inverse (l.patch y l.q l.root)

namespace Probe

variable {l} (h : l.Probe y)
include h

theorem mass_pos (ne : y ≠ 0) : 0 < mass y := h.dom.small.money_sq_pos ne

theorem test_eq (u) : l.test y u = money fun x => y x * l.run u x := by
  refine money_congr fun x => ?_
  change see (2+2) (pack 2 y * l.low u) x = _
  rw [see_mul,h.dom.small.see_pack,l.see_low]

theorem patched (u) :
    see 2 (l.patch y l.q l.root u) =
      fun x => ham l.q l.V (l.run u) x + l.test y u * y x := by
  funext x
  simp [patch,see_add,l.see_op,l.see_root,see_smul,h.dom.small.see_pack]

theorem payment (u) :
    money (fun x => y x * see 2 (l.patch y l.q l.root u) x) =
      l.test y u * mass y := by
  rw [← sub_eq_zero,mass, ← money_scale, ← money_sub]
  have j := h.dom.symmetry (l.dom u) l.q l.V
  rw [h.kernel] at j
  simp only [Pi.zero_apply, zero_mul,money_zero] at j
  rw [← j,h.patched]
  exact money_congr fun _ => by ring

theorem detects (u) (e : ham l.q l.V (l.run u) = 0)
    (t : l.test y u = 0) : u = 0 := by
  by_contra ne
  have z : l.run u ≠ 0 := fun q => ne (l.inj (q.trans (map_zero l.line).symm))
  have live := h.live ⟨l.run u,l.dom u,e,z⟩
  have w : Tame 4 (wr (l.run u) y) :=
    ((l.dom u).tame_d.mul h.dom.small).sub ((l.dom u).small.mul h.dom.tame_d)
  obtain ⟨a,r⟩ := hom_line (l.tame.scale _).ct ((l.dom u).hom l.pos.ne' e)
    (h.dom.hom l.pos.ne' h.kernel) live w.right
  have a0 : a = 0 := by
    apply (mul_eq_zero_iff_right (h.mass_pos live).ne').mp
    rw [mass, ← money_scale, ← t, h.test_eq, r]
    exact money_congr fun _ => by ring
  exact z (by funext x; simp [r,a0])

theorem unit : IsUnit (l.patch y l.q l.root) := by
  refine fredholm _ ?_ (fun u e => ?_)
  · have t := compact_of_finite (l.test y).continuous
    have j := (l.compact.smul l.m).sub
      (t.continuous_comp (continuous_id.smul (continuous_const (y := pack 2 y))))
    convert! j using 1
    ext1 x
    simp [patch,l.base l.see_root]
    abel
  · have z : l.test y u = 0 := by
      rcases eq_or_ne y 0 with rfl|ne
      · simp [h.test_eq,money_zero]
      · apply (mul_eq_zero_iff_right (h.mass_pos ne).ne').mp
        simp [← h.payment,e, see_zero,money_zero]
    exact h.detects u (funext fun x => by
      simpa [z,e,see_zero] using (congrFun (h.patched u) x).symm) z

theorem solves (norm : y = 0 ∨ mass y = 1) (f : Line) (b : Tame 2 f) :
    ham l.q l.V (l.run (l.resolver y (pack 2 f))) =
      fun x => f x - money (fun t => y t * f t) * y x := by
  let u := l.resolver y (pack 2 f)
  have t := h.patched u
  have j := h.payment u
  have eq : see 2 (l.patch y l.q l.root u) = f := by
    rw [show l.patch y l.q l.root u = pack 2 f from undo h.unit _, b.see_pack]
  rw [eq] at t j
  funext x
  rw [j,eq_sub_iff_add_eq]
  change ham l.q l.V (l.run u) x + _ = _
  rw [show l.test y u * mass y * y x = l.test y u * y x by
    rcases norm with n|n <;> simp [n]]
  exact (congrFun t x).symm

end Probe

theorem resonates_iff (b A) : Resonates b (see (-1) A) ↔
    ∃ u, l.op b A u = 0 ∧ u ≠ 0 := by
  constructor
  · rintro ⟨z,d,k,n⟩
    obtain ⟨u,rfl⟩ := l.rep d
    exact ⟨u,see_ext 2 (fun _ => by rw [l.see_op,k,see_zero]; rfl),
      by rintro rfl; exact n (map_zero l.line)⟩
  · rintro ⟨u,k,n⟩
    exact ⟨_,l.dom u,by rw [← l.see_op,k]; exact funext (see_zero 2),
      fun z => n (l.inj (z.trans (map_zero l.line).symm))⟩

def score (y) (b A) :=
  l.test y (Ring.inverse (l.patch y b A) (pack 2 y)) - 1

theorem score_iff (b A) (g : IsUnit (l.patch y b A)) :
    Resonates b (see (-1) A) ↔ l.score y b A = 0 := by
  let v := Ring.inverse (l.patch y b A) (pack 2 y)
  have e : l.patch y b A v = pack 2 y := undo g _
  rw [l.resonates_iff, score, sub_eq_zero]
  constructor
  · rintro ⟨u,k,n⟩
    have r : u = l.test y u • v := by
      apply (ContinuousLinearMap.isUnit_iff_bijective.mp g).1
      rw [map_smul,e]
      simp [patch,k]
    have ne : l.test y u ≠ 0 := fun z => n (by simpa [z] using r)
    apply mul_left_cancel₀ ne
    change _ * l.test y v = _
    rw [mul_one, ← smul_eq_mul, ← map_smul, ← r]
  · intro t
    change l.test y v = 1 at t
    exact ⟨v, by simpa [patch,t] using e,
      fun z => zero_ne_one (by simpa only [z,map_zero] using t)⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open ContinuousLinearMap in
theorem op_analytic {b : P → ℝ} {A : P → Box} {x : P}
    (hb : AnalyticAt ℝ b x) (ha : AnalyticAt ℝ A x) (ne : b x ≠ 0) :
    AnalyticAt ℝ (fun p => l.op (b p) (A p)) x := by
  let j := ((compL ℝ Box Box Box).flip l.gain).comp (mul ℝ Box)
  let m := (ContinuousLinearMap.id ℝ ℝ).smulRight l.accel
  exact ((m.analyticAt (F := Box →L[ℝ] Box) _).comp ((hb.inv ne).neg)).add
    ((j.analyticAt (F := Box →L[ℝ] Box) _).comp ha)

/-- Locally the parameters carrying a mode are exactly the zeros of
an analytic scalar. -/
theorem germ {b : P → ℝ} {A : P → Box} {x : P}
    (hb : AnalyticAt ℝ b x) (ha : AnalyticAt ℝ A x)
    (v : b x = l.q) (w : see (-1) (A x) = l.V) :
    ∃ f : P → ℝ, AnalyticAt ℝ f x ∧
      ∀ᶠ p in 𝓝 x, Resonates (b p) (see (-1) (A p)) ↔ f p = 0 := by
  obtain ⟨z,h⟩ := l.probe
  have ax := see_injective (-1) (w.trans l.see_root.symm)
  have an : AnalyticAt ℝ (fun p => l.patch z (b p) (A p)) x :=
    (l.op_analytic hb ha (v.symm ▸ l.pos.ne')).add analyticAt_const
  have g : IsUnit (l.patch z (b x) (A x)) := by rw [v,ax]; exact h.unit
  refine ⟨fun p => l.score z (b p) (A p), ?_, ?_⟩
  · let j := (l.test z).comp (ContinuousLinearMap.apply ℝ Box (pack 2 z))
    have inv : AnalyticAt ℝ Ring.inverse ((fun p => l.patch z (b p) (A p)) x) :=
      analyticAt_inverse (𝕜 := ℝ) (A := Box →L[ℝ] Box) g.unit
    exact ((j.analyticAt _).comp (inv.comp (f := fun p => l.patch z (b p) (A p)) an)).sub analyticAt_const
  · have o : ∀ᶠ u in 𝓝 (l.patch z (b x) (A x)), IsUnit u :=
      (Units.isOpen (R := Box →L[ℝ] Box)).mem_nhds g
    filter_upwards [an.continuousAt.eventually o] with p hp
    exact l.score_iff _ _ hp

end Lens

/-! ## Positivity stability among solutions -/

theorem see_together (k) : Continuous (fun p : Box × ℝ => see k p.1 p.2) :=
  (continuous_fst.eval continuous_snd).div ((continuous_wk k).comp continuous_snd)
    (fun _ => (wk_pos _ _).ne')

theorem core_pos {A u : Box} (g : Grows (see (-1) A))
    (p : ∀ x, 0 < see 2 u x) :
    ∀ᶠ d in 𝓝 (A,u), (see 2 d.2 ≠ 0 ∧ ∀ x, see (-1) d.1 x ≤ 0 → 0 < see 2 d.2 x) := by
  obtain ⟨a,h,b,c⟩ := g
  have inner : ∀ᶠ v in 𝓝 u, ∀ x ∈ Metric.closedBall 0 (max (b/(a/2)) 0), 0 < see 2 v x :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x _ =>
      ((see_together 2).continuousAt (x := (u,x))).eventually (eventually_gt_nhds (p x))
  filter_upwards [continuous_snd.continuousAt.eventually inner,
    continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds A (half_pos h))] with d w g
  refine ⟨Function.ne_iff.mpr ⟨0,(w _ (Metric.mem_closedBall_self (le_max_right ..))).ne'⟩,
    fun x n => w x ?_⟩
  have j := (see_cost (-1) (d.1-A)).le (by simpa [Metric.mem_ball,dist_eq_norm] using
    (show dist d.1 A < a/2 from g).le) |>.decay x
  rw [see_sub,neg_neg,zpow_one] at j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (abs_le_w x).trans (((le_div_iff₀ (half_pos h)).mpr
    (by linarith [(abs_le.mp j).1,c x])).trans (le_max_left ..))

theorem positive_stable {A u : Box} (g : Grows (see (-1) A))
    (p : ∀ x, 0 < see 2 u x) :
    ∀ᶠ d in 𝓝 (A,u), ∀ q : ℝ, 0 < q →
      Hom (fun x => q * see (-1) d.1 x) (see 2 d.2) → ∀ x, 0 < see 2 d.2 x := by
  filter_upwards [core_pos g p] with d h q qp r
  refine Hom.positive (((see_tame (-1) d.1).scale q).ct) r h.1
    (fun x => Hom.ge_of_core r (see_tame 2 d.2) le_rfl ?_ x)
  exact fun _ t => (h.2 _ (nonpos_of_mul_nonpos_right t qp)).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
