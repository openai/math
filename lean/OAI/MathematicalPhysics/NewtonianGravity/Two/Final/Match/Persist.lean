module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shore
import OAI.MathematicalPhysics.NewtonianGravity.Two.Packing
import OAI.MathematicalPhysics.NewtonianGravity.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.GeographicAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Metric Triple
open scoped ContDiff Topology FastNormed

variable {d : ℕ}

/-! ## Finite or limiting columns -/

/-- Depth index: none = limit; otherwise depth number & whether
to include a leg. -/
abbrev Depth := Option (ℕ × Bool)

/-- At limit and all sufficiently large depths, either with or
without a leg. -/
def deep : Filter Depth :=
  pure none ⊔ map (fun i => some (i, false)) atTop ⊔ map (fun i => some (i, true)) atTop

lemma eventually_deep {p : Depth → Prop} :
    (∀ᶠ i in deep, p i) ↔ p none ∧ ∀ᶠ i in atTop, ∀ b, p (some (i, b)) := by
  rw [deep, eventually_sup, eventually_sup, eventually_pure, eventually_map, eventually_map,
    and_assoc, ← eventually_and]
  simp only [Bool.forall_bool]

variable {P : Plant d} {k N C : ℕ}

/-- Endpoint in the root seat. -/
def column (P : Plant d) (b : Bool) : Depth → Loc d → PC d
  | none => P.limit b
  | some (i, leg) => (bif leg then P.coLeg else P.co) b i

/-- Endpoint at the root cut. At limit, `root P b`. At finite
depth, `Wing.point`. -/
def endpoint (P : Plant d) (b : Bool) (i : Depth) (x : Loc d) : Loc d :=
  (P.seat b 0).push.eval (x.1, column P b i x)

private lemma tau_zero (hv : P.Valid k N C) : Tendsto P.τ atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ one_lt_two hv.radix.ne')).inv_tendsto_atTop

theorem column_conv (hv : P.Valid k N C) (hN : 0 < N) (b) (z : PC d) :
    CConv (k + 1) deep (P.p, z) (column P b) (P.limit b) := by
  rw [← Nat.cast_add_one, cConv_nat]
  refine ⟨?_, {x | x.1 ∈ P.patch},
    continuousAt_fst (mem_interior_iff_mem_nhds.mp hv.center), ?_⟩
  · rw [Nat.cast_add_one]
    exact limit_smooth hv b (base_mem hv)
  intro ε hε
  rw [eventually_deep]
  constructor
  · intro y hy
    rw [column, sub_self]
    exact CBound.zero.mono hε.le
  rw [eventually_all]
  intro leg
  have e : P.Extension k N b (fun i => column P b (some (i, leg))) := by
    cases leg
    · exact hv.co b
    · exact hv.coLeg b
  obtain ⟨M, _, bound⟩ := e.rate.jet.bound
  rw [eventually_wide, eventually_top] at bound
  have small := ((tau_zero hv).pow N).abs.const_mul M
  rw [zero_pow hN.ne', abs_zero, mul_zero] at small
  exact (small.eventually (ge_mem_nhds hε)).mono fun i hi y hy =>
    (cScaled_one.mp (bound i y ⟨hy, trivial⟩)).mono hi

private lemma finite_order (k : ℕ) : (k : ℕ∞ω) + 1 ≠ ∞ := by
  rw [← Nat.cast_add_one]
  simp

theorem endpoint_conv (hv : P.Valid k N C) (hN : 0 < N) (b)
    {X} (hx : ‖X‖ ≤ P.R) :
    CConv (k + 1) deep (P.p, 0, X) (endpoint P b) (endpoint P b none) := by
  have r := (seat_ok hv b (x := (P.p, 0, X)) ⟨base_mem hv, box_start hx⟩).2.1
  have g := cConv_id.fst.prodMk (column_conv hv hN b (0, X))
  exact g.comp_left (r.analytic_eval.contDiffAt.eventually (finite_order k))

/-! ## Use on covered bands

All assertions on neighborhoods at Y = 0 apply at
`Y = P.τ i ^ 3 • u`, at sufficiently large depth
and uniformly for bounded wide coordinates u. For depth coordinates
in `thin` (no leg), or additionally in `band` (for that leg),
the endpoint uses the actual column: take its endpoint in root seat
coordinates and apply the root seat chart. Thus also the statements
on derivatives in root units hold on these bands.
-/

section Bands

/-- Bounded wide coordinates fit in any root neighborhood, for
all sufficiently large depths (with or without legs). -/
theorem wide_small (hv : P.Valid k N C)
    {p : Depth → Rn d → Prop} (hp : ∀ᶠ z in deep ×ˢ 𝓝 0, p z.1 z.2) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ b u, ‖u‖ ≤ R → p (some (i, b)) (P.τ i ^ 3 • u) := by
  obtain ⟨I, hI, U, hU, e⟩ := mem_prod_iff.mp hp
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp hU
  have t := ((tau_zero hv).pow 3).norm.mul_const R
  rw [zero_pow (by decide), norm_zero, zero_mul] at t
  filter_upwards [(eventually_deep.mp hI).2, t (gt_mem_nhds hδ)] with i hi ht
  intro b u hu
  refine @e (some (i, b), _) ⟨hi b, sub (mem_ball_zero_iff.mpr ?_)⟩
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_lt ht

theorem depth_thin {u X : Rn d} (hu : ‖u‖ ≤ P.R) (hx : ‖X‖ ≤ P.R) (i) :
    P.depth i (P.τ i ^ 3 • u, X) ∈ P.thin i := by
  refine ⟨?_, ?_⟩
  · change ‖_ • (P.τ i ^ 3 • u)‖ ≤ P.R
    rw [inv_smul_smul₀ (pow_ne_zero _ (P.τ_pos i).ne')]
    exact hu
  · change ‖P.τ i • X‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (P.τ_pos i).le]
    exact mul_le_mul_of_nonneg_left hx (P.τ_pos i).le

/-- Staying inside the band when the wide coordinate is in
the prescribed footprint (or slightly beyond). -/
theorem depth_band (hv : P.Valid k N C) (t : SyncBranch d) :
    ∀ᶠ i in atTop, ∀ u X, ‖u‖ ≤ P.R → ‖X‖ ≤ P.R →
      (u, 0) ∈ cthickening (P.buffer / 2 / 2) t.dom →
      P.depth i (P.τ i ^ 3 • u, X) ∈ P.band t i := by
  have δ := half_pos (half_pos (hv.positive.trans_le hv.buffer))
  have h := (tau_zero hv).mul_const P.R
  rw [zero_mul] at h
  filter_upwards [h (ge_mem_nhds δ)] with i hi
  intro u X hu hx mem
  have h := depth_thin hu hx i
  refine ⟨h, ?_⟩
  rw [← add_halves (P.buffer / 2)]
  refine cthickening_cthickening_subset δ.le δ.le _
    (mem_cthickening_of_dist_le _ _ _ _ mem ?_)
  rw [Prod.dist_eq]
  apply max_le
  · change dist (_ • (P.τ i ^ 3 • u)) u ≤ _
    rw [inv_smul_smul₀ (pow_ne_zero _ (P.τ_pos i).ne'), dist_self]
    exact δ.le
  · rw [dist_zero_right]
    exact h.2.trans hi

private lemma depth_tendsto (P : Plant d) (i) (x : Loc d) :
    Tendsto (fun y => (y.1, P.depth i y.2)) (𝓝 x) (𝓝 (x.1, P.depth i x.2)) :=
  continuousAt_fst.prodMk
    ((continuousAt_snd.fst.const_smul ((P.τ i ^ 3)⁻¹)).prodMk
      (continuousAt_snd.snd.const_smul (P.τ i)))

private lemma depth_unit (P : Plant d) (i z) : P.units i (P.depth i z) = z :=
  Prod.ext (smul_inv_smul₀ (pow_ne_zero _ (P.τ_pos i).ne') _) (inv_smul_smul₀ (P.τ_pos i).ne' _)

theorem endpoint_col (hv : P.Valid k N C) (b i)
    {x : Loc d} (hx : x.1 ∈ P.patch) (hb : P.depth i x.2 ∈ P.thin i) :
    ∀ᶠ y in 𝓝 x, endpoint P b (some (i, false)) y =
      (P.seat b 0).push.eval (((P.col b i).map b).eval (y.1, P.depth i y.2)) := by
  filter_upwards [(depth_tendsto P i x).eventually (hv.agree b i _ ⟨hx, hb⟩)] with y e
  rw [depth_unit] at e
  exact congrArg (fun z => (P.seat b 0).push.eval (y.1, z)) e

theorem endpoint_leg (hv : P.Valid k N C) (b i)
    {x : Loc d} (hx : x.1 ∈ P.patch)
    {t} (ht : t ∈ P.legs b) (hb : P.depth i x.2 ∈ P.band t i) :
    ∀ᶠ y in 𝓝 x, endpoint P b (some (i, true)) y =
      (P.seat b 0).push.eval
        (((P.reach b t i).map b).eval (y.1, t.word.act (P.depth i y.2))) := by
  filter_upwards [(depth_tendsto P i x).eventually (hv.agreeLeg b i t ht _ ⟨hx, hb⟩)] with y e
  rw [depth_unit] at e
  exact congrArg (fun z => (P.seat b 0).push.eval (y.1, z)) e

end Bands

/-- Buffered narrow & parameter domains; the column endpoint
is in the seat chart, hence on the cut. -/
structure Inside (P : Plant d) (b : Bool) (i : Depth) (x : Loc d) : Prop where
  params : x.1 ∈ interior P.patch
  narrow : ‖x.2.2‖ < P.R
  seat : column P b i x ∈ P.disk
  cut : P.cut.At (endpoint P b i x)

private lemma column_close (hv : P.Valid k N C) (b i) :
    P.Close (column P b i) := by
  rcases i with _|⟨i, _ | _⟩
  · exact hv.close b
  · exact (hv.co b).close i
  · exact (hv.coLeg b).close i

lemma inside (hv : P.Valid k N C) (b)
    {X} (hx : ‖X‖ < P.R) :
    ∀ᶠ x in 𝓝 (P.p, 0, X), ∀ i, Inside P b i x := by
  have hp := (norm_nonneg _).trans_lt hx
  have h : ‖((0, X) : PC d)‖ < P.R := by
    rw [Prod.norm_def]
    exact max_lt (by simpa using hp) hx
  filter_upwards [continuousAt_fst (isOpen_interior.mem_nhds hv.center),
    continuousAt_snd.norm (gt_mem_nhds h)] with x h₁ h₂
  change ‖x.2‖ < P.R at h₂
  intro i
  have hp' := interior_subset h₁
  have seat := seat_mem hv (column_close hv b i) (x := x) hp' h₂.le
  exact ⟨h₁, (norm_snd_le _).trans_lt h₂, seat,
    (hv.charts.good (some b) 0 (x.1, column P b i x) ⟨hp', seat⟩).2⟩

/-! ## Persistence by regularity -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {o : ι}

def partialJac (f : E × F → G) (x : E × F) :=
  fderiv ℝ (fun y => f (x.1, y)) x.2

lemma partial_eq {f : E × F → G} {x} (h : ContDiffAt ℝ 1 f x) :
    partialJac f x = (fderiv ℝ f x).comp (.inr ℝ E F) :=
  DFunLike.ext _ _ (Regular.slice_deriv (h.differentiableAt one_ne_zero))

lemma partial_tendsto {f : ι → E × F → G} {x : E × F}
    (h : CConv (k + 1) l x f (f o)) :
    Tendsto (fun z => partialJac (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (partialJac (f o) x)) := by
  have h := h.of_le (succ_order k)
  rw [partial_eq h.contDiffAt]
  have c : Continuous (fun L : E × F →L[ℝ] G => L.comp (.inr ℝ E F)) :=
    continuous_id'.clm_comp continuous_const
  refine ((c.tendsto _).comp (h.fderiv (k' := 0) (by simp)).tendsto).congr' ?_
  exact h.eventually_contDiffAt.mono fun _ h => (partial_eq h).symm

lemma partial_regular [CompleteSpace F] {f : ι → E × F → G} {x : E × F}
    (h : CConv (k + 1) l x f (f o))
    (hj : Regular (fun y => f o (x.1, y)) x.2) :
    ∀ᶠ z in l ×ˢ 𝓝 x, Regular (fun y => f z.1 (z.2.1, y)) z.2.2 := by
  have op : IsOpen {L : F →L[ℝ] G | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  filter_upwards [(h.of_le (succ_order k)).eventually_contDiffAt,
    partial_tendsto h (op.mem_nhds hj.2)] with z hz hj
  exact ⟨(vertical hz).differentiableAt one_ne_zero, hj⟩

/-- Persistent test. Solve in the last variable, keeping
nonsingular derivative there. The other variables and the
desired output may vary freely on a neighborhood.
The filter `l` used below is for independent depth indices,
with `o` denoting use of limit columns. -/
structure Standing (k : ℕ) (l : Filter ι) (o : ι)
    (f : ι → E × F → G) (x : E) (y : F) (w : G) : Prop where
  conv : CConv (k + 1) l (x, y) f (f o)
  jac : ∀ᶠ z in l ×ˢ 𝓝 (x, y), Regular (fun t => f z.1 (z.2.1, t)) z.2.2
  /-- Solutions track the given one; unique nearby as well. -/
  tracks : ∃ g : ι → E × G → F, g o (x, w) = y ∧
    CConv (k + 1) l (x, w) g (g o) ∧
    Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 (x, w)) (𝓝 y) ∧
    (∀ᶠ z in l ×ˢ 𝓝 (x, w), f z.1 (z.2.1, g z.1 z.2) = z.2.2) ∧
    ∀ᶠ z in l ×ˢ 𝓝 ((x, w), y), f z.1 (z.2.1.1, z.2.2) = z.2.1.2 → z.2.2 = g z.1 z.2.1

theorem standing [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f : ι → E × F → G} {x y w}
    (h : CConv (k + 1) l (x, y) f (f o)) (he : f o (x, y) = w)
    (hj : Regular (fun t => f o (x, t)) y) :
    Standing k l o f x y w := by
  refine ⟨h, partial_regular h hj, ?_⟩
  have a := cConv_id (k := k + 1) (l := l) (x := ((x, w), y))
  have c := ((a.fst.fst.prodMk a.snd).post h).sub a.fst.snd
  have b := c.implicit (succ_order k) (sub_eq_zero.mpr he) (by
    change (fderiv ℝ (fun z => f o (x, z) - w) y).IsInvertible
    rw [fderiv_sub_const]; exact hj.2)
  refine ⟨_, b.center, b.conv, ?_, b.solves.mono fun _ => sub_eq_zero.mp,
    b.unique.mono fun _ hu e => hu (sub_eq_zero.mpr e)⟩
  have t := b.conv.tendsto
  rw [b.center] at t
  exact t

/-! ## Phase response -/

/-- Change of a coordinate per unit phase change, measured
by the inverse Jacobian (holding orbital data and parameters
fixed). -/
def response (π : F →L[ℝ] ℝ) (f : E × F → G × ℝ) (x : E × F) : ℝ :=
  π ((partialJac f x).inverse (0, 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma response_ne (π : F →L[ℝ] ℝ) {f : E × F → G × ℝ} {x : E × F}
    (h : Regular (fun y => f (x.1, y)) x.2)
    (hi : Function.Injective (fderiv ℝ (fun y => ((f (x.1, y)).1, π y)) x.2)) :
    response π f x ≠ 0 := by
  let J := partialJac f x
  let v := J.inverse (0, 1)
  have e : J v = (0, 1) := h.2.self_apply_inverse _
  intro hn
  rw [(h.1.hasFDerivAt.fst.prodMk π.hasFDerivAt).fderiv] at hi
  have hz := congrArg Prod.fst e
  have hv : v = 0 := hi (by rw [map_zero]; exact Prod.ext hz hn)
  rw [hv, map_zero] at e
  exact zero_ne_one (congrArg Prod.snd e)

private lemma response_bound [CompleteSpace F]
    (π : F →L[ℝ] ℝ)
    {f : ι → E × F → G × ℝ} {x : E × F}
    (h : CConv (k + 1) l x f (f o))
    (hj : Regular (fun y => f o (x.1, y)) x.2)
    (hi : Function.Injective (fderiv ℝ (fun y => ((f o (x.1, y)).1, π y)) x.2)) :
    ∃ c > 0, ∀ᶠ z in l ×ˢ 𝓝 x, c < |response π (f z.1) z.2| := by
  obtain ⟨c, hc, e⟩ := exists_between (abs_pos.mpr (response_ne π hj hi))
  have cont : ContinuousAt (fun L => |π (L.inverse (0, 1))|) (partialJac (f o) x) :=
    (π.continuous.continuousAt.comp
      (((hj.2.contDiffAt_map_inverse (n := 0)).continuousAt).clm_apply continuousAt_const)).abs
  exact ⟨c, hc, (cont.tendsto.comp (partial_tendsto h)).eventually (lt_mem_nhds e)⟩

def wideCoord (d : ℕ) (a : Fin d) : PC d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (.fst ℝ _ _)

/-- Phased readings at one end: persistent as local
coordinates; one axis responds to phase uniformly. -/
structure Phased (k : ℕ) (f : Depth → Loc d → HyperLabel d) (x : Loc d) : Prop where
  stands : Standing k deep none f x.1 x.2 (f none x)
  axis : ∃ a : Fin d, ∃ c > 0, ∀ᶠ z in deep ×ˢ 𝓝 x,
    c < |response (wideCoord d a) (f z.1) z.2|

/-- Explicitly realizing the response by varying phase at this point,
taking the phase itself as parameter. This applies in `Phased`
on a neighborhood, by `stands.conv.eventually_contDiffAt` and
`stands.jac`. -/
theorem phase_curve [CompleteSpace F]
    {π : F →L[ℝ] ℝ} {f : E × F → G × ℝ} {x}
    (hf : ContDiffAt ℝ 1 f x)
    (h : Regular (fun y => f (x.1, y)) x.2) :
    ∃ g : ℝ → F, g (f x).2 = x.2 ∧
      DifferentiableAt ℝ g (f x).2 ∧
      (∀ᶠ s in 𝓝 (f x).2, f (x.1, g s) = ((f x).1, s)) ∧
      HasDerivAt (fun s => π (g s)) (response π f x) (f x).2 := by
  obtain ⟨L, e⟩ := h.2
  have d := (vertical hf).hasStrictFDerivAt one_ne_zero
  rw [← e] at d
  have line : HasDerivAt (fun s => ((f x).1, s)) (0, 1) (f x).2 :=
    ((hasFDerivAt_const (𝕜 := ℝ) _ _).prodMk (hasFDerivAt_id _)).hasDerivAt
  have inverse := d.to_localInverse.hasFDerivAt
  have curve := inverse.comp_hasDerivAt (f x).2 line
  refine ⟨_, d.localInverse_apply_image, curve.differentiableAt,
    line.continuousAt.eventually d.eventually_right_inverse, ?_⟩
  rw [response, partialJac, ← e, ContinuousLinearMap.inverse_equiv]
  exact π.hasFDerivAt.comp_hasDerivAt _ curve

/-! ## End readings -/

/-- Read in a hyperbolic chart. -/
def hyperRead (P : Plant d) (a : Access d) (i : Depth) (x : Loc d) : HyperLabel d :=
  a.chart.label (a.leave.eval (endpoint P a.recv i x))

/-- Read on a parabolic port. We reorder as binding & center,
then phase, to use the same data type as for hyperbolic ends. -/
def paraRead (P : Plant d) (b : Bool) (A : Branch d) (i : Depth) (x : Loc d) :
    HyperLabel d :=
  portToLabel d (A.tip (endpoint P b i x))

variable {b : Bool} {s : Split} {rule : ℝ → ℝ} {a : Access d} {z : Pair} {η : ℝ}

theorem HyperEnd.phased (h : HyperEnd P s b rule z η a)
    (hv : P.Valid k N C) (hN : 0 < N) :
    Phased k (hyperRead P a) (a.center P) := by
  have leave := leave_ok h.valid
  have col := (endpoint_conv hv hN a.recv h.valid.narrow.le).comp_left
    (leave.analytic_eval.contDiffAt.eventually (finite_order k))
  have label := a.chart.nc_label h.valid.mem
  have conv := col.comp_left (label.analyticAt.contDiffAt.eventually (finite_order k))
  obtain ⟨r, hr⟩ := h.axis
  exact ⟨standing conv rfl h.jac, r, response_bound _ conv h.jac hr.1⟩

/-- Legitimate readings, close to target, on neighborhoods.
Use `h.valid` for standing properties of the access itself,
such as cut and side. -/
theorem HyperEnd.stable (h : HyperEnd P s b rule z η a)
    (hv : P.Valid k N C) (hN : 0 < N) :
    ∀ᶠ p in deep ×ˢ 𝓝 (a.center P),
      Inside P a.recv p.1 p.2 ∧
      dist (hyperRead P a p.1 p.2).1.2 (aim d z) < η ∧
      let x := endpoint P a.recv p.1 p.2
      let y := a.leave.eval x
      y ∈ a.chart.source ∧
        (bif a.recv then y else x) ∈ interior a.atom.core := by
  have close := (h.phased hv hN).stands.conv.tendsto.fst_nhds.snd_nhds
  have tx := (endpoint_conv hv hN a.recv h.valid.narrow.le).tendsto
  have ty := (leave_ok h.valid).analytic_eval.continuousAt.tendsto.comp tx
  have t := (show Continuous (fun p : Loc d × Loc d => bif a.recv then p.1 else p.2) from by
    cases a.recv; exact continuous_snd; exact continuous_fst).continuousAt.tendsto.comp
      (ty.prodMk_nhds tx)
  filter_upwards [tendsto_snd.eventually (inside hv a.recv h.valid.narrow),
    close (isOpen_ball.mem_nhds h.close), ty (a.chart.open_source.mem_nhds h.valid.mem),
    t (isOpen_interior.mem_nhds h.valid.core)]
    with p h c m v using ⟨h p.1, c, m, v⟩

variable {H : Harbor} {A B : Branch d} {X Y : Rn d}

theorem ParaEnd.phased (h : ParaEnd P b H A X)
    (hv : P.Valid k N C) (hN : 0 < N) :
    Phased k (paraRead P b A) (P.p, 0, X) := by
  have atTip := h.valid.2.smooth.of_le
    (show (k : ℕ∞ω) + 1 ≤ ∞ by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)
  have col := (endpoint_conv hv hN b h.valid.1.le).comp_left
    (atTip.eventually (finite_order k))
  let e := portToLabel d
  have conv := col.clm e.toContinuousLinearMap
  have jac := h.jac.post (Regular.cle e _)
  obtain ⟨r, hr⟩ := h.axis
  unfold Branch.Axis at hr
  exact ⟨standing conv rfl jac, r, response_bound _ conv jac
    (hr.post (Regular.cle e _)).2.injective⟩

theorem ParaEnd.stable (h : ParaEnd P b H A X)
    (hv : P.Valid k N C) (hN : 0 < N) :
    ∀ᶠ p in deep ×ˢ 𝓝 (P.p, 0, X),
      Inside P b p.1 p.2 ∧
      let x := endpoint P b p.1 p.2
      Reaches P.cut b H x (A.tip x) (A.fee x) := by
  have tx := (endpoint_conv hv hN b h.valid.1.le).tendsto
  filter_upwards [tendsto_snd.eventually (inside hv b h.valid.1),
    tx.eventually h.valid.2.reaches] with p h r using ⟨h p.1, r⟩

/-! ## Persistence of matches -/

/-- One end's external variables: spin & mass parameters,
root wide coordinates. -/
abbrev Control (d : ℕ) := Param × Rn d

def here (P : Plant d) : Control d := (P.p, 0)

def point (p : Control d) (X : Rn d) : Loc d := (p.1, p.2, X)

abbrev TwoControl (d : ℕ) := Control d × Control d
abbrev Narrow (d : ℕ) := Rn d × Rn d

abbrev Read (d : ℕ) := Depth → Loc d → HyperLabel d

def readings (f g : Read d) (i : Depth × Depth) (p : TwoControl d × Narrow d) :
    OrbitLabel d × OrbitLabel d :=
  ((f i.1 (point p.1.1 p.2.1)).1, (g i.2 (point p.1.2 p.2.2)).1)

private lemma readings_conv
    {f g : Read d} {p q X Y}
    (hf : CConv (k + 1) deep (point p X) f (f none))
    (hg : CConv (k + 1) deep (point q Y) g (g none)) :
    CConv (k + 1) (deep ×ˢ deep) ((p, q), X, Y)
      (readings f g) (readings f g (none, none)) := by
  have a := cConv_id (x := ((p, q), X, Y)) (l := deep ×ˢ deep) (k := k + 1)
  have l := a.fst.fst
  have r := a.fst.snd
  have L := (l.fst.prodMk (l.snd.prodMk a.snd.fst)).post (hf.reindex tendsto_fst)
  have R := (r.fst.prodMk (r.snd.prodMk a.snd.snd)).post (hg.reindex tendsto_snd)
  exact L.fst.prodMk R.fst

/-- Parabolic seam test: both bindings zero and centers equal.
Use at equal parameters (so momenta compare in the same units).
The test continues even allowing the two parameter inputs to
vary independently. -/
def paraTest (P : Plant d) (A B : Branch d)
    (i : Depth × Depth) (p : TwoControl d × Narrow d) :=
  let r := readings (paraRead P false A) (paraRead P true B) i p
  ((r.1.1, r.2.1), r.2.2 - r.1.2)

/-- Parabolic persistence. In particular continuing
the solution for target output zero. -/
theorem ParaPair.persist (h : ParaPair P s η H A B X Y)
    (hv : P.Valid k N C) (hN : 0 < N) :
    Standing k (deep ×ˢ deep) (none, none) (paraTest P A B)
      (here P, here P) (X, Y) 0 := by
  have r := readings_conv (p := here P) (q := here P)
    (h.send.phased hv hN).stands.conv (h.recv.phased hv hN).stands.conv
  have c := (r.fst.fst.prodMk r.snd.fst).prodMk (r.snd.snd.sub r.fst.snd)
  exact standing c h.eqn h.fixed

/-- Hyperbolic test with axial equation. -/
def fullTest (P Q : Plant d) (a a' : Access d) (i j : Bool)
    (n : Depth × Depth) (z : TwoControl d × Narrow d × ℝ) :=
  let r := readings (hyperRead P a) (hyperRead Q a') n (z.1, z.2.1)
  augmented i j z.2.2 r.1 r.2

/-- The same with twist as a control rather than an unknown,
omitting the axial equation. -/
def fixedTest (P Q : Plant d) (a a' : Access d) (i j : Bool)
    (n : Depth × Depth) (z : (TwoControl d × ℝ) × Narrow d) :=
  (fullTest P Q a a' i j n (z.1.1, z.2, z.1.2)).1

variable {Q : Plant d} {r : Split} {c i j : Bool} {rule' : ℝ → ℝ}
    {w v : ℝ} {a' : Access d} {t : ℝ}

/-- Hyperbolic persistence. In particular, solve with
prescribed speeds near the given ones, either with axial
equation (solve for twist) or without (fix twist).
The fixed-twist Jacobian persists also for the solutions
using the axial equation. -/
theorem HyperPair.persist (h : HyperPair P Q s r b c rule rule' w v z η i j a a' t)
    (hv : P.Valid k N C) (hN : 0 < N)
    {k' N' C'} (hv' : Q.Valid k' N' C') (hN' : 0 < N') :
    Standing (min k k') (deep ×ˢ deep) (none, none) (fullTest P Q a a' i j)
      (here P, here Q) ((a.X, a'.X), t) (((w, v), 0), 0) ∧
    Standing (min k k') (deep ×ˢ deep) (none, none) (fixedTest P Q a a' i j)
      ((here P, here Q), t) (a.X, a'.X) ((w, v), 0) := by
  have le {m n : ℕ} (e : m ≤ n) : (m : ℕ∞ω) + 1 ≤ n + 1 := by
    rw [← Nat.cast_add_one, ← Nat.cast_add_one]
    exact_mod_cast Nat.succ_le_succ e
  have r := readings_conv (k := min k k') (p := here P) (q := here Q)
    ((h.left.phased hv hN).stands.conv.of_le (le (min_le_left ..)))
    ((h.right.phased hv' hN').stands.conv.of_le (le (min_le_right ..)))
  have p := cConv_id (l := deep ×ˢ deep) (k := (min k k' : ℕ) + (1 : ℕ∞ω))
    (x := ((here P, here Q), (a.X, a'.X), t))
  have f := (((p.fst.prodMk p.snd.fst).post r).prodMk p.snd.snd).comp_left
    (.of_forall fun _ => (augmented_smooth d i j).contDiffAt)
  refine ⟨standing f h.eqn h.full, ?_⟩
  have p := cConv_id (l := deep ×ˢ deep) (k := (min k k' : ℕ) + (1 : ℕ∞ω))
    (x := (((here P, here Q), t), (a.X, a'.X)))
  have g := ((p.fst.fst.prodMk (p.snd.prodMk p.fst.snd)).post f).fst
  have e := congrArg Prod.fst h.eqn
  exact standing g e h.fixed

/-! For jointly reflected solutions the equations without
shape mismatch flip to each other exactly, negating twist.
Thus start with the paired matches in `Paired` and solve, say,
the augmented test here. Jointly reflected, it solves the
other one, and remains near that reference match. Thus all
the patch statements (including nonsingularity of the
Jacobians) hold on both sides for this same solution up to
negating twist. -/

lemma gap_flip (hd : d = 2 ∨ d = 3) {r s : OrbitLabel d} {w}
    (h : gap i j t r s = (w, 0)) :
    gap (!i) (!j) (-t) r s = (w, 0) := by
  obtain ⟨e, h⟩ := Prod.mk.inj h
  rw [gap, reflect_flip hd, reflect_flip hd, swivel_flip hd, ← map_sub, h, map_zero, e]

lemma augmented_flip (hd : d = 2 ∨ d = 3) {r s : OrbitLabel d} {w}
    (h : augmented i j t r s = ((w, 0), 0)) :
    augmented (!i) (!j) (-t) r s = ((w, 0), 0) := by
  have e := congrArg (fun z => (z.1.2, z.2)) h
  have e' := Shape.test_flip hd (i := i) (j := j) (a := r.2) (b := s.2) (t := t) e
  obtain ⟨g, -⟩ := Prod.mk.inj h
  exact Prod.ext (gap_flip hd g) (Prod.mk.inj e').2

/-! ## Keeping a common passage -/

/-- Chain neighborhoods to preserve connectedness as well as
stability. -/
private lemma chain {K : Set E} (hk : IsPreconnected K)
    {R : ι → E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, R z.1 z.2)
    {α : Type*} [Finite α] (i₀ : α) (x : α → E) (hx : ∀ i, x i ∈ K) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ (∀ i, x i ∈ U) ∧
      ∀ᶠ j in l, ∀ y ∈ U, R j y := by
  have pair (i : α) :
      ∃ U, x i₀ ∈ U ∧ x i ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
        ∀ᶠ j in l, ∀ y ∈ U, R j y := by
    refine hk.induction₂
      (fun a b => ∃ U, a ∈ U ∧ b ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
        ∀ᶠ j in l, ∀ y ∈ U, R j y) ?_ ?_ ?_ (hx i₀) (hx i)
    · intro a ha
      obtain ⟨I, hI, V, hV, e⟩ := mem_prod_iff.mp (h a ha)
      obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp hV
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)] with b hb
      refine ⟨ball a δ, mem_ball_self hδ, hb, isOpen_ball,
        (convex_ball _ _).isPreconnected, ?_⟩
      filter_upwards [hI] with j hj using fun y hy => @e (j, y) ⟨hj, sub hy⟩
    · rintro a b c _ _ _ ⟨U, ha, hb, o, k, h⟩ ⟨V, hb', hc, o', k', h'⟩
      refine ⟨U ∪ V, .inl ha, .inr hc, o.union o', IsPreconnected.union b hb hb' k k', ?_⟩
      filter_upwards [h, h'] with j u v using fun y hy => Or.elim hy (u y) (v y)
    · rintro a b _ _ ⟨U, ha, hb, h⟩; exact ⟨U, hb, ha, h⟩
  choose V h₀ hx o k r using pair
  refine ⟨⋃ i, V i, isOpen_iUnion o, isPreconnected_iUnion ⟨_, mem_iInter.mpr h₀⟩ k,
    fun i => mem_iUnion_of_mem i (hx i), ?_⟩
  filter_upwards [eventually_all.mpr r] with j hj
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact hj i y hi

/-- A continued reading at the wave. -/
structure WavePatch (P : Plant d) (b : Bool) (H : Harbor)
    (A : Branch d) (k : ℕ) (i : Depth) (x : Loc d) : Prop where
  inside : Inside P b i x
  smooth : ContDiffAt ℝ (k + 1) (endpoint P b i) x
  tip : ContDiffAt ℝ (k + 1) A.tip (endpoint P b i x)
  cost : ContDiffAt ℝ (k + 1) A.fee (endpoint P b i x)
  reaches : ∀ᶠ y in 𝓝 (endpoint P b i x), Reaches P.cut b H y (A.tip y) (A.fee y)

private lemma patch (hv : P.Valid k N C) (hN : 0 < N) (h : A.OnPlaque P b H X) :
    ∀ᶠ p in (deep ×ˢ 𝓝 (here P)) ×ˢ 𝓝 X,
      WavePatch P b H A k p.1.1 (point p.1.2 p.2) := by
  have ha : A.Valid P.cut b H (endpoint P b none (P.p, 0, X)) := h.2
  have conv := endpoint_conv hv hN b h.1.le
  have le : (k : ℕ∞ω) + 1 ≤ ∞ := by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top
  have patch : ∀ᶠ p in deep ×ˢ 𝓝 (P.p, 0, X), WavePatch P b H A k p.1 p.2 := by
    filter_upwards [conv.eventually_contDiffAt, tendsto_snd.eventually (inside hv b h.1),
      conv.tendsto.eventually ((ha.smooth.of_le le).eventually (finite_order k)),
      conv.tendsto.eventually ((ha.cost.of_le le).eventually (finite_order k)),
      conv.tendsto.eventually ha.reaches.eventually_nhds]
      with p s i t c r using ⟨i p.1, s, t, c, r⟩
  have a : Tendsto _ ((deep ×ˢ 𝓝 (here P)) ×ˢ 𝓝 X) (deep ×ˢ 𝓝 (here P)) := tendsto_fst
  exact (a.fst.prodMk (a.snd.fst_nhds.prodMk_nhds
    (a.snd.snd_nhds.prodMk_nhds tendsto_snd))).eventually patch

/-- The same passage persists on a connected open neighborhood
in narrow coordinates. And the wave orbit reading still agrees
with the hyperbolic-chart reading near the solutions. Thus one
can use this passage also for the continued solutions. -/
theorem SamePassage.stable {a : Bool → Bool → Access d}
    (h : SamePassage P s b a)
    (hv : P.Valid k N C) (hN : 0 < N) (hr : ∀ i j, (a i j).recv = b) :
    ∃ H : Harbor, H.IsWave ∧ H.split = s ∧ ∃ A : Branch d,
      (∃ U, IsOpen U ∧ IsPreconnected U ∧ (∀ i j, (a i j).X ∈ U) ∧
        ∀ᶠ p in deep ×ˢ 𝓝 (here P), ∀ X ∈ U, WavePatch P b H A k p.1 (point p.2 X)) ∧
      ∀ i j, ∀ᶠ p in deep ×ˢ 𝓝 ((a i j).center P),
        (hyperRead P (a i j) p.1 p.2).1 =
          orbitOfPort s p.2.1.mass (A.tip (endpoint P b p.1 p.2)) := by
  obtain ⟨H, wave, rfl, A, K, hk, ha, e⟩ := h
  refine ⟨H, wave, rfl, A, ?_, ?_⟩
  · obtain ⟨U, o, k, m, r⟩ := chain hk
      (R := fun (p : Depth × Control d) X => WavePatch P b H A k p.1 (point p.2 X))
      (fun X hX => patch hv hN (ha X hX)) (false, false)
      (fun q => (a q.1 q.2).X) (fun q => (e q.1 q.2).1)
    exact ⟨U, o, k, fun i j => m (i, j), r⟩
  · intro i j
    obtain e' := hr i j
    subst b
    have hx := (ha _ (e i j).1).1
    exact (endpoint_conv hv hN (a i j).recv hx.le).tendsto.eventually (e i j).2

/-! ## Parabolic admissibility on neighborhoods -/

/-- The angular momentum and latitude tolerances. -/
def Suitable (s : Split) (η : ℝ) (p : Param) (z : Center d) : Prop :=
  let v := ‖(Geographic.stereo z).2‖
  0 < v ∧ v < s.k p.mass ∧ |Real.arcsin (Center.area d z / p.1)| < η

lemma Suitable.persist {p : Param} {z : Center d}
    (h : Suitable s η p z) (hp : p.Valid) :
    ∀ᶠ y in 𝓝 (p, z), Suitable s η y.1 y.2 := by
  have t := continuous_id'.tendsto (p, z)
  have t₁ := t.fst_nhds
  have t₂ := t.snd_nhds
  have v := ((Geographic.analyticAt_stereo z).continuousAt.tendsto.comp t₂).snd_nhds.norm
  have k := (s.ncAt_k hp.2).analyticAt.continuousAt.tendsto.comp
    ((Param.analyticAt_mass p).continuousAt.tendsto.comp t₁)
  have area := ((area_smooth (k := 0) d).continuous.tendsto z).comp t₂
  have lat := ((Real.continuous_arcsin.tendsto _).comp
    (area.div t₁.fst_nhds hp.1.ne')).abs
  exact (v.eventually (lt_mem_nhds h.1)).and ((v.eventually_lt k h.2.1).and
    (lat.eventually (gt_mem_nhds h.2.2)))

private lemma ParaEnd.suitable (h : ParaEnd P b H A X)
    (hv : P.Valid k N C) (hN : 0 < N)
    (hs : Suitable s η P.p (A.read P b X).1) :
    ∀ᶠ p in deep ×ˢ 𝓝 (P.p, 0, X), Suitable s η p.2.1 (paraRead P b A p.1 p.2).1.2 := by
  have t := (h.phased hv hN).stands.conv.tendsto.fst_nhds.snd_nhds
  exact (tendsto_snd.fst_nhds.prodMk_nhds t).eventually
    (hs.persist (hv.params _ (base_mem hv)))

theorem ParaPair.suitable (h : ParaPair P s η H A B X Y)
    (hv : P.Valid k N C) (hN : 0 < N) :
    (∀ᶠ p in deep ×ˢ 𝓝 (P.p, 0, X), Suitable s η p.2.1 (paraRead P false A p.1 p.2).1.2) ∧
    (∀ᶠ p in deep ×ˢ 𝓝 (P.p, 0, Y), Suitable s η p.2.1 (paraRead P true B p.1 p.2).1.2) := by
  refine ⟨h.send.suitable hv hN h.admissible, h.recv.suitable hv hN ?_⟩
  rw [sub_eq_zero.mp (Prod.mk.inj h.eqn).2]
  exact h.admissible

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
