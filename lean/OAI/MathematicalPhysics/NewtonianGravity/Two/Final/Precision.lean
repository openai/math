module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open NC Metric

namespace Precision

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]

/-- Coordinate entries: curry rightmost input first, using column
coordinates of linear maps recursively. -/
@[implicit_reducible]
def coords : ∀ (j : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F],
    Coord (E [×j]→L[ℝ] F)
  | 0, F, _, _, _ => .ofEquiv (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
  | j+1, F, _, _, _ =>
    letI : Coord (E [×j]→L[ℝ] E →L[ℝ] F) := coords j (E →L[ℝ] F)
    .ofEquiv (F := E [×j]→L[ℝ] E →L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ j E F).toContinuousLinearEquiv

attribute [scoped instance] coords

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable {d : ℕ}

/-- Precise prediction. Norm errors (including input, derivative output)
are absolute; output error at most 2^(-nP). The query (`q`) allows
random access to marks of a trip; leave it blank for single-value problems.

See `RWord` and `code` for input/output formats. Strings needn't be
canonical, as long as `unword` is close enough and they fit the size bound. -/
def Precise (A : Stage d) (C j : ℕ) (s : ℕ → Set E)
    (f : ℕ → Option ℕ → E → F) : Prop :=
  ∃ δ > 0, ∀ P k : ℕ, ∃ circuits : ℕ → Circuit, Uniform circuits ∧
    ∀ (n i : ℕ) (q : Option ℕ) (w : RWord),
      i ≤ (n+2)^k → (code q).size ≤ (n+2)^k → (code w).size ≤ (n+2)^k →
      ∀ x ∈ s i, dist (unword E w) x ≤ δ * A.τ i ^ (C * (j+2)) / 2 ^ (n * P) →
      ∃ v : RWord,
        (circuits n).run (code (i, q, w)).testBit = (code v).testBit ∧
        dist (unword _ v) (iteratedFDeriv ℝ j (f i q) x) ≤ (2 ^ (n * P))⁻¹

/-- A reduced point (including parameters), a clock increment and a
longitude increment. -/
abbrev Reading (d : ℕ) := Loc d × ℝ × ℝ

/-- To a physical cut in a trip, starting in oriented start gauge,
given the cut index (clipped to length, `none` also asks for last).
Mark 0 is at the **physical** start even for a reversed trip. -/
def mark (T : Trip d) (rev : Bool) (q : Option ℕ) (x : Loc d) : Reading d :=
  let H := T.toStop rev (.mark (q.getD T.word.length))
  (H.eval x, H.clock (epochPrim d) x, H.yaw (epochPrim d) x)

/-- Readouts both for the entire trip (in anchor gauges) and at any
physical cut. Besides the anchor-to-anchor reading, we output
* from oriented start to physical start (mark 0),
* from oriented start to requested cut,
* difference (cut minus start) of their clock and yaw increments.
So in particular with query `none` (final cut) we output elapsed physical
time and change in epoch longitude between the two physical ends, in the
direction of positive time (even when reversed). -/
def report (T : ℕ → Trip d) (rev : Bool) (i : ℕ) (q : Option ℕ) (x : Loc d) :=
  let start := mark (T i) rev (some 0) x
  let cut := mark (T i) rev q x
  (Wing.read T rev i x, start, cut, cut.2 - start.2)

/-- Prediction for a trip family in the indicated direction on the
indicated domain; and in the opposite direction on its image. -/
structure Both (P : Plant d) (C : ℕ) (T : ℕ → Trip d) (b : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  along (j) : Precise P.toStage C j s (report T b)
  inverse (j) : Precise P.toStage C j (fun i => ((T i).map b).eval '' s i) (report T (!b))

variable (P : Plant d)

/-- A level primitive predictable at any depth via `Plant.Fast`. -/
def Level (p : ℕ → Prim d) : Prop :=
  p = P.gauge ∨ p = fun _ => P.gauge 0

/-- Trip service at all depths, between level gauges. -/
structure Lane (C : ℕ) (T : ℕ → Trip d) (b : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  safe : Wing.Safe P C ⊤ T b s
  fast : Trip.FastOn T b s
  params (i) : ∀ x ∈ s i, x.1 ∈ P.patch
  start : Level P (fun i => ((T i).start b).prim)
  finish : Level P (fun i => ((T i).finish b).prim)

/-- Depth `(u,v)`, unscaled `(u,X)`, root `(Y,X)`. -/
inductive Units
  | depth | unscaled | root

def convert : Units → ℕ → PC d → PC d
  | .depth => fun _ z => z
  | .unscaled => fun i z => (z.1, P.τ i • z.2)
  | .root => P.depth

/-- Lift a change of coordinates by a word `w` (local → chart).
It changes neither depth nor action scale; in particular the
longitude correction from `pred:gauge` now uses the local pairs.
We normalize action at the origin of the local coordinates. -/
def shift (w : Word d) (i : ℕ) : Arr d where
  red _ := w.equiv
  K x := P.S i x.1 * (w.K x.2 - w.K 0)

def localPort (c : Option Bool) (w : Word d) (i : ℕ) : Anchor d :=
  ⟨P.cut, P.gauge i, P.chart c i * shift P w i⟩

/-- Empty trip effecting just the change of anchor. -/
def bridge (b : Bool) (c : Option Bool) (w : Word d) (i : ℕ) :=
  Trip.oriented b (localPort P c w i) (P.port c i) []

/-- Column without or with a leg. With leg, use the **local** gauge
at depth: identify the relevant work patch with the band via the
prescribed leg word, and include this change of anchor in the trip.
Thus the reduced map in this case applies the prescribed word and
then `P.reach` (toward root). -/
def column (b : Bool) : Option (SyncBranch d) → ℕ → Trip d
  | none => P.col b
  | some t => fun i => (bridge P b none t.word i).concat b (P.reach b t i)

/-- Covered bands with margins. In seat depth coordinates. -/
def band (l : Option (SyncBranch d)) (r margin : ℝ) (i : ℕ) : Set (PC d) :=
  {z | ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ P.τ i * r ∧ ∀ t ∈ l, z ∈ cthickening margin t.dom}

/-- Prediction for a column (`l = none`) or a column with leg (`l = some _`).
Includes prediction at all orders in each of three input unit systems
(toward root). -/
structure Column (C : ℕ) (K : Set Param) (b : Bool) (l : Option (SyncBranch d))
    (r margin : ℝ) : Prop where
  direct : Both P C (column P b l) b (fun i => K ×ˢ band P l r margin i)
  seats (u : Units) (j) : Precise P.toStage C j
    (fun i => K ×ˢ (convert P u i ⁻¹' band P l r margin i))
    (fun i q z => report (column P b l) b i q (z.1, convert P u i z.2))

/-- Through-like. `rev` is the orientation of the **prescribed word**. -/
structure Branch (C : ℕ) (K : Set Param) (t : SyncBranch d) (T : ℕ → Trip d) (rev : Bool)
    (margin : ℝ) : Prop where
  domain : Both P C T rev (fun _ => K ×ˢ cthickening margin t.dom)
  image : Both P C T (!rev) (fun _ => K ×ˢ (t.word.act '' cthickening margin t.dom))

/-- Extension in root units, including plaque data. Uses one spare
derivative on the analysis side. We can compute limiting data directly, without needing an
auxiliary-depth choice. -/
structure Extension (k : ℕ) (K : Set Param) (b : Bool) : Prop where
  co {j} : j ≤ k → Precise P.toStage 0 j (fun _ => K ×ˢ P.box)
    (fun i _ => P.co b i)
  coLeg {j} : j ≤ k → Precise P.toStage 0 j (fun _ => K ×ˢ P.box)
    (fun i _ => P.coLeg b i)
  limit {j} : j ≤ k → Precise P.toStage 0 j (fun _ => K ×ˢ P.box)
    (fun _ _ => P.limit b)

/-- Precision estimates for installed columns and through instructions. -/
structure Installed (k C : ℕ) (K : Set Param) : Prop where
  bridges (b c) (w : Word d) : w.Dyadic →
    Lane P 200 (bridge P b c w) b (fun _ => P.patch ×ˢ (w.act ⁻¹' P.disk))
  lane (b) : ∀ l ∈ Wing.choices P b, Lane P C (column P b l) b
    (fun i => P.patch ×ˢ band P l P.R (P.buffer/2) i)
  col (b) : ∀ l ∈ Wing.choices P b, ∀ {r margin}, 0 < r → r < P.R →
    0 ≤ margin → margin < P.buffer/2 → Column P C K b l r margin
  thru : ∀ t ∈ P.req.thru, ∀ {margin}, 0 ≤ margin → margin < P.buffer →
    Branch P C K t (P.thru t) false margin
  leg (b) : ∀ t ∈ P.legs b, ∀ {margin}, 0 ≤ margin → margin < P.buffer →
    Branch P C K t (P.leg b t) (!b) margin
  root (b) : Extension P k K b

def late {α : Type} (m : ℕ) (s : ℕ → Set α) (i : ℕ) : Set α := {x ∈ s i | m ≤ i}

/-- Another corollary for the power estimates, e.g. for ray longitude.
Sufficiently deep, staying within buffers. -/
def Powers : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    {s : ℕ → Set X} {f : ℕ → X → Y} {D},
    Wing.Power P D (Wing.thick P D s) f →
    ∃ m, ∀ j, Precise P.toStage D j (late m s) (fun i _ => f i)

/-- Input format sanity: moderate real arguments indeed have suitably
short approximations. -/
def Strings : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X],
    ∃ k, ∀ (n : ℕ) (x : X), ‖x‖ ≤ 2^n → ∃ w,
      dist (unword X w) x ≤ (2^n)⁻¹ ∧ (code w).size ≤ k * (n+1)

/-- An absolute overhead allowing also for the local gauge change;
derived from a single extra concatenation (factor 300 on cost). -/
def allowance (C : ℕ) := 100 * (300 * (200 + C))

end Precision

open Precision

/-- Existence of uniform circuits with finite input precision.
Multipliers in exponents are loose; only absoluteness matters. -/
structure Numerics : Prop where
  strings : Strings
  installed : ∀ {d} {P : Plant d} {k N C}, P.Valid k N C → P.Fast →
    ∀ {K}, IsCompact K → K ⊆ interior P.patch → Installed P k (allowance C) K
  powers : ∀ {d} (P : Plant d), Powers P
  travel : ∀ {d} {P : Plant d} {D T rev s}, Wing.Travel P D T rev s →
    ∃ m, ∀ j, Precise P.toStage (100*D) j (late m s) (report T rev)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

end
end

/-!
# From analytic estimates and NC to prediction

`Ready`: a family has power-cost analytic bounds, and NC evaluation
on buffers. This implies `Precise` (uniform circuits, finite input
precision), even for derivatives. We put the supplied approximations,
not the true argument, through the NC evaluator; use finite differences
for derivatives, and stability from the analytic estimate.
There is also a version using just finite regularity.

For convenience we index by both depth and optional query throughout.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision
open NC Filter Metric

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]

variable {d : ℕ}

section
variable (A : Stage d) (D : ℕ)

/-- Radius factor. -/
@[expose] def r (i : ℕ) := A.τ i ^ D

theorem rp (i) : 0 < r A D i := pow_pos (A.τ_pos i) _

private theorem tau (i) : A.τ i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))

theorem r1 (i) : r A D i ≤ 1 :=
  pow_le_one₀ (A.τ_pos i).le (tau A i)

theorem r_le {a b : ℕ} (h : a ≤ b) (i : ℕ) : r A b i ≤ r A a i :=
  pow_le_pow_of_le_one (A.τ_pos i).le (tau A i) h

theorem r_add (a b i) : r A (a+b) i = r A a i * r A b i := pow_add ..
theorem r_mul (a b i) : r A (a*b) i = (r A a i)^b := pow_mul ..

theorem guard {α : Type*} {C : Ctx α} {i : α → ℕ} (hi : C.Poly i) :
    Guarded C (fun a => r A D (i a)) :=
  .of_inv (Eventually.of_forall fun _ => rp ..) <|
    (Moderate.two_pow (((NC.IsPoly.const A.radix).mul hi).mul (NC.IsPoly.const D))).congr
      (Eventually.of_forall fun _ => by
        dsimp only
        rw [pow_mul, pow_mul, r, Stage.τ, inv_pow, inv_inv]; rfl)

variable (s : ℕ → Set E) (f : ℕ → Option ℕ → E → F)

/-- NC evaluation on a buffer, around arbitrary true arguments in the domain. -/
@[expose] def Can (δ : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃i : α → ℕ⦄ ⦃q : α → Option ℕ⦄ ⦃x y : α → E⦄,
    Runs .nc C i → C.Poly i → Runs .nc C q →
    (∀ᶠ a in C.l, x a ∈ s (i a)) → RunsR .nc C y →
    (∀ᶠ a in C.l, dist (y a) (x a) < δ * r A D (i a)) →
    RunsR .nc C (fun a => f (i a) (q a) (y a))

/-- Power-cost analytic bounds and NC evaluation together on power buffers. -/
@[expose] def Ready : Prop :=
  ∃ δ > 0, ∃ M > 0,
    (∀ i q, ∀ x ∈ s i, ABound (δ * r A D i) (f i q) x (M / r A D i)) ∧
    Can A D s f δ

end

variable {A : Stage d} {D D' : ℕ} {s : ℕ → Set E} {f : ℕ → Option ℕ → E → F}

namespace Can

variable {δ : ℝ}

theorem runsROn (h : Can A D s f δ)
    {α : Type} {C : Ctx α} {i : α → ℕ} {q : α → Option ℕ} {x : α → E}
    (hi : Runs .nc C i) (hp : C.Poly i) (hq : Runs .nc C q)
    (hx : ∀ᶠ a in C.l, x a ∈ s (i a)) :
    RunsROn .nc C (fun a => f (i a) (q a)) (fun a => ball (x a) (δ * r A D (i a))) := by
  intro β C' p he y hy hmem
  exact h (hi.lift he) (he.poly hp) (hq.lift he) (he.tendsto.eventually hx) hy hmem

theorem mono (h : Can A D s f δ) {δ' : ℝ}
    (hδ : ∀ i, δ' * r A D' i ≤ δ * r A D i) : Can A D' s f δ' := by
  intro α C i q x y hi hp hq hx hy he
  exact h hi hp hq hx hy (he.mono fun _ he => he.trans_le (hδ _))

end Can

namespace Ready

theorem mono (h : Ready A D s f) (hle : D ≤ D') : Ready A D' s f := by
  obtain ⟨δ, hd, M, hM, ha, hc⟩ := h
  have he i := mul_le_mul_of_nonneg_left (r_le A hle i) hd.le
  exact ⟨δ, hd, M, hM, fun i q x hx => ((ha i q x hx).shrink (he i)).mono
    (div_le_div_of_nonneg_left hM.le (rp ..) (r_le A hle i)), hc.mono he⟩

theorem pair {g : ℕ → Option ℕ → E → G} (h : Ready A D s f) (k : Ready A D s g) :
    Ready A D s (fun i q z => (f i q z, g i q z)) := by
  obtain ⟨δ, hd, M, hM, ha, hc⟩ := h
  obtain ⟨ε, he, N, _, ka, kc⟩ := k
  have hl i := mul_le_mul_of_nonneg_right (min_le_left δ ε) (rp A D i).le
  have hr i := mul_le_mul_of_nonneg_right (min_le_right δ ε) (rp A D i).le
  refine ⟨min δ ε, lt_min hd he, max M N, hM.trans_le (le_max_left ..), ?_, ?_⟩
  · intro i q x hx
    refine (((ha i q x hx).shrink (hl i)).prodMk ((ka i q x hx).shrink (hr i))).mono ?_
    exact max_le (div_le_div_of_nonneg_right (le_max_left ..) (rp ..).le)
      (div_le_div_of_nonneg_right (le_max_right ..) (rp ..).le)
  · intro α C i q x y hi hp hq hx hy hb
    exact (hc.mono hl hi hp hq hx hy hb).pair (kc.mono hr hi hp hq hx hy hb)

theorem projections {g : ℕ → Option ℕ → E → F × G} (h : Ready A D s g) :
    Ready A D s (fun i q z => (g i q z).1) ∧ Ready A D s (fun i q z => (g i q z).2) := by
  obtain ⟨δ, hd, M, hm, ha, hc⟩ := h
  constructor
  · exact ⟨δ, hd, M, hm, fun _ _ _ hx => (ha _ _ _ hx).fst,
      fun _ _ _ _ _ _ hi hp hq hx hy hl => (hc hi hp hq hx hy hl).fst⟩
  · exact ⟨δ, hd, M, hm, fun _ _ _ hx => (ha _ _ _ hx).snd,
      fun _ _ _ _ _ _ hi hp hq hx hy hl => (hc hi hp hq hx hy hl).snd⟩

theorem add {g : ℕ → Option ℕ → E → F} (h : Ready A D s f) (k : Ready A D s g) :
    Ready A D s (fun i q z => f i q z + g i q z) := by
  obtain ⟨δ, hd, M, hm, ha, hc⟩ := h.pair k
  refine ⟨δ, hd, M + M, add_pos hm hm, ?_, ?_⟩
  · intro i q x hx
    rw [add_div]
    exact (ha i q x hx).fst.add (ha i q x hx).snd
  · intro α C i q x y hi hp hq hx hy hl
    have r := hc hi hp hq hx hy hl
    exact r.fst.add r.snd

theorem fixed (h : Ready A D s f) (k : Option ℕ) : Ready A D s (fun i _ => f i k) := by
  obtain ⟨δ, hd, M, hm, ha, hc⟩ := h
  exact ⟨δ, hd, M, hm, fun i _ => ha i k, fun _ _ _ _ _ _ hi hp _ => hc hi hp (.const _)⟩

theorem neg (h : Ready A D s f) : Ready A D s (fun i q z => -f i q z) := by
  obtain ⟨δ, hd, M, hm, ha, hc⟩ := h
  exact ⟨δ, hd, M, hm, fun _ _ _ hx => (ha _ _ _ hx).neg,
    fun _ _ _ _ _ _ hi hp hq hx hy hl => (hc hi hp hq hx hy hl).neg⟩

end Ready

private theorem radius_calc {u v m δ ε b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < δ) (hm : 0 < m)
    (hb : b ≤ ε * δ / (4*m)) :
    2 * (m / u) * (b * (u * u * v)) / (δ * u) ≤ ε * v / 2 := by
  rw [div_le_iff₀ (mul_pos hd hu), ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ hu]
  have he := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (mul_pos (by est []) hm)).mp hb)
    (mul_pos (mul_pos hu hu) hv).le
  est [he]

omit [Coord E] [Coord F] in
/-- Power-cost radius bookkeeping for composition. -/
theorem shrink (A : Stage d) (D D' : ℕ)
    {δ ε M : ℝ} (hd : 0 < δ) (he : 0 < ε) (hM : 0 < M) :
    ∃ b > 0,
      (∀ i, b * r A (D+D+D') i ≤ δ * r A D i) ∧
      ∀ i {g : E → F} {x},
        ABound (δ * r A D i) g x (M / r A D i) →
        ABound (b * r A (D+D+D') i) (fun y => g y - g x) x (ε * r A D' i) ∧
        ∀ y, dist y x < b * r A (D+D+D') i → dist (g y) (g x) < ε * r A D' i := by
  let b := min δ (ε * δ / (4*M))
  have hl i : b * r A (D+D+D') i ≤ δ * r A D i :=
    mul_le_mul (min_le_left ..) (r_le A (by omega) i) (rp ..).le hd.le
  refine ⟨b, lt_min hd (div_pos (mul_pos he hd) (mul_pos (by est []) hM)), hl, ?_⟩
  intro i g x hx
  have hv := hx.variation (hl i)
  have hv' := hv.mono (show _ ≤ ε * r A D' i / 2 from by
    rw [r_add, r_add]
    exact radius_calc (rp ..) (rp ..) hd hM (min_le_right ..))
  have hlt := half_lt_self (mul_pos he (rp A D' i))
  refine ⟨hv'.mono hlt.le, fun y hy => ?_⟩
  rw [dist_eq_norm]
  exact (hv'.bound y hy).trans_lt hlt

theorem Ready.comp {t : ℕ → Set F} {g : ℕ → Option ℕ → F → G}
    (k : Ready A D' t g) (h : Ready A D s f)
    (m : ∀ i q, Set.MapsTo (f i q) (s i) (t i)) :
    Ready A (D+D+D') s (fun i q z => g i q (f i q z)) := by
  obtain ⟨δ, hd, M, hM, ha, hc⟩ := h
  obtain ⟨ε, he, N, hN, ka, kc⟩ := k
  obtain ⟨b, hb, hle, hmov⟩ := shrink (E := E) (F := F) A D D' hd he hM
  refine ⟨b, hb, N, hN, ?_, ?_⟩
  · intro i q x hx
    exact ((ka i q _ (m i q hx)).comp (hmov i (ha i q x hx)).1 (mul_pos he (rp ..))).mono
      (div_le_div_of_nonneg_left hN.le (rp ..) (r_le A (Nat.le_add_left ..) i))
  · intro α C i q x y hi hp hq hx hy hl
    exact kc hi hp hq (hx.mono fun _ h => m _ _ h) (hc.mono hle hi hp hq hx hy hl)
      ((hx.and hl).mono fun _ h => (hmov _ (ha _ _ _ h.1)).2 _ h.2)

/-! ## Computing derivatives -/

private theorem half_guard {α : Type*} {C : Ctx α} {v : α → ℝ}
    (hv : Guarded C v) : Guarded C (fun a => v a / 2) :=
  (hv.mul (.const (inv_pos.mpr zero_lt_two))).congr
    (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

private theorem ball_half {X : Type*} [PseudoMetricSpace X] {x y : X} {v : ℝ}
    (h : dist y x < v / 2) : ball y (v/2) ⊆ ball x v :=
  ball_subset_ball' ((add_le_add_right h.le _).trans_eq (add_halves v))

/-- NC for derivatives from NC on the function itself on a guarded
neighborhood, using C^(j+1) bounds of moderate size. -/
theorem runs_iterated {α : Type} {C : Ctx α} {m : NC.Mode}
    {x : α → E} {g : α → E → F} {u : α → Set E} {v M : α → ℝ}
    (j : ℕ) (hx : RunsR m C x) (hg : RunsROn m C g u)
    (hv : Guarded C v) (hM : Moderate C M)
    (hb : ∀ᶠ a in C.l, ∀ y ∈ ball (x a) (v a), y ∈ u a ∧ CBound (j+1) (g a) y (M a)) :
    RunsR m C (fun a => iteratedFDeriv ℝ j (g a) (x a)) := by
  induction j generalizing F u v with
  | zero =>
      apply (runsR_ofEquiv (X := F)
        (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv).mpr
      have hu := (hv.pos.and hb).mono fun _ h => (h.2 _ (mem_ball_self h.1)).1
      exact (hg (.refl C) hx hu).congr (Eventually.of_forall fun a =>
        ((continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply (g a (x a))).symm)
  | succ j ih =>
      apply (runsR_ofEquiv (X := E [×j]→L[ℝ] E →L[ℝ] F)
        (continuousMultilinearCurryRightEquiv' ℝ j E F).toContinuousLinearEquiv).mpr
      have hd : RunsROn m C (fun a => fderiv ℝ (g a)) (fun a => ball (x a) (v a/2)) := by
        intro β C' p he y hy hu
        refine hy.fderiv (hg.lift he) ((half_guard hv).lift he) (hM.lift he) ?_
        filter_upwards [he.tendsto.eventually hb, hu] with b h hy z hz
        obtain ⟨hm, hb⟩ := h _ (ball_half hy hz)
        have hb' := hb.of_le (show 2 ≤ _ by omega)
        exact ⟨hm, by simpa only [Nat.cast_ofNat] using hb'.contDiffAt, hb'.bound 2 le_rfl⟩
      have k := (hv.pos.and hb).mono fun a h y (hy : y ∈ ball (x a) (v a/2)) =>
        And.intro hy (h.2 y (ball_subset_ball (half_le_self h.1.le) hy)).2.fderiv
      refine (ih hd (half_guard hv) k).congr (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact ((continuousMultilinearCurryRightEquiv' ℝ j E F).apply_symm_apply _).symm

/-! ## Finite precision transfer -/

omit [Coord E] [Coord F] in
private theorem lip {x y : E} {g : E → F} {M v : ℝ} {j : ℕ}
    (h : ∀ z ∈ ball x v, CBound (j+1) g z M)
    (hv : 0 < v) (hy : dist y x < v) :
    dist (iteratedFDeriv ℝ j g y) (iteratedFDeriv ℝ j g x) ≤ M * dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_ball x v).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).contDiffAt.differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr j.lt_succ_self)) _ (mem_ball_self hv) hy
  intro z hz
  rw [norm_fderiv_iteratedFDeriv]
  exact (h z hz).bound _ le_rfl

private theorem approx {α : Type} {C : Ctx α} {b : α → ℕ} {x : α → E}
    (hx : RunsR .nc C x) (hb : C.Poly b) :
    ∃ cir : ℕ → Circuit, Uniform cir ∧
      ∀ᶠ a in C.l, ∃ v : RWord,
        (cir (C.n a)).run (C.inp a).testBit = (code v).testBit ∧
        dist (unword E v) (x a) ≤ (2^(b a))⁻¹ / 2 := by
  obtain ⟨k, hk⟩ := hb.add (NC.IsPoly.const 1)
  obtain ⟨v, hv, he⟩ := hx k
  rw [Runs, Computes] at hv
  obtain ⟨cir, hu, hc⟩ := hv
  refine ⟨cir, hu, ?_⟩
  filter_upwards [hc, he, hk] with a ha he hk
  refine ⟨v a, ha, ?_⟩
  rw [dist_comm, div_eq_mul_inv, ← mul_inv, ← pow_succ]
  exact he.trans (inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_right₀ one_le_two hk))

private theorem small {α : Type} {l : Filter α} {i n : α → ℕ} {q : α → Option ℕ}
    {w : α → RWord} (hi : NC.IsPoly l n i)
    (hq : NC.IsPoly l n (fun a => (code (q a)).size))
    (hw : NC.IsPoly l n (fun a => (code (w a)).size)) :
    NC.IsPoly l n (fun a => (code (i a, q a, w a)).size) :=
  ((NC.IsPoly.const 2).mul
    ((hi.mono (Eventually.of_forall fun a =>
        show (i a).size ≤ _ from Nat.size_le.mpr Nat.lt_two_pow_self)).max
      (((NC.IsPoly.const 2).mul (hq.max hw)).mono
        (Eventually.of_forall fun a => size_code_pair (q a) (w a))))).mono
    (Eventually.of_forall fun a => size_code_pair (i a) (q a, w a))

private structure Sample (E : Type) where
  n : ℕ
  i : ℕ
  q : Option ℕ
  w : RWord
  x : E

/-- Take predictions on inputs already in NC, together with a stability
estimate. Put these together using the principal filter of *all* eligible
problem instances (`adm`), feeding the rational inputs themselves as NC
arguments to the evaluator. Thus if one input approximates several
different real arguments in the specification, the algorithm is required
to solve for all of them. -/
private theorem precision_bridge (D j : ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ {α : Type} {C : Ctx α} {i : α → ℕ} {q : α → Option ℕ}
      {x y : α → E} {b : α → ℕ}, Runs .nc C i → C.Poly i → Runs .nc C q →
      RunsR .nc C y → (∀ᶠ a in C.l, x a ∈ s (i a)) →
      (∀ᶠ a in C.l, dist (y a) (x a) ≤ δ * r A (D*(j+2)) (i a) / 2 ^ b a) →
      RunsR .nc C (fun a => iteratedFDeriv ℝ j (f (i a) (q a)) (y a)) ∧
        ∀ᶠ a in C.l, dist (iteratedFDeriv ℝ j (f (i a) (q a)) (y a))
          (iteratedFDeriv ℝ j (f (i a) (q a)) (x a)) ≤ (2 ^ b a)⁻¹ / 2) :
    Precise A D j s f := by
  refine ⟨δ, hd, fun P k => ?_⟩
  let adm : Set (Sample E) := {a | a.i ≤ (a.n+2)^k ∧
    (code a.q).size ≤ (a.n+2)^k ∧ (code a.w).size ≤ (a.n+2)^k ∧ a.x ∈ s a.i ∧
    dist (unword E a.w) a.x ≤ δ * r A (D*(j+2)) a.i / 2 ^ (a.n * P)}
  have hi : NC.IsPoly (𝓟 adm) Sample.n Sample.i := ⟨k, fun _ h => h.1⟩
  let C : Ctx (Sample E) := ⟨Sample.n, 𝓟 adm, fun a => code (a.i, a.q, a.w),
    small hi ⟨k, fun _ h => h.2.1⟩ ⟨k, fun _ h => h.2.2.1⟩⟩
  have hv : Runs .nc C (fun a => (a.i, a.q, a.w)) := .of_encode .inp
  obtain ⟨hjet, he⟩ := h (b := fun a => a.n * P) (x := Sample.x)
    hv.fst hi hv.snd.fst (.unword hv.snd.snd)
    (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)
  obtain ⟨cir, hu, hc⟩ := approx hjet (NC.IsPoly.self.mul (NC.IsPoly.const P))
  refine ⟨cir, hu, fun n i q w hi hq hw x hx hdist => ?_⟩
  have ha : (⟨n,i,q,w,x⟩ : Sample E) ∈ adm := ⟨hi,hq,hw,hx,hdist⟩
  obtain ⟨v, hv, hv'⟩ := hc ha
  exact ⟨v, hv, (dist_triangle ..).trans
    ((add_le_add hv' (he ha)).trans_eq (add_halves _))⟩

private theorem transfer_arith {u v ε δ M p e : ℝ}
    (hu : 0 < u) (hv : v ≤ u) (hv' : 0 < v)
    (hd : 0 < δ) (he : 0 < ε) (hle : ε ≤ δ/4)
    (hm : 0 < M) (hle' : ε ≤ 1/(2*M))
    (hp : 1 ≤ p) (hb : e ≤ ε * v / p) :
    e < (δ * u)/2 ∧ M / v * e ≤ p⁻¹ / 2 := by
  have hp' := zero_lt_one.trans_le hp
  constructor
  · exact ((hb.trans (div_le_self (mul_pos he hv').le hp)).trans
      (mul_le_mul hle hv hv'.le ((he.trans_le hle).le))).trans_lt (by est [hu, hd])
  · apply (mul_le_mul_of_nonneg_left hb (div_pos hm hv').le).trans
    rw [← mul_div_assoc, mul_comm ε, ← mul_assoc, div_mul_cancel₀ _ hv'.ne',
      ← one_div p, div_right_comm (1 : ℝ) p 2]
    refine div_le_div_of_nonneg_right ?_ hp'.le
    est [(le_div_iff₀ (mul_pos zero_lt_two hm)).mp hle']

/-- Finite regularity criterion. -/
theorem precise_of_C {j : ℕ} {δ M : ℝ} (hd : 0 < δ) (hm : 0 < M)
    (hb : ∀ i q, ∀ x ∈ s i, ∀ y ∈ ball x (δ * r A D i),
      CBound (j+1) (f i q) y (M / r A (D*(j+2)) i))
    (hc : Can A D s f δ) : Precise A D j s f := by
  let ε := min (δ/4) (1/(2*M))
  have he : 0 < ε := lt_min (div_pos hd (by est [])) (one_div_pos.mpr (mul_pos zero_lt_two hm))
  refine precision_bridge D j he ?_
  intro α C i q x y b hi hp hq hy hx he'
  have hdist := he'.mono fun a hea => transfer_arith (rp A D (i a))
    (r_le A (Nat.le_mul_of_pos_right D (Nat.succ_pos _)) _) (rp ..)
    hd he (min_le_left ..) hm (min_le_right ..) (one_le_pow₀ one_le_two) hea
  constructor
  · have hv := (Guarded.const hd).mul (guard A D hp)
    have hM : Moderate C (fun a => M / r A (D*(j+2)) (i a)) :=
      ((Moderate.const M).mul (guard A _ hp).moderate_inv
        (Eventually.of_forall fun _ => inv_nonneg.mpr (rp ..).le)).congr
        (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)
    refine runs_iterated j hy (hc.runsROn hi hp hq hx) (half_guard hv) hM ?_
    filter_upwards [hx, hdist] with a ha h z hz
    exact ⟨ball_half h.1 hz, hb _ _ _ ha _ (ball_half h.1 hz)⟩
  · filter_upwards [hx, hdist] with a ha h
    have hp := mul_pos hd (rp A D (i a))
    exact (lip (hb _ _ _ ha) hp (h.1.trans (half_lt_self hp))).trans h.2

/-- `Ready` implies `Precise` at all orders, by the finite smoothness
criterion and Cauchy estimates. -/
theorem Ready.precise (h : Ready A D s f) (j : ℕ) : Precise A D j s f := by
  obtain ⟨δ, hd, M, hm, ha, hc⟩ := h
  let b := min (δ/2) 1
  have hb : 0 < b := lt_min (half_pos hd) one_pos
  refine precise_of_C hb (div_pos (mul_pos
    (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) (j+1)) hm) (pow_pos hb (j+1))) ?_
    (hc.mono fun i => mul_le_mul_of_nonneg_right
      ((min_le_left ..).trans (half_le_self hd.le)) (rp ..).le)
  intro i q x hx y hy
  have hp := mul_pos hb (rp A D i)
  have hh : dist y x + b * r A D i ≤ δ * r A D i := by
    apply (add_le_add_left (mem_ball.mp hy).le _).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (add_halves δ)) (rp ..).le
  have hg := ((ha i q x hx).move hh).cScaled hp (j+1)
  refine ⟨hg.contDiffAt, fun k hk => ?_⟩
  have hz := hg.bound k hk
  rw [abs_of_pos hp] at hz
  rw [r_mul, pow_succ (r A D i) (j+1), div_div,
    ← mul_assoc, ← mul_pow, mul_comm _ (r A D i), ← div_div,
    mul_div_assoc, le_div_iff₀ (pow_pos hp _)]
  have hle : b * r A D i ≤ 1 :=
    (mul_le_of_le_one_right hb.le (r1 ..)).trans (min_le_right ..)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hle hk) (norm_nonneg _)).trans hz

/-! ## Input lengths -/

private theorem small_digit (k : ℕ) (x : ℝ) (hx : |x| ≤ 2^k) :
    ∃ p : ℤ × ℕ, |(p.1 : ℝ) / p.2 - x| ≤ (2^k)⁻¹ ∧ (code p).size + 1 ≤ 5*(k+1) := by
  let z : ℤ := ⌊x * 2^k⌋
  have h := pow_pos (show (0:ℝ) < 2 from zero_lt_two) k
  have hl : (z : ℝ) ≤ x * 2^k := Int.floor_le _
  have hu : x * 2^k < (z : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨(z, 2^k), ?_, ?_⟩
  · change |(z : ℝ) / ↑((2:ℕ)^k) - x| ≤ _
    rw [Nat.cast_pow, Nat.cast_ofNat, div_sub' h.ne', abs_div,
      abs_of_pos h, ← one_div]
    exact div_le_div_of_nonneg_right (by est [hl, hu]) h.le
  · have hz : z.natAbs < 2^(k+k+1) := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add]
      have hy : |x * 2^k| ≤ 2^k * 2^k := by
        rw [abs_mul, abs_of_pos h]
        exact mul_le_mul_of_nonneg_right hx h.le
      rw [Nat.cast_natAbs, Int.cast_abs]
      est [hy, one_le_pow₀ (n := k) (show (1:ℝ) ≤ 2 from one_le_two), hl, hu]
    have hz' := Nat.size_le.mpr hz
    have hi := size_code_int z
    have hp := size_code_pair z ((2:ℕ)^k)
    rw [code_nat, Nat.size_pow] at hp
    omega

theorem strings : Strings := by
  intro X _ _ _
  let L := Coord.e X
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt
    (max ‖L.toContinuousLinearMap‖ ‖L.symm.toContinuousLinearMap‖)
    (show (1:ℝ) < 2 from one_lt_two)
  refine ⟨2 * (Coord.d X * (5*(b+1))), fun n x hx => ?_⟩
  have h : ‖L x‖ ≤ 2^(b+n) := by
    rw [pow_add]
    exact (L.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul (le_of_max_le_left hb.le) hx (norm_nonneg _) (pow_pos zero_lt_two _).le)
  choose p hp hs using fun i => small_digit (b+n) (L x i)
    ((pi_norm_le_iff_of_nonneg (pow_pos zero_lt_two _).le).mp h i)
  refine ⟨List.ofFn p, ?_, ?_⟩
  · let y : Fin (Coord.d X) → ℝ := fun i => (p i).1 / ((p i).2 : ℝ)
    have hy : unword X (List.ofFn p) = L.symm y := by
      apply congrArg L.symm
      funext i
      simp [y]
    calc
      _ = ‖L.symm (y - L x)‖ := by rw [hy, map_sub, L.symm_apply_apply, dist_eq_norm]
      _ ≤ 2^b * (2^(b+n))⁻¹ := by
        refine (L.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul (le_of_max_le_right hb.le) ?_ (norm_nonneg _) (pow_pos zero_lt_two _).le)
        exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (pow_pos zero_lt_two _).le)).mpr hp
      _ = _ := by rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_pos zero_lt_two _).ne']
  · apply (size_code_list _).trans
    rw [List.map_ofFn, mul_assoc, mul_assoc (Coord.d X), mul_assoc 5]
    apply Nat.mul_le_mul_left
    rw [List.sum_ofFn, ← smul_eq_mul]
    have hv : b+n+1 ≤ (b+1)*(n+1) := by rw [add_mul, mul_add]; omega
    simpa only [Finset.card_univ, Fintype.card_fin, Function.comp_def] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => (hs i).trans (Nat.mul_le_mul_left 5 hv))

/-! ## Consequences for Power estimates -/

variable {P : Plant d}

theorem ready_of_power {g : ℕ → E → F} (h : Wing.Power P D (Wing.thick P D s) g) :
    ∀ᶠ m in atTop, Ready P.toStage D (late m s) (fun i _ => g i) := by
  obtain ⟨-, δ, hd, M, hm, ha⟩ := h.est
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_wide.mp ha)
  obtain ⟨n, hn⟩ := h.fast
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop n] with m hk' hn'
  refine ⟨min δ 1, lt_min hd one_pos, M, hm, ?_, ?_⟩
  · rintro i q x ⟨hx, hi⟩
    have hp := rp P.toStage D i
    have hb : ABound (δ * r P.toStage D i) (g i) x (M * |(r P.toStage D i)⁻¹|) :=
      hk i (hk'.trans hi) x (self_subset_thickening hp _ hx)
    rw [abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv] at hb
    exact hb.shrink (mul_le_mul_of_nonneg_right (min_le_left ..) hp.le)
  · intro α C i q x y hi hp _ hx hy he
    refine hn hi hp hy ?_
    filter_upwards [hx, he] with a ha he
    exact ⟨hn'.trans ha.2, mem_thickening_iff.2 ⟨_, ha.1, he.trans_le
      (mul_le_of_le_one_left (rp ..).le (min_le_right ..))⟩⟩

theorem powers (P : Plant d) : Powers P := by
  intro _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨m, hm⟩ := (ready_of_power h).exists
  exact ⟨m, hm.precise⟩

/-! ## Consequences for the extensions -/

open Set

private theorem precise_compact {k : ℕ} {K t : Set E} {g : ℕ → E → F} {m : ℝ}
    (hc : IsCompact K) (hk : K ⊆ interior t) (hn : DepthNC g t)
    (hb : ∀ i, ∀ y ∈ t, CBound (k+1) (g i) y (m + max 1 ‖y‖)) :
    ∀ {j}, j ≤ k → Precise A 0 j (fun _ => K) (fun i _ => g i) := by
  intro j hj
  obtain ⟨δ, hd, hv⟩ := hc.exists_thickening_subset_open isOpen_interior hk
  obtain ⟨M, hM⟩ := (hc.isBounded.thickening (δ := δ)).exists_norm_le
  refine precise_of_C hd (lt_max_of_lt_right (b := m + max 1 M) one_pos) ?_ ?_
  · intro i q x hx y hy
    simp only [r, pow_zero, zero_mul, div_one, mul_one] at hy ⊢
    have ht : y ∈ thickening δ K := mem_thickening_iff.mpr ⟨_, hx, hy⟩
    exact ((hb i y (interior_subset (hv ht))).of_le (Nat.succ_le_succ hj)).mono
      (le_max_of_le_left (add_le_add_right (max_le_max le_rfl (hM _ ht)) _))
  · intro α C i q x y hi hp _ hx hy he
    refine hn hi hp hy ?_
    filter_upwards [hx, he] with a ha he
    rw [r, pow_zero, mul_one] at he
    exact interior_subset (hv (mem_thickening_iff.mpr ⟨_, ha, he⟩))

theorem extension {k N C : ℕ} {K} (h : P.Valid k N C) (hf : P.Fast)
    (hc : IsCompact K) (hk : K ⊆ interior P.patch) (b : Bool) :
    Extension P k K b := by
  have ht : K ×ˢ P.box ⊆ interior (P.patch ×ˢ (univ : Set (PC d))) := by
    rw [interior_prod_eq, interior_univ]
    exact Set.prod_mono hk (subset_univ _)
  have hc' : IsCompact (K ×ˢ P.box) := hc.prod (isCompact_closedBall ..)
  obtain ⟨-, m, _, hm⟩ := h.bound b
  obtain ⟨δ, hd, hm⟩ := eventually_near.mp hm
  have hl (x : Loc d) (hx : x ∈ P.patch ×ˢ univ) :
      CBound (k+1) (P.limit b) x (m + max 1 ‖x‖) := by
    have hb : CBound (k+1) (fun y => P.limit b y - y.2) x m := by
      rw [← cScaled_one, show m = m * |1| by rw [abs_one, mul_one]]
      exact hm hx x (mem_ball_self (mul_pos hd one_pos))
    simpa only [sub_add_cancel] using hb.add CBound.id.snd
  have fin (g) (hg : P.Extension k N b g) (hn : DepthNC g (P.patch ×ˢ univ)) :
      ∀ {j}, j ≤ k → Precise P.toStage 0 j (fun _ => K ×ˢ P.box) (fun i _ => g i) := by
    obtain ⟨-, M, hM, hv⟩ := hg.rate
    obtain ⟨δ, hd, hv⟩ := eventually_near.mp hv
    refine precise_compact (m := M+m) hc' ht hn ?_
    intro i x hx
    have hb : CBound (k+1) (g i - P.limit b) x M :=
      (cScaled_one.mp (eventually_top.mp (eventually_wide.mp hv) i x hx x
        (mem_ball_self (mul_pos hd one_pos)))).mono (by
          change M * |r P.toStage N i| ≤ M
          rw [abs_of_pos (rp ..)]
          exact mul_le_of_le_one_right hM.le (r1 ..))
    rw [add_assoc]
    simpa only [Pi.sub_apply, sub_add_cancel] using hb.add (hl x hx)
  refine ⟨fin _ (h.co b) (hf.co b), fin _ (h.coLeg b) (hf.coLeg b),
    precise_compact hc' ht ?_ (fun _ => hl)⟩
  intro _ _ _ _ _ _ hx he
  exact hf.limit b hx he

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision
