module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet.Place
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Tuning finite differences ([V] J2)

* A quantitative symbolic lemma on the FD of a smooth nonlinear
  composition (`tracks_cube`). We want to estimate through the
  order of the *mixed difference*, despite the nonlinearity.
* `Trial`, `Tune.Good`: do single tangent calculations alongside the FD
  ones to interface with the single-wave theorem. Summary lemmas:
  `Tune.Good.post` for the nonlinear step with leading model
  `forecast`, and `Show.play_down` for negligibility to the target
  accuracy under the sensor-reader map.
* For the latter: sensor inaudibility of an osc mode (or mode pair),
  given just local demod estimates, at one infinitesimal neighborhood
  at a time. Use a chip partition to localize the test integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance

section

open scoped Accelerate FastAdditive

open Beat

open ER Veil

open Set Filter Topology

/-- Non-center entries in finite-difference coordinates. -/
inductive Key
  | side (i a : Bool)
  | both (a b : Bool)
  deriving DecidableEq, Fintype

variable {E F : Type}

namespace Key

def col : Key → Slot
  | side false a | both a _ => some a
  | _ => none

def row : Key → Slot
  | side true b | both _ b => some b
  | _ => none

lemma nonzero (e : Key) : e.col ≠ none ∨ e.row ≠ none := by
  cases e with
  | side i a => cases i <;> simp [col, row]
  | both => simp [col]

lemma of_nonzero {i j : Slot} (h : i ≠ none ∨ j ≠ none) :
    ∃ e : Key, e.col = i ∧ e.row = j := by
  cases i <;> cases j
  · simp at h
  · exact ⟨side true _, rfl, rfl⟩
  · exact ⟨side false _, rfl, rfl⟩
  · exact ⟨both _ _, rfl, rfl⟩

def cost (s : ℝ) : Key → ℝ
  | side .. => s
  | both .. => s^2

abbrev fd [Sub E] [SMul ℝ E] (e : Key) (d : ℝ) (u : Cube E) :=
  Cube.diff d u e.col e.row

section
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma map (e : Key) (d : ℝ) (f : E →ₗ[ℝ] F) (u : Cube E) :
    f (e.fd d u) = e.fd d (fun i j => f (u i j)) := Cube.map_diff ..

lemma add (e : Key) (d : ℝ) (u v : Cube E) :
    e.fd d (fun i j => u i j + v i j) = e.fd d u + e.fd d v := Cube.diff_add ..

lemma sub (e : Key) (d : ℝ) (u v : Cube E) :
    e.fd d (fun i j => u i j - v i j) = e.fd d u - e.fd d v := Cube.diff_sub ..

lemma const (e : Key) (d : ℝ) (v : E) : e.fd d (fun _ _ => v) = 0 := by
  rw [fd, Cube.diff_const, ite_eq_right]
  exact fun h => e.nonzero.elim (· h.1) (· h.2)

lemma apply {A : Type} (e : Key) (d : ℝ) (u : Cube (A → E)) (x : A) :
    e.fd d u x = e.fd d (fun i j => u i j x) := (Cube.diff_apply ..).symm

end
end Key

open Key (side both)

section

variable [AddCommGroup E] [Module ℝ E]

/-- Build a cube from finite differences. -/
def grid (d : ℝ) (x : E) (v : Key → E) : Cube E
  | none, none => x
  | some a, none => x + d • v (side false a)
  | none, some b => x + d • v (side true b)
  | some a, some b =>
    x + d • v (side false a) + d • (v (side true b) + d • v (both a b))

lemma grid_fd {d : ℝ} (hd : d ≠ 0) (x : E) (v : Key → E) (e : Key) :
    e.fd d (grid d x v) = v e := by
  rcases e with ⟨(_|_), a⟩ | ⟨a, b⟩ <;>
    simp [Key.fd, Key.col, Key.row, Cube.diff, Cube.diff1, grid, inv_smul_smul₀ hd]

lemma grid_eq {d : ℝ} (hd : d ≠ 0) (u : Cube E) :
    grid d u.center (fun e => e.fd d u) = u := by
  funext i j
  cases i <;> cases j <;>
    simp only [grid, Cube.center, Key.fd, Key.col, Key.row, Cube.diff, Cube.diff1,
      smul_inv_smul₀ hd, add_sub_cancel]

lemma grid_ext {d : ℝ} (hd : d ≠ 0) {u v : Cube E}
    (h : u.center = v.center) (h' : ∀ e : Key, e.fd d u = e.fd d v) :
    u = v := by
  rw [← grid_eq hd u, h, funext h', grid_eq hd]

lemma grid_closed (δ : ℝ) (R : E → Prop)
    (add : ∀ {x y}, R x → R y → R (x+y))
    (smul : ∀ {x}, R x → ∀ r : ℝ, R (r • x))
    {x} (hx : R x) {v : Key → E} (hv : ∀ e, R (v e)) (i j) :
    R (grid δ x v i j) := by
  cases i <;> cases j
  · exact hx
  · exact add hx (smul (hv _) _)
  · exact add hx (smul (hv _) _)
  · exact add (add hx (smul (hv _) _)) (smul (add (hv _) (smul (hv _) _)) _)

lemma grid_periodic (δ : ℝ) {L : ℝ} {x : Pt → E} (hx : Cyl.Periodic x L)
    {v} (hv : ∀ e, Cyl.Periodic (v e) L) (i j) :
    Cyl.Periodic (grid δ x v i j) L :=
  grid_closed δ (Cyl.Periodic · L)
    (fun a b z => congrArg₂ (·+·) (a z) (b z))
    (fun a r z => congrArg (r • ·) (a z)) hx hv i j

end

/-! ## Relative error estimates

Mixed estimates by applying a slope lemma twice.
-/

variable {K : Scale} {x : ℋ Pt}

section
variable {c d μ : ℋ ℝ}

/-- Index local FD estimates by a `Tune` proof. This bundles scale,
point x, spatial differentiation cost c, FD step d and anticipated
first FD size μ, with d μ small. -/
structure Tune (K : Scale) (x : ℋ Pt) (c d μ : ℋ ℝ) : Prop where
  ne : Ev (d ≠ 0)
  tiny : K.Bd (-1) (d*μ)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predicted FD through a nonlinear map. -/
def forecast (f : E → F) (b : Pt → E) (v : Key → Pt → E) : Key → Pt → F
  | .side i a => fun z => fderiv ℝ f (b z) (v (side i a) z)
  | .both a a' => fun z =>
      fderiv ℝ (fderiv ℝ f) (b z) (v (side false a) z) (v (side true a') z) +
      fderiv ℝ f (b z) (v (both a a') z)

namespace Tune

/-- Symbol size s for model v, tracking actual u to relative accuracy d μ. -/
structure Tracks (_ : Tune K x c d μ) (s : ℋ ℝ) (u v : ℋ (Pt → E)) : Prop where
  model : K.g.Sym ⊤ v x (fun _ => c) s
  error : K.g.Sym ⊤ (u - v) x (fun _ => c) (d*μ*s)

variable {q : Tune K x c d μ} {r s : ℋ ℝ} {u v : ℋ (Pt → E)}

lemma same (q : Tune K x c d μ) (hu : K.g.Sym ⊤ u x (fun _ => c) s) :
    q.Tracks s u u :=
  ⟨hu, Gauge.Sym.zero.congr (Ev.all (EventuallyEq.of_eq (sub_self _)))⟩

lemma small (q : Tune K x c d μ) (hu : K.g.Sym ⊤ u x (fun _ => c) (d*μ*s)) :
    q.Tracks s u 0 :=
  ⟨.zero, hu.congr (Ev.all (EventuallyEq.of_eq (sub_zero _)))⟩

namespace Tracks

lemma actual (h : q.Tracks s u v) : K.g.Sym ⊤ u x (fun _ => c) s :=
  ((h.error.mono (by dominance only [q.tiny])).add h.model).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma mono (h : q.Tracks s u v) (hd : K.g.Dom s r) :
    q.Tracks r u v :=
  ⟨h.model.mono hd, h.error.mono (hd.mul_left _)⟩

lemma congr {u' v' : ℋ (Pt → E)} (h : q.Tracks s u v)
    (ha : Ev (u' =ᶠ[𝓝 x] u)) (hb : Ev (v' =ᶠ[𝓝 x] v)) :
    q.Tracks s u' v' :=
  ⟨h.model.congr hb, h.error.congr
    ((ha.and hb).mono fun g => g.1.sub g.2)⟩

lemma left {u' : ℋ (Pt → E)} (h : q.Tracks s u v)
    (ha : Ev (u' =ᶠ[𝓝 x] u)) : q.Tracks s u' v :=
  h.congr ha (Ev.all EventuallyEq.rfl)

lemma right {v' : ℋ (Pt → E)} (h : q.Tracks s u v)
    (hb : Ev (v' =ᶠ[𝓝 x] v)) : q.Tracks s u v' :=
  h.congr (Ev.all EventuallyEq.rfl) hb

lemma add {u' v' : ℋ (Pt → E)} (h : q.Tracks s u v)
    (h' : q.Tracks s u' v') :
    q.Tracks s (fun z => u z + u' z) (fun z => v z + v' z) :=
  ⟨h.model.add h'.model, (h.error.add h'.error).congr
    (Ev.all (Eventually.of_forall fun _ => add_sub_add_comm ..))⟩

lemma prod {u' v' : ℋ (Pt → F)} (h : q.Tracks s u v)
    (h' : q.Tracks s u' v') :
    q.Tracks s (fun z => (u z, u' z)) (fun z => (v z, v' z)) :=
  ⟨h.model.prodMk h'.model, h.error.prodMk h'.error⟩

lemma eval {L M : ℋ (Pt → E →L[ℝ] F)} (g : q.Tracks r L M)
    (h : q.Tracks s u v) :
    q.Tracks (r*s) (fun z => L z (u z)) (fun z => M z (v z)) := by
  refine ⟨g.model.eval h.model, ?_⟩
  refine (((g.error.eval h.actual).mono ?_).add
    ((g.model.eval h.error).mono ?_)).congr ?_
  · dominance
  · dominance
  evt []
  apply Eventually.of_forall
  intro z
  change _ - _ = (_ - M z (u z)) + M z (u z - v z)
  rw [ContinuousLinearMap.map_sub, sub_add_sub_cancel]; rfl

lemma bd (h : q.Tracks 1 u v) : K.Bd (-1) (u x - v x) :=
  Scale.bd_iff_dom.mpr (h.error.val.trans (by dominance only [q.tiny]))

lemma cv (h : q.Tracks 1 u v) {a} (hv : Cv (v x) a) : Cv (u x) a :=
  hv.perturb_bd h.bd (by norm_num)

lemma post [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : q.Tracks 1 u v) {a} (hv : Cv (v x) a) {f : E → F} (hf : CAt ⊤ f a) :
    q.Tracks 1 (f ∘ u) (f ∘ v) :=
  ⟨h.model.drift.post_smooth_cv hv hf, h.error.compare_cv h.actual.drift h.model.drift
    (h.cv hv) hv (by simpa using hf)⟩

lemma step (h : q.Tracks s u v) (hd : K.g.Dom s (μ*r)) :
    q.Tracks r (d • u) 0 :=
  q.small (((Gauge.Sym.const (show K.g.Dom d d from .refl)).smul h.actual).mono
    (by dominance only [hd]))

lemma rise {b b' : ℋ (Pt → E)} (hb : q.Tracks r b b') (h : q.Tracks s u v)
    (hd : K.g.Dom s (μ*r)) : q.Tracks r (fun z => b z + d • u z) b' :=
  (hb.add (h.step hd)).right (Ev.all (Eventually.of_forall fun _ => (add_zero _).symm))

end Tracks

section
variable [FiniteDimensional ℝ E] [CompleteSpace F]
variable {a : E} {f : E → F} {b b' : ℋ (Pt → E)}

omit [FiniteDimensional ℝ E] in
private lemma slope_reg (hf : CAt ⊤ f a) : CAt ⊤ (slopeMap f) (a, 0) :=
  CAt.slope_smooth (by simpa using hf)

private lemma slope (hf : CAt ⊤ f a) (cv : Cv (b' x) a)
    (hb : q.Tracks 1 b b') (hu : q.Tracks μ u v) :
    q.Tracks 1 (fun z => slopeMap f (b z, d • u z)) (fderiv ℝ f ∘ b') ∧
    Ev (∀ᶠ z in 𝓝 x, d⁻¹ • (f (b z + d • u z) - f (b z)) =
      slopeMap f (b z, d • u z) (u z)) := by
  have p := hb.prod (hu.step (by dominance))
  have cp := cv.prodMk_nhds (cv_const (a := (0 : E)))
  refine ⟨(p.post cp (slope_reg hf)).right
    (Ev.all (Eventually.of_forall fun _ => (slopeMap_zero ..).symm)), ?_⟩
  evt [q.ne, p.actual.uc.slope_factor (p.cv cp) (hf.lower le_top)] with hd e
  filter_upwards [e] with z hz
  change f (b z + d • u z) - _ = slopeMap f (b z, d • u z) (d • u z) at hz
  rw [hz, ContinuousLinearMap.map_smul, inv_smul_smul₀ hd]

lemma tracks_diff (hf : CAt ⊤ f a) (cv : Cv (b' x) a)
    (hb : q.Tracks 1 b b') (hu : q.Tracks μ u v) :
    q.Tracks μ (fun z => d⁻¹ • (f (b z + d • u z) - f (b z)))
      (fun z => fderiv ℝ f (b' z) (v z)) :=
  let h := slope hf cv hb hu
  ((h.1.eval hu).left h.2).mono (by dominance)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma along {g : E × E → F} {l : E → F} (hg : CAt ⊤ g (a, 0)) (e : ∀ x, g (x, 0) = l x) :
    ∀ᶠ z in 𝓝 a, ∀ w, fderiv ℝ g (z, 0) (w, 0) = fderiv ℝ l z w := by
  have h : CAt 1 g (a, 0) := hg.lower le_top
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (h.eventually (by simp))] with z hz w
  change CAt 1 g (z, 0) at hz
  rw [← fderiv_left (hz.diff le_rfl), funext e]

def corner (f : E → F) (d : ℝ) (b u v w : E) :=
  d⁻¹ • (d⁻¹ • (f ((b + d • u) + d • (v + d • w)) - f (b + d • u)) -
    d⁻¹ • (f (b + d • v) - f b))

lemma tracks_corner {u' v' w w' : ℋ (Pt → E)}
    (hf : CAt ⊤ f a) (cv : Cv (b' x) a)
    (hb : q.Tracks 1 b b') (hu : q.Tracks μ u u') (hv : q.Tracks μ v v')
    (hw : q.Tracks (μ^2) w w') :
    q.Tracks (μ^2) (fun z => corner f d (b z) (u z) (v z) (w z))
      (fun z => fderiv ℝ (fderiv ℝ f) (b' z) (u' z) (v' z) +
        fderiv ℝ f (b' z) (w' z)) := by
  have o₁ : K.g.Dom μ (μ * 1) := by dominance
  have o₂ : K.g.Dom (μ^2) (μ * μ) := by dominance
  -- Right edge and left edge of the grid. Each difference is slope × inner FD.
  have R := slope hf cv (hb.rise hu o₁) (hv.rise hw o₂)
  have L := slope hf cv hb hv
  -- Apply single FD estimate to the slope function itself (corner takes
  -- right-minus-left): still variation of order μ in BOTH arguments.
  have delta := tracks_diff (slope_reg hf) (cv.prodMk_nhds cv_const)
    (hb.prod (hv.step o₁)) (hu.prod (hw.step o₂))
  -- Product difference.
  refine (((delta.eval hv).mono ?_).add ((R.1.eval hw).mono ?_)).congr ?_ ?_
  · dominance
  · dominance
  · evt [R.2, L.2, q.ne] with e₁ e₂ ne
    filter_upwards [e₁, e₂] with z h₁ h₂
    rw [corner, h₁, h₂]
    rw [show (b z, (d • v) z) + d • (u z, (d • w) z) =
      (b z + d • u z, d • (v z + d • w z)) by rw [smul_add]; rfl]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, add_sub_right_comm,
      smul_add, inv_smul_smul₀ ne]
    rfl
  · evt [cv.ev (along (slope_reg hf) (slopeMap_zero _)).eventually_nhds, hb.model.uc.continuous] with h hc
    filter_upwards [hc.eventually h] with z hz
    rw [← hz]
    rfl

/-- The smooth composition rule: propagate tracking estimates through
a cube. Center track by `Tracks.post`; the others: -/
theorem tracks_cube (hf : CAt ⊤ f a)
    {g : ℋ (Cube (Pt → E))} {w : ℋ (Key → Pt → E)}
    (hb : q.Tracks 1 g.center b)
    (cv : Cv (b x) a)
    (h : ∀ e : Key, q.Tracks (e.cost μ) (e.fd d g) (w e)) (e : Key) :
    q.Tracks (e.cost μ) (e.fd d (fun i j => f ∘ g i j)) (forecast f b w e) := by
  let z : ℋ (Cube (Pt → E)) := grid d g.center (fun e => e.fd d g)
  refine Tracks.left (u := e.fd d (fun i j => f ∘ z i j)) ?_
    (q.ne.mono fun ne => by rw [show z = _ from grid_eq ne g])
  cases e with
  | side i l =>
    have t := tracks_diff hf cv hb (h (side i l))
    cases i <;> exact t
  | both l l' =>
    exact tracks_corner hf cv hb (h (side false l)) (h (side true l')) (h (both l l'))

end
end Tune
end

/-! ## Heads and trials -/

inductive Entry
  | take (i j : Slot)
  | dot (i a : Bool)
  deriving Fintype

/-- Actual grid values and actual tangent values. -/
abbrev Trial (E : Type) := Entry → E

def Trial.cube (t : Trial E) : Cube E := fun i j => t (.take i j)

/-- Lift a constant quantity with vanishing tangents. -/
def Trial.const [Zero E] (x : E) : Trial E
  | .take .. => x
  | .dot .. => 0

/-- Heads tested in a trial computation: first variations are tracked
in parallel with the differences in order to exploit the single-probe
linearized equation estimate. -/
inductive Head
  | sec (e : Key)
  | tangent (i a : Bool)

def Head.key : Head → Key
  | sec e => e
  | tangent i a => side i a

section
variable [Sub E] [SMul ℝ E] [Sub F] [SMul ℝ F]

lemma Key.rel {u : Cube E} {v : Cube F} (e : Key) (d : ℝ) (R : E → F → Prop)
    (sub : ∀ {x y a b}, R x a → R y b → R (x-y) (a-b))
    (smul : ∀ {x a}, R x a → ∀ r : ℝ, R (r • x) (r • a))
    (h : ∀ i j, R (u i j) (v i j)) : R (e.fd d u) (e.fd d v) := by
  have edge (f : Slot → E) (g : Slot → F) (fg : ∀ i, R (f i) (g i)) (i) :
      R (Cube.diff1 d f i) (Cube.diff1 d g i) := by
    cases i
    · exact fg _
    · exact smul (sub (fg _) (fg _)) _
  exact edge _ _ (fun i => edge _ _ (h i) _) _

lemma Key.closed {u : Cube E} (e : Key) (d : ℝ)
    (R : E → Prop) (sub : ∀ {x y}, R x → R y → R (x-y))
    (smul : ∀ {x}, R x → ∀ r : ℝ, R (r • x))
    (h : ∀ i j, R (u i j)) : R (e.fd d u) :=
  e.rel (v := u) d (fun x _ => R x) (fun hx hy => sub hx hy) (fun hx => smul hx) h

def Head.read (m : Head) (d : ℝ) (t : Trial E) : E :=
  match m with
  | .sec e => e.fd d t.cube
  | .tangent i a => t (.dot i a)

lemma Head.rel {u : Trial E} {v : Trial F} (m : Head) (d : ℝ) (R : E → F → Prop)
    (sub : ∀ {x y a b}, R x a → R y b → R (x-y) (a-b))
    (smul : ∀ {x a}, R x a → ∀ r : ℝ, R (r • x) (r • a))
    (h : ∀ k, R (u k) (v k)) : R (m.read d u) (m.read d v) := by
  cases m with
  | sec e => exact e.rel d R sub smul (fun _ _ => h _)
  | tangent => exact h _

end

namespace Head
variable [AddCommGroup E] [Module ℝ E] (m : Head) (d : ℝ)

lemma const (x : E) : m.read d (Trial.const x) = 0 := by
  cases m with
  | sec e => exact e.const ..
  | tangent => rfl

lemma add (u v : Trial E) : m.read d (u + v) = m.read d u + m.read d v := by
  cases m with
  | sec e => exact e.add ..
  | tangent => rfl

lemma sub (u v : Trial E) : m.read d (u - v) = m.read d u - m.read d v := by
  cases m with
  | sec e => exact e.sub ..
  | tangent => rfl

lemma apply {ι : Type} (u : Trial (ι → E)) (i) : m.read d u i = m.read d (fun k => u k i) := by
  cases m with
  | sec e => exact e.apply ..
  | tangent => rfl

end Head

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma trial_fir {L : (Pt → E) → Pt → F} {r : ℝ} {W : Set Pt}
    (h : ExactFIR r W L) (t : Trial (Pt → E)) (d : ℝ) (x : Pt)
    (cu : ∀ k, ContinuousOn (t k) (stencil r W x)) (m : Head) :
    ContinuousOn (m.read d t) (stencil r W x) ∧
    m.read d (L ∘ t) =ᶠ[𝓝 x] L (m.read d t) := by
  refine m.rel d (fun u v => ContinuousOn u (stencil r W x) ∧ v =ᶠ[𝓝 x] L u)
    ?_ ?_ (fun k => ⟨cu k, .rfl⟩)
  · exact fun a b => ⟨a.1.sub b.1, (a.2.sub b.2).trans (h.germ_sub a.1 b.1).symm⟩
  · intro _ _ a c
    exact ⟨a.1.const_smul c, by rw [h.smul]; exact a.2.const_smul c⟩

namespace Tune

/-- Joint control in trial coordinates at one point. -/
structure Good (q : Tune K x c d μ)
    (t : ℋ (Trial (Pt → E))) (b : ℋ (Pt → E)) (v : ℋ (Key → Pt → E)) : Prop where
  core : q.Tracks 1 t.cube.center b
  test (m : Head) : q.Tracks (m.key.cost μ) (m.read d t) (v m.key)

namespace Good
variable {q : Tune K x c d μ}
variable {t : ℋ (Trial (Pt → E))} {b : ℋ (Pt → E)} {v : ℋ (Key → Pt → E)}
variable (h : q.Good t b v)
include h

lemma corner (i j) : q.Tracks 1 (t.cube i j) b := by
  have sec (e : Key) : q.Tracks (e.cost μ) (e.fd d t.cube) (v e) :=
    h.test (.sec e)
  refine Tracks.left (u := grid d t.cube.center (fun e => e.fd d t.cube) i j) ?_
    (q.ne.mono fun hd => by rw [grid_eq hd])
  have o₁ : K.g.Dom μ (μ * 1) := by dominance
  have o₂ : K.g.Dom (μ^2) (μ * μ) := by dominance
  rcases i with _ | i <;> rcases j with _ | j
  · exact h.core
  · exact h.core.rise (sec (side true j)) o₁
  · exact h.core.rise (sec (side false i)) o₁
  · exact (h.core.rise (sec (side false i)) o₁).rise
      ((sec (side true j)).rise (sec (both i j)) o₂) o₁

lemma dot (i a) : q.Tracks μ (t (.dot i a)) (v (side i a)) :=
  h.test (.tangent i a)

lemma uc (i) : UCAt ⊤ (t i) x := by
  cases i with
  | take i j => exact (h.corner i j).actual.uc
  | dot i a => exact (h.dot i a).actual.uc

/-- Composition through a smooth function. FD part actual composition,
tangent part by the chain rule at b. Forecast tracks both. -/
lemma post [FiniteDimensional ℝ E] [CompleteSpace F]
    {a} (cv : Cv (b x) a)
    {f : E → F} (hf : CAt ⊤ f a)
    {w : ℋ (Trial (Pt → F))}
    (cu : Ev (w.cube = fun i j => f ∘ t.cube i j))
    (tan : ∀ i l, Ev (w (.dot i l) =ᶠ[𝓝 x] fun z => fderiv ℝ f (b z) (t (.dot i l) z))) :
    q.Good w (f ∘ b) (forecast f b v) := by
  refine ⟨(h.core.post cv hf).left (cu.mono fun e => by rw [e]), fun m => ?_⟩
  cases m with
  | sec e =>
    exact (tracks_cube hf h.core cv (fun i => h.test (.sec i)) e).left
      (cu.mono fun e => by rw [Head.read, e])
  | tangent i l =>
    have df : CAt ⊤ (fderiv ℝ f) a := hf.fderiv_c (by simp)
    have g := q.same (h.core.model.drift.post_smooth_cv cv df)
    exact ((g.eval (h.dot i l)).mono (show K.g.Dom _ μ by dominance)).left (tan i l)

end Good
end Tune

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Quiet phases -/

open MeasureTheory Fourth

abbrev pitch (K : Scale) : ℋ ℝ := K.val ^ (0.5 : ℝ)

structure Chip (K : Scale) (W : Set Pt) (x : ℋ Pt) (φ : ℋ ScalF) : Prop where
  loc : Ev (x ∈ W)
  supp : Ev (tsupport φ ⊆ W ∩ Metric.closedBall x (pitch K)⁻¹)
  slow : (View.all K Pt).Cap 0.5 φ

/-- Quiet testing on chips of width `k^(-1/2)`. -/
structure Hushed (K : Scale) (W : Set Pt) (u : ℋ (Pt → E)) : Prop where
  cont : Ev (ContinuousOn u W)
  test : ∀ {x : ℋ Pt} {φ : ℋ ScalF}, Chip K W x φ → K.Negl (∫ y, φ y • u y)

variable {W : Set Pt} {u : ℋ (Pt → E)}
variable {ι : Type} [Fintype ι] {φ : ℋ ScalF}

lemma Chip.int (h : Chip K W x φ) (hu : Ev (ContinuousOn u W)) :
    Ev (Integrable (fun y => φ y • u y)) := by
  evt [h.supp, hu, Ev.forall_iff.mpr fun y => (h.slow.uc y trivial).continuous] with hs hu hc
  have compact : IsCompact (tsupport φ) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans inter_subset_right)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (ContinuousOn.integrableOn_compact compact ?_) ?_
  · exact ((continuous_iff_continuousAt.mpr hc).continuousOn.smul hu).mono
      (hs.trans inter_subset_left)
  · intro y hy; rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

namespace Hushed

lemma clm [CompleteSpace E] [CompleteSpace F] (h : Hushed K W u)
    (L : E →L[ℝ] F) : Hushed K W (L ∘ u) where
  cont := h.cont.mono fun g => L.continuous.comp_continuousOn g
  test {x φ} hh := by
    have ha : K.Negl (L (∫ y, φ y • u y)) := fun a =>
      Scale.bd_iff_dom.mpr ((h.test hh a).dom.clm L)
    refine ha.congr ?_
    evt [hh.int h.cont] with hi
    rw [← L.integral_comp_comm hi]
    simp only [ContinuousLinearMap.map_smul, Function.comp_apply]

lemma pi [CompleteSpace E] {u : ℋ (Pt → ι → E)}
    (h : ∀ i, Hushed K W (fun y => u y i)) : Hushed K W u := by
  have hc' : Ev (ContinuousOn u W) :=
    Ev.mono (eventually_all.mpr fun i => (h i).cont) fun g => continuousOn_pi.mpr g
  refine ⟨hc', fun {x φ} hh a => Scale.bd_iff_dom.mpr (Gauge.Dom.pi fun i => ?_)⟩
  refine ((h i).test hh a).dom.congr ?_
  evt [hh.int hc'] with hi
  let L : (ι → E) →L[ℝ] E := .proj i
  exact L.integral_comp_comm hi

lemma eq {v : ℋ (Pt → E)} (h : Hushed K W u)
    (he : ∀ [Cur] y, u y = v y) : Hushed K W v :=
  (show (@u) = (@v) from funext fun _ => funext he) ▸ h

lemma broad (h : Hushed K W u)
    (hf : (View.all K Pt).Cap 0 φ)
    (hs : Ev (tsupport φ ⊆ W ∩ Metric.closedBall x K.val)) :
    K.Negl (∫ y, φ y • u y) := by
  let r : ℋ ℝ := (pitch K)⁻¹
  have hr : Ev (0 < r) := Ev.all (inv_pos.mpr (Real.rpow_pos_of_pos K.pos _))
  obtain ⟨c, spec, card, cut⟩ := Chips.on_ball (q := 0.5) hr
    (by unfold r pitch; dominance) K.val_mag.bd (hs.mono fun h => h.trans inter_subset_right)
  let f : ℋ (ℕ → ScalF) := fun i y => φ y * c.cut i y
  have chip (i : ℋ ℕ) (hi : Ev (i ∈ c.keys)) : Chip K W (c.ctr i) (f i) := by
    refine ⟨?_, ?_, (cut i).cap.mul_left (hf.mono (by norm_num))⟩
    · evt [hs, spec, hi]
      exact (hs (spec.mem i hi)).1
    · evt [hs, spec, hi]
      intro z hz
      exact ⟨(hs (tsupport_mul_subset_left hz)).1, spec.supp i hi (tsupport_mul_subset_right hz)⟩
  have total : K.Negl (∑ i ∈ c.keys, ∫ y, f i y • u y) :=
    .hsum card.modt fun i hi => h.test (chip i hi)
  refine total.congr ?_
  have int : Ev (∀ i ∈ c.keys, Integrable (fun y => f i y • u y)) :=
    Ev.forall_imp.mpr fun i hi => (chip i hi).int h.cont
  evt [spec, int]
  rw [← integral_finsetSum _ int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp [f]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  by_cases hy : φ y = 0
  · rw [hy, zero_mul]
  rw [spec.sum y (subset_tsupport _ hy), mul_one]

lemma quiet {u : ℋ (Pt → ι → ℝ)} (h : Hushed K W u) : QuietTest K W u where
  continuous := h.cont
  quiet _ _ i := (h.clm (.proj i)).broad

end Hushed

lemma radius : K.Bd (-0.5) ((pitch K)⁻¹) := by unfold pitch; dominance

lemma chip_volume {S : ℋ (Set Pt)}
    (hs : Ev (S ⊆ Metric.closedBall x (pitch K)⁻¹)) :
    K.Modt (volume.real S) := by
  have b : K.Modt (volume.real (Metric.closedBall x (pitch K)⁻¹)) := by
    simp (disch := exact inv_nonneg.mpr (Real.rpow_nonneg K.pos.le _)) only
      [Measure.addHaar_real_closedBall]
    exact ((radius.pow _).mul (K.const_bd _)).modt
  refine b.mono_left (hs.mono fun h => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono h (isCompact_closedBall ..).measure_lt_top.ne

lemma solo_chip {u : ℋ (Pt → Voices (ι → ℝ))}
    (h : Chip K W x φ)
    (f : ℋ ScalF) (b : ℝ)
    (loc : ∀ y : ℋ Pt, Ev (y ∈ tsupport φ) →
      Slow K y 1 f ∧ K.g.Dom (1 : ℋ ℝ) ‖grad4 f y‖ ∧ Solo K y (K.val ^ b) f u) :
    K.Negl (∫ y, φ y • combine (u y)) := by
  obtain ⟨a, ha⟩ := h.slow
  let amp : ℋ (Pt → ι → ℂ) := fun y => φ y • (osc K.val (f y) • combine (u y))
  let g : ℋ ScalF := K.val • f
  have sub : Ev (tsupport amp ⊆ tsupport φ) := Ev.all (fun e => tsupport_smul_subset_left _ _ e)
  have near := (sub.and h.supp).mono fun e => e.1.trans (e.2.trans inter_subset_right)
  have at_amp := fun (y : ℋ Pt) (hy : Ev (y ∈ tsupport amp)) =>
    loc y ((sub.and hy).mono fun e => e.1 e.2)
  have lower (y : ℋ Pt) (hy : Ev (y ∈ tsupport amp)) :
      K.g.Dom K.val ‖grad4 g y‖ := by
    simp only [g, grad4_smul, Pi.smul_apply, norm_smul]
    dominance only [(at_amp y hy).2.1]
  suffices hn : K.Negl (SP.osc g amp) by
    refine hn.congr ?_
    evt []
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [amp, g]
    rw [smul_comm _ (φ y), smul_smul]
    have he : SP.cis (K.val * f y) * osc K.val (f y) = 1 := by
      rw [SP.cis, osc, ← Complex.exp_add, Complex.ofReal_mul, neg_mul, neg_mul, mul_assoc,
        add_neg_cancel, Complex.exp_zero]
    rw [he, one_smul]
  have cap : K.g.Dom (1 : ℋ ℝ) (pitch K) := by unfold pitch; dominance
  refine SP.negl_osc_iso (A := K.val^a * K.val^b) (B := pitch K)
    (Ev.all (Real.rpow_pos_of_pos K.pos _))
    (near.mono fun e => (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) e)
    (chip_volume near) (by dominance) ?_ ?_ ?_
  · exact fun y hy => (View.Band.bare_sym (d := View.all K Pt) ha (by norm_num) y trivial).smul
      ((solo_iff.mp (at_amp y hy).2.2).cost (fun _ => cap))
  · intro y hy
    have h0 : Slow K y K.val g :=
      ((Gauge.Sym.const (show K.g.Dom K.val K.val from .refl)).smul
        (at_amp y hy).1).mono (by dominance)
    exact ⟨h0.uc, Gauge.Sym.pi fun i => ((slow_pd h0 i).mono (lower y hy)).cost
      (fun _ => cap)⟩
  · intro y hy hn
    change K.g.Dom (grad4 g y) _ at hn
    unfold pitch at hn
    dominance only [lower y hy, hn]

open Focus

variable {c : Source.Config} {j : Job c}

lemma hush_solo [c.Ready] {u : ℋ (Pt → Voices (ι → ℝ))}
    (hj : Booth.Base j)
    (per : Ev (Cyl.Periodic u j.base.L))
    (loc : ∀ z ∈ Booth.patch j, ∃ (f : ScalF) (b : ℝ), Moving z f ∧
      ∀ y : ℋ Pt, Cv y z → Solo K y (K.val^b) f u) :
    Hushed K (Booth.patch j) u := by
  have wide (y : ℋ Pt) (hy : Ev (y ∈ Booth.patch j)) :
      ∃ (g : ℋ ScalF) (b : ℝ), ∀ t : ℋ Pt, K.Bd (-0.5) (t - y) →
        Slow K t 1 g ∧ K.g.Dom (1 : ℋ ℝ) ‖grad4 g t‖ ∧ Solo K t (K.val^b) g u := by
    obtain ⟨n, z, hz, cv⟩ := hj.sweep_patch hy
    obtain ⟨f, b, hf, solo⟩ := loc z hz
    refine ⟨f ∘ j.echo n, b, fun t ht => ?_⟩
    have echo : K.g.Fits ⊤ (j.echo n) t 1 1 := Gauge.Fits.id.add (.const _)
    have d : K.Bd (-0.5) (j.echo n t - j.echo n y) := by
      simpa only [Job.echo, add_sub_add_right_eq_sub] using ht
    have ct := cv.cv.perturb_bd d (by norm_num)
    refine ⟨(fixed_slow ct hf.reg).comp echo, ?_, ?_⟩
    · simp only [Job.grad4_echo]
      have hg : CAt ⊤ (grad4 f) z := grad4_cAt (hf.reg.lower le_top)
      exact (Cv.lower_dom (ct.post hg.continuousAt).norm (norm_ne_zero_iff.mpr hf.grad)).of_ordinary
    · refine ((solo _ ct).comp echo).congr ?_
      evt [per]
      exact Eventually.of_forall fun v => (per.int_mul n v).symm
  suffices h : Hushed K (Booth.patch j) (fun y => combine (u y)) from
    (h.clm parts).eq (fun _ => parts_combine _)
  refine ⟨?_, ?_⟩
  · refine Ev.forall_imp.mpr fun y hy => ?_
    obtain ⟨g, b, h⟩ := wide y hy
    obtain ⟨hf, -, hu⟩ := h y (by simp only [sub_self]; exact .zero)
    exact ((hu.fast hf).clm combine).uc.continuous.mono fun g => g.continuousWithinAt
  · intro y ψ hh
    obtain ⟨g, b, h⟩ := wide y hh.loc
    refine solo_chip hh g b fun t ht => h t (radius.mono_left ?_)
    evt [ht, hh.supp] with ht s
    rw [Real.norm_eq_abs, ← dist_eq_norm_sub]
    exact le_trans (s ht).2 (le_abs_self _)

/-- Local modes for a finite-difference table. -/
structure Vibes (K : Scale) (y : ℋ Pt) (f : Bool → ScalF) (b : ℝ)
    (v : ℋ (Key → Pt → E)) : Prop where
  side (i) : Solo K y (K.val ^ b) (f i) (fun z a => v (side i a) z)
  both : Duo K y (K.val ^ b) (f false) (f true) (fun z a a' => v (both a a') z)

structure Frequencies (j : Job c) (K : Scale) (v : ℋ (Key → Pt → E)) : Prop where
  per : Ev (∀ e, Cyl.Periodic (v e) j.base.L)
  loc : ∀ z ∈ Booth.patch j, ∃ (f : Bool → ScalF) (b : ℝ),
    Modes z f ∧ ∀ y : ℋ Pt, Cv y z → Vibes K y f b v

lemma Frequencies.hush [c.Ready] {v : ℋ (Key → Pt → ι → ℝ)}
    (h : Frequencies j K v) (hj : Booth.Base j) (e) :
    Hushed K (Booth.patch j) (v e) := by
  cases e with
  | side i a =>
    have solo : Hushed K (Booth.patch j) (fun z a => v (side i a) z) := by
      refine hush_solo hj (h.per.mono fun hp z => funext fun t => hp _ z) ?_
      intro z hz
      obtain ⟨f, b, hf, hu⟩ := h.loc z hz
      exact ⟨_, _, hf.single i, fun y cv => (hu y cv).side i⟩
    exact solo.clm (.proj a)
  | both a b =>
    let u : ℋ (Pt → Choir (ι → ℝ)) := fun z i l => v (both i l) z
    have solos : Hushed K (Booth.patch j) (fun z d => diag d (u z)) := by
      refine Hushed.pi fun d => hush_solo hj (h.per.mono fun hp z =>
        congrArg (diag d) (funext fun _ => funext fun _ => hp _ z)) ?_
      intro z hz
      obtain ⟨f, r, hf, hu⟩ := h.loc z hz
      exact ⟨_, _, hf.both d, fun y cv => (hu y cv).both d⟩
    have hh : Hushed K (Booth.patch j) u :=
      (solos.clm recover).eq fun _ => recover_diag _
    exact (hh.clm (.proj a)).clm (.proj b)

lemma read_quiet {p : ℋ ℝ}
    {L : ℋ ((Pt → ι → ℝ) → Pt → E)} {u : ℋ (Pt → ι → ℝ)}
    (r : Reader K p W L) (hu : Hushed K W u) (a : ℝ) :
    Slow K x (K.val ^ a) (L u) := by
  simpa only [Real.rpow_zero] using!
    View.Band.bare_sym (d := View.all K Pt) (x := 0)
      ((r.sensitive hu.quiet).band (n := 0) (b := a)) le_rfl x trivial

lemma patch_time [c.Ready] (hj : Booth.Base j)
    (hx : Ev (x ∈ Booth.patch j)) {t} (cv : Cv (x 0) t) :
    ∃ z ∈ Booth.patch j, Cv x z := by
  obtain ⟨n, p, hp, hs⟩ := hj.sweep_patch hx
  obtain ⟨m, hc⟩ := Cyl.unslip_cv cv hs.cv
  exact ⟨_, Booth.echo_patch m hp, hc⟩

lemma patch_closed [c.Ready] (hj : Booth.Base j) : IsClosed (Booth.patch j) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨y, cv, hy⟩ := exists_follows (mem_closure_iff_frequently.mp hz)
  obtain ⟨p, hp, cy⟩ := patch_time hj hy (Cv.post cv (continuous_apply 0).continuousAt)
  exact tendsto_nhds_unique cy cv ▸ hp

lemma stencil_finite [c.Ready] (hj : Booth.Base j) {z} (cv : Cv x z)
    {y : ℋ Pt} (hy : Ev (y ∈ stencil j.base.L (Booth.patch j) x)) :
    ∃ p ∈ Booth.patch j, Cv y p := by
  have tv := cv.post (continuous_apply 0).continuousAt
  obtain ⟨_, -, hc⟩ := exists_cv_uIcc (tv.sub_const _) tv
    (hy.mono fun h => Icc_subset_uIcc h.2)
  exact patch_time hj (hy.mono fun g => g.1) hc

end

namespace Show

open scoped Accelerate FastAdditive
open ER Veil
open Source (Config)
open Set Filter Topology
open Focus

variable {c : Config} (p : Show c)

variable [c.Ready] {z : Pt} {y : ℋ Pt}

/-- Test steps; `a` negative, tending to minus infinity after all the
symbolic estimates. -/
abbrev step (a : ℝ) : ℋ ℝ := p.K.val^a

omit [c.Ready] in
lemma step_ne (a : ℝ) : Ev (p.step a ≠ 0) :=
  Ev.all (Real.rpow_pos_of_pos p.K.pos a).ne'

abbrev fee (a : ℝ) (m : Head) (y : ℋ Pt) : ℋ ℝ :=
  p.step a * p.vol y * m.key.cost (p.vol y)

variable {p} {a : ℝ}

lemma Room.tune (h : p.Room z y) (ha : a ≤ -10) :
    Tune p.K y (p.cap y) (p.step a) (p.vol y) where
  ne := p.step_ne _
  tiny := by
    have hv := h.1.vu
    unfold loud at hv
    unfold step
    dominance only [ha, hv]

lemma Near.floor (h : p.Near z y) (hz : z ∈ p.D.punct) (a m) :
    p.K.g.Dom (p.step a) (p.fee a m y) := by
  have hv := h.vl hz
  unfold loud at hv
  unfold fee
  cases m.key <;> simp only [Key.cost] <;> dominance only [hv]

lemma Near.ceiling (h : p.Near z y) {z' y'} (h' : p.Near z' y')
    (hz : z' ∈ p.D.punct) (a m) :
    p.K.g.Dom (p.fee a m y) (p.fee a m y') := by
  unfold fee
  cases m.key <;> simp only [Key.cost] <;> dominance only [h.vu, h'.vl hz]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p)

/-- On the fine test step and everywhere in Room. -/
abbrev Tuned (ha : a ≤ -10) (t : ℋ (Trial (Pt → E)))
    (b : ℋ (Pt → E)) (v : ℋ (Key → Pt → E)) :=
  ∀ ⦃z y⦄ (h : p.Room z y), (h.tune ha).Good t b v

variable {ι : Type} [Fintype ι]

/-- Reading out a tuned trial whose forecast entries have frequencies:
the result at every head is itself an error of the target size. -/
theorem play_down {L : (Pt → ι → ℝ) → Pt → E}
    (r : Booth.Reads p.j L)
    {t : ℋ (Trial (Pt → ι → ℝ))}
    {b : ℋ (Pt → ι → ℝ)} {v : ℋ (Key → Pt → ι → ℝ)}
    (freq : Frequencies p.j p.K v)
    {ha : a ≤ -10} (ht : p.Tuned ha t b v)
    (h : p.Near z y) (m : Head) :
    Slow p.K y (p.fee a m y) (m.read (p.step a) (L ∘ t)) := by
  have step (w : ℋ Pt) (hw : Ev (w ∈ stencil p.j.base.L p.patch y)) :
      ∃ q, p.Room q w :=
    (stencil_finite p.root h.cv hw).elim fun _ hz => ⟨_, p.in_room hz.1 hz.2⟩
  have cont : Ev (∀ i, ContinuousOn (t i) (stencil p.j.base.L p.patch y)) := by
    refine eventually_all.mpr fun i => Ev.forall_imp.mpr fun w hw => ?_
    obtain ⟨q, hq⟩ := step w hw
    exact ((ht hq).uc i).continuous.mono fun g => g.continuousWithinAt
  have comm := cont.mono fun hc => trial_fir r.toExactFIR t (p.step a) y hc m
  refine Gauge.Sym.congr ?_ (comm.mono fun g => g.2)
  by_cases hz : p.φ z ∈ p.patch
  · have zp : z ∈ p.D.punct := by
      have hz' := p.root.psi_arena hz
      exact p.charts.psi_phi z ▸ (interior_subset hz').2
    have quiet := freq.hush p.root m.key
    have low := (read_quiet (x := y) (r.reader p.K) quiet a).mono (h.floor zp a m)
    have err := (r.reader p.K).toFIR.sym_sub (b := p.fee a m y) (comm.mono fun g => g.1)
      (quiet.cont.mono fun g => g.mono fun _ hw => hw.1)
    refine ((err ?_).add low).congr
      (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
    intro w hw
    obtain ⟨q, hq⟩ := step w hw
    exact (((ht hq).test m).error.mono (hq.1.ceiling h zp a m)).val
  · have ho : ∀ᶠ x in 𝓝 (p.φ z), x ∉ p.patch := (patch_closed p.root).isOpen_compl.mem_nhds hz
    refine Gauge.Sym.zero.congr ?_
    evt [h.cv.ev ho.eventually_nhds] with g
    exact g.mono fun _ hn => r.off _ hn

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet
