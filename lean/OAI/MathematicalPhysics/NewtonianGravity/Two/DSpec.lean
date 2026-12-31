module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Chart
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D

open Symp Metric Set Filter
open scoped Topology ContDiff

section

open scoped ComplexConjugate
open Real (exp sin)

/-- Restriction to plane (intended for equivariant maps). -/
def planar (f : PC 3 → PC 3) (x : PC 2) : PC 2 :=
  (pcSplit (f (pcUp x))).1

/-- The normal derivative at a planar point. -/
def normal (f : PC 3 → PC 3) (x : PC 2) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun n => (pcSplit (f (pcJoin x n))).2) 0

/-- Disk test in target or box coordinates. We ask for a disk
on a ball of radius δ that is close to the aiming axis. -/
def Aimed {d : ℕ} (δ tol : ℝ) (e : Rn d → PC d) : Prop :=
  ∀ x ∈ closedBall (0 : Rn d) δ, CBound 1 (fun y => e y - (0, y)) x tol

structure Token where
  cut : Set (PC 3)
  src : Set (PC 3)
  step : PC 3 → PC 3
  /-- `false` for sending (forward time), `true` for receiving (backward time). -/
  target : Bool → PC 2 → PC 2
  δ : ℝ

structure Token.Valid (t : Token) : Prop where
  cut_open : IsOpen t.cut
  src_open : IsOpen t.src
  src_sub : t.src ⊆ t.cut
  cut_refl : MapsTo pcRefl t.cut t.cut
  src_refl : MapsTo pcRefl t.src t.src
  maps : MapsTo t.step t.src t.cut
  refl : ∀ x ∈ t.src, t.step (pcRefl x) = pcRefl (t.step x)
  analytic : ∀ x ∈ t.src, ContDiffAt ℝ ω t.step x
  preserves : ∀ x ∈ t.src, Preserves (std 3) (std 3) (fderiv ℝ t.step x)
  δ_pos : 0 < t.δ
  -- We need no separate validity for target:
  -- effective boxes provided by `Supply`.

def Token.Test (t : Token) : (Rn 2 → PC 2) → Prop :=
  Aimed t.δ (t.δ / 3)

/-! ### Soft model with arc access -/

open U

structure Model where
  m : ℝ
  b : ℝ
  target : Bool → PC 2 → PC 2
  δ : ℝ

def Model.T (M : Model) : PC 2 ≃ PC 2 :=
  Soft.T M.m M.b

def Model.box (M : Model) : Set (PC 2) :=
  closedBall 0 (2 * M.δ)

structure Model.Valid (M : Model) : Prop where
  params : Soft.Params M.m M.b
  δ_pos : 0 < M.δ
  δ_le : M.δ ≤ 1
  smooth (s) : ∀ᶠ x in 𝓝ˢ M.box, ContDiffAt ℝ ∞ (M.target s) x
  injOn (s) : M.box.InjOn (M.target s)
  rank (s) : ∀ x ∈ M.box, Function.Injective (fderiv ℝ (M.target s) x)
  access : ∃ γ : ℝ → PC 2,
    Soft.Arc M.m M.b γ ∧
    DiskAccess M.T (M.target false) M.δ γ ∧
    DiskAccess M.T.symm (M.target true) M.δ (Soft.rev M.m ∘ γ)

/-! ### Request for spatial implementation -/

structure Rate where
  /-- Accuracy exponent (positive). -/
  h : ℝ
  /-- The spatial coupling can be very small (negative log at most EK). -/
  E : ℝ
  /-- Tube thickness exponent. -/
  C : ℝ
  /-- Requested spatial derivative order. -/
  low : ℕ

structure Rate.Ok (R : Rate) : Prop where
  h_pos : 0 < R.h
  E_pos : 0 < R.E
  C_pos : 0 < R.C

def Rate.err (R : Rate) (K : ℝ) : ℝ := exp (-R.h * K)

structure Job where
  model : Model
  /-- Size of compact disk of planar states. -/
  radius : ℝ
  /-- Requested planar derivative order. -/
  high : ℕ

def Job.disk (q : Job) : Set (PC 2) := closedBall 0 q.radius

structure Job.Ok (q : Job) : Prop where
  valid : q.model.Valid
  pos : 0 < q.radius
  covers (s) : MapsTo (q.model.target s) q.model.box q.disk

def Job.tube (q : Job) (R : Rate) (K : ℝ) : Set (PC 3) :=
  pcSplit ⁻¹' (q.disk ×ˢ closedBall 0 (exp (-R.C * K)))

/-- Range of requested angles. -/
def Rate.angles (R : Rate) (K : ℝ) : Set ℝ :=
  Icc (Real.pi / 2) (3 * Real.pi / 2) ∩ {θ | R.err K ≤ |sin θ|}

/-- Current scalar of soft model. -/
def obsX (z : PC 2) : ℝ := z.1 0

structure Impl where
  token : Token
  /-- Coordinate map from spatial soft coordinates to the cut. -/
  χ : PC 3 → PC 3
  /-- Spatial map in those coordinates. -/
  P : PC 3 → PC 3
  θ : ℝ
  ε : ℝ
  a : ℂ

/-- The leading part in (F1). -/
def Impl.lead (w : Impl) (z : PC 2) : ℂ →L[ℝ] ℂ :=
  Complex.exp (w.θ * Complex.I) •
    (1 + (w.ε * obsX z) • (w.a • Complex.conjCLE.toContinuousLinearMap))

lemma Impl.lead_apply (w : Impl) (z : PC 2) (n : ℂ) :
    w.lead z n =
      Complex.exp (w.θ * Complex.I) * (n + (w.ε * obsX z) • (w.a * conj n)) :=
  rfl

structure Impl.Bounds (w : Impl) (q : Job) (R : Rate) (K θ₀ : ℝ) : Prop where
  angle : |w.θ - θ₀| ≤ R.err K
  unit : ‖w.a‖ = 1
  lower : exp (-R.E * K) ≤ w.ε
  upper : w.ε ≤ R.err K
  plane : Small q.high q.disk (R.err K) (planar w.P - ⇑q.model.T)
  normal : Small R.low q.disk (w.ε * R.err K) (normal w.P - w.lead)
  bound : Small R.low (q.tube R K) (exp (R.C * K)) w.P

/-- We allow a *smooth* coordinate map (not necessarily analytic). We
need good coordinates on a convex compact containing both the requested
tube and its image under one step. This allows a passage to analytic
coordinates by approximation. -/
structure Impl.Coords (w : Impl) (q : Job) (R : Rate) (K : ℝ)
    (A : Set (PC 3)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  symm : MapsTo pcRefl A A
  sub : q.tube R K ⊆ A
  image : MapsTo w.P (q.tube R K) A
  injOn : A.InjOn w.χ
  smooth : ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ w.χ x
  refl : ∀ᶠ x in 𝓝ˢ A, w.χ (pcRefl x) = pcRefl (w.χ x)
  preserves : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝ˢ A,
    Preserves (c • std 3) (std 3) (fderiv ℝ w.χ x)

structure Impl.Witness (w : Impl) (q : Job) (R : Rate) (K θ₀ : ℝ) : Prop where
  valid : w.token.Valid
  coords : ∃ A, w.Coords q R K A
  bounds : w.Bounds q R K θ₀
  src : MapsTo w.χ (q.tube R K) w.token.src
  intertwine : ∀ᶠ x in 𝓝ˢ (q.tube R K), w.token.step (w.χ x) = w.χ (w.P x)
  δ_eq : w.token.δ = q.model.δ
  target (s) : EqOn (w.token.target s) (planar w.χ ∘ q.model.target s) q.model.box

/-- The hypothesis from block F. We can request arbitrarily high
spatial derivative order `low`. We get exponential rates. *After*
those rates, we can prescribe a soft model with arc access, compact size,
and arbitrarily high planar derivative order. We then get an arbitrarily
large scale parameter `K`, after which we can tune the rotation. -/
def Supply (available : Token → Prop) : Prop :=
  ∀ low : ℕ, ∃ R : Rate, R.Ok ∧ R.low = low ∧
    ∀ q : Job, q.Ok →
    ∃ᶠ K in atTop, ∀ θ₀ ∈ R.angles K,
      ∃ w : Impl, available w.token ∧ w.Witness q R K θ₀

end

section

/-!
## Output of the normal-resonance argument

The goal is `D.Spec`: given the input from F, realize any gate test
in either the planar or spatial dimension.

* All patches are implemented in the **same** chart, by the same
  iterate of an analytic step.
* The chart has a dyadic description. (We've incorporated an
  approximation argument from block Column here.)
* We ensure access in both directions, from arbitrary disks passing
  an exit (or entry) test. We phrase this as **limiting** access to
  a specially symmetric disk germ by bona fide finite-step transports.
  Thus we don't need to talk about saddles here. The disk germ can be
  taken at a point of a planar disk passing a target test. In application,
  this planar disk affords a finite passage giving a seam crossing, so
  one can proceed as in `Match`.

The interface is entirely abstract; physical assembly, including
`thm:finite`, separately.
-/

/-- Which dimension? -/
inductive Size : ℕ → Type where
  | plane : Size 2
  | space : Size 3

variable {d : ℕ}

namespace Size

/-- Inclusion of section coordinates. -/
def up : Size d → PC d →L[ℝ] PC 3
  | .plane => pcUp
  | .space => ContinuousLinearMap.id _ _

def proj : Size d → PC 3 →L[ℝ] PC d
  | .plane => (ContinuousLinearMap.fst ..).comp pcSplit.toContinuousLinearMap
  | .space => ContinuousLinearMap.id _ _

/-- Inclusion of planar disk parameters. -/
def lift : Size d → Rn 2 →L[ℝ] Rn d
  | .plane => ContinuousLinearMap.id _ _
  | .space => rnUp

def refl : Size d → Rn d ≃L[ℝ] Rn d
  | .plane => ContinuousLinearEquiv.refl _ _
  | .space => rnRefl

end Size

/-- A section and a (partial) step in coordinates. -/
structure Section (d : ℕ) where
  cut : Set (PC d)
  src : Set (PC d)
  step : PC d → PC d

structure Section.Valid (S : Section d) : Prop where
  cut_open : IsOpen S.cut
  src_open : IsOpen S.src
  src_sub : S.src ⊆ S.cut
  maps : MapsTo S.step S.src S.cut
  analytic : ∀ x ∈ S.src, ContDiffAt ℝ ω S.step x
  preserves : ∀ x ∈ S.src, Preserves (std d) (std d) (fderiv ℝ S.step x)

def Section.dom (S : Section d) (n : ℕ) : Set (PC d) :=
  {x ∈ S.cut | ∀ i < n, S.step^[i] x ∈ S.src}

def Section.Goes (S : Section d) (n : ℕ) (x y : PC d) : Prop :=
  x ∈ S.dom n ∧ S.step^[n] x = y

/-- Step in the chosen direction (`false` = forward). -/
def Section.Carries (S : Section d) : Bool → ℕ → PC d → PC d → Prop
  | false, n, x, y => S.Goes n x y
  | true, n, x, y => S.Goes n y x

/-- The planar restriction or the original token section. -/
def Token.slice (t : Token) (s : Size d) : Section d where
  cut := s.up ⁻¹' t.cut
  src := s.up ⁻¹' t.src
  step := s.proj ∘ t.step ∘ s.up

/-- `h` near `x` is a limit of disks transported from the disk `f` on `A`.
We require a fixed neighborhood `U` on which transports are defined.
There is no uniform bound on the number of steps. -/
def Section.Render (S : Section d) (b : Bool) (f : Rn d → PC d) (A : Set (Rn d))
    (x : Rn d) (h : Rn d → PC d) : Prop :=
  ∃ H : ℕ → Rn d → PC d, CConv 1 atTop x H h ∧
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ (k : Rn d → Rn d) (n : ℕ),
      ∀ y ∈ U, ContDiffAt ℝ 1 k y ∧ k y ∈ A ∧ S.Carries b n (f (k y)) (H i y)

structure DiskGerm (s : Size d) (x : Rn d) (h : Rn d → PC d) : Prop where
  contDiffAt : ContDiffAt ℝ 2 h x
  rank : Function.Injective (fderiv ℝ h x)
  refl : ∀ᶠ y in 𝓝 x, s.up (h (s.refl y)) = pcRefl (s.up (h y))

/-- Access from `f` to a target of the token; in direction `b`. -/
def Token.Access (t : Token) (s : Size d) (b : Bool) (f : Rn d → PC d)
    (A : Set (Rn d)) : Prop :=
  ∃ e, t.Test e ∧ ∀ x ∈ ball 0 t.δ,
    ∃ h, DiskGerm s (s.lift x) h ∧
      h (s.lift x) ∈ (t.slice s).cut ∧
      (∀ᶠ y in 𝓝 x, s.up (h (s.lift y)) = pcUp (t.target b (e y))) ∧
      (t.slice s).Render b f A (s.lift x) h

/-! ### Gate realization -/

/-- Radius in gate boxes. We reserve a margin for disk tests. -/
structure BoxRadius (G : GateTest d) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  sub : closedBall 0 (2 * δ) ⊆ G.D ×ˢ G.A

def DyadicChart (C : PC d ≃ PC d) : Prop :=
  ∃ (r : ℝ) (w : Word d), 0 < r ∧ IsDyad r ∧ w.Dyadic ∧
    (∀ x, C x = r • w.act x) ∧ IsChart (std d) (std d) C (r ^ 2)

/-- Return and access requirements, with some freedom in
disk error tolerance `tol`. We do not repeat validity of the token
or regularity/symplecticity of the chart here. -/
structure Realization (t : Token) (s : Size d) (G : GateTest d)
    (k : ℕ) (ε δ radius tol : ℝ) (C : PC d ≃ PC d) (n : ℕ) : Prop where
  cut : MapsTo C (closedBall 0 radius) (t.slice s).cut
  pos : 0 < n
  dom (i : G.ι) : MapsTo (C ∘ G.g i) (G.K i) ((t.slice s).dom n)
  approx : G.Matches k ε (C.symm ∘ (t.slice s).step^[n] ∘ C)
  access (b : Bool) (e : Rn d → PC d) : Aimed δ tol e →
    (∀ x ∈ closedBall 0 δ, ContDiffAt ℝ 2 e x) →
    t.Access s b (C ∘ G.box b ∘ e) (ball 0 δ)

/-- Both dimensions, any gate, any accuracy/order, any size of
compact disk to chart fully into the cut. -/
def Spec : Prop :=
  ∀ {available}, Supply available →
    ∀ {d : ℕ} (s : Size d) (G : GateTest d) (k : ℕ) (ε δ radius : ℝ),
      0 < ε → BoxRadius G δ →
      ∃ t, available t ∧ t.Valid ∧
        ∃ C n, DyadicChart C ∧ Realization t s G k ε δ radius (δ / 10) C n

end

/-!
## Section maps

Utilities for using the D interface.
-/

open Function

section

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Analytic and preserving forms (at a point). -/
structure CanAt (Ω : Bil E) (σ : Bil F) (f : E → F) (x : E) : Prop where
  analytic : ContDiffAt ℝ ω f x
  preserves : Preserves Ω σ (fderiv ℝ f x)

namespace CanAt

variable {Ω : Bil E} {σ : Bil F} {τ : Bil G}
    {f f' : E → F} {g : F → G} {x : E}

theorem contDiffAt (h : CanAt Ω σ f x) {k} : ContDiffAt ℝ k f x :=
  h.analytic.of_le le_top

theorem differentiableAt (h : CanAt Ω σ f x) : DifferentiableAt ℝ f x :=
  h.analytic.differentiableAt (by simp)

theorem continuousAt (h : CanAt Ω σ f x) : ContinuousAt f x :=
  h.analytic.continuousAt

theorem congr (h : CanAt Ω σ f x) (eqn : f' =ᶠ[𝓝 x] f) : CanAt Ω σ f' x :=
  ⟨h.analytic.congr_of_eventuallyEq eqn, eqn.fderiv_eq (𝕜 := ℝ) ▸ h.preserves⟩

theorem id (Ω : Bil E) (x : E) : CanAt Ω Ω id x :=
  ⟨contDiffAt_id, by rw [fderiv_id]; exact preserves_id Ω⟩

theorem linear {L : E →L[ℝ] F} (h : Preserves Ω σ L) (x : E) : CanAt Ω σ L x :=
  ⟨L.contDiff.contDiffAt, by rw [L.fderiv]; exact h⟩

theorem comp (hg : CanAt σ τ g (f x)) (hf : CanAt Ω σ f x) :
    CanAt Ω τ (g ∘ f) x :=
  ⟨hg.analytic.comp x hf.analytic, by
    rw [fderiv_comp x hg.differentiableAt hf.differentiableAt]
    exact hg.preserves.comp hf.preserves⟩

theorem smul (h : CanAt Ω σ f x) (c : ℝ) : CanAt (c • Ω) (c • σ) f x :=
  ⟨h.analytic, h.preserves.smul c⟩

theorem comp_scaled {a b : ℝ}
    (hg : CanAt (b • σ) τ g (f x)) (hf : CanAt (a • Ω) σ f x) :
    CanAt ((b * a) • Ω) τ (g ∘ f) x := by
  rw [mul_smul]
  exact hg.comp (hf.smul b)

theorem of_comp_left (hg : CanAt σ τ g (f x)) (h : CanAt Ω τ (g ∘ f) x)
    (hf : ContDiffAt ℝ ω f x) : CanAt Ω σ f x := by
  refine ⟨hf, hg.preserves.of_comp_left ?_⟩
  rw [← fderiv_comp x hg.differentiableAt (hf.differentiableAt (by simp))]
  exact h.preserves

end CanAt

variable {Ω : Bil E} {σ : Bil F} {C : E ≃ F} {c : ℝ}

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Two.IsChart.canAt (h : IsChart Ω σ C c) (x : E) :
    CanAt (c • Ω) σ C x :=
  ⟨h.analytic.contDiffAt, h.preserves x⟩

theorem CanAt.conjugate [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : F → F} {x : E}
    (hf : CanAt σ σ f (C x)) (h : IsChart Ω σ C c) (hΩ : IsSymp Ω) :
    CanAt Ω Ω (C.symm ∘ f ∘ C) x := by
  simpa only [inv_mul_cancel₀ h.ne, one_smul] using
    ((h.symm hΩ).canAt _).comp_scaled (hf.comp (h.canAt x))

end

variable {d : ℕ}

namespace Section

variable {S : Section d} {n m : ℕ} {x y z : PC d}

theorem dom_zero (S : Section d) : S.dom 0 = S.cut :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩

theorem Goes.zero (hx : x ∈ S.cut) : S.Goes 0 x x :=
  ⟨S.dom_zero.symm ▸ hx, rfl⟩

theorem Goes.trans (h : S.Goes n x y) (g : S.Goes m y z) : S.Goes (n + m) x z := by
  refine ⟨⟨h.1.1, fun i hi => ?_⟩, ?_⟩
  · rcases lt_or_ge i n with hi'|hi'
    · exact h.1.2 i hi'
    rw [← Nat.sub_add_cancel hi', iterate_add_apply, h.2]
    exact g.1.2 _ (by omega)
  · rw [Nat.add_comm, iterate_add_apply, h.2, g.2]

theorem Carries.zero (b : Bool) (hx : x ∈ S.cut) : S.Carries b 0 x x := by
  cases b <;> exact Goes.zero hx

theorem Carries.trans {b : Bool} (h : S.Carries b n x y) (g : S.Carries b m y z) :
    S.Carries b (n + m) x z := by
  cases b
  · exact Goes.trans h g
  · rw [Nat.add_comm]
    exact Goes.trans g h

namespace Valid

theorem canAt (h : S.Valid) (hx : x ∈ S.src) : CanAt (std d) (std d) S.step x :=
  ⟨h.analytic x hx, h.preserves x hx⟩

theorem dom_succ (h : S.Valid) :
    S.dom (n+1) = S.src ∩ S.step ⁻¹' S.dom n := by
  ext x
  constructor
  · intro hx
    have h0 : x ∈ S.src := hx.2 0 (Nat.zero_lt_succ _)
    exact ⟨h0, h.maps h0, fun i hi => hx.2 i.succ (Nat.succ_lt_succ hi)⟩
  · rintro ⟨hx, -, hx'⟩
    refine ⟨h.src_sub hx, ?_⟩
    rintro (_ | i) hi
    · exact hx
    · exact hx' i (Nat.lt_of_succ_lt_succ hi)

theorem dom_one (h : S.Valid) : S.dom 1 = S.src := by
  rw [h.dom_succ, dom_zero]
  exact inter_eq_left.mpr h.maps.subset_preimage

theorem goes_step (h : S.Valid) (hx : x ∈ S.src) : S.Goes 1 x (S.step x) :=
  ⟨h.dom_one.symm ▸ hx, rfl⟩

theorem open_dom (h : S.Valid) (n : ℕ) : IsOpen (S.dom n) := by
  induction n with
  | zero => rw [dom_zero]; exact h.cut_open
  | succ n ih =>
    rw [h.dom_succ]
    exact isOpen_iff_mem_nhds.mpr fun x hx =>
      inter_mem (h.src_open.mem_nhds hx.1)
        ((h.canAt hx.1).continuousAt (ih.mem_nhds hx.2))

theorem maps_iterate (h : S.Valid) (n : ℕ) : MapsTo (S.step^[n]) (S.dom n) S.cut := by
  induction n with
  | zero => exact fun _ hx => hx.1
  | succ n ih => rw [h.dom_succ]; exact fun _ hx => ih hx.2

theorem canAt_iterate (h : S.Valid) (hx : x ∈ S.dom n) :
    CanAt (std d) (std d) (S.step^[n]) x := by
  induction n generalizing x with
  | zero => exact CanAt.id _ _
  | succ n ih =>
    rw [h.dom_succ] at hx
    exact (ih (x := S.step x) hx.2).comp (h.canAt hx.1)

theorem analytic_iterate (h : S.Valid) (hx : x ∈ S.dom n) :
    ContDiffAt ℝ ω (S.step^[n]) x :=
  (h.canAt_iterate hx).analytic

theorem preserves_iterate (h : S.Valid) (hx : x ∈ S.dom n) :
    Preserves (std d) (std d) (fderiv ℝ (S.step^[n]) x) :=
  (h.canAt_iterate hx).preserves

end Valid

end Section

/-! ### Restriction -/

namespace Size

@[simp] theorem proj_up (s : Size d) (x : PC d) : s.proj (s.up x) = x := by
  cases s
  · exact congrArg Prod.fst (pcSplit_up x)
  · rfl

theorem up_injective (s : Size d) : Injective s.up :=
  LeftInverse.injective (proj_up s)

theorem preserves_up (s : Size d) : Preserves (std d) (std 3) s.up := by
  cases s
  · exact std_up
  · exact fun _ _ => rfl

@[simp] theorem refl_lift (s : Size d) (x : Rn 2) : s.refl (s.lift x) = s.lift x := by
  cases s
  · rfl
  · exact rnRefl_up _

theorem lift_injective (s : Size d) : Injective s.lift := by
  cases s
  · exact injective_id
  · have h : LeftInverse (fun x => (rnSplit x).1) space.lift :=
      fun x => congrArg Prod.fst (rnSplit_up x)
    exact h.injective

theorem up_refl (s : Size d) (x : PC d) :
    s.up (s.refl x.1, s.refl x.2) = pcRefl (s.up x) := by
  cases s
  · exact (pcRefl_up x).symm
  · rfl

theorem up_proj_refl (s : Size d) {x : PC 3} (hx : pcRefl x = x) :
    s.up (s.proj x) = x := by
  cases s
  · apply pcSplit.injective
    change pcSplit (pcUp (pcSplit x).1) = _
    rw [pcSplit_up]
    have e := pcSplit_refl x
    rw [hx] at e
    exact Prod.ext rfl (neg_eq_self.mp (congrArg Prod.snd e.symm)).symm
  · rfl

end Size

theorem pcUp_injective : Injective pcUp := Size.plane.up_injective

section

variable {f : PC 3 → PC 3} {x : PC 2}

theorem planar_eq :
    planar f = Size.plane.proj ∘ (f ∘ pcUp) := rfl

theorem up_planar (h : f (pcRefl (pcUp x)) = pcRefl (f (pcUp x))) :
    pcUp (planar f x) = f (pcUp x) :=
  Size.plane.up_proj_refl (h.symm.trans (congrArg f (pcRefl_up x)))

theorem contDiffAt_planar {k} (hf : ContDiffAt ℝ k f (pcUp x)) :
    ContDiffAt ℝ k (planar f) x :=
  Size.plane.proj.contDiff.contDiffAt.comp x (hf.comp x pcUp.contDiff.contDiffAt)

theorem fderiv_planar (hf : DifferentiableAt ℝ f (pcUp x))
    (hr : ∀ᶠ z in 𝓝 (pcUp x), f (pcRefl z) = pcRefl (f z)) :
    pcUp.comp (fderiv ℝ (planar f) x) = (fderiv ℝ f (pcUp x)).comp pcUp := by
  have e : pcUp ∘ (planar f) =ᶠ[𝓝 x] f ∘ pcUp :=
    (pcUp.continuous.continuousAt.eventually hr).mono (fun _ hy => up_planar hy)
  have h : DifferentiableAt ℝ (planar f) x :=
    Size.plane.proj.differentiableAt.comp x (hf.comp x pcUp.differentiableAt)
  have a := e.fderiv_eq (𝕜 := ℝ)
  rwa [fderiv_comp x pcUp.differentiableAt h, fderiv_comp x hf pcUp.differentiableAt,
    pcUp.fderiv, pcUp.fderiv] at a

theorem preserves_planar {a : ℝ}
    (hf : DifferentiableAt ℝ f (pcUp x))
    (hr : ∀ᶠ z in 𝓝 (pcUp x), f (pcRefl z) = pcRefl (f z))
    (hp : Preserves (a • std 3) (std 3) (fderiv ℝ f (pcUp x))) :
    Preserves (a • std 2) (std 2) (fderiv ℝ (planar f) x) := by
  have hu : Preserves (std 2) (std 3) pcUp := std_up
  apply hu.of_comp_left
  rw [fderiv_planar hf hr]
  exact hp.comp (hu.smul a)

end

namespace Token

theorem slice_cut (t : Token) (s : Size d) :
    (t.slice s).cut = s.up ⁻¹' t.cut := rfl

theorem slice_src (t : Token) (s : Size d) :
    (t.slice s).src = s.up ⁻¹' t.src := rfl

theorem slice_step (t : Token) (s : Size d) :
    (t.slice s).step = s.proj ∘ t.step ∘ s.up := rfl

theorem space_step (t : Token) : (t.slice .space).step = t.step := rfl

theorem plane_step (t : Token) : (t.slice .plane).step = planar t.step := rfl

namespace Valid

variable {t : Token} {s : Size d} {x : PC d} {n : ℕ}

theorem up_step (h : t.Valid) (hx : x ∈ (t.slice s).src) :
    s.up ((t.slice s).step x) = t.step (s.up x) := by
  cases s
  · exact up_planar (h.refl _ hx)
  · rfl

theorem slice (h : t.Valid) (s : Size d) : (t.slice s).Valid where
  cut_open := h.cut_open.preimage s.up.continuous
  src_open := h.src_open.preimage s.up.continuous
  src_sub _ hx := h.src_sub hx
  maps x hx := by
    change s.up _ ∈ t.cut
    rw [h.up_step hx]
    exact h.maps hx
  analytic x hx :=
    s.proj.contDiff.contDiffAt.comp x ((h.analytic _ hx).comp x s.up.contDiff.contDiffAt)
  preserves x hx := by
    cases s
    · rw [plane_step]
      nth_rw 1 [← one_smul ℝ (std 2)]
      exact preserves_planar ((h.analytic _ hx).differentiableAt (by simp))
        (mem_of_superset (h.src_open.mem_nhds hx) (fun _ => h.refl _))
        (by rw [one_smul]; exact h.preserves _ hx)
    · exact h.preserves _ hx

theorem up_iterate (h : t.Valid) (hx : x ∈ (t.slice s).dom n) :
    s.up ((t.slice s).step^[n] x) = t.step^[n] (s.up x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [(h.slice s).dom_succ] at hx
    rw [iterate_succ_apply, iterate_succ_apply, ih hx.2, h.up_step hx.1]

theorem up_dom (h : t.Valid) :
    s.up x ∈ (t.slice .space).dom n ↔ x ∈ (t.slice s).dom n := by
  induction n generalizing x with
  | zero => rw [Section.dom_zero, Section.dom_zero]; rfl
  | succ n ih =>
    rw [(h.slice _).dom_succ, (h.slice s).dom_succ]
    change x ∈ (t.slice s).src ∧ t.step (s.up x) ∈ (t.slice .space).dom n ↔
      _ ∧ (t.slice s).step x ∈ (t.slice s).dom n
    exact and_congr_right fun hx => by rw [← h.up_step hx, ih]

theorem refl_dom_iterate (h : t.Valid) {z : PC 3}
    (hz : z ∈ (t.slice .space).dom n) :
    pcRefl z ∈ (t.slice .space).dom n ∧
      t.step^[n] (pcRefl z) = pcRefl (t.step^[n] z) := by
  induction n generalizing z with
  | zero =>
    rw [Section.dom_zero] at *
    exact ⟨h.cut_refl hz, rfl⟩
  | succ n ih =>
    rw [(h.slice _).dom_succ] at hz ⊢
    obtain ⟨ha, hb⟩ := ih hz.2
    refine ⟨⟨h.src_refl hz.1, ?_⟩, ?_⟩
    · change t.step (pcRefl z) ∈ (t.slice .space).dom n
      rw [h.refl z hz.1]
      exact ha
    · rw [iterate_succ_apply, iterate_succ_apply, h.refl z hz.1]
      exact hb

end Valid

end Token

end OAI.MathematicalPhysics.NewtonianGravity.Two.D
