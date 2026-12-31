module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Supported constraint patching with residual columns

For implantations as in ADc3 and related repairs in ADS. This API is a variant
of the Zd1 argument. It allows both residual columns and symmetry conditions.
Also included: tame estimates (in the given coordinates) and the usual flat
moments. Compare `Constraint` for basic definitions; in particular `Res`
is the modified constraint residual applied to ordinary (metric, second form)
data. Its argument `Λ` is the cosmological constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch

set_option autoImplicit false
@[expose] public section
noncomputable section

open Constraint PDE Set Function Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology

/-! ## Regions -/

/-- Compact patching region with connected interior and the cone property. -/
structure Region (D : Set (V 3)) : Prop where
  compact : IsCompact D
  interior_connected : IsConnected (interior D)
  cone (x : V 3) (hx : x ∈ D) :
    ∃ v, ∀ᶠ z : V 3 × V 3 in 𝓝 (x, v),
      z.1 ∈ D → ∀ t ∈ Ioc (0 : ℝ) 1, z.1 + t • z.2 ∈ D

/-- Closed Euclidean annulus or ball (for `a ≤ 0`). -/
def shell (a b : ℝ) : Set (V 3) := rad ⁻¹' Icc a b

/-- Remove two antipodal open balls from a region. -/
def hollow (D : Set (V 3)) (c : V 3) (r : ℝ) : Set (V 3) :=
  {x ∈ D | r ≤ rad (x - c) ∧ r ≤ rad (x + c)}

/-- Remove one open ball. -/
def excise (D : Set (V 3)) (c : V 3) (r : ℝ) : Set (V 3) :=
  {x ∈ D | r ≤ rad (x - c)}

def Central (D : Set (V 3)) : Prop := ∀ ⦃x⦄, x ∈ D → -x ∈ D

/-! ## Symmetries -/

/-- Time reversal of data. -/
def turn (v : Data) : Data := fun x => ((v x).1, -(v x).2)

/-- Spatial reflection through the origin. -/
def mirror (v : Data) : Data := fun x => v (-x)

/-- Time reversal action on sources. -/
def turnS (f : Source) : Source := fun x => ((f x).1, -(f x).2)

/-- Spatial reflection action on sources. -/
def mirrorS (f : Source) : Source := fun x => turnS f (-x)

/-! ## Solver -/

/-- Regularity and algebraic validity on an open set. -/
structure Good (U : Set (V 3)) (v : Data) : Prop where
  smooth : ContDiffOn ℝ ∞ v U
  valid (x) (hx : x ∈ U) : v.ValidAt x

/-- A space `S` of auxiliary residuals detecting the entire formal-adjoint kernel. -/
structure Detects (Λ₀ : ℝ) (w : Data) (D : Set (V 3)) (S : Submodule ℝ Source) : Prop where
  cols (g) (hg : g ∈ S) : ContDiff ℝ ∞ g ∧ tsupport g ⊆ interior D
  detects (y) (hy : AdjKernel Λ₀ w y (interior D))
    (orth : ∀ g ∈ S, ∫ x, Adj.pair y g x = 0) : EqOn y 0 (interior D)

/-- Inputs: `w` reference data; `v` close in low derivatives;
`f` a supported residual increment. -/
structure Small (Λ₀ : ℝ) (w : Data) (D U : Set (V 3)) (δ : ℝ)
    (Λ : ℝ) (v : Data) (f : Source) : Prop where
  cosmo : |Λ - Λ₀| ≤ δ
  good : Good U v
  near : CBall 10 U (v - w) δ
  smooth : ContDiff ℝ ∞ f
  supp : support f ⊆ D
  low : CBall 10 univ f δ

abbrev Map := ℝ → Data → Source → Data

/-- Tame continuity estimate. Both inputs are bounded by `Q` in the high norm,
their difference bounded by `b` in low norms and `Q * b` in high norms. -/
def Lip (Λ₀ : ℝ) (w : Data) (D U : Set (V 3)) (δ : ℝ) (corr : Map) (m : ℕ) (C : ℝ) : Prop :=
  ∀ {Λ Λ' v v' f f'}, Small Λ₀ w D U δ Λ v f → Small Λ₀ w D U δ Λ' v' f' →
  ∀ {Q}, 1 ≤ Q →
    CBall (m + 10) U (v - w) Q → CBall (m + 10) univ f Q →
    CBall (m + 10) U (v' - w) Q → CBall (m + 10) univ f' Q →
  ∀ {b}, |Λ - Λ'| ≤ b → CBall 10 U (v - v') b → CBall 10 univ (f - f') b →
    CBall (m + 10) U (v - v') (Q * b) → CBall (m + 10) univ (f - f') (Q * b) →
    CBall m univ (corr Λ v f - corr Λ' v' f') (C * Q * b)

/-- Output correction requirements. Symmetry applies whenever the problem
is invariant (`w` need only be invariant on `U`). -/
structure Solves (Λ₀ : ℝ) (w : Data) (D U : Set (V 3))
    (S : Submodule ℝ Source) (δ : ℝ) (corr : Map) : Prop where
  zero {Λ v} (h : Small Λ₀ w D U δ Λ v 0) : corr Λ v 0 = 0
  smooth {Λ v f} (h : Small Λ₀ w D U δ Λ v f) : ContDiff ℝ ∞ (corr Λ v f)
  good {Λ v f} (h : Small Λ₀ w D U δ Λ v f) : Good U (v + corr Λ v f)
  supp {Λ v f} (h : Small Λ₀ w D U δ Λ v f) : support (corr Λ v f) ⊆ D
  col {Λ v f} (h : Small Λ₀ w D U δ Λ v f) : Res Λ (v + corr Λ v f) - Res Λ v - f ∈ S
  time {Λ v v' f} (h : Small Λ₀ w D U δ Λ v f) (h' : Small Λ₀ w D U δ Λ v' (turnS f))
    (hw : EqOn (turn w) w U) (hs : ∀ g ∈ S, turnS g ∈ S) (hv : EqOn (turn v) v' U) :
    turn (corr Λ v f) = corr Λ v' (turnS f)
  parity {Λ v v' f} (h : Small Λ₀ w D U δ Λ v f) (h' : Small Λ₀ w D U δ Λ v' (mirrorS f))
    (hd : Central D) (hu : Central U)
    (hw : EqOn (mirror w) w U) (hs : ∀ g ∈ S, mirrorS g ∈ S) (hv : EqOn (mirror v) v' U) :
    mirror (corr Λ v f) = corr Λ v' (mirrorS f)
  estimate (m : ℕ) : ∃ C > 0, Lip Λ₀ w D U δ corr m C

/-! ## Flat moments -/

def mass (f : Source) : ℝ := ∫ x, (f x).1

def boost (f : Source) (i : Fin 3) : ℝ := ∫ x, x i * (f x).1

def momentum (f : Source) (i : Fin 3) : ℝ := ∫ x, (f x).2 i

def rotation (f : Source) (i j : Fin 3) : ℝ :=
  ∫ x, x i * (f x).2 j - x j * (f x).2 i

structure NoMoments (f : Source) : Prop where
  mass : mass f = 0
  boost (i) : boost f i = 0
  momentum (i) : momentum f i = 0
  rotation (i j) : rotation f i j = 0

/-- Linearization at Euclidean data and zero cosmological constant.
Note sign choice in `Res`: first entry is minus the usual linearized scalar curvature. -/
def flatL (v : Data) : Source :=
  L fun x => ((v.h x).trace • 1 - v.h x, v.k x - (v.k x).trace • 1)

structure FlatColumns (D : Set (V 3)) (S : Submodule ℝ Source) : Prop where
  detection : Detects 0 Data.euclidean D S
  separates : ∀ g ∈ S, NoMoments g → g = 0
  time : ∀ g ∈ S, turnS g ∈ S
  parity : Central D → ∀ g ∈ S, mirrorS g ∈ S

/-! ## API -/

class API : Prop where
  /-- Patch with residual columns. -/
  solve {Λ₀ : ℝ} {w : Data} {D U : Set (V 3)} {S : Submodule ℝ Source}
    (hd : Region D) (hu : IsOpen U) (sub : D ⊆ U)
    (hw : Good U w) (hs : Detects Λ₀ w D S) :
    ∃ δ > 0, ∃ corr, Solves Λ₀ w D U S δ corr

  /-- No need for columns if a small patch kills the adjoint kernel. -/
  none {Λ₀ : ℝ} {w : Data} {D V' : Set (V 3)}
    (hd : Region D) (hw : Good (interior D) w)
    (ho : IsOpen V') (hv : V'.Nonempty) (hs : V' ⊆ D)
    (h : ∀ y, AdjKernel Λ₀ w y V' → EqOn y 0 V') :
    Detects Λ₀ w D ⊥

  /-- Flat case: columns with independent moments. -/
  flat {D : Set (V 3)} (hd : Region D) : ∃ S, FlatColumns D S

  cancellation {v : Pair} (hs : IsSymm v) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : NoMoments (L v)
  flat_cancellation {v : Data} (hs : IsSymm v) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : NoMoments (flatL v)
  flat_estimate :
    ∃ δ > 0, ∃ C > 0, ∀ {Λ a : ℝ} {U : Set (V 3)} {x : V 3} {v v' : Data},
      IsOpen U → x ∈ U → Good U v → Good U v' → a ≤ δ → |Λ| ≤ a →
      jnorm 2 (v - Data.euclidean) x ≤ a → jnorm 2 (v' - Data.euclidean) x ≤ a →
      ‖Res Λ v x - Res Λ v' x - flatL (v - v') x‖ ≤ C * a * jnorm 2 (v - v') x
  parity_cancellation {f : Source} (hp : mirrorS f = f) (hm : mass f = 0)
    (hr : ∀ i j, rotation f i j = 0) : NoMoments f

  shell {a b : ℝ} (hb : 0 < b) (hab : a < b) : Region (shell a b)
  excise {D : Set (V 3)} {c : V 3} {r : ℝ} (hd : Region D) (hr : 0 < r)
    (sub : {x | rad (x - c) ≤ r} ⊆ interior D) : Region (excise D c r)
  hollow {D : Set (V 3)} {c : V 3} {r : ℝ} (hd : Region D) (h : Central D)
    (hr : 0 < r) (hc : r < rad c)
    (sub : {x | rad (x - c) ≤ r} ⊆ interior D) : Region (hollow D c r)

  res_turn (Λ : ℝ) {U : Set (V 3)} {v : Data} (hu : IsOpen U) (hv : Good U v) :
    EqOn (Res Λ (turn v)) (turnS (Res Λ v)) U
  res_mirror (Λ : ℝ) {U : Set (V 3)} {v : Data} (hu : IsOpen U) (hv : Good U v) :
    EqOn (Res Λ (mirror v)) (mirrorS (Res Λ v)) ((- ·) ⁻¹' U)

/-! ## Basic lemmas -/

theorem res_congr [SecondAPI] (Λ : ℝ) {x} {v v' : Data} (h : v =ᶠ[𝓝 x] v') :
    Res Λ v x = Res Λ v' x := by
  have h1 : fst v =ᶠ[𝓝 x] fst v' := h.mono fun _ he => congrArg Prod.fst he
  have h2 : snd v =ᶠ[𝓝 x] snd v' := h.mono fun _ he => congrArg Prod.snd he
  rw [Res, Res, Coord.ham_congr h1 h2, Coord.mom_congr h1 h2, h1.self_of_nhds]

theorem res_zero_at (Λ : ℝ) {x} {v : Data} (hv : v.ValidAt x) :
    Res Λ v x = 0 ↔ Coord.ham v.h v.k x = 2 * Λ ∧ Coord.mom v.h v.k x = 0 := by
  have hu : IsUnit (fst v x) := hv.pos.isUnit
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [Res, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero_iff_left (neg_ne_zero.mpr hd),
      sub_eq_zero, (Matrix.mulVec_injective_of_isUnit
        (Matrix.isUnit_nonsing_inv_iff.mpr hu)).eq_iff' (Matrix.mulVec_zero _)]
  rfl

theorem central_shell (a b : ℝ) : Central (shell a b) :=
  fun x hx => by change rad (-x) ∈ Icc a b; rw [rad_neg]; exact hx

theorem Central.hollow {D} (h : Central D) (c : V 3) (r : ℝ) :
    Central (hollow D c r) := by
  intro x hx
  exact ⟨h hx.1, by rw [← neg_add', rad_neg]; exact hx.2.2,
    by rw [add_comm, ← sub_eq_add_neg, ← neg_sub, rad_neg]; exact hx.2.1⟩

theorem good_euclidean (U : Set (V 3)) : Good U Data.euclidean :=
  ⟨contDiffOn_const, fun x _ => Data.validAt_euclidean x⟩

variable {Λ₀ Λ δ : ℝ} {D U : Set (V 3)} {w v : Data} {S : Submodule ℝ Source}
  {corr : Map} {f : Source}

theorem Small.zero (h : Small Λ₀ w D U δ Λ v f) : Small Λ₀ w D U δ Λ v 0 :=
  { h with smooth := contDiff_const, supp := by simp, low := CBall.zero.mono h.low.nonneg }

theorem Solves.bound (h : Solves Λ₀ w D U S δ corr) {m C}
    (lip : Lip Λ₀ w D U δ corr m C)
    (hi : Small Λ₀ w D U δ Λ v f)
    {Q} (hQ : 1 ≤ Q)
    (hv : CBall (m + 10) U (v - w) Q) (hf : CBall (m + 10) univ f Q)
    {b} (hb : CBall 10 univ f b) (hb' : CBall (m + 10) univ f (Q * b)) :
    CBall m univ (corr Λ v f) (C * Q * b) := by
  rw [← sub_zero (corr Λ v f), ← h.zero hi.zero]
  refine lip hi hi.zero hQ hv hf hv (CBall.zero.mono hf.nonneg) ?_ ?_ ?_ ?_ ?_
  · rw [sub_self, abs_zero]; exact hb.nonneg
  · rw [sub_self]; exact CBall.zero.mono hb.nonneg
  · rwa [sub_zero]
  · rw [sub_self]; exact CBall.zero.mono hb'.nonneg
  · rwa [sub_zero]

theorem Solves.turn_eq (h : Solves Λ₀ w D U S δ corr)
    (hi : Small Λ₀ w D U δ Λ v f)
    (hw : EqOn (turn w) w U) (hs : ∀ g ∈ S, turnS g ∈ S)
    (hv : EqOn (turn v) v U) (hf : turnS f = f) :
    turn (corr Λ v f) = corr Λ v f := by
  rw [h.time hi _ hw hs hv, hf]
  rwa [hf]

theorem Solves.mirror_eq (h : Solves Λ₀ w D U S δ corr)
    (hi : Small Λ₀ w D U δ Λ v f)
    (hd : Central D) (hu : Central U)
    (hw : EqOn (mirror w) w U) (hs : ∀ g ∈ S, mirrorS g ∈ S)
    (hv : EqOn (mirror v) v U) (hf : mirrorS f = f) :
    mirror (corr Λ v f) = corr Λ v f := by
  rw [h.parity hi _ hd hu hw hs hv, hf]
  rwa [hf]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch
