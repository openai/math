module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Background properties of the free spectral station

Return hypotheses, depletion on auxiliaries, and persistence below a
spectral cut. The properties not talking about the spectrum
(`Base`) are robust already in *low* norms on the expanding side,
where we need this extra flexibility. Armor and spectral frames
require stronger control here (in other applications one can instead
use an unchanged core and finite propagation).

We use cubical gauges for the perturbation bounds, compatible with the
chamber stability theory.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

namespace East

/-- Low convergence (relevant non-target settings uniformly, field in C¹). -/
structure Weak (P : ℝ) (k : ℕ) (s : Setup) (u : U) (s' : Hy Setup) (u' : Hy U) : Prop where
  no_alloc : Ev (s'.na = 0)
  setup : Ev (s'.RightE k P)
  tail : ((fun t x => (s'.localS t x).2) - fun t x => (s.localS t x).2) ≺₀g[Iso 0 univ] 1
  profile : Ev (Profile k u')
  periodic : Ev (Function.Periodic u' P)
  field : u' - u ≺₀g[Iso 1 univ] 1

/-- Full convergence. -/
structure Close (P : ℝ) (k : ℕ) (s : Setup) (u : U) (s' : Hy Setup) (u' : Hy U) : Prop where
  keys : Ev (s.Keys s')
  setup : Ev (s'.RightE k P)
  wires : s'.wires - s.wires ≺₀g[Setup.iso k] 1
  profile : Ev (Profile k u')
  periodic : Ev (Function.Periodic u' P)
  field : u' - u ≺₀g[Iso k univ] 1

/-- Consequences and persistence of the station background conditions
(armor does not enter the hypotheses for most of these). -/
class BaseAPI : Prop where
  mono {θ γ P k s u} (h : Base θ γ P k s u)
      {j} (lo : 600000 ≤ j) (hi : j ≤ k) :
    Base θ γ P j s u
  «repeat» {θ γ P k s u} (h : Base θ γ P k s u) {n : ℕ} (hn : 0 < n) :
    Base θ γ (n * P) k s u

  strong {θ γ P k s u} (h : Base θ γ P k s u) : Strong γ P (cell s u) k
  cold {θ γ P k s u} (h : Base θ γ P k s u) {j : ℕ} (lo : 1 ≤ j) (hi : j ≤ k) :
    Cold γ P (cell s u) j

  frozen {θ γ P k s u} (h : Base θ γ P k s u)
      {β : ℝ} (hb : -0.1 ≤ β) {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k) :
    (ret γ P β s u).Frozen r
  auxFrozen {θ γ P k s u} (h : Base θ γ P k s u)
      (a) {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k) :
    (aux γ P s u a).Frozen r

  armored_iff {θ γ P k s u} (h : Base θ γ P k s u) :
    ((s.expand 0).Armored u core shop ↔ ∀ a, (aux γ P s u a).past = ⊥)

  weak {θ γ P k s u} (h : Base θ γ P k s u) {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') :
    Weak P k s u s' u'
  lower {P k s u} {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') {j} (hj : j ≤ k) :
    Close P j s u s' u'
  close_self {θ γ P k s u} (h : Base θ γ P k s u) : Close P k s u s u
  weak_persist {θ γ P k s u} (h : Base θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Weak P k s u s' u') :
    Ev (Base θ γ P k s' u')
  hubNear {θ γ P k s u} (h : Base θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') :
    HubNear γ P (cell s u) k (cell s' u')
  limit {θ γ P k s u} (h : Base θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') (β : ℝ)
      {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k) :
    (ret γ P β s u).Limit r (ret γ P β s' u')
  persist {θ γ P k s u} (h : Stable θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') :
    Ev (Stable θ γ P k s' u')

namespace Close

export BaseAPI (lower)
end Close

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : U}

theorem Base.level (h : Base θ γ P k s u)
    {j} (lo : 600000 ≤ j) (hi : 10 * j ≤ 8 * θ.S)
    (hs : s.RightE j P) (hu : Profile j u) :
    Base θ γ P j s u :=
  { h with low := lo, high := hi
           hall := ⟨{h.hall.studio with setup := hs}, hu, h.hall.periodic⟩ }

theorem Stable.level (h : Stable θ γ P k s u)
    {j} (lo : 600000 ≤ j) (hi : 10 * j ≤ 8 * θ.S)
    (hs : s.RightE j P) (hu : Profile j u) :
    Stable θ γ P j s u := ⟨h.toBase.level lo hi hs hu, h.armored⟩

variable [BaseAPI]

namespace Base

export BaseAPI (mono «repeat» strong cold frozen auxFrozen armored_iff close_self
  weak weak_persist hubNear limit)

theorem hub (h : Base θ γ P k s u) : Hub γ P (cell s u) k := h.strong.hub

theorem persist (h : Base θ γ P k s u)
    {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') :
    Ev (Base θ γ P k s' u') :=
  h.weak_persist (h.weak hc)

end Base

namespace Stable

export BaseAPI (persist)

theorem mono (h : Stable θ γ P k s u) {j} (lo : 600000 ≤ j) (hi : j ≤ k) :
    Stable θ γ P j s u :=
  ⟨h.toBase.mono lo hi, h.armored⟩

theorem «repeat» (h : Stable θ γ P k s u) {n : ℕ} (hn : 0 < n) :
    Stable θ γ (n * P) k s u :=
  ⟨h.toBase.repeat hn, h.armored⟩

theorem auxPast (h : Stable θ γ P k s u) (a) : (aux γ P s u a).past = ⊥ :=
  h.toBase.armored_iff.mp h.armored a

theorem auxGap (h : Stable θ γ P k s u) (a) : (aux γ P s u a).gap :=
  Green.gap_of_zero (h.auxPast a)

end Stable

end East

/-!
## Working with a frame

Direct consequences of the stationary return API for the chamber frame.
-/

namespace East

/-- Working level for seam return theory. -/
abbrev precision (k : ℕ) : ℝ := k - 20

variable {θ : Turf} {γ : ℕ} {P : ℝ} {k : ℕ} {s : Setup} {u : U}
  {β : ℝ} {d : ℕ} {R : Reader d} {m : ℕ}
  {s' : Hy Setup} {u' : Hy U}

namespace Base

theorem le_precision (h : Base θ γ P k s u) :
    Machine.threshold ≤ precision k := by
  apply le_sub_iff_add_le.mpr
  refine le_trans ?_ (Nat.cast_le.mpr h.low)
  norm_num [Machine.threshold]

theorem precision_hi : precision k + 20 ≤ k :=
  (sub_add_cancel _ _).le

variable [BaseAPI] (h : Base θ γ P k s u)
include h

theorem frozen_ret (hb : -0.1 ≤ β) :
    (ret γ P β s u).Frozen (precision k) :=
  h.frozen hb h.le_precision precision_hi

theorem frozen_aux (a) :
    (aux γ P s u a).Frozen (precision k) :=
  h.auxFrozen a h.le_precision precision_hi

theorem limit_ret (hc : Close P k s u s' u') (β : ℝ) :
    (ret γ P β s u).Limit (precision k) (ret γ P β s' u') :=
  h.limit hc β h.le_precision precision_hi

end Base

namespace Frame

variable (h : Frame θ γ P k s u β R)
include h

theorem level {j : ℕ} (lo : 600000 ≤ j) (hi : 10*j ≤ 8*θ.S)
    (hs : s.RightE j P) (hu : Profile j u) :
    Frame θ γ P j s u β R :=
  ⟨h.toStable.level lo hi hs hu, h.rate, h.gap, h.reads⟩

variable [BaseAPI]

theorem mono {j : ℕ} (lo : 600000 ≤ j) (hi : j ≤ k) :
    Frame θ γ P j s u β R :=
  ⟨h.toStable.mono lo hi, h.rate, h.gap, h.reads⟩

theorem frozen :
    (ret γ P β s u).Frozen (precision k) :=
  h.frozen_ret h.rate

theorem packet :
    Square.Packet γ P β (cell s u) k R where
  firm := h.strong.toFirm
  frozen := h.frozen
  gap := h.gap
  reads := h.reads

variable [Return.API]

theorem atGap :
    (ret γ P β s u).AtGap (precision k) :=
  h.frozen.spectral.atGap h.gap

theorem facts :
    (ret γ P β s u).FrameFacts (precision k) R :=
  h.atGap.frame h.reads

theorem reprise (hm : 0 < m) :
    (ret γ P β s u).Reprise (precision k) m :=
  h.atGap.reprise hm

theorem «repeat» (hm : 0 < m) :
    Frame θ γ (m * P) k s u β R :=
  ⟨h.toStable.repeat hm, h.rate, (h.reprise hm).gap, ((h.reprise hm).frame h.reads).1⟩

theorem repeat_action (hm : 0 < m) :
    (ret γ (m * P) β s u).action R = ((ret γ P β s u).action R)^m :=
  ((h.reprise hm).frame h.reads).2.2.1

theorem nearby (hc : Close P k s u s' u') :
    (ret γ P β s u).FrameNearby (precision k) R (ret γ P β s' u') :=
  h.atGap.frame_nearby h.reads (h.limit_ret hc β)

theorem persist (hc : Close P k s u s' u') :
    Ev (Frame θ γ P k s' u' β R) := by
  filter_upwards [h.toStable.persist hc, (h.nearby hc).reads,
    (h.atGap.nearby (h.limit_ret hc β)).gap]
    using fun _ hs hr hg => ⟨hs, h.rate, hg, hr⟩

end Frame

end East

/-! ## Analogous properties in the shrinking chamber -/

namespace West

/-- Full convergence. -/
structure Close (P : ℝ) (k : ℕ) (s : Setup) (u : U) (s' : Hy Setup) (u' : Hy U) : Prop where
  keys : Ev (s.Keys s')
  setup : Ev (s'.RightI k P)
  wires : s'.wires - s.wires ≺₀g[Setup.iso k] 1
  profile : Ev (Profile k u')
  periodic : Ev (Function.Periodic u' P)
  field : u' - u ≺₀g[Iso k univ] 1

/-- Consequences and persistence of the station background conditions
(armor does not enter the hypotheses for most of these). -/
class BaseAPI : Prop where
  mono {θ γ P k s u} (h : Base θ γ P k s u)
      {j : ℕ} (lo : 600000 ≤ j) (hi : j ≤ k) :
    Base θ γ P j s u
  frozen {θ γ P k s u} (h : Base θ γ P k s u)
      {β : ℝ} {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k)
      (budget : 1 + (1.1 / θ.S) * (r+1) ≤ β) :
    (ret γ P β s u).Frozen r
  auxFrozen {θ γ P k s u} (h : Base θ γ P k s u)
      (a) {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k)
      (budget : r+1 ≤ 2 * θ.S) :
    (aux γ P s u a).Frozen r

  auxPast {θ γ P k s u} (h : Stable θ γ P k s u) (a) :
    (aux γ P s u a).past = ⊥

  lower {P k s u} {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') {j : ℕ} (hj : j ≤ k) :
    Close P j s u s' u'
  close_self {θ γ P k s u} (h : Base θ γ P k s u) : Close P k s u s u
  limit {θ γ P k s u} (h : Base θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') (β : ℝ)
      {r : ℝ} (lo : Machine.threshold ≤ r) (hi : r + 20 ≤ k) :
    (ret γ P β s u).Limit r (ret γ P β s' u')
  persist {θ γ P k s u} (h : Stable θ γ P k s u)
      {s' : Hy Setup} {u' : Hy U} (hc : Close P k s u s' u') :
    Ev (Stable θ γ P k s' u')

namespace Close

export BaseAPI (lower)
end Close

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : U}
variable [BaseAPI]

namespace Base

export BaseAPI (mono frozen auxFrozen close_self limit)
end Base

namespace Stable

export BaseAPI (auxPast persist)

theorem mono (h : Stable θ γ P k s u) {j : ℕ} (lo : 600000 ≤ j) (hi : j ≤ k) :
    Stable θ γ P j s u :=
  ⟨h.toBase.mono lo hi, h.armored⟩

theorem auxGap (h : Stable θ γ P k s u) (a) : (aux γ P s u a).gap :=
  Green.gap_of_zero (h.auxPast a)

end Stable

end West

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
