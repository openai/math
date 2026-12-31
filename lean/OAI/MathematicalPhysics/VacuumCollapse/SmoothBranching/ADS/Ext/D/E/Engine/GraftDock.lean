module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Nylon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Compass

/-!
# Combining WKB inverses on a single oscillator axis

For use during axial reduction (ADS dann; F D). We use common criteria for
both types of waves, even though the constructions of the waves and of their
inverses are different. A dock packages a frequency plan, WKB operators, and
the various **retained** parts (e.g. projected TT parts). We can:

* remove these parts of the response when solving an equation, with no loss
  in the contraction estimates;
* keep qualitative calibration (and recovery criteria) for the *full*
  operators;
* merge two such designs, provided their frequency ranges are separated by
  a lifted symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Axis G.Lyre

/-- Full response; retaining certain pure modes; macroscopic solve
(optionally indexed by date). -/
inductive Ret
  | full
  | wall
  | mac (date : Option ℕ)
deriving DecidableEq

section
variable [Zoom]

/-- Vacuum WKB operator data. A buzz is the part to retain. -/
structure Dock (i : Type) where
  plan : Plan i
  horn : Horn i
  buzz : Ret → Kernel i

namespace Dock

variable {i : Type}

/-- `p` selects the left sector. -/
def merge (g e : Dock i) (p : Clock i → Bool) : Dock i where
  plan := {
    Λ := g.plan.Λ
    range := g.plan.range ∪ e.plan.range
    face k := if p k then g.plan.face k else e.plan.face k
    windows k := if p k then g.plan.windows k else e.plan.windows k
    extra f := g.plan.extra f ∧ e.plan.extra f }
  horn := {
    C k := if p k then g.horn.C k else e.horn.C k
    T k := if p k then g.horn.T k else e.horn.T k }
  buzz r k := if p k then g.buzz r k else e.buzz r k

variable [Finite i]

/-- Trim out the retained part. -/
def trim (d : Dock i) (r : Ret) (y : MP i) : MP i :=
  y - (d.buzz r).play y

/-- Operators giving the remaining response. -/
def ops (d : Dock i) (r : Ret) : Raw.Ops (Clock i) where
  C y := d.trim r (d.horn.ops.C y)
  T y := d.trim r (d.horn.ops.T y)

/-! ## Calibration checks -/

/-- Qualitative checks.

* Pathed: representation by kernels sampling along moves.
* Properness of `extra`: nothing imposed on a waveform invisible at the
  frequencies of this plan.
* Resolution: trim deletes TT, deletes everything or leaves all,
  pointwise through every window.
-/
structure Safe (d : Dock i) : Prop where
  calibrated : d.plan.Calibrated d.horn
  dc : 0 ∉ d.plan.range
  extra_sub {f g} : d.plan.extra f → d.plan.extra g → d.plan.extra (f - g)
  extra_smul (c : KC) {f} : d.plan.extra f → d.plan.extra (c • f)
  extra_void (f) : (∀ k, d.plan.Has k → Clock.mode f k = 0) → d.plan.extra f
  C : Nylon d.horn.C
  T : Nylon d.horn.T
  buzz (r) : Nylon (d.buzz r)
  paths_C : Pathed d.horn.C
  paths_T : Pathed d.horn.T
  paths_buzz (r) : Pathed (d.buzz r)
  full : d.buzz .full = 0
  local_eq (r k) : d.plan.Has k → ∀ (x : K4) (f g : MF), f x = g x →
    d.buzz r k f x = d.buzz r k g x
  resolution (r k) : d.plan.Has k → ∀ w ∈ d.plan.windows k, ∀ z ∈ w.S,
    (∀ y, w.Y (d.buzz r k y) z = 0) ∨
    (∀ y, w.Y (y - d.buzz r k y) z = w.rest y z) ∨
    (∀ y, w.Y (d.buzz r k y) z = w.Y y z)

/-- Strengthened stability checks over U. The driver test hypotheses are
particularly local: for example, the waveform need not have spectrum
contained in this sector. -/
structure Solid (d : Dock i) (U : Set K4) (c ε : ℝ) : Prop where
  cost : 0 ≤ c
  gain : 0 < ε
  entropy (x) : x ∈ U → Clock.Weight (d.plan.here x) c
  checks (k) : d.plan.Has k → ∀ w ∈ d.plan.windows k,
    w.Bounds c ∧ ε ≤ w.fee ∧ w.Wide (w.S ∩ w.chart ⁻¹' U) ∧ w.Closed (w.S ∩ w.chart ⁻¹' U)
  tracks {y : MP i} : Lifts y → (∀ a b, d.plan.extra (fun s => y s a b)) →
    ∀ k, d.plan.Has k → ∀ w ∈ d.plan.windows k, ∀ p,
    w.Weight (w.S ∩ w.chart ⁻¹' U) p (Clock.mode y k) →
    w.Tracks (w.S ∩ w.chart ⁻¹' U) p (Clock.mode y k)

/-- Frequency separation and common cosmological parameters. -/
structure Pair (g e : Dock i) (p : Clock i → Bool) : Prop where
  lambda : g.plan.Λ = e.plan.Λ
  left (k) : g.plan.Has k → p k = true
  right (k) : e.plan.Has k → p k = false
  lifted : LiftsOn (fun k => if p k then (1 : KC) else 0) (Clock.lattice i)

/-- Sector inclusion used to pass to a larger axis. -/
structure Sector (d d' : Dock i) : Prop where
  has {k} : d.plan.Has k → d'.plan.Has k
  basic {f} : d.plan.Basic f → d'.plan.Basic f
  fine {f} : d.plan.Fine f → d'.plan.Fine f
  sliced {f} : d.plan.Basic f → d.plan.Sliced f → d'.plan.Sliced f
  C {f} : d.plan.Basic f → d'.horn.ops.C f = d.horn.ops.C f
  T {f} : d.plan.Basic f → d'.horn.ops.T f = d.horn.ops.T f
  buzz (r) {f} : d.plan.Basic f → (d'.buzz r).play f = (d.buzz r).play f

variable {d d' g e : Dock i} {p : Clock i → Bool}

theorem merge_has {k} :
    (merge g e p).plan.Has k ↔ g.plan.Has k ∨ e.plan.Has k :=
  and_or_left

theorem Pair.has_left (hp : Pair g e p) {k} (hk : p k = true) :
    (merge g e p).plan.Has k ↔ g.plan.Has k :=
  merge_has.trans (or_iff_left fun h => Bool.noConfusion (hk.symm.trans (hp.right k h)))

theorem Pair.has_right (hp : Pair g e p) {k} (hk : p k = false) :
    (merge g e p).plan.Has k ↔ e.plan.Has k :=
  merge_has.trans (or_iff_right fun h => Bool.noConfusion (hk.symm.trans (hp.left k h)))

namespace Safe

variable (h : d.Safe)
include h

theorem trim_full (y : MP i) : d.trim .full y = y := by
  rw [trim, h.full, Kernel.zero_play, Pi.zero_apply, sub_zero]

theorem ops_full : d.ops .full = d.horn.ops := by
  unfold ops
  simp only [h.trim_full]

theorem linear_trim (r) : IsLinearMap KC (d.trim r) :=
  (LinearMap.id - (Kernel.play_linear (h.buzz r).linear).mk' _).isLinear

theorem linearC (r) : IsLinearMap KC (d.ops r).C :=
  (((h.linear_trim r).mk' _).comp ((Kernel.play_linear h.C.linear).mk' _)).isLinear

theorem linearT (r) : IsLinearMap KC (d.ops r).T :=
  (((h.linear_trim r).mk' _).comp ((Kernel.play_linear h.T.linear).mk' _)).isLinear

variable [Axis.Theory] {U : Set K4} {c ε : ℝ}

theorem stable (hs : d.Solid U c ε) : d.plan.Stable U (d.plan.above U) c ε :=
  h.calibrated.stable_above hs.cost hs.gain hs.entropy hs.checks
    (fun _ hy _ k hk w hw _ =>
      hs.tracks hy.fineM_basic.lifts (fun a b => (hy a b).extra) k hk w hw _)

theorem stable_all (hs : d.Solid Set.univ c ε) : d.plan.Stable Set.univ d.plan.all c ε := by
  rw [← Plan.above_univ]
  exact h.stable hs

end Safe
end Dock
end

/-! ## API contract -/

local macro "∀clock " i:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i], $e)

local macro "∀dock " i:ident ppSpace d:ident ", " e:term : term =>
  `(∀clock $i, ∀ {$d : Dock $i}, $e)

local macro "∀safe " i:ident ppSpace d:ident ", " e:term : term =>
  `(∀dock $i $d, Dock.Safe $d → $e)

local macro "∀pair " i:ident ppSpace g:ident ppSpace t:ident ppSpace p:ident ", " e:term : term =>
  `(∀dock $i $g, ∀ {$t $p}, Dock.Pair $g $t $p → $e)

open Dock in
class GraftTheory : Prop where
  path_local : ∀clock i, ∀ {u : Kernel i}, Nylon u →
    (∀ k, CartInt k → ∀ (x : K4) (f g : MF), f x = g x → u k f x = u k g x) →
    Pathed u

  basic_buzz : ∀safe i d, ∀ r {y}, d.plan.Basic y → d.plan.Basic ((d.buzz r).play y)
  mode_buzz : ∀safe i d, ∀ r {y}, d.plan.Basic y → ∀ {k}, CartInt k →
    Clock.mode ((d.buzz r).play y) k = d.buzz r k (Clock.mode y k)
  trimmed : ∀safe i d, ∀ r {y}, d.plan.Basic y → d.plan.Trim y (d.trim r y)
  trim_trim : ∀safe i d, ∀ r {y}, d.plan.Basic y →
    d.trim r (d.trim r y) = d.trim r y
  contractsOn : ∀safe i d, ∀ {U s c ε}, d.plan.Stable U s c ε →
    ∀ r, ∀ Λ ∈ d.plan.Λ, (d.ops r).ContractsOn d.plan.zone Λ U
      (300 * c) ε (d.plan.wtOn U s c)
  solid_weaken : ∀dock i d, ∀ {U c c' ε ε'}, d.Solid U c ε →
    c ≤ c' → ε' ≤ ε → 0 < ε' → d.Solid U c' ε'

  safe : ∀pair i g e p, g.Safe → e.Safe → (merge g e p).Safe
  solid : ∀pair i g e p, ∀ {U c ε}, g.Solid U c ε → e.Solid U c ε →
    (merge g e p).Solid U c ε
  background : ∀pair i g e p, ∀ {x}, (merge g e p).plan.Background x ↔
    g.plan.Background x ∧ e.plan.Background x
  sector_left : ∀pair i g e p, g.Safe → e.Safe → Sector g (merge g e p)
  sector_right : ∀pair i g e p, g.Safe → e.Safe → Sector e (merge g e p)
  swap : ∀pair i g e p, Pair e g (!p ·) ∧ merge g e p = merge e g (!p ·)

/-! ## Consequences -/

namespace Dock

namespace Pair
export GraftTheory (safe solid background sector_left sector_right swap)
end Pair

variable [Zoom] {i : Type} [Finite i] {d : Dock i} {y : MP i}

namespace Safe
export GraftTheory (basic_buzz mode_buzz trimmed trim_trim contractsOn)

variable [GraftTheory] (h : d.Safe)
include h

theorem basic_trim (r) (hy : d.plan.Basic y) : d.plan.Basic (d.trim r y) :=
  hy.sub (h.basic_buzz r hy)

theorem buzz_trim (r) (hy : d.plan.Basic y) : (d.buzz r).play (d.trim r y) = 0 :=
  sub_eq_self.mp (h.trim_trim r hy)

theorem sliced_trim (r) (hy : d.plan.Basic y) (hs : d.plan.Sliced y) :
    d.plan.Sliced (d.trim r y) :=
  h.calibrated.trim_sliced (h.trimmed r hy) hs

variable [Axis.Theory]

theorem C_response (r) (hy : d.plan.Basic y) :
    d.plan.Basic ((d.ops r).C y) ∧ d.plan.Sliced ((d.ops r).C y) :=
  let e := h.calibrated.C_response hy
  ⟨h.basic_trim _ e.1, h.sliced_trim _ e.1 e.2⟩

theorem T_response (r) (hy : d.plan.Basic y) :
    d.plan.Basic ((d.ops r).T y) ∧ d.plan.Sliced ((d.ops r).T y) :=
  let e := h.calibrated.T_response hy
  ⟨h.basic_trim _ e.1, h.sliced_trim _ e.1 e.2⟩

theorem contracts {c ε} (hs : d.Solid Set.univ c ε) (r) (Λ) (hΛ : Λ ∈ d.plan.Λ) :
    (d.ops r).Contracts d.plan.zone Λ (300 * c) ε (d.plan.wt c) :=
  Raw.Ops.contractsOn_univ_iff.mp (h.contractsOn (h.stable_all hs) r Λ hΛ)

end Safe

theorem Solid.weaken [GraftTheory] {U c c' ε ε'} (hs : d.Solid U c ε)
    (hc : c ≤ c') (he : ε' ≤ ε) (hp : 0 < ε') : d.Solid U c' ε' :=
  GraftTheory.solid_weaken hs hc he hp

namespace Sector
variable {e : Dock i} (h : Sector d e)
include h

theorem fineM (hy : d.plan.FineM y) : e.plan.FineM y :=
  fun a b => h.fine (hy a b)

theorem trim (r) (hy : d.plan.Basic y) : e.trim r y = d.trim r y :=
  congrArg (y - ·) (h.buzz _ hy)

variable [Axis.Theory]

theorem saneY (hy : d.plan.zone.saneY y) : e.plan.zone.saneY y :=
  ⟨h.fineM hy.1, h.sliced hy.1.fineM_basic hy.2⟩

theorem ops_C (hd : d.Safe) (r) (hy : d.plan.Basic y) :
    (e.ops r).C y = (d.ops r).C y :=
  (congrArg (e.trim r) (h.C hy)).trans (h.trim _ (hd.calibrated.C_response hy).1)

theorem ops_T (hd : d.Safe) (r) (hy : d.plan.Basic y) :
    (e.ops r).T y = (d.ops r).T y :=
  (congrArg (e.trim r) (h.T hy)).trans (h.trim _ (hd.calibrated.T_response hy).1)

end Sector
end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
