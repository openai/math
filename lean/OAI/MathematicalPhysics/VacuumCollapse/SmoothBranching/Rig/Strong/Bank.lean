module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Strings

/-!
# Banks and itineraries on a cycle (Nf)

The certificate for the scalar recurrence on a tuned cycle has two parts:

* `Spindle`: the center and the two banks. These are local, exact
  solutions, organized one step at a time.
* `Verdict`: what can be said about arbitrary matched chains, even far
  from those solutions.

A **label** is the value of the center coordinate, based at tick zero of
the current period; it changes by the scalar map `f` on crossing a
period boundary. The future (stable) bank gives the leg data for given
label and left transverse coordinate; the resulting right coordinate
can be fed into the next bank with the new label. Similarly the past
(unstable) bank processes data in reverse. Following the center is a
special case of each, where both banks give the same chain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Hb Set Filter
open scoped Topology FastInstances

/-- Cycle tick. -/
abbrev cy (j : Node) (i : ℤ) : Tick := ⟨.cy j, i⟩

/-- Outer (prescribed) transverse coordinate. -/
def outer (s : End) (q : Ends) : V 2 := match s with
  | .stable => q.1.2
  | .unstable => q.2

/-- Inner (propagated) transverse coordinate. -/
def hand (s : End) (q : Ends) : V 2 := match s with
  | .stable => q.2
  | .unstable => q.1.2

attribute [simp] outer.eq_1 outer.eq_2 hand.eq_1 hand.eq_2

namespace Strings

variable (X : Strings)

/-- State at outer end. -/
def port (s : End) (t : Tick) (q : Ends) : Phase := match s with
  | .stable => launch (X.E t) q
  | .unstable => land (X.E t) q

@[simp] theorem port_x (s : End) (t : Tick) (q : Ends) : (X.port s t q).1.2 = outer s q := by
  cases s <;> rfl

/-- Longitudinal displacement at outer end from the tuned chord. -/
def lift (s : End) (t : Tick) (q : Ends) : ℝ :=
  (X.port s t q).1.1 - (X.port s t (X.chord t)).1.1

def height : ℝ := X.k.h * X.ε

def span : ℝ := 8 * X.height

/-- Label used for connections through apertures. -/
def key (s : End) : ℝ := signed s X.height

def patch : Set Pos := {p | |p.1| ≤ X.span ∧ ‖p.2‖ ≤ X.k.R}

/-- Data near the prescribed height (or its negative for an outlet).
These are necessary conditions in an itinerary through an aperture. -/
def Lip (s : End) (t : Tick) (q : Ends) : Prop :=
  |X.lift s t q - X.key s| ≤ X.height / 5 ∧ ‖outer s q‖ ≤ X.k.R

/-- Range for matching through chains; includes a bound at both ends. -/
def Fits (B : ℝ) (t : Tick) (q : Ends) : Prop :=
  ‖q‖ ≤ B ∧ |X.E t q| ≤ B

theorem Fits.mono {X : Strings} {t : Tick} {q : Ends} {A B : ℝ}
    (h : X.Fits A t q) (hAB : A ≤ B) : X.Fits B t q :=
  ⟨h.1.trans hAB, h.2.trans hAB⟩

/-- Local stitch equation at the corner *after* the `i`th leg. -/
def Pair (j : Node) (i : ℤ) (q q' : Ends) : Prop :=
  X.Stitch (cy j (i + 1)) q q'

theorem pair_iff (j : Node) (i : ℤ) (q q' : Ends) :
    X.Pair j i q q' ↔ Join (X.T (cy j (i + 1)))
      (land (X.E (cy j i)) q) (launch (X.E (cy j (i + 1))) q') := by
  rw [Pair, cy, stitch_cy, add_sub_cancel_right]

/-- Legs of a chain have indices in the set `I`; data outside are ignored. -/
structure Chain (B : ℝ) (j : Node) (I : Set ℤ) (q : ℤ → Ends) : Prop where
  fits {i} : i ∈ I → X.Fits B (cy j i) (q i)
  pair {i} : i ∈ I → i + 1 ∈ I → X.Pair j i (q i) (q (i + 1))

/-- Convergence measured on the subsequence of seam legs. -/
def Settles (j : Node) (l : Filter ℤ) (q : ℤ → Ends) : Prop :=
  Tendsto (fun n => q (n * X.s.N)) l (𝓝 (X.chord (cy j 0)))

def Slow (j : Node) (l : Filter ℤ) (q : ℤ → Ends) : Prop :=
  ¬ Tendsto (fun n : ℤ => (n : ℝ) * dist (q (n * X.s.N)) (X.chord (cy j 0))) l (𝓝 0)

structure Verdict (B : ℝ) (j : Node) : Prop where
  full {q} : X.Chain B j univ q → ∀ i, q i = X.chord (cy j i)
  future {a q} : X.Chain B j (Ici a) q →
    X.Settles j atTop q ∧ (X.Lip .stable (cy j a) (q a) → X.Slow j atTop q)
  past {a q} : X.Chain B j (Iic a) q →
    X.Settles j atBot q ∧ (X.Lip .unstable (cy j a) (q a) → X.Slow j atBot q)
  block {a b q} : a ≤ b → X.Chain B j (Icc a b) q →
    X.Lip .stable (cy j a) (q a) → X.Lip .unstable (cy j b) (q b) → False

end Strings

/-- Center and banks for one cycle. -/
structure Spindle where
  f : ℝ → ℝ
  center : ℤ → ℝ → Ends
  bank : End → ℤ → Pos → Ends

namespace Spindle

variable (Y : Spindle) (X : Strings)

/-- Update the label after leg `i`. -/
def shift (N i : ℤ) (a : ℝ) : ℝ :=
  if (i + 1) % N = 0 then Y.f a else a

def feed (s : End) (i : ℤ) (p : Pos) : V 2 :=
  hand s (Y.bank s i p)

def dock (j : Node) (s : End) (i : ℤ) (p : Pos) : Phase :=
  X.port s (cy j i) (Y.bank s i p)

def w (j : Node) (s : End) (i : ℤ) (p : Pos) : ℝ :=
  (Y.dock X j s i p).1.1

/-- Coordinate of the center on a bank. -/
def root (s : End) (i : ℤ) (a : ℝ) : Pos :=
  (a, outer s (Y.center i a))

/-- Local bank estimates, with large constant `K` and small constant `κ`. -/
structure Bounds (j : Node) (K κ : ℝ) (s : End) (i : ℤ) (p : Pos) : Prop where
  cd : ContDiffAt ℝ 1 (Y.bank s i) p
  outer_eq : outer s (Y.bank s i p) = p.2
  fits : X.Fits K (cy j i) (Y.bank s i p)
  feed : ‖Y.feed s i p‖ ≤ 3 * X.k.R / 4
  derivative : ‖fderiv ℝ (Y.bank s i) p‖ ≤ K
  dw : dw (Y.w X j s i) p ∈ Icc (9/10) (11/10)
  shear (x : V 2) : |fderiv ℝ (Y.w X j s i) p (0, x)| ≤ κ * ‖x‖
  contraction (x : V 2) : ‖fderiv ℝ (Y.feed s i) p (0, x)‖ ≤ κ * ‖x‖
  lift : p.1 = X.key s →
    |X.lift s (cy j i) (Y.bank s i p) - X.key s| ≤ X.height / 10

def curvature (a : ℝ) : ℝ := -deriv (deriv Y.f) a

structure Good (j : Node) (K κ : ℝ) : Prop where
  strict : StrictMono Y.f
  onto : Function.Surjective Y.f
  zero : Y.f 0 = 0
  linear : deriv Y.f 0 = 1
  cd_f {a} : |a| ≤ X.span → ContDiffAt ℝ 2 Y.f a
  slope {a} : |a| ≤ X.span → deriv Y.f a ∈ Icc (9/10) (11/10)
  bulge {a} : |a| ≤ X.span → Y.curvature a ∈ Icc (1/K) K
  close {a} : |a| ≤ X.span → |Y.curvature a - Y.curvature 0| ≤ κ
  periodic : Function.Periodic Y.center X.s.N
  periodic_bank (s : End) : Function.Periodic (Y.bank s) X.s.N
  chord (i : ℤ) : Y.center i 0 = X.chord (cy j i)
  cd_center (i : ℤ) {a} : |a| ≤ X.span → ContDiffAt ℝ 2 (Y.center i) a
  tangent (i : ℤ) {a} : |a| ≤ X.span → ‖deriv (Y.center i) a‖ ≤ K
  root_mem (s : End) (i : ℤ) {a} : |a| ≤ X.span → Y.root s i a ∈ X.patch
  root_eq (s : End) (i : ℤ) {a} : |a| ≤ X.span →
    Y.bank s i (Y.root s i a) = Y.center i a
  bounds (s : End) (i : ℤ) {p} : p ∈ X.patch → Y.Bounds X j K κ s i p
  center_pair (i : ℤ) {a b} : |a| ≤ X.span → Y.shift X.s.N i a = b → |b| ≤ X.span →
    X.Pair j i (Y.center i a) (Y.center (i+1) b)
  stable (i : ℤ) {p b} : p ∈ X.patch → Y.shift X.s.N i p.1 = b → |b| ≤ X.span →
    X.Pair j i (Y.bank .stable i p)
      (Y.bank .stable (i+1) (b, Y.feed .stable i p))
  unstable (i : ℤ) {a} {p : Pos} : |a| ≤ X.span → p ∈ X.patch → Y.shift X.s.N i a = p.1 →
    X.Pair j i (Y.bank .unstable i (a, Y.feed .unstable (i+1) p))
      (Y.bank .unstable (i+1) p)

end Spindle

structure Spindle.Tends {ι : Type*} (X : Strings)
    (l : Filter ι) (Z : ι → Spindle) (Y : Spindle) : Prop where
  f {a} : |a| ≤ X.span → TendsCAt 2 l (fun k => (Z k).f) Y.f a
  bank (s : End) (i : ℤ) {p} : p ∈ X.patch →
    TendsCAt 1 l (fun k => (Z k).bank s i) (Y.bank s i) p

/-! ## Some consequences -/

namespace Strings
open SmoothBranching.Extensions
variable {X : Strings}

namespace Good
variable (h : X.Good)
include h

theorem R_pos : 0 < X.k.R := lt_trans (by norm_num) h.seed.R_big

theorem height_pos : 0 < X.height := mul_pos h.seed.h_pos h.ε_pos

theorem key_abs (s : End) : |X.key s| = X.height := by
  cases s <;> simp [key, signed, abs_of_pos h.height_pos]

theorem span_pos : 0 < X.span := mul_pos (by norm_num) h.height_pos

theorem key_small (s : End) : |X.key s| < X.span := by
  rw [h.key_abs, span]; linarith [h.height_pos]

theorem zero_small : |(0 : ℝ)| ≤ X.span := by simpa using h.span_pos.le

end Good

theorem patch_mem {p : Pos} (ha : |p.1| < X.span) (hx : ‖p.2‖ < X.k.R) : X.patch ∈ 𝓝 p :=
  let h₁ := continuous_fst.abs.continuousAt.eventually (gt_mem_nhds ha)
  let h₂ := continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hx)
  (h₁.and h₂).mono fun _ hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩

theorem cd_port {B : ℝ} (h : X.Clean B) (s : End) {t : Tick} (ht : X.s.Leg t)
    {q : Ends} (hq : ‖q‖ ≤ B) : ContDiffAt ℝ 5 (X.port s t) q := by
  have he := (h.E ht hq).tendsCAt (l := pure ())
  cases s
  · exact (tends_launch he (h.lu_pos ht hq).ne' (m := 5) (by decide)).contDiffAt
  · exact (tends_land he (m := 5) (by decide)).contDiffAt

theorem Tends.port {ι : Type*} {B : ℝ} {l : Filter ι} {W : ι → Strings}
    (h : Tends B l W X) (s : End) {t : Tick} (ht : X.s.Leg t)
    {q : Ends} (hq : ‖q‖ ≤ B) :
    TendsCAt 5 l (fun i => (W i).port s t) (X.port s t) q := by
  cases s
  · exact tends_launch (h.E ht hq) (h.clean.lu_pos ht hq).ne' (by decide)
  · exact tends_land (h.E ht hq) (by decide)

end Strings

namespace Spindle

variable {X : Strings} {Y : Spindle} {K κ : ℝ} {j : Node} {s : End} {i : ℤ}

theorem Bounds.x {p : Pos} (h : Y.Bounds X j K κ s i p) :
    (Y.dock X j s i p).1.2 = p.2 :=
  (X.port_x ..).trans h.outer_eq

theorem Bounds.cd_feed {p : Pos} (h : Y.Bounds X j K κ s i p) :
    ContDiffAt ℝ 1 (Y.feed s i) p := by
  cases s
  · exact h.cd.snd
  · exact h.cd.fst.snd

theorem Bounds.cd_dock {p : Pos} (h : Y.Bounds X j K κ s i p)
    {B : ℝ} (hc : X.Clean B) (hj : j ∈ X.s.c.nodes) (hK : K ≤ B) :
    ContDiffAt ℝ 1 (Y.dock X j s i) p := by
  have hf := Strings.cd_port hc s (t := cy j i) (X.s.leg_cy.mpr hj) (h.fits.1.trans hK)
  exact (hf.of_le (m := 1) (by decide)).comp p h.cd

theorem Bounds.weaken {p : Pos} (h : Y.Bounds X j K κ s i p)
    {K' κ' : ℝ} (hK : K ≤ K') (hκ : κ ≤ κ') : Y.Bounds X j K' κ' s i p :=
  { h with
    fits := h.fits.mono hK
    derivative := h.derivative.trans hK
    shear := fun x => (h.shear x).trans (by gcongr)
    contraction := fun x => (h.contraction x).trans (by gcongr) }

theorem Good.weaken (h : Y.Good X j K κ) (hpos : 0 < K)
    {K' κ' : ℝ} (hK : K ≤ K') (hκ : κ ≤ κ') : Y.Good X j K' κ' :=
  { h with
    bounds := fun s i _ hp => (h.bounds s i hp).weaken hK hκ
    tangent := fun i _ ha => (h.tangent i ha).trans hK
    close := fun ha => (h.close ha).trans hκ
    bulge := fun ha =>
      Icc_subset_Icc (one_div_le_one_div_of_le hpos hK) hK (h.bulge ha) }

theorem Tends.mono {ι : Type*} {l l' : Filter ι} {Z : ι → Spindle} (h : Tends X l Z Y)
    (hl : l' ≤ l) : Tends X l' Z Y :=
  ⟨fun ha => (h.f ha).reindex (tendsto_id'.mpr hl),
   fun s i _ hp => (h.bank s i hp).reindex (tendsto_id'.mpr hl)⟩

theorem Tends.dock {ι : Type*} {l : Filter ι} {Z : ι → Spindle} (h : Tends X l Z Y)
    {B : ℝ} {W : ι → Strings} (hW : Strings.Tends B l W X)
    (hy : Y.Good X j K κ) (hj : j ∈ X.s.c.nodes) (hK : K ≤ B)
    (s : End) (i : ℤ) {p} (hp : p ∈ X.patch) :
    TendsCAt 1 l (fun k => (Z k).dock (W k) j s i) (Y.dock X j s i) p :=
  (h.bank s i hp).andThen
    ((hW.port s (X.s.leg_cy.mpr hj) ((hy.bounds s i hp).fits.1.trans hK)).of_le (by decide))

theorem Good.center_fits (h : Y.Good X j K κ)
    (i : ℤ) {a} (ha : |a| ≤ X.span) :
    X.Fits K (cy j i) (Y.center i a) := by
  rw [← h.root_eq .stable i ha]
  exact (h.bounds _ _ (h.root_mem _ _ ha)).fits

theorem Good.root_inner (h : Y.Good X j K κ) (s : End)
    (i : ℤ) {a} (ha : |a| ≤ X.span) :
    ‖(Y.root s i a).2‖ ≤ 3 * X.k.R / 4 := by
  have he (s' : End) := (h.bounds s' i (h.root_mem s' i ha)).feed
  simp only [feed, h.root_eq _ _ ha] at he
  cases s
  · exact he .unstable
  · exact he .stable

end Spindle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
