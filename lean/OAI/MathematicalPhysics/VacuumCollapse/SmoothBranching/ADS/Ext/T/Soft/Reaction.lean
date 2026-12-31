module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.LocalSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Chamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Grade

/-!
# Solving on the private disk

Here we finish the proof of `World`, the soft responses used for the
mean metric in the torus solve. In particular we give the new soft
solver to be used on an active private disk.

We separate the estimates on the seed (scaling and matching global
data) from the nonlinear reaction (local PDE in D units). So the
file is organized as two reductions:

* local data and seed estimates, leaving to construct the reaction;
* nonlinear iteration, leaving certain elementary estimates on
  differential operators.

Finally we prove the elementary estimates using a graded test
calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false -- keep internal lemmas in assembly context

noncomputable section

section
namespace Forge
open ZoomCalc

open Ell Ell.Mer Filter Cal EE.Spot
open scoped Matrix

variable [Request] [Design] [Block] [Ridge] [Ridge.Valid] [Atlas.Geometry]
variable [CupTheory] [LogTheory] [IntegrationTheory] [ArcTheory] [GenericTheory] [ElemTheory]
variable [EE.Theory] [GaugeTheory] [Cal.ZoomTheory] [KCartDiff] [KerrK.Theory]
variable [PatchTheory] [Socket] [KRespond] [Mer.Theory] [LightTheory]
variable [LocalSlideTheory]

open Forge.Units (amt Same)
/-!
# Local data on D-scale zones and the seed for the private solve

The D-scale measurements at a station. We pass global estimates
to a local zone, then set up the solution on the active disk.

The source, in D units, is a ring packet plus a tiny bonus. As seed
we take:

* a Poisson solution for the change of packet, centered integrally;
* affine additions for trim;
* a correction for the bonus from the linear solver.

We record the linear PDE and range condition, as well as the
change made to the sharp signature. Finally, we give parity
approximation conditions, later used to get the mixed components
to high precision from the nonlinear solve.
-/

section
variable {z : Zone} {w b : ℝ} {x y Z : Plane} {j : Center} {g G : MField} {d : Disk}

/-! ## Coordinates -/

abbrev toY (j : Center) (G : ProfileM) : MField := G ∘ site j
abbrev toX (j : Center) (g : MField) : ProfileM := g ∘ unsit j

lemma sameY (j G) : Same j G (toY j G) := fun _ => rfl

lemma sameX (j g) : Same j (toX j g) g := fun _ => congrArg g (unsit_site ..)

abbrev ringRead (g : MField) : ProfileM := fun Z => g (εZ • Z)

abbrev unroll (y : Plane) := εZ⁻¹ • y

@[simp] lemma unroll_cancel (Z) : unroll (εZ • Z) = Z := inv_smul_smul₀ Roll.ε_ne _

@[simp] lemma roll_cancel (y) : εZ • unroll y = y := smul_inv_smul₀ Roll.ε_ne _

lemma Units.Same.read (e : Same j G g) : here j G = ringRead g := by
  funext Z; rw [here, place_eq_site, e]

lemma place_unroll (j y) : place j (unroll y) = site j y := by rw [place_eq_site, roll_cancel]

lemma pinpoint_site (j y) : pinpoint j (site j y) = unroll y := by
  rw [← place_unroll, pinpoint_place]

lemma unroll_disc (y) (w) :
    Set.MapsTo unroll (disc w y) (disc (w - εVal) (unroll y)) := by
  intro x hx
  change High _ (_ - _)
  unfold unroll
  rw [← smul_sub]
  zprice [hx]

/-! ### Local interface -/

def Zone.area (z : Zone) : Set Plane := {Z | εZ • Z ∈ z.set}

lemma unroll_area (hy : y ∈ z.set) : unroll y ∈ z.area :=
  show εZ • unroll y ∈ z.set by simpa

lemma Station.localProps (h : Station z g) (e : Same j G g) (wz : w - DVal = z.w)
    (core : Silk g)
    (rough : ∀ y ∈ z.set, Price (1.99 * hVal) (g y - toY j ref y)) :
    Local j w z.area G where
  lifts := by
    rw [e.read]
    exact h.cost.reg.liftsOn.comp (.smul (.const _) .id) (fun _ hx => hx)
  hol Z hZ := by
    rw [e.read]
    apply (h.cost.reg.hol _ hZ).comp (.smul (.const _) .id)
    intro X hX
    change High z.w (εZ • X - _)
    rw [← smul_sub, ← wz]; zprice [hX]
  core := by rw [e.read]; exact core
  symm _ hZ := by rw [e.read]; exact h.symm hZ
  det _ hZ := by rw [e.read]; exact h.det hZ
  rough _ hZ := by rw [e.read, (sameY j ref).read]; exact rough _ hZ

lemma Cost.restrict {z' : Zone} {k : ℕ} {p : ℝ}
    (h : Cost z k p g) (hw : z.w ≤ z'.w) (sub : z'.set ⊆ z.set) : Cost z' k p g := by
  induction k generalizing g with
  | zero => exact .base ((h.reg.mono sub).weaken hw) (fun _ hx => h.price (sub hx))
  | succ k ih =>
    exact .step ((h.reg.mono sub).weaken hw) (fun _ hx => h.price (sub hx)) (fun i => ih (h.der i))

/-! ## Global estimates on a zone -/

lemma site_thin (j) (hy : Price 0 y) : site j y ∈ Mer.thin :=
  High.shadows (by zprice [site_price j hy])

abbrev width0 := startWidth - DVal
abbrev fee := 1.8 * hVal

def globe (w : ℝ) (hw : 0 ≤ w) : Zone where
  w := w
  set := {y | Price 0 y}
  wide := by
    intro x (hx : Price 0 x) y hy
    change Price 0 y
    zprice [hx, hy, hw]

lemma globe_reg (pg : Mer.Patch b G) (le : b ≤ w + DVal) (hw : 0 ≤ w) (j) :
    (globe w hw).Reg (toY j G) :=
  Zone.build
    (pg.lifts.comp ((site_lifts j).mono (Set.subset_univ _)) (fun _ => site_thin j))
    (fun x hx => ((pg.hol _ (site_thin j hx)).mono (disc_anti le)).comp
      ((site_hol j).mono (Set.subset_univ _)) (site_disc j x w))

private lemma cauchy {p q : ℝ} {hw} (r : (globe w hw).Reg g)
    (h : ∀ y, Price 0 y → Price p (g y))
    (wz : w ≤ z.w) (sub : ∀ y ∈ z.set, Price 0 y)
    (le : q ≤ p - 3 * w) : Cost z 3 q g :=
  (((Cost.base r h).cauchy hw 3).restrict wz (fun y => sub y)).weaken
    (by simpa only [Nat.cast_ofNat] using! le)

lemma station_ref (wz : 0 ≤ z.w) (sub : ∀ y ∈ z.set, Price 0 y) (j) : Station z (toY j ref) where
  small := cauchy ((globe_reg ref_patch (by zprice []) le_rfl j).sub (.const _))
    (fun _ hy => ref_near (site_price j hy) (by zprice [])) wz sub (by zprice [])
  symm hx := ref_patch.symm _ (site_thin j (sub _ hx))

lemma unmixed_ref (j) (hy : Price 0 y) : unmixed (toY j ref y) :=
  fun _ _ => ((ref_patch.symm _ (site_thin j hy)).apply ..).trans (ref_mixed ..)

lemma silk_ref (j) : Silk (toY j ref) := by
  intro f hf
  change Arc (fun t => ref (site j (εZ • f t)))
  refine ref_patch.hol 0 thin_zero (site_hol j ((Arc.const _).smul hf.arc) (fun _ _ => trivial)) ?_
  intro t ht
  have e := site_price j (show Price 0 (εZ • f t) by zprice [(hf.core.move (hf.close t ht)).price])
  change High _ (_ - _)
  zprice [e]

section
variable {P : Loadout} {S : KFieldM} {H : KFieldV} (hp : Batch P) (hs : Seam w S H)
include hp hs

lemma actual_fee (wz : w - DVal ≤ z.w) (sub : ∀ y ∈ z.set, Price 0 y) (j) :
    Cost z 3 fee (toY j (actual P S H) - toY j ref) := by
  have a : Cost z 3 fee (toY j (naked P) - toY j ref) :=
    cauchy ((globe_reg (naked_patch hp) (w := width0) (by zprice []) (by zprice []) j).sub
      (globe_reg ref_patch (by zprice []) _ j))
      (fun _ hy => actual_bound hp (.zero le_rfl) (site_thin j hy))
      (by zprice [hs.width, wz]) sub (by zprice [])
  have s := cauchy ((globe_reg (actual_patch hp hs) (by zprice []) (by zprice [hs.width]) j).sub
    (globe_reg (naked_patch hp) (by zprice [hs.width]) _ j))
    (fun _ hy => actual_diff hp hs (site_thin j hy)) wz sub (q := fee) (by zprice [hs.width])
  exact (s.add a).congr (fun _ _ => sub_add_sub_cancel ..)

lemma station_actual (wz : w - DVal ≤ z.w) (sub : ∀ y ∈ z.set, Price 0 y) (j) :
    Station z (toY j (actual P S H)) where
  small := (((actual_fee hp hs wz sub j).weaken (by zprice [])).add
    (station_ref (by zprice [wz, hs.width]) sub j).small).congr (fun _ _ => sub_add_sub_cancel ..)
  symm hx := (actual_patch hp hs).symm _ (site_thin j (sub _ hx))

end

/-! ## Forcing by a packet -/

def salt (p : ProfileM) : MField := fun y => amt • toDenMap (p (unroll y))

lemma salt_eq (j p y) : salt p y = amt • source j p (site j y) := by
  rw [source, pinpoint_site]; rfl

variable {p p₀ F : ProfileM} {t : ℝ} {a : KV 2} {B : Trim}
  {f f₀ : Shapes} {J J₀ : Currents}

lemma unroll_reg (l : LiftsOn G z.area) (e : t ≤ z.w - εVal)
    (h : ∀ Z ∈ z.area, Hol G (disc t Z)) : z.Reg (G ∘ unroll) :=
  Zone.build (l.comp (.smul (.const _) .id) (fun _ => unroll_area))
    (fun _ hx => ((h _ (unroll_area hx)).mono (disc_anti e)).comp
      ((Hol.const _).smul .id) (unroll_disc ..))

lemma ring_reg (r : RegularZ (2 * τVal) G Set.univ) (hw : width0 ≤ z.w) :
    z.Reg (G ∘ unroll) :=
  unroll_reg (r.liftsOn.mono (Set.subset_univ _)) (by zprice [hw]) (fun _ _ => r.hol _ trivial)

lemma silk_unroll (h : Luma.SmoothCore G) : Silk (G ∘ unroll) := by
  unfold Silk; simpa

lemma salt_reg (hp : Packet p) (hw : width0 ≤ z.w) : z.Reg (salt p) :=
  (RegularZ.const _).smul ((ring_reg (packet hp).reg hw).linear _)

lemma salt_silk (hp : Packet p) : Silk (salt p) :=
  fun _ hc => (Arc.const _).smul ((silk_unroll hp.core hc).linear _)

lemma salt_price (hp : Packet p) (y) : Price (-2 * εVal) (salt p y) := by
  rw [salt, toDenMap_apply]
  zprice [toDen_price (hp.price.apply (unroll y))]

/-! ## Local properties global -/

private def eye (w : ℝ) (hw : εVal ≤ w) : Zone where
  w := w
  set := {y | Luma.Core (unroll y)}
  wide := by
    intro x (hx : Luma.Core _) y hy
    exact hx.move ((disc_anti (by zprice [hw])) (unroll_disc _ w hy))

lemma y_price (h : Price 0 (unroll y)) : High 0 y := by
  rw [← roll_cancel y]
  zprice [h]

section Global
variable {P : Loadout} {S : KFieldM} {H : KFieldV} (hp : Batch P) (hs : Seam w S H)
include hp hs

lemma silk_actual (j) : Silk (toY j (actual P S H)) := by
  let z := eye (w - DVal) (by zprice [hs.width])
  have wz : w - DVal ≤ z.w := le_rfl
  have sub : ∀ y ∈ z.set, Price 0 y := fun _ hy => (y_price (Luma.Core.price hy)).price
  have pg := station_actual hp hs wz sub j
  have pb := station_ref (by zprice [wz, hs.width]) sub j
  have c : Circuit z (toY j (actual P S H)) (toY j ref) (salt (P j)) := by
    refine ⟨pg, pb, salt_reg (hp.packet j) (by zprice [wz, hs.width]), ?_⟩
    intro y hy
    rw [Units.color_eq pg pb (sameY _ _) (sameY _ _) hy, salt_eq j,
      global_red hp hs (j := j), bot_atX]
    rw [bot_atX, pinpoint_site]
    exact hy
  refine c.silk (by zprice [wz, hs.width]) ?_ (fun _ _ => salt_price (hp.packet j) _)
    (silk_ref j) (salt_silk (hp.packet j))
  intro Z hZ
  change Luma.Core _
  rwa [unroll_cancel]

lemma global_local (j) : Local j w halo (actual P S H) := by
  let z := globe (w - DVal) (by zprice [hs.width])
  have hg := station_actual (z := z) hp hs le_rfl (fun _ hy => hy) j
  exact hg.localProps (sameY _ _) rfl (silk_actual hp hs j)
    (fun _ hy => actual_bound hp hs (site_thin j hy))

end Global

lemma licensed (e : Same j G g) (hg : Station z g)
    (h : ∀ Z ∈ z.area, miss j G (source j p) Z = 0) :
    Set.EqOn (color g g) (salt p) z.set := by
  intro y hy
  rw [Units.self_eq hg e hy, salt_eq j]
  have k := sub_eq_zero.mp (h _ (unroll_area hy))
  rw [place_unroll] at k
  exact congrArg _ k

/-! ## Parity

When the metric is invariant under simultaneous reflection
of the two fiber coordinates, there are no mixed components.
Especially useful for a sharp estimate here are fields which can
be cheaply approximated by such unmixed fields, in the C³ cost.
-/

abbrev tax := 2.8 * hVal
abbrev tip := 3.6 * hVal

variable {m n : MField} {u v : M4}

lemma unmixed.duo' (a) : unmixed (duo a) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma duo_symm (a) : (duo a).IsSymm := by rw [duo_diag]; exact Matrix.diagonal_transpose _

lemma unmixed.add (h : unmixed u) (k : unmixed v) : unmixed (u + v) :=
  fun i j => by rw [Matrix.add_apply, h i j, k i j, add_zero]

lemma unmixed.sub (h : unmixed u) (k : unmixed v) : unmixed (u - v) :=
  fun i j => by rw [Matrix.sub_apply, h i j, k i j, sub_zero]

lemma unmixed.smul (h : unmixed u) (c : K) : unmixed (c • u) :=
  fun i j => by rw [Matrix.smul_apply, h i j, smul_zero]

lemma unmixed.toDual (h : unmixed u) : unmixed (dual u) := by
  intro i j
  rw [dual_apply, eta_apply, ite_eq_right, mul_zero, sub_zero]
  · rw [show Equiv.swap 0 1 (mer i) = mer i from by fin_cases i <;> rfl]
    fin_cases j
    · exact h i 1
    · exact h i 0
  · fin_cases i <;> fin_cases j <;> decide

abbrev Sym (z : Zone) (m : MField) := ∀ y ∈ z.set, (m y).IsSymm
abbrev Split (z : Zone) (m : MField) := ∀ y ∈ z.set, unmixed (m y)

def Veil (z : Zone) (t : ℝ) (m : MField) :=
  ∃ v, Sym z v ∧ Split z v ∧ Cost z 3 t (m - v)

lemma Split.veil (u : Split z m) (s : Sym z m) : Veil z t m :=
  ⟨m, s, u, by rw [sub_self]; exact Cost.zero⟩

lemma Cost.veil (c : Cost z 3 t m) : Veil z t m :=
  ⟨0, fun _ _ => Matrix.isSymm_zero, fun _ _ _ _ => rfl, by rwa [sub_zero]⟩

lemma Veil.add (h : Veil z t m) (k : Veil z t n) : Veil z t (m + n) := by
  obtain ⟨v, s, u, c⟩ := h
  obtain ⟨v', s', u', c'⟩ := k
  exact ⟨v + v', fun _ hy => (s _ hy).add (s' _ hy), fun _ hy => (u _ hy).add (u' _ hy),
    by rw [add_sub_add_comm]; exact c.add c'⟩

lemma Veil.sub (h : Veil z t m) (k : Veil z t n) : Veil z t (m - n) := by
  obtain ⟨v, s, u, c⟩ := h
  obtain ⟨v', s', u', c'⟩ := k
  exact ⟨v - v', fun _ hy => (s _ hy).sub (s' _ hy), fun _ hy => (u _ hy).sub (u' _ hy),
    by rw [sub_sub_sub_comm]; exact c.sub c'⟩

lemma Disk.in_ring (d : Disk) (hZ : Price 0 Z) : εZ • Z ∈ d.zone.set :=
  d.inside (d.facts.inside_of_high (by zprice [hZ]))

lemma silent_change (c : Cost d.zone 3 tax m) (v : Veil d.zone tip m) :
    Imprint (ringRead m) 0 0 := by
  obtain ⟨n, s, u, c'⟩ := v
  have b X (hX : Price 0 X) : Price tax (ringRead m X) := c.price (d.in_ring hX)
  refine .silent (fun _ hx => (b _ hx).mono (by zprice []))
    (fun _ hx => ((b _ hx).sub (b 0 .zero)).mono (by zprice [])) ?_
  intro Z hZ v hv i a
  have hx := d.in_ring hZ
  have k := (HasDifZ.id (x := Z) (v := v) |>.const_smul εZ |>.comp (c'.hol hx)).linear
    (slot (fiber i) (mer a))
  have p := ((c'.direction (show Price 0 (εZ • v) by zprice [hv])).price hx).entry (fiber i) (mer a)
  refine ⟨_, p.mono (by zprice []), k.congr ?_⟩
  filter_upwards [disc_mem_nhdsZ 0] with X hX
  have hy := d.in_ring (show Price 0 X by zprice [hZ, hX])
  change (_ - n _) _ _ = _
  rw [Matrix.sub_apply, (s _ hy).apply, u _ hy a i, sub_zero]

/-! ## Seed conditions -/

abbrev lead (s : MField) : MField := fun y => -dual (s y)

lemma lead_add (m n) : lead (m + n) = lead m + lead n := by
  funext y; simp only [lead, Pi.add_apply, dual_add, neg_add]

lemma lead_zero : lead 0 = 0 := by funext y; simp [lead]

/-- Linear seed claims before the nonlinear reaction.
The argument s will be a change of forcing. -/
structure Suit (d : Disk) (s : MField) (m : MField) : Prop where
  cost : Cost d.zone 3 fee m
  symm : Sym d.zone m
  eqn : d.Balanced (lead s) 0 m

lemma Suit.add {s t} (a : Suit d s m) (b : Suit d t n) : Suit d (s + t) (m + n) where
  cost := a.cost.add b.cost
  symm _ hy := (a.symm _ hy).add (b.symm _ hy)
  eqn := by
    have h : d.zone.Reg (0 : VField) := RegularZ.const 0
    rw [lead_add]
    simpa only [add_zero] using a.eqn.add b.eqn a.cost.reg b.cost.reg h h

/-! ### Packet part -/

def start (p : ProfileM) : MField :=
  fun y => single p (unroll y) - single p 0

@[simp] lemma unroll_zero : unroll 0 = 0 := smul_zero _

@[simp] lemma start_zero (p) : start p 0 = 0 := by simp [start]

private lemma start_sub (p p₀) : start (p - p₀) = start p - start p₀ := by
  have h (Z) : single (p - p₀) Z = single p Z - single p₀ Z := by
    simp only [single_apply]
    rw [← smul_sub, ← pot_sub]
    rfl
  funext y
  rw [start, h, h, sub_sub_sub_comm]
  rfl

lemma start_price (hp : Packet p) (c : Price (t - 2 * τVal) p) (y) :
    Price (2 * hVal + t) (start p y) :=
  (single_price (packet hp) c _).sub (single_price (packet hp) c _)

private lemma lead_eq (p) :
    lead (salt p) = fun y =>
      (-4 * hZ ^ 2 * K.pi * εZ⁻¹ ^ 2) • p (unroll y) := by
  funext y
  rw [lead, salt, toDenMap_apply, toDen, dual_smul, dual_smul, dual_dual,
    smul_smul, ← neg_smul, amt, rZ_eq]
  congr 1
  have := Units.nz; have := Roll.ε_ne
  field_simp

private lemma inner (hp : Packet p) (hw : width0 ≤ d.zone.w) :
    d.Inner (lead (salt p)) := by
  rw [lead_eq]
  refine ⟨(RegularZ.const _).smul (ring_reg (packet hp).reg hw), ?_⟩
  intro y hy
  apply y_price
  refine (hp.ring ?_).price
  intro n
  exact hy (by rw [n, smul_zero])

private lemma start_eq (hp : Packet p) :
    start p = fun y => pot (lead (salt p)) y - pot (lead (salt p)) 0 := by
  obtain ⟨C, -, e⟩ := rescale (packet hp) (inv_ne_zero Roll.ε_ne)
  rw [lead_eq]
  funext y
  rw [pot_smul, pot_smul]
  unfold unroll
  rw [e, e, smul_zero, add_sub_add_right_eq_sub]
  rfl

private lemma start_cost (hp : Packet p) (hw : width0 ≤ d.zone.w)
    (c : Price (t - 2 * τVal) p) :
    Cost d.zone 3 (1.9 * hVal + t) (start p) :=
  cauchy (((RegularZ.const _).smul (ring_reg (z := globe width0 (by zprice []))
      (packet hp).reg_pot le_rfl)).sub (.const _))
    (fun _ _ => start_price hp c _) hw (fun _ => d.price) (by zprice [])

lemma start_suit (hp : Packet p) (hw : width0 ≤ d.zone.w) :
    Suit d (salt p) (start p) where
  cost := (start_cost hp hw (t := floorFee) (by zprice [hp.price])).weaken (by zprice [])
  symm := by
    have e := (inner hp hw).pot_symm
      (fun _ _ => (dual_symm ((toDen_symm (hp.symm _)).smul _)).neg)
    rw [start_eq hp]
    exact fun _ _ => (e _).sub (e _)
  eqn := by
    rw [start_eq hp]
    exact (inner hp hw).balanced.offset
      ((inner hp hw).band.pot_reg.mono (Set.subset_univ _)) _

private lemma start_split (hp : Packet p) (hw : width0 ≤ d.zone.w)
    (h : ∀ Z, unmixed (p Z)) :
    Split d.zone (start p) := by
  have e : Split d.zone (lead (salt p)) := by
    rw [lead_eq]; exact fun _ _ => (h _).smul _
  rw [start_eq hp, ← (inner hp hw).fill]
  exact fun _ _ => (Disk.solve_unmixed e _).sub (Disk.solve_unmixed e _)

lemma arc_start {p : K → ProfileM} (hp : ∀ t ∈ delta, Packet (p t))
    (ap : ∀ Z, Arc fun t => p t Z) (y) :
    Arc (fun t => start (p t) y) := by
  have e := arc_pot ap (fun _ ht => (packet (hp _ ht)).int)
  exact ((Arc.const _).smul (e _)).sub ((Arc.const _).smul (e _))

private lemma packet_sub (hp : Packet p) (hk : Packet p₀) : Packet (p - p₀) :=
  let w := (packet hp).sub (packet hk)
  ⟨w.lifts, w.core, @w.ring, hp.price.sub hk.price, fun _ => (hp.symm _).sub (hk.symm _)⟩

private lemma start_suit_sub (hp : Packet p) (hk : Packet p₀) (hw : width0 ≤ d.zone.w) :
    Suit d (salt p - salt p₀) (start p - start p₀) := by
  have e : salt (p - p₀) = salt p - salt p₀ := by
    funext y; rw [salt, Pi.sub_apply, map_sub, smul_sub]; rfl
  rw [← start_sub, ← e]
  exact start_suit (packet_sub hp hk) hw

private lemma duo_packet (s : ∀ i, Envelope (f i)) :
    Packet (fun Z => duoMap (fun i => f i Z)) where
  lifts := (LiftsOn.pi fun i => (s i).lifts).linear _
  core _ hc := (arc_pi_iff.mpr fun i => (s i).core hc).linear _
  ring := by
    intro Z hn
    by_contra hz
    have e : (fun i => f i Z) = 0 :=
      funext fun i => not_ne_iff.mp (mt (s i).ring hz)
    exact hn (by rw [e, map_zero])
  symm _ := duo_symm _
  price := price_pi_iff.mpr fun _ =>
    (duo_price (price_pi_iff.mpr (fun i => (s i).price.apply _))).mono (by zprice [])

lemma start_veil (hp : Packet p) (hw : width0 ≤ d.zone.w)
    (s : Sharp p f J) : Veil d.zone tax (start p) := by
  have k := duo_packet s.shapes
  refine ⟨_, (start_suit k hw).symm, start_split k hw (fun _ => unmixed.duo' _), ?_⟩
  rw [← start_sub]
  exact (start_cost (packet_sub hp k) hw (price_pi_iff.mpr (fun _ => s.dust _))).weaken (by zprice [])

lemma sharp_free (s : Sharp p f J) : Price (0 - 2 * τVal) p := by zprice [s.price]

lemma start_imprint (hp : Packet p) (s : Sharp p f J) :
    Imprint (ringRead (start p)) (own f) (signal J) := by
  have c := (single_price (packet hp) (sharp_free s) 0)
  rw [add_zero] at c
  have h : Imprint (fun _ => single p 0) 0 0 :=
    .silent (fun _ _ => c) (fun _ _ => by simp) (fun _ _ _ _ _ _ => ⟨_, .zero, .const _⟩)
  exact ((own_imprint (packet hp) s).sub h).congr
    (fun _ _ => by simp [ringRead, start]) (by simp) (by simp)

/-! ### Affine trim -/

/-- Change in center reading `a` and in slope `B`. -/
def pad (a : Plane) (B : Trim) : MField :=
  fun y => duoMap ((-2 * hZ ^ 2) • (a + fun i => B i ⬝ᵥ y))

private def stretch (B : Trim) : Plane →ₗ[K] Plane where
  toFun y i := B i ⬝ᵥ y
  map_add' _ _ := funext fun _ => dotProduct_add ..
  map_smul' _ _ := funext fun _ => dotProduct_smul ..

lemma pad_price (ha : Price t a) (hb : Price t B) (hy : Price 0 y) :
    Price (2 * hVal + t) (pad a B y) := by
  have h : Price t (fun i => B i ⬝ᵥ y) := by
    rw [price_pi_iff]
    intro i
    unfold dotProduct
    apply Price.sum
    intro j _
    zprice [hb, hy]
  exact duo_price (by zprice [ha, h])

private lemma arc_pad {a : K → Plane} {B : K → Trim}
    (ha : Arc a) (hb : Arc B) (y) : Arc (fun t => pad (a t) (B t) y) :=
  ((Arc.const _).smul (ha.add (arc_pi_iff.mpr fun i =>
    Arc.sum fun j _ => ((hb.apply i).apply j).mul (.const _)))).linear _

private lemma pad_reg (a B) : z.Reg (pad a B) :=
  let r : z.Reg (fun y => y) := Zone.build .id (fun _ _ => .id)
  ((RegularZ.const _).smul ((RegularZ.const a).add (r.linear (stretch B)))).linear _

private lemma pad_dx (a B i) :
    dx i (pad a B) = fun _ => duo ((-2 * hZ ^ 2) • stretch B (unit i)) := by
  funext y
  have h := ((((HasDifZ.const a).add
    ((HasDifZ.id (x := y) (v := unit i)).linear (stretch B))).const_smul
    (-2 * hZ ^ 2)).linear duoMap).difZ
  rwa [zero_add] at h

private lemma row_duo (i a) : beltRow i (duo a) = 0 := by
  have h : flatTrace (duo a) = 0 := by simp [flatTrace, duo_diag]
  funext j
  rw [beltRow_apply, h, zero_div, ite_self, sub_zero]
  fin_cases i <;> fin_cases j <;> rfl

lemma pad_suit (d : Disk) (ha : Price floorFee a) (hb : Price floorFee B) :
    Suit d 0 (pad a B) where
  cost := cauchy (hw := le_rfl) (pad_reg ..) (fun _ => pad_price ha hb)
    d.nonneg (fun _ => d.price) (by zprice [])
  symm _ _ := duo_symm _
  eqn := {
    lap := fun _ _ => by
      rw [lead_zero]
      simp only [lap_eq, pad_dx, dx_const, add_zero, Pi.zero_apply]
    gauge := by simp only [bill, pad_dx, row_duo, add_zero, Pi.zero_apply, sub_zero]; exact d.zero_range
  }

lemma pad_veil (a B) : Veil z t (pad a B) :=
  Split.veil (fun _ _ => unmixed.duo' _) (fun _ _ => duo_symm _)

lemma pad_imprint (a B) : Imprint (ringRead (pad a B)) (slope B) 0 := by
  refine (slope_imprint B ((-2 * hZ ^ 2) • a)).congr (fun Z _ => ?_) rfl rfl
  rw [ringRead, pad, duoMap_apply]
  congr 1
  funext i
  rw [Pi.smul_apply, Pi.add_apply, dotProduct_smul, Pi.smul_apply, slope]
  simp only [smul_eq_mul]
  ring

lemma pad_none (y) : pad 0 0 y = 0 := by
  rw [pad, show (fun i => (0 : Trim) i ⬝ᵥ y) = 0 from funext fun _ => zero_dotProduct _,
    add_zero, smul_zero, map_zero]

lemma pad_center (a B i) : potential i (pad a B 0) = a i := by
  rw [potential, pad, duoMap_apply, duo_square, Pi.smul_apply, Pi.add_apply, dotProduct_zero,
    add_zero, smul_eq_mul]
  have h : hZ ≠ 0 := (mon_pos _).ne'
  field_simp

/-! ### Tiny load -/

structure Fits (d : Disk) (w : ℝ) : Prop where
  eqn : w - DVal = d.zone.w
  ok : width0 ≤ d.zone.w

def bonus (F : ProfileM) : MField := fun y => amt • F (unroll y)
def tiny (d : Disk) (F : ProfileM) : MField := d.pump (lead (bonus F)) 0

lemma bonus_silk (h : Load w z.area F) : Silk (bonus F) :=
  fun _ hc => (Arc.const _).smul (silk_unroll h.core hc)

namespace Fits

lemma bonus_cost (fit : Fits d w) (h : Load w d.zone.area F) :
    Cost d.zone 1 tip (bonus F) := by
  have c : Cost d.zone 0 (10 * w) (bonus F) := .base
    ((RegularZ.const _).smul (unroll_reg h.lifts (by rw [← fit.eqn]; zprice []) h.hol))
    (fun y hy => by rw [bonus]; zprice [h.price _ (unroll_area hy)])
  exact (c.cauchy d.nonneg 1).weaken (by zprice [fit.ok, fit.eqn])

private lemma tiny_arc (fit : Fits d w) {F : K → ProfileM}
    (h : ∀ t ∈ delta, Load w d.zone.area (F t))
    (a : ∀ Z ∈ d.zone.area, Arc fun t => F t Z) (hy : y ∈ d.zone.set) :
    Arc (fun t => tiny d (F t) y) := by
  have c : Track d.zone 1 tip (fun t => bonus (F t)) := {
    each := fun ht => fit.bonus_cost (h _ ht)
    arc := fun hx => (Arc.const _).smul (a _ (unroll_area hx))
  }
  exact (Disk.pump_track (c.linear dualMap dual_price).neg .zero).arc hy

private lemma tiny_src (fit : Fits d w) (h : Load w d.zone.area F) :
    Cost d.zone 1 tip (lead (bonus F)) :=
  ((fit.bonus_cost h).linear dualMap dual_price).neg

lemma tiny_cost (fit : Fits d w) (h : Load w d.zone.area F) :
    Cost d.zone 3 tip (tiny d F) := Disk.pump_cost (fit.tiny_src h) .zero

lemma tiny_suit (fit : Fits d w) (h : Load w d.zone.area F) :
    Suit d (bonus F) (tiny d F) where
  cost := (fit.tiny_cost h).weaken (by zprice [])
  symm _ _ := Disk.pump_symm
    (fun _ hy => (dual_symm ((h.symm _ (unroll_area hy)).smul _)).neg) 0 _
  eqn := Disk.pump_law (fit.tiny_src h) .zero

end Fits

lemma tiny_zero (h : ∀ Z ∈ d.zone.area, F Z = 0) (hy : y ∈ d.zone.set) :
    tiny d F y = 0 := by
  refine Disk.pump_null ?_ (fun _ _ => rfl) hy
  intro x hx; simp [lead, bonus, h _ (unroll_area hx)]

/-! ## Interface with nonlinear solver

It takes a seed and reacts it with the background. -/

/-- Response g to forcing s, with background b and seed m. -/
structure Reply (d : Disk) (b s m g : MField) : Prop where
  circuit : Circuit d.zone g b s
  recovery {q : ℝ} :
    (∀ y ∈ d.zone.set, Price q (seep g s y)) →
    ∀ y ∈ d.zone.set, Price q (gap g s y)
  center : g 0 = b 0 + m 0
  error : Cost d.zone 3 tax (g - b - m)
  veil : Veil d.zone fee b → Veil d.zone tax m → Veil d.zone tip (g - b - m)

/-- Reaction with a particular background. -/
structure Motor (d : Disk) (b : MField) (r : MField → MField) : Prop where
  reply {s₀ s m : MField} :
    Set.EqOn (color b b) s₀ d.zone.set →
    d.zone.Reg s → Suit d (s - s₀) m → Reply d b s m (r m)
  arc {m : K → MField} :
    Track d.zone 3 fee m → ∀ y ∈ d.zone.set, Arc fun t => r (m t) y
  idle {m : MField} : Set.EqOn m 0 d.zone.set → Set.EqOn (r m) b d.zone.set

def Ignition : Prop :=
  ∀ d : Disk, ∀ b, Station d.zone b → ∃ r, Motor d b r

/-! ## Putting it together -/

def src (p F : ProfileM) : MField := salt p + bonus F

lemma src_eq (j p F y) : src p F y = amt • assigned j p F (site j y) := by
  rw [src, Pi.add_apply, salt_eq j, assigned, Pi.add_apply, Function.comp_apply,
    pinpoint_site, smul_add]; rfl

abbrev Book := Center → Hand → K

/-- Ready for a disk solve, after ignition. -/
structure Bench where
  d : Disk
  j : Center
  w : ℝ
  p₀ : ProfileM
  G₀ : ProfileM
  M : Book
  f₀ : Shapes
  J₀ : Currents
  r : MField → MField

namespace Bench

abbrev zone (c : Bench) := c.d.zone
abbrev bg (c : Bench) := toY c.j c.G₀
abbrev refY (c : Bench) := toY c.j ref
abbrev readout (c : Bench) := reading c.j c.G₀

structure Ready (c : Bench) : Prop where
  fit : Fits c.d c.w
  motor : Motor c.d c.bg c.r
  exact : Set.EqOn (color c.bg c.bg) (salt c.p₀) c.zone.set
  packet : Packet c.p₀
  sharp : Sharp c.p₀ c.f₀ c.J₀
  note : Note c.j c.G₀ c.f₀ c.J₀ c.M 0
  veil : Veil c.zone fee c.bg
  silk : Silk c.bg
  size : ∀ y ∈ c.zone.set, Price (2 * hVal) (c.bg y - c.refY y)
  center : Price 0 c.readout

def seed (c : Bench) (p F : ProfileM) (a : Plane) (B : Trim) :=
  start p - start c.p₀ + pad (a - c.readout) B + tiny c.d F

def bounce (c : Bench) (p F : ProfileM) (a : Plane) (B : Trim) :=
  c.r (c.seed p F a B)

def solve (c : Bench) : Answer := fun p F a B => toX c.j (c.bounce p F a B)

lemma same (c : Bench) (p F a B) : Same c.j (c.solve p F a B) (c.bounce p F a B) := sameX _ _

namespace Ready
variable {c : Bench} (h : Ready c) (o : Offer c.w c.zone.area p F a B)
include h o

lemma suit : Suit c.d (src p F - salt c.p₀) (c.seed p F a B) := by
  have ha : Price floorFee (a - c.readout) := by zprice [o.target_price, h.center]
  rw [src, ← sub_add_eq_add_sub, ← add_zero (salt p - salt c.p₀)]
  exact ((start_suit_sub o.packet h.packet h.fit.ok).add (pad_suit c.d ha o.slope_price)).add
    (h.fit.tiny_suit o.load)

lemma response : Reply c.d c.bg (src p F) (c.seed p F a B) (c.bounce p F a B) :=
  h.motor.reply h.exact
    ((salt_reg o.packet h.fit.ok).add (h.fit.bonus_cost o.load).reg)
    (h.suit o)

lemma change_center : reading c.j (c.solve p F a B) = a := by
  have h0 := c.same p F a B 0
  have k := (h.response o).center
  simp only [seed, Pi.add_apply, Pi.sub_apply, start_zero, sub_zero, zero_add, tiny,
    Disk.pump_center, add_zero] at k
  rw [site_zero, k] at h0
  funext i
  have lp (x y) : potential i (x + y) = potential i x + potential i y := by
    rw [potential, Matrix.add_apply, neg_add, add_div]; rfl
  rw [reading, h0, lp, pad_center, Pi.sub_apply]
  rw [bg, toY, Function.comp_apply, site_zero]
  exact add_sub_cancel ..

lemma change_size (ht : t ≤ 0) (cp : Price (t - 2 * τVal) p) (ha : Price t a) (hb : Price t B)
    (hy : y ∈ c.zone.set) :
    Price (2 * hVal + t) (c.bounce p F a B y - c.refY y) := by
  have s : Price (2 * hVal + t) (c.seed p F a B y) :=
    (((start_price o.packet cp y).sub (start_price h.packet
      (by zprice [h.sharp.price, ht]) y)).add
      (pad_price (ha.sub (h.center.mono ht)) hb (c.d.price hy))).add
      (((h.fit.tiny_cost o.load).price hy).mono (by zprice [ht]))
  have e := (h.response o).error.price hy
  simp only [Pi.sub_apply] at e
  rw [← sub_add_sub_cancel _ (c.bg y), ← sub_add_cancel (_ - c.bg y) (c.seed p F a B y)]
  zprice [e, s, ht, h.size y hy]

lemma state : Local c.j c.w c.zone.area (c.solve p F a B) := by
  have r := (h.response o).circuit
  refine r.current.localProps (c.same p F a B) h.fit.eqn ?_ ?_
  · apply r.silk (by zprice [h.fit.ok]) (fun _ hz => c.d.in_ring hz.price) _ h.silk
    · exact fun _ hc => (salt_silk o.packet hc).add (bonus_silk o.load hc)
    · exact fun _ hy => (salt_price o.packet _).add
        (((h.fit.bonus_cost o.load).price hy).mono (by zprice []))
  · intro y hy
    exact (h.change_size o (by zprice []) (by zprice [o.packet.price])
      o.target_price o.slope_price hy).mono (by zprice [])

lemma gain {q : ℝ}
    (hl : ∀ Z ∈ c.zone.area, Price q (leak c.j (c.solve p F a B) (assigned c.j p F) Z))
    (hZ : Z ∈ c.zone.area) :
    Price (q + 0.45 * hVal) (miss c.j (c.solve p F a B) (assigned c.j p F) Z) := by
  have r := h.response o
  have m := r.circuit.current
  have eg := c.same p F a B
  have k := r.recovery (q := 3 * DVal + q) (fun y hy => by
    rw [Units.seep_eq m r.circuit.clock eg (src_eq c.j p F) hy, ← place_unroll]
    change Price _ (_ • leak c.j _ _ _)
    zprice [hl _ (unroll_area hy)]) _ hZ
  rw [Units.miss_eq m eg (src_eq c.j p F) hZ] at k
  rw [← inv_smul_smul₀ Units.amt_ne (miss _ _ _ _)]
  zprice [k]

/-- Change of sharp signature. One doesn't even need the sharp bounds on
the trims for this. -/
lemma change_note (s : Sharp p f J) : Note c.j (c.solve p F a B) f J c.M B := by
  have r := h.response o
  have tinyFee := h.fit.tiny_cost o.load
  have tinyTax := tinyFee.weaken (q := tax) (by zprice [])
  have v : Veil c.zone tax (c.seed p F a B) :=
    (((start_veil o.packet h.fit.ok s).sub (start_veil h.packet h.fit.ok h.sharp)).add
      (pad_veil ..)).add tinyTax.veil
  have ce := silent_change r.error (r.veil h.veil v)
  have cf := silent_change tinyTax tinyFee.veil
  have add : Imprint (ringRead (c.seed p F a B))
      (own f - own c.f₀ + slope B + 0) (signal J - signal c.J₀ + 0 + 0) :=
    (((start_imprint o.packet s).sub (start_imprint h.packet h.sharp)).add
      (pad_imprint ..)).add cf
  have old := h.note
  unfold Note at old ⊢
  rw [slope_zero, (sameY c.j c.G₀).read] at old
  rw [(c.same _ _ _ _).read]
  refine ((ce.add add).add old).congr (fun Z _ => ?_) (by abel) (by abel)
  simp only [ringRead, Pi.add_apply, Pi.sub_apply, sub_add_cancel, bg, sub_add_sub_cancel]

lemma receipt : Receipt c.j c.w c.zone.area c.M p F a B (c.solve p F a B) where
  state := h.state o
  reading_eq := h.change_center o
  gain hl _ hZ := h.gain o hl hZ
  signature s _ _ := (h.change_note o s).signature
  size ht cp ha hb _ hZ := by
    rw [(c.same _ _ _ _).read, (sameY c.j ref).read]
    exact h.change_size o ht cp ha hb hZ

omit o

lemma responds : Responds c.j c.w c.zone.area c.M c.p₀ c.G₀ c.solve where
  receipt o := h.receipt o
  arc {p F a B} offers ap aF aa ab Z hZ := by
    simp_rw [(c.same _ _ _ _).read]
    have t : Track c.zone 3 fee (fun t => c.seed (p t) (F t) (a t) (B t)) :=
      ⟨fun ht => (h.suit (offers _ ht)).cost, fun {y} hy =>
        (((arc_start (fun _ ht => (offers _ ht).packet) ap y).sub (Arc.const _)).add
          (arc_pad (aa.sub (.const _)) ab y)).add
            (h.fit.tiny_arc (fun _ ht => (offers _ ht).load) aF hy)⟩
    exact h.motor.arc t _ hZ
  unchanged {F} e Z hZ := by
    have q : Set.EqOn (c.seed c.p₀ F c.readout 0) 0 c.zone.set :=
      fun y hy => by simp [seed, pad_none, tiny_zero e hy]
    rw [(c.same _ _ _ _).read, (sameY c.j c.G₀).read]
    exact h.motor.idle q hZ

end Ready
end Bench

/-! ## Reduction to ignition -/

lemma sharp_report (ig : Ignition) {P : Loadout} {S : KFieldM} {H : KFieldV}
    {f : Center → Shapes} {J : Center → Currents}
    (hp : Batch P) (hs : Seam w S H) (s : ∀ j, Sharp (P j) (f j) (J j)) :
    SharpReport w P S H (globalSolve P S H) f J := by
  have k := size hp hs le_rfl (sharp_public s)
  refine ⟨price_pi_iff.mpr (fun j => strength (s j).shapes), k, sharp_source hp s,
    fun j => (note hp hs s j).signature, logs hp hs s, ?_⟩
  intro j c b le hc hw
  let d : Disk := {cup := c, w := b - DVal, good := hc.good}
  have wz : w - DVal ≤ d.zone.w := sub_le_sub_right le _
  have sub : ∀ y ∈ d.zone.set, Price 0 y := fun _ => d.price
  have bg := station_actual hp hs wz sub j
  obtain ⟨r, hr⟩ := ig d _ bg
  let bench : Bench := ⟨d, j, b, P j, actual P S H, mass ∘ f, f j, J j, r⟩
  suffices ready : bench.Ready from ⟨_, ready.responds⟩
  refine ⟨⟨rfl, show width0 ≤ d.zone.w by zprice [hs.width, wz]⟩, hr,
    licensed (sameY _ _) bg (exact_disk hp hs hc hw),
    hp.packet j, s j, note hp hs s j, ?_, silk_actual hp hs j, ?_, k.center j⟩
  · exact ⟨_, fun _ => (station_ref d.nonneg sub j).symm,
      fun _ hy => unmixed_ref j (d.price hy), actual_fee hp hs wz sub j⟩
  · intro y hy
    simpa only [add_zero] using! k.chart _ (site_thin j (d.price hy))

lemma world (ig : Ignition) : World where
  report hp hs := {
    cargo := manifest hp
    light := light hp hs
    patch := actual_patch hp hs
    state := global_local hp hs
    size := size hp hs
    sharp := sharp_report ig hp hs
    gain := gain hp hs
    exact_disk := exact_disk hp hs
  }
  dipole := dipole

end

/-!
# Reaction of a seed with the background

Write the changed solution as g=b+m. The seed takes care of the
direct change of source. We iterate on m, starting it at zero,
using the linear solver `pump` on the nonlinear remainders. This
solves the equation and the gauge range condition / harmonic corrections
together (ADS `tprivate`).

Crude estimates through the third derivative suffice here. For
instance, the seed is priced rather loosely at 1.8H through that
order, with no weighted derivatives, so the nonlinear reaction is
priced at 2.8H. Rather than sharpen that estimate in general we do
so just for the mixed components, by parity.

We also prove recovery: given a bound on the leak, the Bianchi
identity and the range condition bound the gauge defect at the
same price in D units.
-/

/-! ## Nonlinear remainders

Here are the needed differential estimates; proved separately. -/

/-- Laplace forcing for metric change m=g-b, besides the seed. -/
def fault (g b : MField) : MField :=
  fun y => lap2 g y - lap2 b y + dual (color g b y - color b b y)

/-- Gauge forcing: remainder between flat gauge of m and
relative nonlinear gauge of g. -/
def slant (g b : MField) : VField :=
  fun y => bill g y - bill b y - chord g b y

abbrev Near (z : Zone) (g : MField) :=
  Cost z 3 hVal (fun y => g y - eta)
abbrev NearPath (z : Zone) (g : K → MField) :=
  Track z 3 hVal (fun t y => g t y - eta)

abbrev pairFee := 2 * hVal

structure PricesOK : Prop where
  nonlinear {z g b} :
    NearPath z g → NearPath z b →
    Track z 1 pairFee (fun t => fault (g t) (b t)) ∧
      Track z 2 pairFee (fun t => slant (g t) (b t))
  vec {z g} {v : VField} {q} :
    Near z g → Cost z 2 q v →
    ∀ y ∈ z.set,
      Price (q + hVal) (lap2 v y - Reduced.vecForm (state g y) (state v y))

section
variable {z : Zone} {d : Disk} {g b m s : MField} {y : Plane} {q : ℝ}

/-! ## Recovery -/

lemma recover (ok : PricesOK) (h : Circuit d.zone g b s)
    (c : Cost d.zone 2 0 (chord g b)) (r : d.Range (chord g b))
    (l : ∀ y ∈ d.zone.set, Price q (seep g s y)) :
    ∀ y ∈ d.zone.set, Price q (gap g s y) := by
  have pos : 0 < hVal := by zprice []
  have k (n : ℕ) (p : ℝ) (le : p ≤ q) (pn : p ≤ n * hVal) :
      Cost d.zone 2 p (chord g b) := by
    induction n generalizing p with
    | zero => exact c.weaken (by simpa using pn)
    | succ n ih =>
      have v := ok.vec h.current.small
        (ih (p - hVal) (by linarith) (by push_cast at pn; linarith))
      rw [sub_add_cancel] at v
      have a := Cost.base c.lap.reg (fun y hy =>
        cost ((v y hy).add ((h.price_vec c.reg hy (l y hy)).mono le)) (sub_add_cancel ..).symm)
      exact (Disk.solve_cost a (by decide)).congr r
  obtain ⟨n, hn⟩ := exists_nat_gt (q / hVal)
  exact fun _ hy => h.price_gap (k n q le_rfl ((div_lt_iff₀ pos).mp hn).le) hy

/-! ## Symmetry and parity -/

/-- A symmetry projection (any one will do here). -/
def mirror : M4 →ₗ[K] M4 where
  toFun m := Matrix.of (fun i j => m (min i j) (max i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mirror_symm (a) : (mirror a).IsSymm := by
  ext i j
  change a (min j i) (max j i) = a (min i j) (max i j)
  rw [min_comm, max_comm]

lemma mirror_id {a : M4} (h : a.IsSymm) : mirror a = a := by
  ext i j
  change a (min i j) (max i j) = _
  rcases le_total i j with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle, h.apply]

lemma mirror_price {a : M4} (h : Price q a) : Price q (mirror a) :=
  price_matrix_iff.mpr fun _ _ => h.entry _ _

lemma Station.lap_symm (h : Station z g) (hy : y ∈ z.set) :
    (lap2 g y).IsSymm := by
  have s := lap_linear (h.cost.hol hy) mirror
  rw [lap_congr (g := g) (fun _ hx => mirror_id (h.symm hx)) hy] at s
  rw [s]
  exact mirror_symm _

lemma Station.lap_split (h : Station z g) (u : Split z g) (hy : y ∈ z.set) :
    unmixed (lap2 g y) := by
  intro i j
  refine (lap_linear (h.cost.hol hy) (slot _ _)).symm.trans ?_
  simp only [slot_apply]
  rw [lap_congr (g := fun _ => 0) (fun _ hx => u _ hx i j) hy, lap_const]

lemma straight.sub {a b} (h : straight a) (k : straight b) : straight (a - b) :=
  fun i => by rw [Pi.sub_apply, h i, k i, sub_zero]

lemma mirror_fault (h : Station z g) (k : Station z b) (hy : y ∈ z.set) :
    mirror (fault g b y) = fault g b y :=
  mirror_id (((h.lap_symm hy).sub (k.lap_symm hy)).add
    (dual_symm ((h.color_symm k hy).sub (k.color_symm k hy))))

lemma parity (h : Station z g) (k : Station z b) (u : Split z g) (v : Split z b)
    (hy : y ∈ z.set) :
    unmixed (mirror (fault g b y)) ∧ straight (slant g b y) := by
  have ⟨a, c⟩ := h.parity k u v hy
  rw [mirror_fault h k hy]
  exact ⟨((h.lap_split u hy).sub (k.lap_split v hy)).add
    (a.sub (k.parity k v v hy).1).toDual,
    ((straight_bill hy (h.cost.hol hy) u).sub
      (straight_bill hy (k.cost.hol hy) v)).sub c⟩

lemma chord_same (b y) : chord b b y = 0 := by
  funext i; simp [chord, Reduced.wForm, Reduced.gauge]

/-! ## Nonlinear correction

Mirror the Poisson forcing in this step so we can use a plain
fixed point on the full matrix field space. -/

def sat (d : Disk) (b m : MField) :=
  d.pump (fun y => mirror (fault (b + m) b y)) (slant (b + m) b)

lemma sat_symm (d b m y) : (sat d b m y).IsSymm :=
  Disk.pump_symm (fun _ _ => mirror_symm _) _ _

lemma sat_null (hy : y ∈ d.zone.set) : sat d b 0 y = 0 := by
  rw [sat, add_zero]
  exact Disk.pump_null (fun _ _ => by simp [fault]) (fun _ _ => by simp [slant, chord_same]) hy

lemma sat_center (d b m) : sat d b m 0 = 0 := Disk.pump_center

namespace PricesOK
variable (ok : PricesOK)
include ok

lemma rough {b m : K → MField} (h : NearPath d.zone b) (c : Track d.zone 3 hVal m) :
    Track d.zone 3 pairFee (fun t => sat d (b t) (m t)) := by
  have w : NearPath d.zone (fun t => b t + m t) :=
    (Track.add h c).congr fun _ _ _ _ => sub_add_eq_add_sub ..
  have f := ok.nonlinear w h
  exact Disk.pump_track (f.1.linear mirror mirror_price) f.2

lemma stop (h : Near d.zone b) : Stop d.zone 3 hVal (sat d b) where
  w := d.nonneg
  pos := by zprice []
  track c := ok.rough h.track c

lemma tax_cost (h : Near d.zone b) (c : Cost d.zone 3 fee m) :
    Cost d.zone 3 tax (sat d b m) := by
  have k := (ok.stop h).shrink (c.weaken (by zprice [])) .zero (c.sub .zero)
  exact (k.weaken (by zprice [])).congr
    (fun _ hy => by change _ - sat _ _ 0 _ = _; rw [sat_null hy, sub_zero])

lemma tax_path {b m : K → MField} (h : NearPath d.zone b) (c : Track d.zone 3 fee m) :
    Track d.zone 3 tax (fun t => sat d (b t) (m t)) :=
  ⟨fun ht => ok.tax_cost (h.each ht) (c.each ht),
    (ok.rough h (c.weaken (by zprice []))).arc⟩

lemma fields (h : Near d.zone g) (k : Near d.zone b) :
    Cost d.zone 1 pairFee (fun y => mirror (fault g b y)) ∧
      Cost d.zone 2 pairFee (slant g b) :=
  let r := ok.nonlinear h.track k.track
  ⟨r.1.atZero.linear _ mirror_price, r.2.atZero⟩

lemma sat_split (h : Station d.zone (b + m)) (k : Station d.zone b)
    (u : Split d.zone b) (v : Split d.zone m) :
    Split d.zone (sat d b m) :=
  let r := ok.fields h.small k.small
  let p := fun {y} (hy : y ∈ d.zone.set) =>
    parity h k (fun _ hx => (u _ hx).add (v _ hx)) u hy
  fun _ hy => Disk.pump_unmixed r.1.reg r.2.reg (fun _ hx => (p hx).1) (fun _ hx => (p hx).2) hy

/-- Higher precision on reaction. Interpolate jointly in both arguments. -/
lemma sat_veil (h : Near d.zone b) (c : Cost d.zone 3 fee m)
    (vb : Veil d.zone fee b) (vm : Veil d.zone tax m) :
    Veil d.zone tip (sat d b m) := by
  obtain ⟨b', sb, ub, db⟩ := vb
  obtain ⟨m', sm, um, dm⟩ := vm
  have h' : Near d.zone b' :=
    (h.sub (db.weaken (by zprice []))).congr (fun _ _ => by rw [Pi.sub_apply]; abel)
  have c' : Cost d.zone 3 fee m' :=
    (c.sub (dm.weaken (by zprice []))).congr (fun _ _ => sub_sub_cancel ..)
  have s : Station d.zone b' := ⟨h', fun hx => sb _ hx⟩
  refine ⟨sat d b' m', fun _ _ => sat_symm ..,
    ok.sat_split (s.plus (c'.weaken (by zprice [])) sm) s ub um, ?_⟩
  let q := 0.8 * hVal
  have cm : Track d.zone 3 fee (magnify q m m') :=
    c'.magnify (dm.weaken (by unfold q; zprice []))
  have hb : NearPath d.zone (magnify q b b') := by
    refine (h'.magnify (q := q) (f := fun x => b x - eta) ?_).congr ?_
    · exact (db.weaken (by unfold q; zprice [])).congr
        (fun _ _ => (sub_sub_sub_cancel_right ..).symm)
    · intro t _ x _
      rw [magnify, sub_sub_sub_cancel_right, sub_add_eq_add_sub]
      rfl
  have dd := (ok.tax_path hb cm).diff (q := q) (by unfold q; zprice [])
  rw [magnify_mon, magnify_mon, magnify_zero, magnify_zero] at dd
  exact dd.weaken (by unfold q; zprice [])

/-! ## Reading off the PDE -/

lemma read {s₀} (h : Station d.zone g) (k : Station d.zone b) (hs : d.zone.Reg s)
    (eb : Set.EqOn (color b b) s₀ d.zone.set)
    (e : d.Balanced (lead (s - s₀) + fault g b) (slant g b) (g - b)) :
    Circuit d.zone g b s ∧
    ∀ q, (∀ y ∈ d.zone.set, Price q (seep g s y)) → ∀ y ∈ d.zone.set, Price q (gap g s y) := by
  have cir : Circuit d.zone g b s := by
    refine ⟨h, k, hs, ?_⟩
    intro y hy
    have a := (lap_sub (h.cost.hol hy) (k.cost.hol hy)).symm.trans (e.lap hy)
    rw [Pi.add_apply, fault, lead, Pi.sub_apply, eb hy, add_left_comm] at a
    have t := congrArg dual (neg_add_eq_zero.mp (left_eq_add.mp a))
    rw [dual_dual, dual_dual] at t
    exact (sub_left_inj.mp t).symm
  have r : d.Range (chord g b) := e.gauge.congr fun y hy => by
    have l : bill (g - b) y = _ := bill_sub (h.cost.hol hy) (k.cost.hol hy)
    dsimp only
    rw [slant, l, sub_sub_cancel]
  have c := (ok.fields h.small k.small).2.weaken (q := 0) (by zprice [])
  have dg := h.cost.track.toBill.atZero
  have db := k.cost.track.toBill.atZero
  have w : Cost d.zone 2 0 (chord g b) :=
    ((dg.sub db).sub c).congr (fun _ _ => sub_sub_cancel ..)
  exact ⟨cir, fun _ => recover ok cir w r⟩

end PricesOK

lemma Veil.congr {g'} (h : Veil z q g) (e : Set.EqOn g g' z.set) : Veil z q g' :=
  let ⟨v, s, u, c⟩ := h
  ⟨v, s, u, c.congr fun _ hy => by rw [Pi.sub_apply, Pi.sub_apply, e hy]⟩

lemma PricesOK.reply (ok : PricesOK) {a s₀} (k : Station d.zone b)
    (eb : Set.EqOn (color b b) s₀ d.zone.set) (hs : d.zone.Reg s)
    (ha : Suit d (s - s₀) a)
    (hm : Cost d.zone 3 hVal m) (em : Set.EqOn m (a + sat d b m) d.zone.set) :
    Reply d b s a (b + m) := by
  have h : Station d.zone (b + m) :=
    k.plus hm (fun _ hy => by rw [em hy]; exact (ha.symm _ hy).add (sat_symm ..))
  have cm : Cost d.zone 3 fee m :=
    (ha.cost.add (((ok.stop k.small).bind hm).weaken (by zprice []))).congr em.symm
  have t := ok.tax_cost k.small cm
  have f := ok.fields h.small k.small
  have l := ha.eqn.add (Disk.pump_law f.1 f.2) ha.cost.reg t.reg (RegularZ.const 0) f.2.reg
  rw [zero_add] at l
  have ⟨cir, re⟩ := ok.read h k hs eb (by
    rw [add_sub_cancel_left]
    exact l.congr em.symm (fun _ hy => congrArg (_ + ·) (mirror_fault h k hy)) (fun _ _ => rfl))
  have e : Set.EqOn (sat d b m) (b + m - b - a) d.zone.set := by
    intro y hy
    rw [add_sub_cancel_left, Pi.sub_apply, em hy, Pi.add_apply, add_sub_cancel_left]
  refine ⟨cir, re _, ?_, t.congr e, ?_⟩
  · rw [Pi.add_apply, em d.zero, Pi.add_apply, sat_center, add_zero]
  · intro vb va
    exact (ok.sat_veil k.small cm vb ((va.add t.veil).congr em.symm)).congr e

lemma PricesOK.ignition (ok : PricesOK) : Ignition := by
  intro d b k
  have t := ok.stop k.small
  refine ⟨fun a => b + Stop.result (sat d b) a, ?_, ?_, ?_⟩
  · intro s₀ s a eb hs ha
    have c := ha.cost.weaken (q := hVal) (by zprice [])
    exact ok.reply k eb hs ha (t.cost c) (fun _ => t.equation c)
  · intro a c y hy
    exact (Arc.const _).add (t.arc (c.weaken (by zprice [])) hy)
  · intro a e y hy
    have ea : Set.EqOn (Stop.result (sat d b) a) 0 d.zone.set :=
      t.unique (Cost.zero.congr e.symm) Cost.zero
        (fun _ hx => by rw [e hx, sat_null hx, add_zero])
    rw [Pi.add_apply, ea hy, Pi.zero_apply, add_zero]

end

/-! ## Proof of the remainder estimates

Test formulas in pairs. Compare them with surrogate formulas
obtained by zeroing some of the metric slots. If we do this in a
suitable grading (see Reduced.Grade), we gain a factor on the
difference from the surrogate. On the other hand we can then use
explicit cancellations in the surrogate formula (e.g., its
second-order part is exact).

We do not need symmetry in these estimates, because here we are
only working with slot formulas. -/

namespace Pairing

structure Rules where
  base : ℕ → ℝ
  diff : ℕ → ℝ
  base_zero : base 0 = 0
  diff_zero : diff 0 = hVal
  base_mul (i j : ℕ) : base (i + j) ≤ base i + base j
  diff_mul (i j : ℕ) : diff (i + j) ≤ diff i + base j

abbrev Two := Bool × K × Plane
abbrev line (x : Two → K) (a : Bool) (t : K) (y : Plane) := x (a, t, y)

structure Pass (r : Rules) (z : Zone) (k i : ℕ) (x : Two → K) : Prop where
  base (a : Bool) : Track z k (r.base i) (line x a)
  diff : Track z k (r.diff i) (fun t y => line x true t y - line x false t y)

variable {r : Rules} {z : Zone} {k i j : ℕ} {x y : Two → K}

lemma same (h : Track z k (r.base i) (line x true))
    (e : line x true = line x false) :
    Pass r z k i x where
  base := by rwa [Bool.forall_bool, ← e, and_self]
  diff := by rw [e]; simp only [ sub_self]; exact Track.zero

lemma fixed {c : K} (p : Price 0 c) : Pass r z k 0 (fun _ => c) :=
  same (Track.const (by rwa [r.base_zero])) rfl

lemma passes
    (h : Track z k (r.diff i) (fun t y => line x true t y - line x false t y))
    (hd : r.base i ≤ r.diff i)
    (b : Track z k (r.base i) (line x false)) :
    Pass r z k i x where
  base a := by
    cases a
    · exact b
    · exact ((h.weaken hd).add b).congr (fun _ _ _ _ => sub_add_cancel ..)
  diff := h

def test (r : Rules) (z : Zone) (k : ℕ) : Reduced.Grade (fun _ : Two => K) where
  ok := Pass r z k
  zero _ := same .zero rfl
  one := fixed .one
  half := fixed price_half
  add h g :=
    ⟨fun _ => (h.base _).add (g.base _),
      (h.diff.add g.diff).congr (fun _ _ _ _ => sub_add_sub_comm ..)⟩
  neg h :=
    ⟨fun _ => (h.base _).neg,
      h.diff.neg.congr (fun _ _ _ _ => neg_sub' ..)⟩
  mul {i j x y} h g := by
    refine ⟨fun _ => ((h.base _).mul (g.base _)).weaken (r.base_mul ..), ?_⟩
    have l := (h.diff.mul (g.base true)).weaken (r.diff_mul ..)
    have p := ((h.base false).mul g.diff).weaken
      (show r.diff (i + j) ≤ _ by rw [add_comm i, add_comm (r.base _)]; exact r.diff_mul ..)
    exact (l.add p).congr (fun _ _ _ _ => by rw [sub_mul, mul_sub, sub_add_sub_cancel])

/-- Degree zero entries are bounded, differing at price H.
Positive-degree entries cost H, differing at
price 2H from a degree threshold (here n+1) on. -/
def threshold (n : ℕ) : Rules where
  base i := if i = 0 then 0 else hVal
  diff i := if i ≤ n then hVal else pairFee
  base_zero := rfl
  diff_zero := ite_eq_left (Nat.zero_le _)
  base_mul i j := by
    by_cases h : j = 0
    · subst j; simp
    by_cases g : i = 0
    · subst i; simp
    simp only [ite_eq_right g, ite_eq_right h]
    split <;> zprice []
  diff_mul i j := by
    by_cases h : j = 0
    · subst j; simp
    rw [ite_eq_right h]
    split <;> split <;> zprice []

/-- Degree is vector degree. -/
def affine (q : ℝ) : Rules where
  base i := i * q
  diff i := i * q + hVal
  base_zero := by simp
  diff_zero := by simp
  base_mul _ _ := by simp [add_mul]
  diff_mul _ _ := by rw [Nat.cast_add, add_mul, add_right_comm]

lemma base0_apply
    (p : Track z k hVal (fun t y => line x true t y - line x false t y))
    (b : Track z k 0 (line x false)) :
    (test r z k).ok 0 x :=
  passes (by rwa [r.diff_zero]) (by rw [r.base_zero, r.diff_zero]; zprice []) (by rwa [r.base_zero])

lemma to_zero (hi : r.base i ≤ hVal) (di : r.diff i ≤ hVal)
    (p : Track z k hVal (line x true)) (e : line x false = 0) :
    (test r z k).ok i x :=
  ⟨fun a => by
      cases a
      · rw [e]; exact Track.zero
      · exact p.weaken hi,
    by rw [e]; simp only [Pi.zero_apply, sub_zero]; exact p.weaken di⟩

lemma out (p : (test r z k).ok i x) :
    Track z k (r.diff i) (fun t y => line x true t y - line x false t y) := Pass.diff p

/-! ### Metric slots -/

abbrev Fam := K → MField

variable {g b : Fam}

lemma det {m} (h : m ∈ disc 0 eta) : ExactPrice 0 m.det :=
  det_close eta_price (by rw [eta_det]; zprice []) h

lemma vary {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
    (h : Track z k hVal (fun t y => g t y - eta)) {F : M4 → A}
    (hf : Hol F (disc 0 eta)) (p : ∀ m ∈ disc 0 eta, Price 0 (F m)) :
    Track z k hVal (fun t y => F (g t y) - F eta) := by
  have e (m) (hm : m ∈ disc 0 (0 : M4)) : m + eta ∈ disc 0 eta := by
    change High _ (_ - _)
    change High _ (_ - _) at hm
    simpa using hm
  refine (h.compose (by zprice []) ((hf.comp (Hol.id.add (.const _)) e).sub (.const (F eta)))
    (by rw [zero_add, sub_self])
    (fun m hm => (p _ (e m hm)).sub (p _ mem_disc_self))).congr ?_
  intro t _ y _
  rw [sub_add_cancel]

abbrev left {A : Type} (f s : K → Plane → A) : Two → A
  | (true, t, y) => f t y
  | (false, t, y) => s t y

abbrev cell0 (g : Fam) := left g (fun _ _ => eta)

lemma matrix (h : Track z k hVal (fun t y => g t y - eta)) :
    (test r z k).mx 0 (cell0 g) :=
  fun i j => base0_apply (h.slot i j) (.const (eta_price.entry i j))

lemma inverse (h : Track z k hVal (fun t y => g t y - eta)) :
    (test r z k).mx 0 (fun a => (cell0 g a)⁻¹) := by
  have p m (hm : m ∈ disc 0 eta) : Price 0 m⁻¹ :=
    price_inv (by zprice [hm, eta_price]) (det hm)
  have d := vary h (Hol.id.matrix_invZ (fun _ => det)) p
  exact fun i j => base0_apply (d.slot i j) (.const ((p _ mem_disc_self).entry i j))

lemma volume (h : Track z k hVal (fun t y => g t y - eta)) :
    (test r z k).ok 0 (fun a => rt (cell0 g a).det) := by
  have f : Hol (fun m => rt m.det) (disc 0 eta) :=
    fun _ c s => arc_rt c.detZ (fun _ ht => det (s ht))
  have p m (hm : m ∈ disc 0 eta) : Price 0 (rt m.det) := (exact_rt (det hm)).1
  exact base0_apply (vary h f p) (.const (p _ mem_disc_self))

/-! ### Gauge remainder: two derivatives; start the gain at degree one -/

abbrev gau (g : Fam) (a : Two) : MS :=
  (cell0 g a, pd (g a.2.1) a.2.2, 0)

lemma gauge_metric (h : NearPath z g) :
    (test (threshold 0) z 2).OnMetric 1 (gau g) where
  val := matrix h.down
  inv := inverse h.down
  grad i j k := same ((h.der_shift i).slot j k) rfl
  hess _ _ _ _ := (test _ _ _).zero _

lemma gau_false (g b t y) :
    Reduced.wForm (gau g (false, t, y)) (gau b (false, t, y)) =
      bill (g t) y - bill (b t) y := by
  let Γ := Reduced.gamma (gau b (false, t, y))
  rw [Reduced.wForm]
  change Reduced.gauge eta⁻¹ Γ (eta - eta) (pd (g t) y - pd (b t) y) = _
  rw [eta_inv, sub_self, ← gauge_bill _ Γ, ← gauge_bill _ Γ]
  funext i
  rw [Pi.sub_apply, gauge_flat, gauge_flat, gauge_flat]
  simp only [flatTrace, Pi.sub_apply, Matrix.sub_apply]
  ring

lemma slant_track (h : NearPath z g) (hb : NearPath z b) :
    Track z 2 pairFee (fun t => slant (g t) (b t)) := by
  apply Track.pi
  intro i
  refine (out ((test _ _ _).wForm (gauge_metric h) (gauge_metric hb) i)).neg.congr ?_
  intro t _ y _
  dsimp only [line]
  rw [gau_false, neg_sub]
  rfl

/-! ### Fault: one derivative; start the gain at degree two -/

abbrev form (g : Fam) (a : Two) : MS :=
  (cell0 g a,
   left (fun t y => pd (g t) y) (fun _ _ => 0) a,
   pdd (g a.2.1) a.2.2)

abbrev P (z) := test (threshold 1) z 1

lemma form_metric (h : NearPath z g) :
    (P z).OnMetric 1 (form g) where
  val := matrix h.down.down
  inv := inverse h.down.down
  grad i j k := to_zero le_rfl le_rfl ((h.der_shift i).down.slot j k) rfl
  hess i j l k := same (((h.der_shift j).pdAt i).slot l k) rfl

def op (g b : Fam) (a : Two) := redSlot (form g a) (form b a)

lemma op_test (h : NearPath z g) (hb : NearPath z b) : (P z).mx 2 (op g b) := by
  let p := P z
  have m := form_metric h
  have rm := p.redForm m (form_metric hb)
  have v : p.mx 2 (fun a => EE.rev (form g a).1 (form g a).1⁻¹
      (Reduced.redForm (form g a) (form b a))) :=
    fun i j => p.sub (rm i j)
      (p.mul (p.mul₀ p.half (p.sum fun l => p.sum fun k =>
        p.mul₀ (m.inv l k) (rm l k))) (m.val i j))
  have a := p.mm (p.mm₀ m.inv v) m.inv
  exact fun i j => p.mul₀ (p.mul₀ p.two (volume h.down.down)) (a i j)

def common (b : Fam) (t y) :=
  (2 : K) • Reduced.redLower eta 0 (form b (false, t, y))

lemma dual_at_eta {m : MS} (e : m.1 = eta) (b : MS) :
    dual (redSlot m b) = (2 : K) • Reduced.redForm m b := by
  have vol : rt eta.det = 1 := by
    change |eta.det|.sqrt = 1
    rw [eta_det, abs_neg, abs_one, K.sqrt_one]
  have l x := eta_metric.rev_raise x
  rw [eta_inv] at l
  rw [redSlot, e, eta_inv, vol, mul_one, dual_smul, ← l]
  rw [← dual, dual_dual]

lemma baseline (g b : Fam) (t y) :
    dual (op g b (false, t, y)) = common b t y - lap2 (g t) y := by
  rw [op, dual_at_eta rfl, Reduced.redForm, smul_sub, smul_smul, EE.two_mul_half, one_smul]
  change common b t y - Reduced.tr eta⁻¹ (pdd (g t) y) = _
  rw [eta_inv, lap_state]

lemma main_track (h : NearPath z g) (hb : NearPath z b) :
    Track z 1 pairFee (fun t y => lap2 (g t) y + dual (color (g t) (b t) y) - common b t y) := by
  have c : Track z 1 pairFee (fun t y => op g b (true, t, y) - op g b (false, t, y)) :=
    .matrix fun i j => out (op_test h hb i j)
  refine (c.linear dualMap dual_price).congr ?_
  intro t _ y _
  rw [map_sub, dualMap_apply, dualMap_apply, baseline]
  change dual (color (g t) (b t) y) - _ = _
  abel

lemma fault_track (h : NearPath z g) (hb : NearPath z b) :
    Track z 1 pairFee (fun t => fault (g t) (b t)) := by
  refine ((main_track h hb).sub (main_track hb hb)).congr ?_
  have e x y : dual (x - y) = dual x - dual y := map_sub dualMap x y
  intro t _ y _
  rw [fault, e]
  abel

/-! ### Vector equation: no derivatives; use the degree of the vector -/

variable {q : ℝ}

abbrev loop (g : Fam) (a : Two) : MS :=
  (cell0 g a,
   left (fun t y => pd (g t) y) (fun _ _ => 0) a,
   left (fun t y => pdd (g t) y) (fun _ _ => 0) a)

abbrev Q (q : ℝ) (z) := test (affine q) z 0

lemma cost_zero (q : ℝ)
    (p : Track z 0 hVal (line x true)) (e : line x false = 0) :
    (Q q z).ok 0 x :=
  to_zero (by rw [Rules.base_zero]; zprice []) (Rules.diff_zero _).le p e

lemma loop_metric (h : NearPath z g) :
    (Q q z).OnMetric 0 (loop g) where
  val := matrix h.down.down.down
  inv := inverse h.down.down.down
  grad i j k := cost_zero _ ((h.der_shift i).down.down.slot j k) rfl
  hess i j l k := cost_zero _ (((h.der_shift j).pdAt i).down.slot l k) rfl

lemma constant (p : Track z 0 q (line x true)) (e : line x true = line x false) :
    (Q q z).ok 1 x :=
  same (by rw [show (affine q).base 1 = q from by simp [affine]]; exact p) e

open Ell.Reduced

lemma lower_zero (g : M4) (v dv) : vecLower (g, 0, 0) v dv = 0 := by
  have c (u : M4) : EE.christ u 0 = 0 := by funext i j k; simp [EE.christ]
  have cg : gamma (g, 0, 0) = 0 := c _
  have dc : dGamma (g, 0, 0) = 0 := by funext i; simp [dGamma, EE.dChrist, EE.linChrist, c]
  have ds : symDiff 0 0 v dv = 0 := by
    ext i j k; simp [symDiff, sym, EE.nablaCov]
  rw [vecLower, cg, dc, ds]
  funext i; simp [Reduced.gauge]

abbrev vs (v : K → VField) (a : Two) := state (v a.2.1) a.2.2

variable {v : K → VField}

lemma vector (cv : Track z 2 q v) :
    (Q q z).OnVS 0 1 (vs v) where
  val i := constant (cv.down.down.entry i) rfl
  grad i j := constant ((cv.pdAt i).down.entry j) rfl
  hess i j l := constant (((cv.pdAt j).pdAt i).entry l) rfl

lemma vec_base (g v t y) :
    vecForm (loop g (false, t, y)) (vs v (false, t, y)) = lap2 (v t) y := by
  change tr eta⁻¹ (pdd (v t) y) + vecLower (eta, 0, 0) _ _ = _
  rw [lower_zero, add_zero, eta_inv, lap_state]

lemma vec_track (h : NearPath z g) (cv : Track z 2 q v) :
    Track z 0 (q + hVal)
      (fun t y => lap2 (v t) y - vecForm (state (g t) y) (state (v t) y)) := by
  rw [← show (affine q).diff 1 = q + hVal from by simp [affine]]
  apply Track.pi
  intro i
  refine (out ((Q q z).vecForm (loop_metric h) (vector cv) i)).neg.congr ?_
  intro t _ y _
  dsimp only [line]
  rw [vec_base, neg_sub]
  rfl

end Pairing

lemma estimates : PricesOK where
  nonlinear h k := ⟨Pairing.fault_track h k, Pairing.slant_track h k⟩
  vec h c _ hy := (Pairing.vec_track h.track c.track).atZero.price hy

end Forge
end

public section

section
open ZoomCalc Ell Ell.Mer

set_option linter.unusedSectionVars true

theorem softWorld
    [Request] [Design] [Block] [Ridge] [Ridge.Valid] [Atlas.Geometry]
    [CupTheory] [LogTheory]
    [IntegrationTheory] [ArcTheory] [GenericTheory] [ElemTheory]
    [EE.Theory] [GaugeTheory] [Cal.ZoomTheory] [KmanTheory] [KerrK.Theory]
    [PatchTheory] [Socket] [KRespond] [Mer.Theory] [LightTheory] [LocalSlideTheory] :
    World :=
  Forge.world Forge.estimates.ignition

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Soft.softWorld

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
