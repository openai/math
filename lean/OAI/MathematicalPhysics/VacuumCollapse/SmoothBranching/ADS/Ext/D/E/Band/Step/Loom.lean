module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Shuttle

/-!
# The packet loom

For choke comparisons (ADS `dann`; F.D9). We use packet variables throughout,
including in the linearizations. We have to repeatedly reason about:

* legality of the packets being manipulated
  (separate from magnitude estimates on them);
* slicing out parts of a packet for different purposes,
  e.g. the fresh part, the axial part;
* pricing them, or differences between them,
  sometimes in limited regions.

Here we set up elementary calculus of these aspects of the packets,
e.g. recording that when we localize we can extract the axial violation
before or after and can account through any region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Posterior
open scoped Cash
open Elastic
open ZoomCalc Place Engine Engine.Kiln

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {b : Book}

abbrev Endo (m : Menu) := Packet m → Packet m

section
variable (o : Office b) (j : ℕ)

/-!
## Packet classes at a positive day

Our basic space is `Cabin` (here at `late j`). In particular, this
is suited both to the macroscopic solve and to the mode projections.
Recall the hierarchy:

* `Weft` adds the metric slice condition.
* `Yarn` is for retained contents only. Thus `tt` acts as identity
  (meaning: retaining core data and emitted TT; see `Kiln.fig`).
* `Patch` is a real `Yarn` and `Skein` additionally has a price.

`Mill`: the packet operations needed here are available; later we
also use the mask operation, and `Loom` adds these and the calendar
geometry `Outfit`.
-/

structure Mill : Prop where
  latch : Latch o (late j)
  handle : handle o ≤ b.tiny

structure Patch (x : Packet b.page) : Prop extends Yarn o j x where
  real : companion x = x

structure Skein (p : ℝ) (x : Packet b.page) : Prop extends Patch o j x where
  price : Price p x

abbrev InCabin := Cabin o (late j)

/-- An additive alignment-preserving operation in the cabin,
with regional estimate. -/
structure Shuttle (F : Endo b.page) (fee : ℝ := b.tiny) : Prop where
  mill : Mill o j
  sub (x y) : F (x - y) = F x - F y
  closed {x} : InCabin o j x → InCabin o j (F x)
  weft {x} : Weft o j x → Weft o j (F x)
  tt {x} : InCabin o j x → tt o (F x) = F (tt o x)
  conj {x} : InCabin o j x → companion (F x) = F (companion x)
  keep {x} : InCabin o j x → ∀ k, keep k (F x) = F (keep k x)
  off {x} : InCabin o j x → off o (F x) = F (off o x)
  through {D p x} : InCabin o j x → Through D p x → Through D (p - fee) (F x)

/-- Take out the violation. On retained channels, this leaves
the correct axial frequency. -/
def paid (x : Packet b.page) := x - off o x

end

variable {o : Office b} {j : ℕ} {p q : ℝ} {x y : Packet b.page}

theorem Skein.cut (h : Skein o j p x) (l : q ≤ p) : Skein o j q x :=
  ⟨h.toPatch, h.price.mono l⟩

namespace Mill

variable (M : Mill o j)
include M

theorem zero : InCabin o j 0 := M.latch.zero

theorem sub (hx : InCabin o j x) (hy : InCabin o j y) : InCabin o j (x - y) :=
  M.latch.sub hx hy

theorem add (hx : InCabin o j x) (hy : InCabin o j y) : InCabin o j (x + y) :=
  M.latch.add hx hy

theorem weftZero : Weft o j 0 := by
  refine ⟨M.zero, M.zero.has, M.zero.symm, fun a => ?_⟩
  rw [Pi.zero_apply, Clock.osc_zero]
  exact .zero

theorem weftSub (hx : Weft o j x) (hy : Weft o j y) : Weft o j (x - y) := by
  have h := M.sub hx.cabin hy.cabin
  refine ⟨h, h.has, h.symm, fun a => ?_⟩
  rw [Pi.sub_apply, Clock.osc_sub]
  exact (hx.met.sliced a).sub (hy.met.sliced a)

theorem yarnZero : Yarn o j 0 := ⟨M.weftZero, tt_zero _⟩

theorem yarnSub (hx : Yarn o j x) (hy : Yarn o j y) : Yarn o j (x - y) :=
  ⟨M.weftSub hx.toWeft hy.toWeft, by rw [(linear_tt _).map_sub, hx.tt, hy.tt]⟩

theorem patchZero : Patch o j 0 := ⟨M.yarnZero, companion_zero⟩

theorem patchSub (hx : Patch o j x) (hy : Patch o j y) : Patch o j (x - y) :=
  ⟨M.yarnSub hx.toYarn hy.toYarn, by rw [linear_companion.map_sub, hx.real, hy.real]⟩

theorem skeinZero : Skein o j p 0 := ⟨M.patchZero, .zero⟩

theorem skeinSub (hx : Skein o j p x) (hy : Skein o j p y) : Skein o j p (x - y) :=
  ⟨M.patchSub hx.toPatch hy.toPatch, hx.price.sub hy.price⟩

theorem weftAdd (hx : Weft o j x) (hy : Weft o j y) : Weft o j (x + y) := by
  simpa only [zero_sub, sub_neg_eq_add] using M.weftSub hx (M.weftSub M.weftZero hy)

theorem yarnAdd (hx : Yarn o j x) (hy : Yarn o j y) : Yarn o j (x + y) := by
  simpa only [zero_sub, sub_neg_eq_add] using M.yarnSub hx (M.yarnSub M.yarnZero hy)

theorem patchAdd (hx : Patch o j x) (hy : Patch o j y) : Patch o j (x + y) := by
  simpa only [zero_sub, sub_neg_eq_add] using M.patchSub hx (M.patchSub M.patchZero hy)

theorem skeinAdd (hx : Skein o j p x) (hy : Skein o j p y) : Skein o j p (x + y) := by
  simpa only [zero_sub, sub_neg_eq_add] using M.skeinSub hx (M.skeinSub M.skeinZero hy)

end Mill

namespace Shuttle

variable {F G : Endo b.page} {f g : ℝ}
variable (h : Shuttle o j F f)
include h

theorem zero : F 0 = 0 := by simpa only [sub_self] using h.sub 0 0

theorem add (x y) : F (x + y) = F x + F y := by
  have := h.sub (x + y) y
  rw [add_sub_cancel_right] at this
  exact (eq_sub_iff_add_eq.mp this).symm

theorem yarn (hx : Yarn o j x) : Yarn o j (F x) :=
  ⟨h.weft hx.toWeft, by rw [h.tt hx.cabin, hx.tt]⟩

theorem patch (hx : Patch o j x) : Patch o j (F x) :=
  ⟨h.yarn hx.toYarn, by rw [h.conj hx.cabin, hx.real]⟩

theorem price (hx : InCabin o j x) (px : Price p x) : Price (p - f) (F x) :=
  fun a z => through_iff.mp (h.through hx (Step.through px)) a z (Set.mem_univ _)

theorem skein (hx : Skein o j p x) : Skein o j (p - f) (F x) :=
  ⟨h.patch hx.toPatch, h.price hx.cabin hx.price⟩

theorem holds {k} (hx : InCabin o j x) (hk : Kiln.keep k x = x) :
    Kiln.keep k (F x) = F x := by rw [h.keep hx, hk]

theorem paid (hx : InCabin o j x) (hk : Kiln.off o x = 0) :
    Kiln.off o (F x) = 0 := by rw [h.off hx, hk, h.zero]

theorem owes (hx : InCabin o j x) (hk : Kiln.off o x = x) :
    Kiln.off o (F x) = F x := by rw [h.off hx, hk]

variable {D : Set K4}

theorem diff (hx : InCabin o j x) (hy : InCabin o j y) (d : Through D p (x - y)) :
    Through D (p - f) (F x - F y) := by
  rw [← h.sub]
  exact h.through (h.mill.sub hx hy) d

theorem agrees (hx : InCabin o j x) (hy : InCabin o j y) (e : Agrees D x y) :
    Agrees D (F x) (F y) :=
  Agrees.of_price fun r => (h.diff hx hy (p := r + f) e.price).weaken
    (add_sub_cancel_right _ _).ge

theorem only (hx : InCabin o j x) (g : Only D x) : Only D (F x) := by
  have e := h.agrees (D := Dᶜ) hx h.mill.zero g
  rw [h.zero] at e
  exact e

theorem weaken (l : f ≤ g) : Shuttle o j F g :=
  { h with through := fun hx px => (h.through hx px).weaken (sub_le_sub_left l _) }

theorem after (k : Shuttle o j G g) :
    Shuttle o j (fun x => F (G x)) (g + f) where
  mill := h.mill
  sub x y := by rw [k.sub, h.sub]
  closed hx := h.closed (k.closed hx)
  weft hx := h.weft (k.weft hx)
  tt hx := by rw [h.tt (k.closed hx), k.tt hx]
  conj hx := by rw [h.conj (k.closed hx), k.conj hx]
  keep hx a := by rw [h.keep (k.closed hx), k.keep hx]
  off hx := by rw [h.off (k.closed hx), k.off hx]
  through hx px := by
    rw [← sub_sub]
    exact h.through (k.closed hx) (k.through hx px)

theorem less (k : Shuttle o j G f) :
    Shuttle o j (fun x => F x - G x) f where
  mill := h.mill
  sub x y := by rw [h.sub, k.sub, sub_sub_sub_comm]
  closed hx := h.mill.sub (h.closed hx) (k.closed hx)
  weft hx := h.mill.weftSub (h.weft hx) (k.weft hx)
  tt hx := by rw [(linear_tt _).map_sub, h.tt hx, k.tt hx]
  conj hx := by rw [linear_companion.map_sub, h.conj hx, k.conj hx]
  keep hx a := by rw [(linear_keep _).map_sub, h.keep hx, k.keep hx]
  off hx := by rw [(linear_off _).map_sub, h.off hx, k.off hx]
  through hx px := (h.through hx px).sub (k.through hx px)

end Shuttle

namespace Mill

variable (M : Mill o j)
include M

theorem one : Shuttle o j (fun x => x) 0 :=
  ⟨M, fun _ _ => rfl, fun h => h, fun h => h, fun _ => rfl, fun _ => rfl,
   fun _ _ => rfl, fun _ => rfl, fun _ h => by rwa [sub_zero]⟩

private theorem byStop {F : Endo b.page}
    (h : Stop o (late j) F)
    (sub : ∀ x y, F (x - y) = F x - F y)
    (t : ∀ {x}, InCabin o j x → tt o (F x) = F (tt o x))
    (c : ∀ {x}, InCabin o j x → companion (F x) = F (companion x))
    (k : ∀ {x}, InCabin o j x → ∀ k, keep k (F x) = F (keep k x))
    (s : ∀ {x}, InCabin o j x → off o (F x) = F (off o x)) :
    Shuttle o j F where
  mill := M
  sub := sub
  closed := h.closed
  weft hx := ⟨h.closed hx.cabin, h.met hx.cabin hx.met⟩
  tt := t
  conj := c
  keep := k
  off := s
  through hx px := Through.weaken
    (fun X hm => h.here hx (px X hm)) (sub_le_sub_left M.handle _)

theorem select (k) : Shuttle o j (keep k) :=
  M.byStop (M.latch.keep_law k) (linear_keep k).map_sub
    (M.latch.tt_keep · k) (M.latch.companion_keep · k)
    (fun hx _ => M.latch.keep_comm hx _ _) (M.latch.off_keep · k)

theorem owe : Shuttle o j (off o) :=
  M.byStop M.latch.off_law (linear_off o).map_sub M.latch.tt_off
    (M.latch.off_companion · |>.symm) (fun hx k => (M.latch.off_keep hx k).symm)
    (fun _ => rfl)

theorem retain : Shuttle o j (tt o) :=
  M.byStop M.latch.tt_law (linear_tt o).map_sub (fun _ => rfl)
    (M.latch.tt_companion · |>.symm) (fun hx k => (M.latch.tt_keep hx k).symm)
    (M.latch.tt_off · |>.symm)

theorem respect : Shuttle o j (paid o) :=
  (M.one.weaken (g := b.tiny) (by step_cash b [])).less M.owe

theorem tt_core (hx : InCabin o j x) (hk : keep .core x = x) :
    tt o x = x := calc
  _ = tt o (keep .core x) := by rw [hk]
  _ = x := by rw [M.latch.tt_keep hx, M.latch.keep_core_tt hx, hk]

theorem center_core (hx : InCabin o j x) :
    center (keep .core x) = center x := by
  rw [M.latch.center_keep hx, M.latch.keep_core_center hx]

theorem center_tt (hx : InCabin o j x) :
    center (tt o x) = center x := by
  rw [← M.center_core (M.retain.closed hx), M.latch.keep_core_tt hx, M.center_core hx]

theorem mean : Shuttle o j center := by
  apply M.byStop M.latch.center_law linear_center.map_sub _
    (fun _ => (center_companion _).symm)
    (fun hx k => (M.latch.center_keep hx k).symm)
    (fun hx => (M.latch.center_off hx).symm)
  intro x hx
  rw [M.center_tt hx]
  exact M.tt_core (M.latch.center_law.closed hx) (M.latch.keep_core_center hx)

theorem yarn (hx : Weft o j x) : Yarn o j (tt o x) :=
  ⟨M.retain.weft hx, M.latch.tt_tt hx.cabin⟩

theorem yarn_ret (hx : Yarn o j x) : keep .ret x = x := by
  simpa only [hx.tt] using M.latch.keep_ret_tt hx.cabin

theorem paid_zero (hx : InCabin o j x) : off o (paid o x) = 0 := by
  rw [paid, M.owe.sub, M.latch.off_off hx, sub_self]

variable {k k' : Kin b.page}

theorem smaller (hx : InCabin o j x) (h : k ⊆ k') : keep k (keep k' x) = keep k x := by
  rw [M.latch.keep_inter hx, Set.inter_eq_left.mpr h]

theorem inside (hx : InCabin o j x) (h : k ⊆ k') : keep k' (keep k x) = keep k x := by
  rw [M.latch.keep_comm hx, M.smaller hx h]

theorem central (hx : InCabin o j x) (h : Kin.core ⊆ k) :
    center (keep k x) = center x := by
  rw [← M.center_core ((M.select _).closed hx), M.smaller hx h, M.center_core hx]

end Mill

/-! ## Hosts and guests

All retained contents split into hosts and guests according to day.
Guests have fresh dates; hosts (the rest) can have weak and veteran
rays, and the core. The channel sets are the `Kin` definitions
of `Kiln`; the arithmetic here pays attention to next-day promotion.
-/

namespace Slots

section
variable {m : Menu} {i : ℕ}

omit [E.Size] [Place.Socket] [Zoom]

theorem core_host : (Kin.core : Kin m) ⊆ Kin.host i := fun _ => Or.inl

theorem veterans : (Kin.veteran i : Kin m) ⊆ Kin.host i := by
  rintro _ (h | ⟨r, rfl, h⟩)
  · exact .inl h
  exact .inr ⟨_, rfl, by omega⟩

theorem rays_core : Disjoint (Kin.rays : Kin m) Kin.core := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ h
  cases h

theorem join : (Kin.host i : Kin m) ∪ Kin.fresh i = Kin.ret := by
  apply Set.Subset.antisymm
  · rintro _ ((h | ⟨r, rfl, _⟩) | ⟨r, rfl, _⟩)
    · exact .inl h
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · rintro _ (h | ⟨r, rfl⟩)
    · exact .inl (.inl h)
    rcases lt_or_ge r.node.date.val i with h | h
    · exact .inl (.inr ⟨_, rfl, h⟩)
    · exact .inr ⟨_, rfl, h⟩

theorem gap : Disjoint (Kin.host i : Kin m) (Kin.fresh i) := by
  apply Set.disjoint_right.mpr
  rintro _ ⟨r, rfl, h⟩ (e | ⟨s, e, k⟩)
  · cases e
  cases e
  exact h.not_gt k

theorem pred : (Kin.veteran i : Kin m) = Kin.host (i - 1) := by
  simp only [Kin.veteran, Kin.host, Nat.lt_sub_iff_add_lt]

end
end Slots

namespace Mill

variable (M : Mill o j)
include M

theorem fork (hx : Yarn o j x) (i : ℕ) :
    keep (.host i) x + keep (.fresh i) x = x := by
  rw [← M.latch.keep_union hx.cabin _ _ Slots.gap, Slots.join, M.yarn_ret hx]

end Mill

/-! ## Spatial masks -/

section
variable {m : Menu}

def stencil (f : K4 → K) (x : Packet m) : Packet m :=
  fun a z => f z.2 • x a z

variable (f g : K4 → K) (x y : Packet m)
omit [Place.Socket]

theorem stencil_sub : stencil f (x - y) = stencil f x - stencil f y :=
  funext fun _ => funext fun _ => smul_sub ..

theorem sub_stencil : stencil (f - g) x = stencil f x - stencil g x :=
  funext fun _ => funext fun _ => sub_smul ..

theorem stencil_zero : stencil f (0 : Packet m) = 0 :=
  funext fun _ => funext fun _ => smul_zero ..

theorem one_stencil : stencil 1 x = x :=
  funext fun _ => funext fun _ => one_smul ..

theorem stencil_one {D} (h : ∀ X ∈ D, f X = 1) : Agrees D (stencil f x) x := by
  intro a z hz; rw [stencil, h _ hz, one_smul]

theorem stencil_only {D} (h : ∀ X, f X ≠ 0 → X ∈ D) :
    Only D (stencil f x) := by
  intro a z hz
  rw [stencil, not_not.mp (mt (h _) hz), zero_smul]

theorem companion_stencil : companion (stencil f x) = stencil f (companion x) := by
  funext a z i j
  exact (starLinearEquiv K (A := KC)).map_smul _ _

private theorem viaKC :
    stencil f x = fun a z => ((algebraMap K KC) ∘ f) z.2 • x a z :=
  funext fun _ => funext fun _ => (IsScalarTower.algebraMap_smul ..).symm

end

section
variable {m : Menu}
variable (f : K4 → K)

theorem tt_stencil (o : Office b) (x : Packet b.page) :
    tt o (stencil f x) = stencil f (tt o x) := by
  rw [viaKC, viaKC]
  exact tt_mask _ _

private theorem viaPrint {v w : Seats m}
    (h : ∀ d l, v d l = algebraMap K KC (f d.2.2) • w d l) :
    publish v = stencil f (publish w) := by
  rw [show v = _ from funext fun _ => funext fun _ => h .., viaKC]
  funext a z
  exact synthZ_smul ..

theorem keep_stencil (k) (x : Packet m) : keep k (stencil f x) = stencil f (keep k x) := by
  apply viaPrint
  intro d l
  split
  · rw [viaKC]; exact seats_mask ..
  exact (smul_zero _).symm

theorem tone_stencil (o : Office b) (ζ) (x : Packet b.page) :
    tone o ζ (stencil f x) = stencil f (tone o ζ x) := by
  apply viaPrint
  intro d l
  unfold pitch
  split
  · rw [viaKC]
    simp only [seats_mask]
    simp only [north, Function.comp_apply]
    exact fourierCoeffZ_smul ..
  exact (smul_zero _).symm

theorem off_stencil (o : Office b) (x : Packet b.page) :
    off o (stencil f x) = stencil f (off o x) := by
  unfold off
  rw [keep_stencil, tone_stencil, stencil_sub]

end

section
variable {D : Set K4} {f : K4 → K}
omit [Place.Socket]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Through.stitch
    (h : Through D p x) (l : Lid b f) :
    Through D p (stencil f x) :=
  fun X k a w => zero_add p ▸ (l.price X).smul (h X k a w)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Through.mask
    (h : Through D p x) (l : Lid b f) (s : ∀ X, f X ≠ 0 → X ∈ D) :
    Price p (stencil f x) :=
  (stencil_only _ _ s).price (h.stitch l)

theorem stencil_price (h : Price p x) (l : Lid b f) : Price p (stencil f x) :=
  (through h).mask l (fun _ _ => Set.mem_univ _)

end

structure Loom (o : Office b) (j : ℕ) : Prop extends Mill o j, Outfit o.a j where
  mask_cabin {f x} : Lid b f → InCabin o j x → InCabin o j (stencil f x)
  mask_met {f x} : Lid b f → Packet.Met (Room o j) x → Packet.Met (Room o j) (stencil f x)

theorem Loom.mask (L : Loom o j) {f} (l : Lid b f) :
    Shuttle o j (stencil f) 0 where
  mill := L.toMill
  sub := stencil_sub f
  closed := L.mask_cabin l
  weft h := ⟨L.mask_cabin l h.cabin, L.mask_met l h.met⟩
  tt _ := tt_stencil ..
  conj _ := companion_stencil ..
  keep _ _ := keep_stencil ..
  off _ := off_stencil ..
  through _ h := by rw [sub_zero]; exact h.stitch l

/-!
## Preparing a packet

To handle a record in a chamber after the edit, we want an object
with which to move among several settings: choke-local transactions,
through-region posterior comparisons, global legal macroscopic inputs.
In each case using the same packet. We

* cut to the chamber with a cloth;
* take the retained part;
* on the old rays, make an additional cut near the rear edge.

In particular, we won't need to apply the comparison with a freshly
cut old background as we change region.

We also present a way of accounting with this object: carrying costs
for a particular group of rays, carrying violation costs, and
extracting cached prices for use the next day.
-/

abbrev senior {m : Menu} (j : ℕ) : Kin m := Kin.host j ∩ Kin.rays

-- Abbreviations to recognize some of the decompositions in comparisons.

abbrev home {m : Menu} (j : ℕ) : Endo m := keep (.host j)
abbrev guests {m : Menu} (j : ℕ) : Endo m := keep (.fresh j)

abbrev guardPrice (b : Book) := b.f * b.page.v 224.6

section
variable (o : Office b) (j : ℕ)

abbrev honor (x : Packet b.page) := paid o (home j x)
abbrev owing (x : Packet b.page) := off o (home j x)

/-- Crop senior rays near the rear edge of the chamber. -/
def dress (x : Packet b.page) :=
  x - stencil (1 - tassel o.a j) (keep (senior j) x)

/-- Crop the perturbation at the chamber boundary. -/
def warp (Y : Page b) :=
  stencil (cloth o.a j) (wake o Y)

def clothTT (Y : Page b) := tt o (warp o j Y)

/-- Our retained extension. -/
def face (Y : Page b) := dress o j (clothTT o j Y)

def Edge (x : Packet b.page) : Prop := Only {X | Crop o j X} (keep (senior j) x)

/-- Quality of the extension irrespective of any good axial
prices. In particular guards against having old rays too early. -/
structure Guard (x : Packet b.page) : Prop extends Skein o j (guardPrice b) x where
  support : Only (wrap o.a j) x
  edge : Edge o j x

/-- Cached for use in a step. The assignment of prices corresponds
to the moving schedule: the weak are a subset of the hosts, complementing
the veterans; at the next step all hosts are veterans.

* The discounted price `.20` for host violations, the full
  `.40` price on veteran violations (increments to transaction order).
* One unit for the weak altogether.
-/
structure Cache (x : Packet b.page) : Prop where
  owed : Zeal.Earns b j (rent b j 0.40) (owing o j x)
  recent : Price (b.pay j 1) (guests (j - 1) (home j x))

theorem clothTT_eq (Y : Page b) :
    clothTT o j Y = stencil (cloth o.a j) (tt o (wake o Y)) :=
  tt_stencil ..

end

theorem Shuttle.edge {F : Endo b.page} {fee : ℝ} (s : Shuttle o j F fee)
    (hx : InCabin o j x) (e : Edge o j x) : Edge o j (F x) := by
  unfold Edge
  rw [s.keep hx]
  exact s.only ((s.mill.select _).closed hx) e

theorem Edge.add (hx : Edge o j x) (hy : Edge o j y) : Edge o j (x + y) := by
  rw [Edge, (linear_keep _).map_add]
  exact Only.add hx hy

theorem Edge.sub (hx : Edge o j x) (hy : Edge o j y) : Edge o j (x - y) := by
  rw [Edge, (linear_keep _).map_sub]
  exact Only.sub hx hy

namespace Loom

variable (L : Loom o j) {Y Y' : Page b}
include L

theorem costume' {i} (S : Outfit o.a i) : Shuttle o j (dress o i) := by
  refine (L.one.weaken (by step_cash b [])).less ?_
  simpa only [add_zero] using
    (L.mask (.sub .one S.tassel_lid)).after (L.select (senior i))

theorem costume : Shuttle o j (dress o j) := L.costume' L.toOutfit

theorem dress_belt {t} : Agrees (belt o.a j t) (dress o j x) x := by
  intro a z h
  rw [dress, Pi.sub_apply, Pi.sub_apply, stencil, Pi.sub_apply, Pi.one_apply,
    L.tassel_belt h, sub_self, zero_smul, sub_zero]

theorem dress_core (hx : InCabin o j x) :
    keep .core (dress o j x) = keep .core x := by
  rw [dress, (linear_keep _).map_sub, keep_stencil,
    L.latch.keep_out ((L.select _).closed hx) (L.latch.keep_keep hx _)
      (Slots.rays_core.mono_left Set.inter_subset_right),
    stencil_zero, sub_zero]

theorem dress_guests (hx : InCabin o j x) :
    guests j (dress o j x) = guests j x := by
  rw [guests, dress, (linear_keep _).map_sub, keep_stencil,
    L.latch.keep_out ((L.select _).closed hx) (L.latch.keep_keep hx _)
      (Slots.gap.mono_left Set.inter_subset_left),
    stencil_zero, sub_zero]

theorem dress_edge (hx : InCabin o j x) : Edge o j (dress o j x) := by
  rw [Edge, dress, (linear_keep _).map_sub, keep_stencil, L.latch.keep_keep hx,
    sub_stencil, one_stencil, sub_sub_cancel]
  apply stencil_only
  intro X h
  have k : X ∈ rail o.a (j - 0.24) :=
    L.rail_anti (by linarith only) (L.tassel_supp h)
  simpa only [rail, Set.mem_ofPred_eq, Crop, map_sub, map_natCast, real_scientific] using k

theorem support : Only (wrap o.a j) (warp o j Y) :=
  stencil_only _ _ (fun _ => L.cloth_supp)

theorem warp_awning : Agrees (awning o.a j) (warp o j Y) (wake o Y) :=
  stencil_one _ _ (fun _ => L.cloth_one)

theorem face_belt {t} :
    Agrees (belt o.a j t) (face o j Y) (clothTT o j Y) := L.dress_belt

theorem face_guests (hY : InCabin o j (warp o j Y)) :
    guests j (face o j Y) = guests j (clothTT o j Y) :=
  L.dress_guests (L.retain.closed hY)

theorem warp_price (h : Legal o (late j) Y) :
    Price (budget b) (warp o j Y) := by
  apply stencil_price _ L.cloth_lid
  intro a z
  change Price (budget b) (Y.1 a z.2 + Y.2 a z - o.oracle.venue a z.2)
  rw [add_sub_right_comm]
  exact (h.price a z.2).add ((h.cash a z).mono (by step_cash b []))

theorem warp_diff (h : Price p (Y - Y')) :
    Price p (warp o j Y - warp o j Y') := by
  rw [warp, warp, ← stencil_sub]
  apply stencil_price _ L.cloth_lid
  intro a z
  change Price p ((Y.1 a z.2 + Y.2 a z - o.oracle.venue a z.2) -
    (Y'.1 a z.2 + Y'.2 a z - o.oracle.venue a z.2))
  rw [sub_sub_sub_cancel_right, add_sub_add_comm]
  exact (h.fst a _).add (h.snd a _)

omit [Socket] L in
theorem warp_only {D} (h : Within D (Y - Y')) :
    Only D (warp o j Y - warp o j Y') := by
  intro a z x
  simp only [Pi.sub_apply, warp, stencil, wake, total, Pi.add_apply]
  rw [show inert (Y.1 a) z = inert (Y'.1 a) z from sub_eq_zero.mp (h.1 a _ x),
    show Y.2 a z = Y'.2 a z from sub_eq_zero.mp (h.2 a _ x), sub_self]

end Loom

/-- A usable chamber crop. -/
structure Gauze (o : Office b) (j : ℕ) (Y : Page b) : Prop where
  legal : Legal o (late j) Y
  beat : OnBeat b Y
  whole : Whole b Y
  weft : Weft o j (warp o j Y)
  real : companion (warp o j Y) = warp o j Y

namespace Loom

variable (L : Loom o j) {Y Y' : Page b} (h : Gauze o j Y) (h' : Gauze o j Y')
include L h

theorem drape : Skein o j (budget b - b.tiny) (clothTT o j Y) where
  toYarn := L.yarn h.weft
  real := by rw [clothTT, L.retain.conj h.weft.cabin, h.real]
  price := L.retain.price h.weft.cabin (L.warp_price h.legal)

theorem guard : Guard o j (face o j Y) :=
  ⟨(L.costume.skein (L.drape h)).cut (by step_cash b []),
    (L.costume.after L.retain).only h.weft.cabin L.support,
    L.dress_edge (L.drape h).cabin⟩

include h' in
theorem face_diff (hy : Price p (Y - Y')) :
    Price (p - (b.tiny + b.tiny)) (face o j Y - face o j Y') := by
  have t := L.costume.after L.retain
  rw [face, face, clothTT, clothTT, ← t.sub]
  exact t.price (L.sub h.weft.cabin h'.weft.cabin) (L.warp_diff hy)

include h' in
theorem face_only {D} (hy : Within D (Y - Y')) :
    Only D (face o j Y - face o j Y') := by
  have t := L.costume.after L.retain
  rw [face, face, clothTT, clothTT, ← t.sub]
  exact t.only (L.sub h.weft.cabin h'.weft.cabin) (warp_only hy)

theorem face_core :
    keep .core (face o j Y) = keep .core (warp o j Y) := by
  rw [face, L.dress_core (L.drape h).cabin, clothTT, L.latch.keep_core_tt h.weft.cabin]

/-- The mean in the face packet is the mean geometric soft deviation
of the record, with the same wrapping. -/
theorem face_center :
    center (face o j Y) =
      stencil (cloth o.a j) (fun a => inert ((Y.1 - o.oracle.venue) a)) := by
  rw [← L.center_core (L.guard h).cabin, L.face_core h, L.center_core h.weft.cabin]
  funext a z
  let D : K4 → KM →ₗ[K] KM := fun X => cloth o.a j X • LinearMap.id
  change Clock.mean (fun z => D z.2 (wake o Y a z)) z.2 =
    D z.2 ((Y.1 a - o.oracle.venue a) z.2)
  rw [Clock.mean_map, wake, total, Clock.mean_sub, Clock.mean_add, Clock.mean_inert,
    h.legal.wave.mean, add_zero, Clock.mean_inert]

end Loom

/-! ## Refreshing the cache -/

/-- Past the meeting, for carrying results forward. -/
def afterCut (a : Atlas b) (j : ℕ) :=
  desk a j true ∩ {X | kerf a j X = 0 ∧ ¬ Thin a j X}

/-- Prices to be established by the two posterior comparisons. -/
structure Harvest (o : Office b) (j : ℕ) (x : Packet b.page) : Prop where
  hosts : Through (afterCut o.a j) (rent b j 0.91) (owing o j x)
  fresh : Through (afterCut o.a j) (rent b j 0.242) (off o (guests j x))
  total : Through (afterCut o.a j) (b.pay j (1 + 0.10 / Rung.order)) (guests j x)

theorem Mill.cleared (M : Mill o j) (hx : Yarn o j x) (h : Harvest o j x) :
    Through (afterCut o.a j) (rent b j 0.242) (off o x) := by
  rw [← M.fork hx j, M.owe.add]
  exact (h.hosts.weaken (by step_cash b [Rung.seed_le b.page j])).add h.fresh

namespace Loom

variable (L : Loom o j) (S : Outfit o.a (j + 1))
include L S

theorem next {Y} :
    clothTT o (j + 1) Y = stencil (cloth o.a (j + 1)) (face o j Y) := by
  rw [clothTT_eq]
  funext a z
  simp only [stencil]
  by_cases h : cloth o.a (j + 1) z.2 = 0
  · rw [h, zero_smul, zero_smul]
  have d := Shift.desk_core (L.next_desk (S.cloth_supp h))
  rw [L.face_belt a z d, clothTT_eq, stencil, L.cloth_one (L.core_awning (L.belt_span d)), one_smul]

/-- Next day's further crop isolates the part where the
harvest applies. Thus we can get global prices at that stage,
and cache precisely because of promotion. -/
private theorem recut (hx : Yarn o j x) (h : Harvest o j x) :
    Cache o (j + 1) (dress o (j + 1) (stencil (cloth o.a (j + 1)) x)) := by
  let F := fun z => dress o (j + 1) (stencil (cloth o.a (j + 1)) z)
  have s : Shuttle o j F (0 + b.tiny) :=
    (L.costume' S).after (L.mask S.cloth_lid)
  have sf {p z} (k : InCabin o j z) (t : Through (afterCut o.a j) p z) :
      Price (p - b.tiny) (F z) :=
    (L.costume' S).price ((L.mask S.cloth_lid).closed k)
      (t.mask S.cloth_lid fun _ i =>
        ⟨L.next_desk (S.cloth_supp i), L.next_fade (S.cloth_supp i)⟩)
  have z := hx.cabin
  have y := L.owe.closed z
  change Cache o (j + 1) (F x)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [owing, home, s.keep z, s.off ((L.select _).closed z), L.latch.off_keep z]
    exact (sf ((L.select _).closed y) ((L.select _).through y (L.cleared hx h))).mono (by
      step_cash b [(Rung.fee_succ b.page j).le, Rung.seed_le b.page j])
  · rw [owing, home, L.latch.off_keep (s.closed z),
      L.smaller (L.owe.closed (s.closed z)) Slots.veterans,
      Slots.pred, Nat.add_sub_cancel, ← L.latch.off_keep (s.closed z),
      s.keep z, s.off ((L.select _).closed z)]
    exact (sf (L.owe.closed ((L.select _).closed z)) h.hosts).mono (by
      step_cash b [(Rung.fee_succ b.page j).le, Rung.seed_le b.page j])
  · have Fz := (L.select (.fresh j)).closed z
    rw [home, guests, Nat.add_sub_cancel, L.latch.keep_comm (s.closed z),
      s.keep z, s.keep Fz]
    exact (sf ((L.select _).closed Fz) ((L.select _).through Fz h.total)).mono (by
      step_cash b [(Rung.fee_succ b.page j).le, Rung.seed_le b.page j])

theorem refresh {Y} (g : Yarn o j (face o j Y)) (h : Harvest o j (face o j Y)) :
    Cache o (j + 1) (face o (j + 1) Y) := by
  rw [face, L.next S]
  exact L.recut S g h

end Loom

namespace Mill

variable (M : Mill o j)
include M

theorem splitHost (hx : InCabin o j x) :
    home j x = keep .core x + keep (senior j) x := by
  have l : Kin.core ∪ senior j = (Kin.host j : Kin b.page) := by
    refine Set.Subset.antisymm (Set.union_subset Slots.core_host Set.inter_subset_left) ?_
    rintro _ (h | h)
    · exact .inl h
    · refine .inr ⟨.inr h, ?_⟩
      obtain ⟨_, rfl, _⟩ := h
      exact ⟨_, rfl⟩
  rw [← M.latch.keep_union hx _ _ (Slots.rays_core.mono_left Set.inter_subset_right).symm, l]

/-- For the initial cache, when *all* senior data is small. -/
theorem deposit (hx : InCabin o j x)
    (pc : Price (rent b j 0.8) (off o (keep .core x)))
    (ps : Price (rent b j 0.8) (keep (senior j) x)) :
    Cache o j x := by
  have z := (M.select (senior j)).closed hx
  have ph : Price (rent b j 0.6) (owing o j x) := by
    rw [owing, M.splitHost hx, M.owe.add]
    exact (pc.mono (by step_cash b [Rung.seed_le b.page j])).add
      ((M.owe.price z ps).mono (by step_cash b [Rung.seed_le b.page j]))
  refine ⟨⟨ph.mono (by step_cash b [Rung.seed_le b.page j]), ?_⟩, ?_⟩
  · exact ((M.select _).price (M.owe.closed ((M.select _).closed hx)) ph).mono
      (by step_cash b [Rung.seed_le b.page j])
  · rw [guests, M.splitHost hx, (M.select _).add,
      M.latch.keep_out ((M.select _).closed hx) (M.latch.keep_keep hx _)
        (Slots.gap.mono_left Slots.core_host), zero_add]
    exact ((M.select _).price z ps).mono (by step_cash b [Rung.seed_le b.page j])

end Mill

/-! ## The inheritance

We will use the clean packet to price and bill transactions. For some
purposes it is important to compare against holding only veterans:
the difference costs essentially one leaf. The cached violation itself
is also a valuable packet to take from this preparation. We use it
to prescribe a target violation.
-/

section
variable (o : Office b) (j : ℕ)

/-- A bill: like Zeal.Bill, with veteran and weak prices;
not necessarily supported at the choke. -/
structure Tab (q : ℝ) (x : Packet b.page) : Prop extends Zeal.Earns b j q x where
  cabin : InCabin o j x
  tt : tt o x = x
  real : companion x = x
  host : home j x = x
  owes : off o x = x

/-- An outstanding metric piece. -/
structure Splice (q : ℝ) (x : Packet b.page) : Prop extends Tab o j q x where
  met : x.Met (Room o j)

abbrev Legacy := Splice o j (rent b j 0.40)
end

theorem incumbent_skein (h : Incumbent o j x) : Skein o j b.hostFloor x where
  cabin := h.cabin
  met := h.met
  tt := h.tt
  real := h.real
  price := h.price

theorem Splice.skein (h : Splice o j q x) : Skein o j (q - b.pay j 0.2) x where
  cabin := h.cabin
  tt := h.tt
  met := h.met
  real := h.real
  price := h.weak

theorem Splice.lower (h : Splice o j q x) (l : p ≤ q) : Splice o j p x :=
  {h with weak := h.weak.mono (sub_le_sub_right l _), strong := h.strong.mono l}

namespace Shuttle
variable {F : Endo b.page} (s : Shuttle o j F 0)
include s

theorem free (hx : InCabin o j x) (px : Price p x) : Price p (F x) := by
  simpa only [sub_zero] using s.price hx px

theorem tab (h : Tab o j q x) : Tab o j q (F x) where
  cabin := s.closed h.cabin
  tt := by rw [s.tt h.cabin, h.tt]
  real := by rw [s.conj h.cabin, h.real]
  host := s.holds h.cabin h.host
  owes := s.owes h.cabin h.owes
  weak := s.free h.cabin h.weak
  strong := by
    rw [s.keep h.cabin]
    exact s.free ((s.mill.select _).closed h.cabin) h.strong

theorem splice (h : Splice o j q x) : Splice o j q (F x) :=
  ⟨s.tab h.toTab, (s.weft h.skein.toWeft).met⟩
end Shuttle

namespace Mill

variable (M : Mill o j)
include M

theorem tabZero : Tab o j q 0 :=
  ⟨⟨.zero, by rw [keep_zero]; exact .zero⟩, M.zero, M.retain.zero, companion_zero,
    (M.select _).zero, M.owe.zero⟩

theorem tabSub (hx : Tab o j q x) (hy : Tab o j q y) : Tab o j q (x - y) where
  cabin := M.sub hx.cabin hy.cabin
  tt := by rw [M.retain.sub, hx.tt, hy.tt]
  real := by rw [linear_companion.map_sub, hx.real, hy.real]
  host := ((M.select _).sub ..).trans (congrArg₂ (· - ·) hx.host hy.host)
  owes := by rw [M.owe.sub, hx.owes, hy.owes]
  weak := hx.weak.sub hy.weak
  strong := by
    rw [(M.select _).sub]
    exact hx.strong.sub hy.strong

theorem tabAdd (hx : Tab o j q x) (hy : Tab o j q y) : Tab o j q (x + y) := by
  simpa only [zero_sub, sub_neg_eq_add] using M.tabSub hx (M.tabSub M.tabZero hy)

theorem spliceAdd (hx : Splice o j q x) (hy : Splice o j q y) : Splice o j q (x + y) :=
  ⟨M.tabAdd hx.toTab hy.toTab, (M.weftAdd hx.skein.toWeft hy.skein.toWeft).met⟩

private theorem senior_eq (hx : InCabin o j x) (k : home j x = x) :
    keep (senior j) x = keep .rays x := by
  rw [senior, Set.inter_comm, ← M.latch.keep_inter hx]
  unfold home at k
  rw [k]

theorem edge (hx : Incumbent o j x) : Edge o j x := by
  rw [Edge, M.senior_eq hx.cabin hx.host]
  exact fun _ _ h => not_not.mp (mt hx.crop h)

theorem incumbent (h : Skein o j b.hostFloor x) (k : home j x = x)
    (o₁ : off o x = 0) (e : Edge o j x) : Incumbent o j x := by
  rw [Edge, M.senior_eq h.cabin k] at e
  exact ⟨h.cabin, h.met, h.tt, k, o₁, h.real, fun hx => of_not_not (mt (e _ _) hx), h.price⟩

/-- An input for the transaction estimate whether or not we
also have a cache. -/
theorem honest (h : Guard o j x) : Incumbent o j (honor o j x) :=
  M.incumbent
    (((M.respect.after (M.select _)).skein h.toSkein).cut (by step_cash b []))
    (M.respect.holds ((M.select _).closed h.cabin) (M.latch.keep_keep h.cabin _))
    (M.paid_zero ((M.select _).closed h.cabin))
    ((M.respect.after (M.select _)).edge h.cabin h.edge)

theorem legacy (h : Guard o j x) (c : Cache o j x) :
    Legacy o j (owing o j x) :=
  have y := (M.owe.after (M.select (.host j))).patch h.toPatch
  ⟨⟨c.owed, y.cabin, y.tt, y.real,
      M.owe.holds ((M.select _).closed h.cabin) (M.latch.keep_keep h.cabin _),
      M.latch.off_off ((M.select _).closed h.cabin)⟩, y.met⟩

theorem recent (h : Yarn o j x) :
    x - keep (.veteran j) x = guests (j - 1) x := by
  rw [Slots.pred]
  exact sub_eq_of_eq_add' (M.fork h _).symm

/-- We can actually use the smaller saving required in
`Zeal.Satiety` for the difference to a veterans-only host.
This matches the discount. -/
theorem satiety (h : Guard o j x) (c : Cache o j x) : Zeal.Satiety o j (honor o j x) := by
  have u := M.honest h
  refine ⟨u, _, M.incumbent ?_ ?_ ?_ ?_, M.latch.keep_keep u.cabin _, ?_⟩
  · have c := (M.select (.veteran j)).after (M.respect.after (M.select (.host j)))
    exact (c.skein h.toSkein).cut (by step_cash b [])
  · exact M.inside u.cabin Slots.veterans
  · exact (M.select _).paid u.cabin u.off
  · exact (M.select _).edge u.cabin (M.edge u)
  rw [M.recent (incumbent_skein u).toYarn, honor, guests,
    M.respect.keep ((M.select _).closed h.cabin)]
  exact (M.respect.price ((M.select _).closed ((M.select _).closed h.cabin)) c.recent).mono
    (by step_cash b [Rung.seed_le b.page j])

end Mill

theorem split_honor (o : Office b) (j : ℕ) (x : Packet b.page) :
    honor o j x + owing o j x = home j x :=
  sub_add_cancel ..

end Posterior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
