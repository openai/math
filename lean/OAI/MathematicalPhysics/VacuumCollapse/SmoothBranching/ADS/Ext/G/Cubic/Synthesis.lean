module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Resonator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Per-group synthesis

Three parts:

* per-group synthesis,
* the soft keyboard,
* combining both controls.

## Overview of the first part

Combining the resonators to synthesize a speaker target. Here the
cubic response is an abstract receiver admitting a single-register
response law, including the agreement with our width kernel in the
screen slots.

* Work at a fixed group (`Dial`, with a few price thresholds) and
  aperture configuration (`Session`).
* Ordinary ink (before conversion to phases) means we have linear
  synthesis; there is only a finite sum over columns and axes here.
* The response decomposes as variation on a back field (supported
  near the wall), plus stress-like fields on the pencil windows.
* After adding these stresses, we compare to our target. Their difference
  vanishes on the characteristic planes and hence, using the flux
  estimate from Slab, is negligible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith

section

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
open SlabFG

variable [Zoom]

structure Dial (d : Day) where
  i : ℕ
  lt : i < nAct

namespace Dial
variable {d : Day} (l : Dial d)

/-- Width threshold for ink regularity: must be on the
slow side of the pitch in order to synthesize. -/
abbrev pitch := pitchRate l.i

/-- Width for the output. -/
abbrev next := pace (l.i + 1)

abbrev base := 3 * fee d.k l.i

/-- Offset from the base (in units of k). -/
def level (a : ℝ) := l.base + a * d.k

abbrev target := l.level (-0.005)
abbrev reed := l.level (-0.006)
abbrev reserve := l.level (-0.015)
abbrev precision := l.level 0.40
abbrev result := l.level 0.39

end Dial

/-! ## Apertures -/

variable {d : Day} {r p q : ℝ} {x : KV 4} {e : K}

/-- Rates usable for Slab and optics. -/
abbrev Rates := Icc σG (3*σG)

abbrev thin (S : Set (KV 4)) := Mesh.disc fineRate S

namespace Rates

omit [Zoom] in
theorem legal (h : r ∈ Rates) : r ∈ Icc 0 wallFee :=
  ⟨le_trans (by norm_num) h.1, h.2.trans (by unfold wallFee; norm_num)⟩

omit [Zoom] in
theorem pos (h : r ∈ Rates) : 0 < r := lt_of_lt_of_le (by norm_num) h.1

end Rates

omit [Zoom] in
theorem rates_pace {i} (hi : i ≤ nAct) : pace i ∈ Rates :=
  ⟨(pace_bounds hi).1, (pace_bounds hi).2.trans (by norm_num)⟩

theorem Dial.rate (l : Dial d) : l.next ∈ Rates := rates_pace l.lt

omit [Zoom] in
theorem fine_fee : wallFee ≤ fineRate := by unfold wallFee fineRate; norm_num

theorem thin_wall [SpoolTheory] (S : Set (KV 4)) (hr : r ∈ Rates) :
    (thin S).pad ≤ (Mesh.wall r S).pad := by
  unfold thin
  rw [←Mesh.cord_self]
  exact Mesh.pad_mono (Mesh.cord_mono ((Rates.legal hr).2.trans fine_fee) fine_fee .rfl)

structure Aperture (d : Day) (e : K) : Prop extends Sun d where
  bound : e ∈ Icc d.ret 1

theorem Sun.ap (s : Sun d) : Aperture d d.ret := ⟨s, le_rfl, s.ground.mem.2⟩

namespace Aperture
variable (a : Aperture d e)
include a

theorem range : e ∈ Icc (-1) 1 := ⟨(Zs.range a.toSound).1.trans a.bound.1, a.bound.2⟩

theorem sub : d.booth.Ice e ⊆ Sun.ice d := ice_mono a.ground.ticks a.bound.1

variable [SpoolTheory]

theorem belt (hr : r ∈ Rates) : Belt r wallFee (d.booth.Ice e) :=
  belt_ice a.ground.ticks a.ground.frugal (Rates.legal hr) a.range

theorem fee_cozy : (Mesh.disc wallFee (d.booth.Ice e)).Cozy := by
  rw [← Mesh.cord_self]
  exact (belt_ice a.ground.ticks a.ground.frugal ⟨wallFee_pos.le, le_rfl⟩ a.range).cozy

theorem disc_sub (hx : x ∈ d.booth.Ice e) :
    disc wallFee x ⊆ d.booth.Ice e :=
  a.fee_cozy.sub hx

theorem fine : (thin (d.booth.Ice e)).Cozy :=
  Mesh.cozy_disc (fun _ hx => (disc_anti fine_fee).trans (a.disc_sub hx))

end Aperture

theorem wall_yard (hx : z x = 0) : x ∈ Yard :=
  mem_yard (by rw [hx, abs_zero]; exact mul_nonneg (by karith) (mon_pos _).le)

theorem wall_ice {b : Ticks K} (hx : z x = 0) : x ∈ b.Ice e :=
  yard_subset_ice (wall_yard hx)

/-! ## Operations on sheets -/

variable {ι : Type} {F H : Sheet}

structure AddHere {A : Type} [AddCommGroup A] (x : KV 4) (L : Sheet → KV 4 → A) : Prop where
  add : ∀ {f g}, HolAt f x → HolAt g x → L (f+g) x = L f x + L g x

namespace AddHere
variable {A : Type} [AddCommGroup A] {L : Sheet → KV 4 → A} (h : AddHere x L)
include h

theorem zero : L 0 x = 0 := by
  have a : HolAt (0 : Sheet) x := .const _
  simpa using (h.add a a).symm

theorem sub (f : HolAt F x) (g : HolAt H x) :
    L (F-H) x = L F x - L H x := by
  rw [eq_sub_iff_add_eq, ← h.add (f := F-H) (f.sub g) g, sub_add_cancel]

theorem neg (f : HolAt F x) : L (-F) x = -L F x := by
  rw [← zero_sub, h.sub (F := 0) (.const _) f, h.zero, zero_sub]

theorem sum [Fintype ι] {T : ι → Sheet} (k : ∀ i, HolAt (T i) x) :
    L (∑ i, T i) x = ∑ i, L (T i) x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa using h.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add (k i), ih]
    rw [Finset.sum_fn]
    exact .sum fun i _ => k i

end AddHere

theorem vary_here [Cal.ZoomTheory] (d x) : AddHere x (vary d) where
  add f g := (WAction.dB_slot ..).add (Cal.niceM_zoom.mpr f) (Cal.niceM_zoom.mpr g)

theorem drain_here [Cal.ZoomTheory] (d x) : AddHere x (drain d) where
  add f g := (resDiv_linear ..).add (Cal.niceM_zoom.mpr f) (Cal.niceM_zoom.mpr g)

theorem jet_here [ArcTheory] (x n) : AddHere x (inwardJet n) where
  add f g := f.iterZ_add g n _

open Filter

theorem vary_congr [Cal.ZoomTheory] (d) (f : HolAt F x) (h : F =ᶠ[nhdsZ x] H) :
    vary d F x = vary d H x :=
  (WAction.dB_slot ..).congr (Cal.niceM_zoom.mpr f) (by rwa [Cal.hood_zoom])

theorem vary_zero [Cal.ZoomTheory] (d) (h : F =ᶠ[nhdsZ x] 0) :
    vary d F x = 0 :=
  (vary_congr d (F := 0) (.const _) h.symm).symm.trans (vary_here ..).zero

theorem jet_zero [ArcTheory] (h : F =ᶠ[nhdsZ x] 0) (n) :
    inwardJet n F x = 0 :=
  (iterZ_congr h ..).trans (jet_here ..).zero

theorem symm_sum [Fintype ι] {T : ι → Sq 4 K} (k : ∀ i, (T i).IsSymm) :
    (∑ i, T i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun i _ => k i)

theorem tile_sum [Fintype ι] {S a} {T : ι → Sheet} (k : ∀ i, TilesOn a S (T i)) :
    TilesOn a S (∑ i, T i) := by
  intro v hv x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => k i hv hx)

theorem suits_sum [Fintype ι] {T : ι → Sheet} (k : ∀ i, Suits d e r p (T i)) :
    Suits d e r p (∑ i, T i) where
  fringe := by rw [Finset.sum_fn]; exact .sum fun i _ => (k i).fringe
  tiles := tile_sum fun i => (k i).tiles
  symm x hx := by rw [Finset.sum_apply]; exact symm_sum fun i => (k i).symm x hx

theorem suits_neg (k : Suits d e r p F) : Suits d e r p (-F) where
  fringe := k.fringe.neg
  tiles _ hv _ hx := congrArg Neg.neg (k.tiles hv hx)
  symm x hx := (k.symm x hx).neg

theorem suits_add (k : Suits d e r p F) (m : Suits d e r p H) : Suits d e r p (F+H) where
  fringe := k.fringe.add m.fringe
  tiles _ hv _ hx := congrArg₂ (· + ·) (k.tiles hv hx) (m.tiles hv hx)
  symm x hx := (k.symm x hx).add (m.symm x hx)

theorem suits_sub (k : Suits d e r p F) (m : Suits d e r p H) : Suits d e r p (F-H) := by
  rw [sub_eq_add_neg]; exact suits_add k (suits_neg m)

theorem suits_mono {r'} (k : Suits d e r p F) (a : r ≤ r') (b : q ≤ p) :
    Suits d e r' q F where
  fringe := (k.fringe.mono b).restrict (Mesh.pad_mono (Mesh.cord_mono a le_rfl .rfl))
  tiles := k.tiles
  symm := k.symm

theorem Aperture.hol [SpoolTheory] (a : Aperture d e) (hr : r ∈ Rates)
    (k : Suits d e r p F) (x : KV 4) (hx : x ∈ d.booth.Ice e) :
    HolAt F x :=
  k.fringe.holAt (a.belt hr).cozy hx

/-- The back fields. -/
structure Back (d : Day) (r p : ℝ) (H : Sheet) : Prop extends Suits d d.ret r p H where
  quiet {x : KV 4} : x ∈ Sun.ice d → x ∉ Yard → H x = 0
  jets {x : KV 4} : z x = 0 → ∀ n ≤ 3, inwardJet n H x = 0

theorem Back.sum [SpoolTheory] [ArcTheory] [Fintype ι] {T : ι → Sheet} (s : Sun d)
    (hr : r ∈ Rates) (h : ∀ i, Back d r p (T i)) :
    Back d r p (∑ i, T i) where
  toSuits := suits_sum (fun i => (h i).toSuits)
  quiet hx hn := by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => (h i).quiet hx hn
  jets hx n hn := by
    rw [(jet_here ..).sum (fun i => s.ap.hol hr (h i).toSuits _ (wall_ice hx))]
    exact Finset.sum_eq_zero fun i _ => (h i).jets hx n hn

/-! ## Flux on windows -/

structure Current (d : Day) (e : K) (p : ℝ) (t : Tilt) (s : Bool) (T : Sheet) : Prop where
  fringe : ∃ q, Fringe (thin (d.booth.Ice e)).pad q T
  tiles : TilesOn d.booth.trueSpace (d.booth.Ice e) T
  symm : ∀ x ∈ d.booth.Ice e, (T x).IsSymm
  quiet : ∀ x ∈ d.booth.Ice e, ¬StageLit d t s 0.6 x → T x = 0
  jets : ∀ x, z x = 0 → ∀ n ≤ 4, inwardJet n T x = 0
  sink : ∀ x ∈ d.booth.Ice e, 0 < z x → Price p (drain d T x)

variable {t : Tilt} {s : Bool}

namespace Current

theorem shrink {e'} (h : Current d e p t s F)
    (k : d.booth.Ice e' ⊆ d.booth.Ice e) : Current d e' p t s F where
  fringe := h.fringe.imp fun _ w => w.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl k))
  tiles _ hv _ hx := h.tiles hv (k hx)
  symm _ hx := h.symm _ (k hx)
  quiet _ hx := h.quiet _ (k hx)
  jets := h.jets
  sink _ hx := h.sink _ (k hx)

theorem zero [ArcTheory] [Cal.ZoomTheory] : Current d e p t s 0 where
  fringe := ⟨0, .const .zero⟩
  tiles _ _ _ _ := rfl
  symm _ _ := rfl
  quiet _ _ _ := rfl
  jets _ _ _ _ := (jet_here ..).zero
  sink _ _ _ := by rw [(drain_here ..).zero]; exact .zero

variable [SpoolTheory] (a : Aperture d e)
include a

theorem hol (h : Current d e p t s F) (hx : x ∈ d.booth.Ice e) : HolAt F x :=
  h.fringe.elim fun _ k => k.holAt a.fine hx

variable [Cal.ZoomTheory] [ArcTheory]

theorem sub (h : Current d e p t s F) (k : Current d e p t s H) :
    Current d e p t s (F-H) where
  fringe := by
    obtain ⟨b, hb⟩ := h.fringe
    obtain ⟨c, hc⟩ := k.fringe
    exact ⟨min b c, (hb.mono (min_le_left ..)).sub (hc.mono (min_le_right ..))⟩
  tiles _ hv _ hx := congrArg₂ (· - ·) (h.tiles hv hx) (k.tiles hv hx)
  symm _ hx := (h.symm _ hx).sub (k.symm _ hx)
  quiet _ hx b := by rw [Pi.sub_apply, h.quiet _ hx b, k.quiet _ hx b, sub_self]
  jets _ hx n hn := by
    have m := wall_ice (b := d.booth.toTicks) (e := e) hx
    rw [(jet_here ..).sub (h.hol a m) (k.hol a m), h.jets _ hx n hn, k.jets _ hx n hn, sub_self]
  sink _ hx hz := by
    rw [(drain_here ..).sub (h.hol a hx) (k.hol a hx)]
    exact (h.sink _ hx hz).sub (k.sink _ hx hz)

theorem neg (h : Current d e p t s F) : Current d e p t s (-F) := by
  rw [← zero_sub]
  exact sub a zero h

theorem sum [Fintype ι] {T : ι → Sheet} (h : ∀ i, Current d e p t s (T i)) :
    Current d e p t s (∑ i, T i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← sub_neg_eq_add]
    exact sub a (h i) (neg a ih)

end Current

variable {l : Dial d} {u : Site d}

theorem Site.Ok.top (h : u.Ok) : Aperture d u.e :=
  ⟨h.toSun, h.ret, h.range.2⟩

theorem Site.Ok.bot (h : u.Ok) : Aperture d u.e' :=
  ⟨h.toSun, h.ret.trans h.step.le, h.last⟩

theorem Current.flux [Bell.WindowTheory] (ag : Agent d) (k : u.Ok)
    (h : Current d u.e' l.precision t s F)
    (m : ∀ j x, Spot u t s j x → Blind ((d.fleet.pen t).dq s x) (F x))
    (x) (hx : x ∈ u.V) (hz : 0 ≤ z x) :
    Price l.result (F x) := by
  by_cases lit : StageLit d t s 0.6 x
  · obtain ⟨j, hj, w⟩ := lit
    obtain ⟨p, f⟩ := h.fringe
    refine (ag.flux k.bot.bound (k.windows.ring.mp hj.1).1
      (f.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl inter_subset_left)))
      (fun _ e => h.symm _ e.1) (fun _ _ => h.jets _)
      (fun _ e g => m j _ ⟨e.1, g, hj, e.2⟩) (fun _ e => h.sink _ e.1) x ⟨hx, w⟩ hz).mono ?_
    unfold Dial.result Dial.precision Dial.level debit
    karith [Nat.cast_nonneg (α := ℝ) d.k]
  · rw [h.quiet x hx lit]; exact .zero

/-! ## Receiver and its register specification -/

structure Receiver where
  E : Ink →ₗ[K] Sheet
  O : Ink →ₗ[K] (TS K → K)

structure Pairing (l : Dial d) (R : Receiver) (f : Ink) (H : Sheet) : Prop where
  usable : Usable d l.i l.reserve f
  back : Back d l.next l.reserve H
  hush : ∀ x ∈ d.booth.Reel d.ret, R.O f x = 0

structure Echo (l : Dial d) (R : Receiver) (t : Tilt) (f : Ink) (H : Sheet)
    (T : Bool → Sheet) : Prop extends Pairing l R f H where
  current : ∀ s, Current d d.ret l.precision t s (T s)
  emits : ∀ x ∈ Sun.ice d, R.E f x = vary d H x + ∑ s, T s x

/-- Specification of a receiver's ability to realize one tuned stave. -/
def Resonant [Plane.KernelData] (l : Dial d) (R : Receiver) : Prop :=
  ∀ t a c F, Tuned l.i l.reed F →
    ∃ f H T, Echo l R t f H T ∧ Sings d t a c F T

variable {R : Receiver}

theorem Usable.mono {i} {f} (h : Usable d i p f) (k : q ≤ p) : Usable d i q f :=
  ⟨h.lift, fun hm => (h.price hm).mono k, h.copy⟩

section
variable [Fintype ι] {f : ι → Ink} {G : ι → Sheet}

theorem Usable.sum {i} (h : ∀ b, Usable d i p (f b)) :
    Usable d i p (∑ b, f b) where
  lift := by rw [Finset.sum_fn]; exact .sum fun b _ => (h b).lift
  price hm := by rw [Finset.sum_apply]; exact .sum fun b _ => (h b).price hm
  copy hm hn := by
    rw [Finset.sum_apply] at hn
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact (h b).copy hm hb

variable [ArcTheory] [SpoolTheory] (w : Sun d)
include w

theorem Pairing.sum (h : ∀ b, Pairing l R (f b) (G b)) :
    Pairing l R (∑ b, f b) (∑ b, G b) where
  usable := Usable.sum fun b => (h b).usable
  back := Back.sum w l.rate fun b => (h b).back
  hush _ hx := by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun b _ => (h b).hush _ hx

variable [Cal.ZoomTheory]

theorem Echo.sum {T : ι → Bool → Sheet} (h : ∀ b, Echo l R t (f b) (G b) (T b)) :
    Echo l R t (∑ b, f b) (∑ b, G b) (fun s => ∑ b, T b s) where
  toPairing := Pairing.sum w fun b => (h b).toPairing
  current s := Current.sum w.ap fun b => (h b).current s
  emits x hx := by
    rw [map_sum, (vary_here ..).sum (fun b => w.ap.hol l.rate (h b).back.toSuits _ hx)]
    simp only [Finset.sum_apply, (h _).emits _ hx, Finset.sum_add_distrib]
    rw [Finset.sum_comm]

end

/-! ## Target recovery -/

structure Audience (u : Site d) (l : Dial d) (t : Tilt) (F : Sheet) : Prop where
  request : Request u l.target t F
  tiles : TilesOn d.booth.trueSpace u.U F
  sink : ∀ x ∈ u.U, 0 < z x → Price l.precision (drain d F x)
  clear : ∀ j x, Spot u t true j x → ClearRay d (d.fleet.pen t) true x (F x)

/-- Synthesis on the smaller aperture; no need for z < 0. -/
def Heard (l : Dial d) (R : Receiver) (e : K) (F : Sheet) : Prop :=
  ∃ f H, Pairing l R f H ∧ ∀ x ∈ d.booth.Ice e, 0 ≤ z x →
    Price l.result (R.E f x - vary d H x - F x)

namespace Heard

theorem congr (k : Heard l R e F) (eq : EqOn F H (d.booth.Ice e)) :
    Heard l R e H := by
  obtain ⟨f, G, w, p⟩ := k
  exact ⟨f, G, w, fun x hx hz => by rw [←eq hx]; exact p x hx hz⟩

variable [ArcTheory] [Cal.ZoomTheory] [SpoolTheory] (a : Aperture d e)
include a

theorem sum [Fintype ι] {T : ι → Sheet} (h : ∀ i, Heard l R e (T i)) :
    Heard l R e (∑ i, T i) := by
  choose f G w p using h
  refine ⟨_, _, Pairing.sum a.toSun w, fun x hx hz => ?_⟩
  have m := a.sub hx
  rw [map_sum, (vary_here ..).sum (fun i => a.ap.hol l.rate (w i).back.toSuits x m)]
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact .sum fun i _ => p i x hx hz

theorem add (h : Heard l R e F) (k : Heard l R e H) :
    Heard l R e (F+H) := by
  let t : Bool → Sheet := fun b => if b then F else H
  have m := sum a (T := t) (by rintro (_|_); exact k; exact h)
  rwa [Fintype.sum_bool] at m

end Heard

/-- A point of a sheet with a wall hole, on which
there is also a hole as a germ. -/
theorem early_germ [SpoolTheory] (a : Aperture d e)
    {r} (k : ∀ y ∈ d.booth.Ice e, z y ≤ mon r → F y = 0)
    (hx : x ∈ d.booth.Ice e) (hz : z x ≤ 0) :
    F =ᶠ[nhdsZ x] 0 := by
  filter_upwards [disc_mem_nhdsZ wallFee, disc_mem_nhdsZ r] with y h w
  apply k y (a.disc_sub hx h)
  have b := (abs_lt.mp (z_high_sub w).abs_lt_mon).2
  karith [hz, b]

namespace Audience
variable [Bell.WindowTheory] [ArcTheory] [SpoolTheory]
  (k : u.Ok) (hr : u.r ∈ Rates) (h : Audience u l t F)
include k hr h

theorem current : Current d u.e l.precision t true F where
  fringe := ⟨_, h.request.fringe.restrict (thin_wall _ hr)⟩
  sink := h.sink
  tiles := h.tiles
  symm _ hx := h.request.symm hx
  quiet _ hx g := by
    by_contra n
    obtain ⟨j, i, w⟩ := h.request.window hx n
    exact g ⟨j, i, k.windows.opal_mono (by karith) w⟩
  jets _ hx n _ := jet_zero
    (early_germ k.top (fun _ => h.request.early) (wall_ice hx) hx.le) n

variable [Cal.ZoomTheory]

theorem compare (s : Bool) :
    Current d u.e' l.precision t s (if s then F else 0) ∧
    ∀ j x, Spot u t s j x → ClearRay d (d.fleet.pen t) s x ((if s then F else 0 : Sheet) x) := by
  cases s
  · refine ⟨Current.zero, fun _ _ _ _ _ => ?_⟩
    simp
  · exact ⟨(h.current k hr).shrink k.nested, h.clear⟩

variable [PorchTheory] [RulingTheory]
  {f : Axis → Ink} {G : Axis → Sheet} {T : Axis → Bool → Sheet}
  (resp : ∀ a, Echo l R t (f a) (G a) (T a))
  (agree : ∀ s a, Matches u t s (if s then F else 0) a (T a s))
  (ag : Agent d)
include resp agree ag

theorem finish :
    Heard l R u.e' F := by
  have g := Echo.sum k.toSun resp
  refine ⟨_, _, g.toPairing, fun x hx hz => ?_⟩
  have c (s) : Current d u.e' l.precision t s (∑ a, T a s) :=
    (g.current s).shrink k.bot.sub
  have p (s) : Price l.result (((∑ a, T a s) - (if s then F else 0)) x) := by
    obtain ⟨b, clear⟩ := h.compare k hr s
    have cur := (c s).sub k.bot b
    exact cur.flux ag k (fun j _ spot => Matches.total k (agree s)
      (fun a _ hy => ((resp a).current s).symm _ (k.bot.sub hy))
      b.symm (clear j) cur.tiles spot) x hx hz
  rw [g.emits x (k.bot.sub hx), add_sub_cancel_left, Fintype.sum_bool, add_sub_right_comm]
  apply (p true).add
  simpa using p false

end Audience

structure Session (u : Site d) (l : Dial d) : Prop extends u.Ok where
  slow : u.r < l.pitch

theorem Session.rates (k : Session u l) : u.r ∈ Rates :=
  ⟨k.rate.1, k.slow.le.trans ((pitchRate_lt _).le.trans l.rate.2)⟩

theorem Tuned.mono {i F} (h : Tuned i p F) (k : q ≤ p) : Tuned i q F :=
  ⟨h.lift, h.soft, h.neutral, fun hi z => (h.price hi z).mono k⟩

section
variable [PorchTheory] [RulingTheory] [Plane.KernelData] [Plane.Solver]
  [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Bell.WindowTheory] [SpoolTheory] [Cal.ZoomTheory]

theorem Resonant.synthesize (w : Resonant l R) (ag : Agent d) {N} (a : Atlas d N)
    (budget : Plate.cost N ≤ 0.001 * d.k) (k : Session u l) (h : Audience u l t F) :
    Heard l R u.e' F := by
  have each (ax : Axis) : ∃ f G T, Echo l R t f G T ∧
      ∀ s, Matches u t s (if s then F else 0) ax (T s) := by
    obtain ⟨_, concert⟩ := h.request.concert k.toOk a ax
    have red : l.reed ≤ l.target - Plate.cost N := by
      unfold Dial.target Dial.reed Dial.level
      karith [budget]
    choose f G T echo sing using fun c => w t ax c _
      (((concert.reed c).tuned l.lt ⟨k.r_pos.le, k.slow⟩).mono red)
    exact ⟨_, _, _, Echo.sum k.toSun echo, concert.matches_axis sing k.toOk⟩
  choose f G T echo same using each
  exact h.finish k.toOk k.rates echo (fun s ax => same ax s) ag

end

/-! ## Targets occurring in the construction -/

theorem slab_audience [Bell.WindowTheory] (k : Session u l)
    (h : Target d u.e u.r (l.base - debit d) (l.level 0.50) F) :
    Audience u l .flat F where
  request := {
    fringe :=
      (h.stored.fringe_cord le_rfl).mono (by
        unfold Dial.target Dial.level debit
        karith [Nat.cast_nonneg (α := ℝ) d.k])
    symm := fun _ => h.symm _
    early := fun _ => h.hole _
    window := by
      intro x hx g
      obtain ⟨j, hj, e, w⟩ := h.support x hx g
      exact ⟨j, ⟨hj, by simp [color, e]⟩, k.windows.opal_mono (by karith) w⟩ }
  tiles _ hv _ _ := h.stored.tile hv _
  sink _ hx _ := (h.small _ hx).mono (by
    unfold Dial.precision Dial.level; karith [Nat.cast_nonneg (α := ℝ) d.k])
  clear _ _ m := h.clear _ (k.nested m.mem)

namespace Raylet
variable [Bell.WindowTheory] [PorchTheory] [SpoolTheory] [Cal.ZoomTheory]

variable (k : Session u l) {a : KV 4 → K} (h : Raylet d u.r p t a)
include k h

theorem audible {x} (hx : x ∈ Sun.ice d) (n : vary d (carve d t a) x ≠ 0) :
    x ∈ Cone d := by
  by_contra c
  apply n
  apply vary_zero
  filter_upwards [disc_mem_nhdsZ wallFee] with y hy
  exact (h.metric k.toSun k.rate_min).vanish (k.ap.disc_sub hx hy)
    (fun w => c ((k.cone_sat half_wall _ hx hy).mp w))

theorem audience (ag : Agent d) (hp : l.target ≤ p-1) :
    Audience u l t (vary d (carve d t a)) := by
  have g := (h.metric k.toSun k.rate_min).toFringe
  have sl : Suits d d.ret u.r p (carve d t a) :=
    ⟨g, h.tile, fun _ _ => carve_symm⟩
  have v := ag.vary_suits k.ap.bound k.rates sl
  exact {
    request := {
      fringe := (v.fringe.mono hp).restrict (Mesh.pad_mono (Mesh.cord_set k.sub))
      symm := fun hx => v.symm _ (k.sub hx)
      early := fun hx hz => by_contra fun n =>
        (Cone.beyond (h.audible k (k.sub hx) n) k.r_pos).not_ge hz
      window := fun hx n => k.lit (h.audible k (k.sub hx) n) _ }
    tiles := fun _ hv _ hx => v.tiles hv (k.sub hx)
    sink := fun _ hx _ =>
      (ag.drain_vary k.ap.bound (g.restrict (thin_wall _ k.rates)) sl.symm _ (k.sub hx)).mono (by
        unfold Dial.target Dial.level at hp
        unfold Dial.precision Dial.level debit
        karith [hp, Nat.cast_nonneg (α := ℝ) d.k])
    clear := fun _ _ m => ag.immune k.ap.bound (k.windows.ring.mp m.active.1).1
      ⟨k.bot.sub m.mem, m.opal⟩ m.pos
      ((h.hem.toFringe.restrict (Mesh.pad_mono Mesh.cord_le_disc)).holAt
        (k.ap.belt k.rates).cozy (k.bot.sub m.mem)) }

end Raylet

structure Responsive (l : Dial d) (R : Receiver) : Prop where
  reply : ∀ {u t F}, Session u l → Audience u l t F → Heard l R u.e' F

theorem Responsive.shout [ArcTheory] [Bell.WindowTheory] [PorchTheory] [SpoolTheory]
    [Cal.ZoomTheory] (h : Responsive l R) (ag : Agent d) (k : Session u l)
    (hp : l.target ≤ p-10-1) (w : Shout d u.r p H) :
    Heard l R u.e' (vary d H) := by
  obtain ⟨a, eq, rays⟩ := w.split k.toSun k.rate_min
  refine (Heard.sum k.bot (fun t => h.reply k ((rays t).audience k ag hp))).congr (fun x hx => ?_)
  have m := k.bot.sub hx
  have g := (w.fringe.restrict (Mesh.pad_mono Mesh.cord_le_disc)).holAt (k.ap.belt k.rates).cozy m
  have hol t := ((rays t).metric k.toSun k.rate_min).toFringe.holAt (k.ap.belt k.rates).cozy m
  rw [Finset.sum_apply, ← (vary_here ..).sum hol]
  symm
  refine vary_congr _ g ?_
  filter_upwards [disc_mem_nhdsZ wallFee] with y hy using (eq (k.ap.disc_sub m hy)).symm

/-! ## Normalization

We'll listen to payoffs slot by slot at a fixed observation point.
In our application, payoffs here should be set to zero except on
the activation group, where they are the oriented cubic contributions.

With a paired choice of phases, the phased payout is the *negative*
of the linear one; hence the phased cubic contribution can be used
to remove a given heard target (if we balance also the back fields).
The normalization involves:

* dividing out the stake three times;
* a clock factor (cube mask integral);
* a compensation at price one related to the interpolation that
  extracts a Laurent coefficient.

In particular, there's room for this normalization in phase
realization, thanks to the gap between fee and stake.
-/

namespace Dial
variable (l : Dial d)

/-- Normalization applied inside the linear receiver. -/
def gain : K := mon (1 - 3 * stake d.k l.i) / maskCube 1

/-- Desired phase size (to be achieved via sums). -/
def coeff : K := -l.gain / 2

section
variable {Z A : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Module KC Z] [IsScalarTower K KC Z]
  [AddCommGroup A] [Module K A] [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]

/-- Linear payment for one observation. -/
def listen (pay : Slot → Z) : Ink →ₗ[K] A where
  toFun f := Tint.re (∫ᶻ m, f m • (l.gain • pay m) ∂roll d)
  map_add' f g := by simp only [Pi.add_apply, add_smul, integralZ_add, Tint.re_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_assoc, integralZ_smul, Tint.re_smul, RingHom.id_apply]

end

def receiver (payE : KV 4 → Slot → Sq 4 KC) (payO : TS K → Slot → KC) : Receiver :=
  ⟨LinearMap.pi (fun x => l.listen (payE x)), LinearMap.pi (fun x => l.listen (payO x))⟩

variable [Bell.WindowTheory] [Catalyst.Theory] (w : Sun d)
include w

theorem price_coeff :
    Price (0.99 - 3 * stake d.k l.i) l.coeff := by
  have low : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  exact (((Price.mon _).div w.kit.mask.cube_low).neg.div low).mono (by karith)

end Dial

/-- Scheduled phases on a dial, to negatively realize the ink f. -/
structure Cast (l : Dial d) (f h : Ink) : Prop extends Phase.Pair d (l.coeff • f) h where
  liftInk : LiftsOn (l.coeff • f) (roll d).set

namespace Cast
variable [Bell.WindowTheory] [Catalyst.Theory]
  (w : Sun d) {f : Ink}
include w

theorem choose (k : Usable d l.i l.reserve f) :
    ∃ h, Cast l f h := by
  have a : LiftsOn (l.coeff • f) (roll d).set := .smul (.const _) k.lift
  obtain ⟨h, b⟩ := Phase.of_high w a fun _ hm =>
    ((l.price_coeff w).smul (k.price hm)).high (by
      unfold Dial.reserve Dial.level Dial.base stake
      karith [Nat.cast_nonneg (α := ℝ) d.k])
  exact ⟨_, b, a⟩

theorem payout [IntegrationTheory] [GenericAPI.FubiniTheory]
    {Z A Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Module KC Z] [IsScalarTower K KC Z]
    [AddCommGroup A] [Module K A] [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀] [SMul ℂ Z₀] [RepsSMul KC ℂ Z Z₀]
    {h} (c : Cast l f h) {pay : Slot → Z} (k : LiftsOn pay (roll d).set)
    (same : ∀ m ∈ (roll d).set, pay (Phase.other m) = pay m) :
    (2 : K) • Tint.re (∫ᶻ m, h m • pay m ∂roll d) = -l.listen pay f := by
  rw [c.toPair.play w c.liftInk k same, ←Tint.re_smul]
  change _ = -Tint.re (∫ᶻ m, f m • (l.gain • pay m) ∂roll d)
  rw [←Tint.re_neg, ←integralZ_smul, ←integralZ_neg]
  refine congrArg Tint.re (integralZ_congr' fun m _ => ?_)
  have e : 2 * l.coeff = -l.gain := by unfold Dial.coeff; karith
  rw [Pi.smul_apply, smul_assoc, ←mul_smul, e, neg_smul, smul_comm l.gain]

end Cast

end

/-!
# The soft keyboard

Some convenient calculus for applying the response theory to
angle-independent commands. We can use the finer dictionary in
order to retain good rates, with the assurance that the result is
unchanged. We also keep track of prices for first differences and
Taylor remainders; here only scalar or two-dimensional paths in
commands are needed.

We isolate in particular the metric effect of a soft potential.
It is essential that its jets give *exactly* the print of that
potential. As a result we can use it for marking a slab trade.
On the other hand in the cancellation calculation we can work
with this metric field as a linearized correction: we will apply
Einstein just to first order.

The third part of this file uses this calculus and cubic
synthesis simultaneously. This is the soft assembly in the black-hole manuscript.
We approach the final result in the theorem `chorus`.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

open Bell Profile Respond SlabFG
open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
variable [Zoom]

structure Noon (d : Day) : Prop extends Sun d where
  big : (10 : ℝ)^200 ≤ d.k
  framed : d.seed.drum.Framed
  stamp : Letter.Stamps d
  linear {x : KV 4} : x ∈ Sun.ice d → ∀ {H : Sheet}, HolAt H x →
    difZ (fun g => WAction.B omega g x) d.g H = vary d H x

abbrev Key := Cmd K
abbrev Pot := KV 4 → Potential K

variable {d : Day}

theorem Noon.huge (k : Noon d) : 10^200 ≤ d.k := by exact_mod_cast k.big

namespace Dial
variable (l : Dial d)

abbrev showtime : Bell.Concert := .fine (l.i+1) none false

theorem valid : d.Valid l.showtime 0 :=
  ⟨⟨l.lt, fun _ => rfl⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩

abbrev play : Key → Report K := d.act l.showtime 0
abbrev space (p : ℝ) (W : Key) := Allowed d l.showtime 0 p W
abbrev ordered (W : Key) := l.space d.tickCost W

theorem works [Respond.Theory] (k : Noon d) : Works d l.showtime 0 :=
  Respond.Theory.works k.toSound k.huge l.valid

end Dial

variable {p q : ℝ} {l : Dial d} {W V : Key}

def Mute (W : Key) : Prop := ∀ θ, W.μ θ = W.μ 0

theorem Mute.soft (h : Mute W) : W.Soft :=
  fun θ _ _ => congrFun (h θ) _

theorem Mute.zero : Mute 0 := fun _ => rfl
theorem Mute.add (h : Mute W) (k : Mute V) : Mute (W+V) :=
  fun θ => congrArg₂ (· + ·) (h θ) (k θ)
theorem Mute.smul (h : Mute W) (a : K) : Mute (a • W) :=
  fun θ => congrArg (a • ·) (h θ)

structure Quiet (R : Report K) : Prop where
  yard (θ) : R.1 θ = R.1 0
  ice (θ) : R.2.1 θ = R.2.1 0
  reel (θ) : R.2.2 θ = R.2.2 0

theorem Quiet.of {R} (g : Gentle d W R) : Quiet R where
  yard θ := by
    simpa only [Report.shift, zero_add] using
      congr_arg (fun r : Report K => r.1 0) (g.invariant θ)
  ice θ := by
    simpa only [Report.shift, zero_add] using
      congr_arg (fun r : Report K => r.2.1 0) (g.invariant θ)
  reel θ := by
    simpa only [Report.shift, zero_add] using
      congr_arg (fun r : Report K => r.2.2 0) (g.invariant θ)

theorem Quiet.avg_E {R} (h : Quiet R) : average R.E = R.E 0 := by
  have e : R.E = fun _ => R.E 0 :=
    funext fun θ => funext fun x => congr_arg (fun f => (f x).2.1) (h.ice θ)
  exact (congr_arg average e).trans (average_const _)

theorem Quiet.avg_O {R} (h : Quiet R) : average R.O = R.O 0 := by
  have e : R.O = fun _ => R.O 0 :=
    funext fun θ => funext fun x => congr_arg (fun f => (f x).2) (h.reel θ)
  exact (congr_arg average e).trans (average_const _)

section

variable {I I₀ X X₀ B B₀ : Type} [Reps I I₀] [Reps X X₀] [Arcs X]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B B₀]
  {M N : Mesh X} {a b : Profile.Prism X}

theorem unskein {P : Pad I} {f : I → Ang → X → B}
    (h : Stitch P M (fun _ => a) p f)
    (e : ∀ i ∈ P.s, ∀ θ, f i θ = f i 0) :
    Fringe (P.prod M.pad) p (fun t => f t.1 0 t.2) :=
  (h.strip.comp (.pair .left (.pair (.const (b := (0 : Ang)) trivial) .right))).congr
    (fun _ hx => congrFun (e _ hx.1 _) _)

variable {f : Ang → X → B}

theorem unpat (h : Pat M a p f) (e : ∀ θ, f θ = f 0) :
    Fringe M.pad p (f 0) :=
  (unskein h fun _ _ => e).fixLeft (x := 0) trivial

variable [Profile.Theory] [AddCommGroup X] [Module K X] [Prices X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem to_pat (e : ∀ θ, f θ = f 0) (g : Fringe M.pad p (f 0)) : Pat M a p f :=
  (Stitch.soft (f := fun _ => f 0) g.right).congr fun _ _ θ _ _ => congrFun (e θ).symm _

theorem repat (h : Pat M a p f) (e : ∀ θ, f θ = f 0) (m : N ≤ M) :
    Pat N b p f := to_pat e (unpat (h.restrict m) e)

end

/-- An admissible, exactly soft command. -/
structure Note (l : Dial d) (W : Key) : Prop where
  ordered : l.ordered W
  mute : Mute W

namespace Note

theorem zero : Note l 0 := ⟨Order.zero, .zero⟩
theorem add (h : Note l W) (g : Note l V) : Note l (W+V) :=
  ⟨h.ordered.add g.ordered, h.mute.add g.mute⟩

variable [Respond.Theory] (k : Noon d)
include k

theorem returns (h : Note l W) : Returns d l.showtime 0 W (l.play W) :=
  (l.works k).reply h.ordered

theorem gentle (h : Note l W) : Gentle d W (l.play W) :=
  (l.works k).soft h.ordered h.mute.soft

theorem quiet (h : Note l W) : Quiet (l.play W) :=
  .of (h.gentle k)

/-- We may use the fine dictionary to calculate a soft response. -/
theorem top [Profile.Theory] (h : Note l W) :
    d.act (.top false) 0 W = l.play W := by
  have top : d.Valid (.top false) 0 := ⟨trivial, by rintro ⟨⟩, by rintro ⟨⟩⟩
  have a := h.ordered
  have r : l.showtime.rate ≤ (Bell.Concert.top false).rate := l.rate.2
  have m : yardM (.top false) ≤ yardM l.showtime := Mesh.cord_mono r le_rfl .rfl
  have n : iceM d (.top false) ≤ iceM d l.showtime := Mesh.cord_mono r le_rfl .rfl
  have j : reelM d (.top false) ≤ reelM d l.showtime := Mesh.disc_mono r .rfl
  have b : Ordered d (.top false) 0 W := {
    μ := repat a.μ h.mute m
    β := a.β.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono n))
    a := a.a.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono j))
    q := a.q.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono (Mesh.disc_mono r .rfl)))
    symm := a.symm
    foam := a.foam
  }
  have p := h.quiet k
  have e := (h.returns k).hem
  exact ((l.works k).compat (Respond.Theory.works k.toSound k.huge top) a b
    ⟨repat e.yard p.yard m, repat e.ice p.ice n, repat e.reel p.reel j⟩).symm

end Note

/-! ## Two-knob test -/

structure Pianissimo (l : Dial d) (p : ℝ) (W : Key) : Prop where
  mute : Mute W
  space : l.space p W
  lt : d.tickCost < p

theorem Pianissimo.mono (h : Pianissimo l p W) (k : q ≤ p) (u : d.tickCost < q) :
    Pianissimo l q W := ⟨h.mute, h.space.mono k, u⟩

theorem Pianissimo.note (h : Pianissimo l p W) : Note l W :=
  ⟨h.space.mono h.lt.le, h.mute⟩

abbrev switchboard (d : Day) (p : ℝ) : Pad (K × K) :=
  .whole (disc (d.tickCost-p) 0)

def press (W V : Key) (x : K × K) : Key :=
  x.1 • W + x.2 • V

@[simp] theorem press_zero : press W V 0 = 0 := by simp [press]

namespace Pianissimo

variable [Profile.Theory] (w : Pianissimo l p W) (v : Pianissimo l p V)
include w v

theorem order :
    Order d l.showtime (switchboard d p) (fun _ => 0) d.tickCost (press W V) :=
  have x : Fringe (switchboard d p) (d.tickCost-p) (fun x => x) :=
    .whole .id (fun _ hx => by rw [mem_disc, sub_zero] at hx; exact hx.price) .id
  ((w.space.family.smulFam x.fst).add (v.space.family.smulFam x.snd)).mono (by rarith)

theorem at_point {x} (hx : x ∈ (switchboard d p).s) : Note l (press W V x) :=
  ⟨(w.order v).at_param hx, (w.mute.smul _).add (v.mute.smul _)⟩

variable [Respond.Theory] (k : Noon d)
include k

theorem hemline :
    Hemline d l.showtime (switchboard d p) (fun _ => 0) 0 (fun t => l.play (press W V t)) :=
  Respond.Theory.joint k.toSound k.huge
    ⟨l.valid.ok, fun _ _ => l.valid, .mk (.const _) (fun _ _ _ _ => rfl)⟩ (w.order v)

theorem g {x} (hx : x ∈ Sun.ice d) :
    Fringe (switchboard d p) 0 (fun t => (l.play (press W V t)).g 0 x) :=
  ((unskein (w.hemline v k).ice
    (fun _ ht => ((w.at_point v ht).quiet k).ice)).fixRight hx).fst

theorem O {x} (hx : x ∈ d.booth.Reel d.ret) :
    Fringe (switchboard d p) 0 (fun t => (l.play (press W V t)).O 0 x) :=
  ((unskein (w.hemline v k).reel
    (fun _ ht => ((w.at_point v ht).quiet k).reel)).fixRight hx).snd

end Pianissimo

namespace switchboard
variable {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B]
  {f : K × K → B}

theorem hol (h : Fringe (switchboard d p) 0 f) : Hol f (disc (d.tickCost-p) 0) :=
  fun _ a b => h.arc ⟨a, b⟩

variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B]
  (k : d.tickCost < p) (h : Fringe (switchboard d p) 0 f)
include k h

theorem price : Price (p - d.tickCost) (f (1, 0) - f 0) := by
  have hp : Price 0 (((1, 0) : K × K) - 0) := by
    rw [sub_zero]; exact .pair .one .zero
  exact ((hol h).price_sub_disc (fun _ => h.price)
    (hp.high (by rarith [k])) mem_disc_self hp).mono (by rarith)

theorem correction :
    Price (2*(p-d.tickCost)) (f (1, 1) - f (1, 0) - difZ f 0 (0, 1)) := by
  have t x (hx : Price 0 x) :
      Price (2*(p-d.tickCost)) (f x - f 0 - difZ f 0 x) := by
    have i : Price 0 (x-0) := by rwa [sub_zero]
    have j := (hol h).price_sub_difZ_disc (fun _ => h.price) (i.high (by rarith [k])) i
    rw [sub_zero] at j
    exact j.mono (by rarith)
  have a : HolAt f 0 := ⟨_, hol h⟩
  rw [show ((0, 1) : K × K) = (1, 1)-(1, 0) by ext <;> simp, a.difZ_dir_sub]
  convert (t _ (.pair .one .one)).sub (t _ (.pair .one .zero)) using 1
  abel

end switchboard

namespace Pianissimo

variable [Profile.Theory] [Respond.Theory] [ArcTheory]
  (k : Noon d) (w : Pianissimo l p W)
include k w

theorem price_g {x} (hx : x ∈ Sun.ice d) :
    Price (p-d.tickCost) ((l.play W).g 0 x - (l.play 0).g 0 x) := by
  simpa only [press, Prod.fst_zero, Prod.snd_zero, zero_smul, one_smul, add_zero] using
    switchboard.price w.lt (w.g w k hx)

theorem price_O {x} (hx : x ∈ d.booth.Reel d.ret) :
    Price (p-d.tickCost) ((l.play W).O 0 x - (l.play 0).O 0 x) := by
  simpa only [press, Prod.fst_zero, Prod.snd_zero, zero_smul, one_smul, add_zero] using
    switchboard.price w.lt (w.O w k hx)

theorem correct_O (v : Pianissimo l p V) {x} (hx : x ∈ d.booth.Reel d.ret) :
    Price (2*(p-d.tickCost))
      ((l.play (W+V)).O 0 x - (l.play W).O 0 x -
        difZ (fun t : K => (l.play (t • V)).O 0 x) 0 1) := by
  have a := switchboard.correction w.lt (w.O v k hx)
  rw [← difZ_line] at a
  simpa [press] using a

end Pianissimo

/-! ## Metric effect -/

variable {x : KV 4} {H : Sheet}
open Letter Filter

theorem difZ_vary [ArcTheory] [SpoolTheory] [PorchTheory] (k : Noon d)
    (hx : x ∈ Sun.ice d) (h : HolAt H x) :
    difZ (Letter.ein x) (bundle x d.g) (bundle x H) = vary d H x := by
  rw [← k.linear hx h]
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  have g := k.metric hx
  congr 1
  funext t
  have tH : HolAt (t • H) x := .smul (.const t) h
  rw [ein_eq (g := d.g + t • H) (g.add tH), bundle_add g tH, bundle_smul h]

namespace Dial

def effect (l : Dial d) (W : Key) : Sheet :=
  (l.play W).g 0 - (l.play 0).g 0

theorem play_g [Respond.Theory] (k : Noon d) (hx : x ∈ Sun.ice d) :
    (l.play W).g 0 x = d.g x + l.effect W x := by
  rw [effect, Pi.sub_apply, (l.works k).zero.g _ _ hx, add_sub_cancel]

end Dial

theorem tiled_zero : (0 : Key).Tiled d :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace Note
variable [Respond.Theory] (k : Noon d) (h : Note l W)
include k h

theorem g_suits (a : W.Tiled d) : Suits d d.ret l.next 0 ((l.play W).g 0) where
  fringe := (unpat (h.returns k).hem.ice (h.quiet k).ice).fst
  symm := (h.returns k).symm 0
  tiles _ ht _ _ := congrArg Prod.fst (((h.returns k).tiled a).ice 0 ht _)

theorem suits (a : W.Tiled d) : Suits d d.ret l.next 0 (l.effect W) :=
  suits_sub (h.g_suits k a) (Note.zero.g_suits k tiled_zero)

/-- Changing only the soft metric & optic channels. -/
theorem response (j : Note l V) (e : W.μ = V.μ) (hx : x ∈ Sun.ice d) :
    l.effect V x = l.effect W x + (V.β x - W.β x) := by
  have f := ((l.works k).auton h.ordered j.ordered
    (fun θ _ _ => congrFun (congrFun e θ) _)).1
  have m : (l.play W).m = (l.play V).m :=
    funext fun θ => funext fun y => congr_arg (fun F => (F θ y).2) f
  rw [Dial.effect, Dial.effect, Pi.sub_apply, Pi.sub_apply,
    (h.gentle k).g _ _ hx, (j.gentle k).g _ _ hx, m]
  abel

theorem away (hx : x ∈ Sun.ice d) (m : x ∉ Yard) : l.effect W x = W.β x := by
  have c : yardCurtain x = 0 :=
    yardCurtain_zero ((mul_le_mul_of_nonneg_right (by norm_num : (3 : K) ≤ 8)
      wallUnit_pos.le).trans (not_lt.mp (fun a => m (ice_mem_yard hx a.le))))
  rw [Dial.effect, Pi.sub_apply, (l.works k).zero.g _ _ hx, (h.gentle k).g _ _ hx,
    stencil, c, zero_smul, add_zero, add_sub_cancel_left]

end Note

namespace Pianissimo
variable [Profile.Theory] [Respond.Theory] [ArcTheory]
  (k : Noon d) (w : Pianissimo l p W) (a : W.Tiled d)
include k w a

theorem suits : Suits d d.ret l.next (p-d.tickCost) (l.effect W) :=
  let b := w.note.suits k a
  ⟨b.fringe.reprice (fun _ => w.price_g k), b.tiles, b.symm⟩

variable [SpoolTheory] [PorchTheory]

theorem price_E (hx : x ∈ Sun.ice d)
    (hp : 1000 < p-d.tickCost - 2*wallFee)
    (hq : q ≤ 2*(p-d.tickCost - 2*wallFee) - 3000) :
    Price q ((l.play W).E 0 x - (l.play 0).E 0 x - vary d (l.effect W) x) := by
  have s := w.suits k a
  have f := k.ap.hol l.rate s x hx
  have e := k.ap.hol l.rate (w.note.g_suits k a) x hx
  have b := k.ap.hol l.rate (Note.zero.g_suits (l := l) k tiled_zero) x hx
  have eq0 : bundle x ((l.play 0).g 0) = gJet d x :=
    bundle_congr ⟨wallFee, fun _ hy => (l.works k).zero.g _ _ (k.ap.disc_sub hx hy)⟩
  have eq : bundle x (l.effect W) = bundle x ((l.play W).g 0) - gJet d x := by
    rw [Dial.effect, bundle_sub e b, eq0]
  have v := bundle_price wallFee_pos.le (s.fringe.hol_disc (k.ap.belt l.rate).cozy hx)
    (fun _ hy => s.fringe.price (k.ap.disc_sub hx hy))
  rw [eq] at v
  rw [(w.note.returns k).ein _ _ hx, (Note.zero.returns (l := l) k).ein _ _ hx,
    ein_eq e, ein_eq b, eq0, ← difZ_vary k hx f, eq]
  exact ((k.stamp.ein.sleeve hx).taylor (v.high hp) v).mono hq

end Pianissimo

/-! ## Fingerprint -/

section
open Drums
variable [ArcTheory]

private theorem blank_bundle (f : HolAt H x) (a : bundle x H = 0)
    (n) (hn : n < 3) (v : Fin n → KV 4) :
    iterZ n H x v = 0 := by
  change f.iterZMultilinear n v = _
  have e : v = fun i => ∑ j, v i j • (Pi.single j 1 : KV 4) := by
    ext i k; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, (f.iterZMultilinear n).map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MultilinearMap.map_smul_univ]
  suffices b : iterZ n H x (fun i => Pi.single (j i) 1) = 0 from
    show _ • iterZ n H x (fun i => Pi.single (j i) 1) = 0 by rw [b, smul_zero]
  match n with
  | 0 => rw [iterZ_zero]; exact congr_arg Prod.fst a
  | 1 => rw [iterZ_one]; exact congr_arg (fun t => t.2.1 (j 0)) a
  | 2 =>
    rw [iterZ_succ]
    simp only [iterZ_one]
    exact congr_arg (fun t => t.2.2 (j 0) (j 1)) a
  | _+3 => omega

variable [Drums.FrameTheory] [Drums.Theory]

private theorem fingerprint {s : Kit} {τ} (a : s.WallAt τ x)
    (hw : ∀ᶠ y in nhdsZ x, s.wave y = 0) (n : ℕ) (hn : n ≤ 3) :
    inwardJet n (s.g - s.d.blank) x = if n = 3 then (6 : K) • τ x else 0 := by
  split
  next e =>
    subst n
    rw [← a.cubic_eq hw, Kit.cubic, smul_inv_smul₀ (by norm_num)]
    rfl
  next e =>
    have g := (Drums.Theory.fit a.toFitAt).g
    have b := a.loc.frame.blankHol
    apply blank_bundle (f := g.sub b) _ n (lt_of_le_of_ne hn e)
    change bundle x (s.g - s.d.blank) = _
    obtain ⟨_, h⟩ := hw
    rw [bundle_sub g b, bundle_eq_jet g, bundle_eq_jet b, a.jet (h mem_disc_self), sub_self]

end

theorem wall_collar [SpoolTheory] (hx : z x = 0) :
    ∀ᶠ y in nhdsZ x, y ∈ Yard ∩ Foam (1/4) := by
  have c := (belt_yard wallFee_pos ⟨le_rfl, wallFee_pos.le⟩).cozy
  have i := wall_yard hx
  refine ⟨wallFee, fun _ hy =>
    ⟨c.sub i (c.disc i hy), foam_mono (by norm_num : (0 : K) ≤ 1/4) ?_⟩⟩
  exact (sat_foam .zero i (c.disc i hy)).mpr (mem_foam (by rw [hx, zero_mul]))

namespace Dial

def kit (l : Dial d) (W : Key) : Drums.Kit :=
  ⟨d.seed.drum, d.seed.ink, (l.play W).y 0⟩

def load (d : Day) (W : Key) : Sheet :=
  Wall.stress d.seed.drum d.seed.charge (d.seed.pot + W.μ 0)

end Dial

theorem Noon.pot (k : Noon d) (x) : HolAt d.seed.pot x :=
  ⟨_, k.good.ready.pot.hol _⟩

theorem wall_around (hx : z x = 0) : x ∈ Around := by
  change High 0 (z x)
  rw [hx]
  exact .zero

namespace Note

variable [SpoolTheory]

theorem pot (h : Note l W) (hx : z x = 0) : HolAt (W.μ 0) x :=
  (unpat h.ordered.μ h.mute).holAt
    (belt_yard wallFee_pos (Rates.legal l.rate)).cozy (wall_yard hx)

variable [Respond.Theory]
  (k : Noon d) (h : Note l W) (hx : z x = 0)
include k h hx

variable [Drums.FrameTheory] [Drums.Theory] [ArcTheory] [Silk.Ward]

theorem wall : (l.kit W).WallAt (Dial.load d W) x := by
  let r := h.returns k
  have b := r.collar.wall 0
  rw [map_zero] at b
  have u (y) (hy : z y = 0) : HolAt (d.seed.pot + W.μ 0) y :=
    (k.pot _).add (h.pot hy)
  have a := Drums.FrameTheory.wall hx k.framed.ne
  exact {
    loc := a
    ink := ⟨_, k.good.ready.ink.hol _⟩
    A := (unpat r.hem.yard (h.quiet k).yard).fst.holAt
      (belt_yard wallFee_pos (Rates.legal l.rate)).cozy (wall_yard hx)
    det := by
      change (d.seed.drum.fabricAt x ((l.play W).y 0 x)).det ≠ 0
      rw [(b x hx).1, Drums.Theory.fabric_zero a]
      exact a.frame.det
    skew := (wall_collar hx).mono fun _ hy => r.collar.skew _ _ hy.1
    on := hx
    hol := by
      obtain ⟨_, s, -⟩ := Silk.Ward.stress k.framed
      exact s.holAt (wall_around hx) (u x hx) _
    cauchy := .of_forall fun y hy => ⟨Silk.Ward.stress_tt k.framed hy _ (u y hy), b y hy⟩
  }

theorem pattern (n : ℕ) (hn : n ≤ 3) :
    inwardJet n ((l.play W).g 0 - d.seed.drum.blank) x =
      if n = 3 then (6 : K) • Dial.load d W x else 0 := by
  let a := wall_collar hx
  let r := h.returns k
  rw [← fingerprint (h.wall k hx) (a.mono fun _ hy => r.collar.wave _ _ hy.1) n hn]
  apply iterZ_congr
  refine a.mono fun y hy => ?_
  rw [Pi.sub_apply, Pi.sub_apply, r.through.g _ _ (yard_subset_ice hy.1) hy.2, r.fabric _ _ hy.1]
  rfl

theorem hol : HolAt ((l.play W).g 0 - d.seed.drum.blank) x :=
  let a := (unpat (h.returns k).hem.ice (h.quiet k).ice).fst
  (a.holAt (k.ap.belt l.rate).cozy (wall_ice hx)).sub
    (h.wall k hx).loc.frame.blankHol

omit [Respond.Theory] [Drums.Theory] in
theorem load : Dial.load d W x - Dial.load d 0 x =
    Wall.stress d.seed.drum 0 (W.μ 0) x := by
  obtain ⟨_, s, -⟩ := Silk.Ward.stress k.framed
  have i := s.add (wall_around hx) (k.pot x) (h.pot hx) d.seed.charge 0
  rw [add_zero] at i
  rw [Dial.load, Dial.load, i, show (0 : Key).μ 0 = 0 from rfl,
    add_zero, add_sub_cancel_left]

omit hx in
theorem prints : Prints d (W.μ 0) (l.effect W) := by
  intro x hx n hn
  rw [Dial.effect, ← sub_sub_sub_cancel_right _ _ d.seed.drum.blank,
    (jet_here x n).sub (h.hol k hx) (Note.zero.hol k hx),
    h.pattern k hx n hn, Note.zero.pattern k hx n hn]
  split
  · rw [← smul_sub, h.load k hx]
  · rw [sub_self]

end Note

/-! ## Plugging in commands -/

abbrev Fan := TS K → K

def plug (μ : Pot) (β : Sheet) (a u : Fan) : Key :=
  (fun _ => μ, β, a, u)

structure Wire (l : Dial d) (p : ℝ) (μ : Pot) : Prop where
  fringe : Fringe (Mesh.wall l.next Yard).pad p μ
  tiles : TilesOn d.booth.trueSpace Yard μ

structure Tongue (l : Dial d) (p : ℝ) (h : K) (β : Sheet) : Prop
    extends Suits d d.ret l.next p β where
  foam : ∀ x ∈ Sun.ice d, x ∈ Foam h → β x = 0

structure Bellows (l : Dial d) (p : ℝ) (a u : Fan) : Prop where
  flow : Fringe (Mesh.disc l.next (d.booth.Reel d.ret)).pad p a
  loft : Fringe (Mesh.disc l.next univ).pad p u
  tiles : TilesOn d.booth.trueOpt (d.booth.Reel d.ret) a
  tile : Tiles d.booth.trueOpt u
  dummy : Tiles d.booth.optPer u
  lofty : Lofted (d.booth.Reel d.ret) a

variable {μ : Pot} {h : K} {β : Sheet} {a u : Fan}

theorem Wire.zero : Wire l p 0 := ⟨.zero, fun _ _ _ _ => rfl⟩

theorem Wire.mono (w : Wire l p μ) (e : q ≤ p) : Wire l q μ :=
  {w with fringe := w.fringe.mono e}

theorem Wire.of {r : ℝ} (w : Stored p r d.booth.trueSpace μ) (e : r ≤ l.next) :
    Wire l p μ :=
  ⟨w.fringe_cord e, w.tile.on⟩

theorem Tongue.zero : Tongue l p h 0 :=
  ⟨⟨.zero, fun _ _ _ _ => rfl, fun _ _ => Matrix.isSymm_zero⟩, fun _ _ _ => rfl⟩

theorem Tongue.mono (t : Tongue l p h β) (e : q ≤ p) : Tongue l q h β :=
  ⟨suits_mono t.toSuits le_rfl e, t.foam⟩

theorem Bellows.zero : Bellows l p 0 0 :=
  ⟨.zero, .zero, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ _ => (smul_zero _).symm⟩

theorem Bellows.mono (b : Bellows l p a u) (e : q ≤ p) : Bellows l q a u :=
  {b with flow := b.flow.mono e, loft := b.loft.mono e}

structure Keyboard (l : Dial d) (p : ℝ) (h : K) (μ : Pot) (β : Sheet)
    (a u : Fan) : Prop where
  wire : Wire l p μ
  tongue : Tongue l p h β
  bellows : Bellows l p a u
  lt : d.tickCost < p
  width : h ∈ Icc (1/4) 1

namespace Keyboard
variable (g : Keyboard l p h μ β a u)
include g

theorem tiled : (plug μ β a u).Tiled d :=
  ⟨fun _ => g.wire.tiles, g.tongue.tiles, g.bellows.tiles, g.bellows.tile⟩

variable [Profile.Theory]

theorem soft : Pianissimo l p (plug μ β a u) where
  mute _ := rfl
  lt := g.lt
  space :=
    ⟨to_pat (fun _ => rfl) g.wire.fringe, g.tongue.fringe.right,
      g.bellows.flow.right, g.bellows.loft.right,
      fun _ _ => g.tongue.symm, fun _ _ x hx f => g.tongue.foam x hx (foam_mono g.width.1 f)⟩

theorem through [Respond.Theory] (k : Noon d) :
    Through d h (l.play (plug μ β a u)) :=
  (g.soft.note.returns k).deeper g.width g.tongue.foam

end Keyboard

theorem through_zero [Respond.Theory] (k : Noon d) :
    Through d 1 (l.play 0) :=
  (Note.zero.returns k).deeper ⟨by norm_num, le_rfl⟩ (fun _ _ _ => rfl)

namespace Dial
variable (l : Dial d)

abbrev trade := l.base - debit d
abbrev seat := l.level (-0.0001)
abbrev shout := l.seat - 1
abbrev playSoft := l.base - 0.05 * d.k
abbrev save := l.level 0.60
abbrev finish := l.level 0.20

theorem lower : (d.k : ℝ) ≤ l.base := by
  unfold base; rarith [le_fee d.k l.i, Nat.cast_nonneg (α := ℝ) d.k]

end Dial

theorem Noon.large (k : Noon d) : (10000000 : ℝ) ≤ d.k :=
  (show (10000000 : ℝ) ≤ 10^200 by norm_num).trans k.big

/-- For simple dial level comparisons. -/
scoped macro "keylevel " k:term:max ppSpace l:term:max : tactic =>
  `(tactic|
    (try dsimp only [Dial.target, Dial.reed, Dial.reserve, Dial.precision, Dial.result,
      Dial.trade, Dial.seat, Dial.shout, Dial.playSoft, Dial.save, Dial.finish, Dial.level,
      debit, Day.tickCost, wallFee]
     karith [Noon.large $k, Dial.lower $l]))

theorem Noon.soft (k : Noon d) (l : Dial d) : d.tickCost < l.playSoft := by
  keylevel k l

abbrev bare (μ : Pot) := plug μ 0 0 0
abbrev Dial.shadow (l : Dial d) (μ : Pot) := l.effect (bare μ)

/-- Contribution generated by the wall channel alone. -/
structure Print (l : Dial d) (μ : Pot) : Prop where
  keyboard : Keyboard l l.trade 1 μ 0 0 0
  suits : Suits d d.ret l.next l.reserve (l.shadow μ)
  prints : Prints d μ (l.shadow μ)
  residual : ∀ x ∈ Sun.ice d, x ∈ Foam 1 → Price l.save (vary d (l.shadow μ) x)

theorem Print.markable (m : Print l μ) : Markable d μ l.save :=
  ⟨_, _, m.prints, m.suits.fringe.restrict (Mesh.pad_mono
    (Mesh.cord_mono l.rate.2 le_rfl (inter_subset_left.trans yard_subset_ice))),
    fun x hx => ⟨m.suits.symm x (yard_subset_ice hx.1),
      m.residual x (yard_subset_ice hx.1) (foam_mono (by norm_num) hx.2)⟩⟩

section
variable [Profile.Theory] [Respond.Theory] [SpoolTheory] [ArcTheory] [PorchTheory]

theorem Keyboard.price_E (k : Noon d) (g : Keyboard l p h μ β a u)
    (hp : l.playSoft ≤ p) (hx : x ∈ Sun.ice d) :
    Price l.save ((l.play (plug μ β a u)).E 0 x - (l.play 0).E 0 x -
      vary d (l.effect (plug μ β a u)) x) :=
  (g.soft.mono hp (k.soft l)).price_E k g.tiled hx (by keylevel k l) (by keylevel k l)

variable [Cal.ZoomTheory] in
theorem Keyboard.correct_E (k : Noon d) (g : Keyboard l l.playSoft h μ β a u)
    (m : Print l μ) (hx : x ∈ Sun.ice d) :
    Price l.save ((l.play (plug μ β a u)).E 0 x - (l.play 0).E 0 x -
      (vary d (l.shadow μ) x + vary d β x)) := by
  have hs := k.ap.hol l.rate m.suits x hx
  have hb := k.ap.hol l.rate g.tongue.toSuits x hx
  have j : l.shadow μ + β =ᶠ[nhdsZ x] l.effect (plug μ β a u) := by
    refine ⟨wallFee, fun _ hy => ?_⟩
    have e := m.keyboard.soft.note.response k g.soft.note rfl (k.ap.disc_sub hx hy)
    exact (e.trans (by rw [Pi.add_apply]; exact congr_arg (_ + ·) (sub_zero _))).symm
  rw [← (vary_here d x).add hs hb, vary_congr d (F := l.shadow μ + β) (hs.add hb) j]
  exact g.price_E k le_rfl hx

theorem Wire.print [Drums.FrameTheory] [Drums.Theory] [Silk.Ward]
    (k : Noon d) (w : Wire l l.trade μ) : Print l μ := by
  have g : Keyboard l l.trade 1 μ 0 0 0 :=
    ⟨w, .zero, .zero, by keylevel k l, by norm_num⟩
  refine ⟨g, suits_mono (g.soft.suits k g.tiled) le_rfl (by keylevel k l), g.soft.note.prints k, ?_⟩
  intro x hx hf
  have t := (g.price_E k (by keylevel k l) hx).neg
  rw [(g.through k).E _ _ hx hf, (through_zero k).E _ _ hx hf,
    sub_self, zero_sub, neg_neg] at t
  exact t

end

end

/-!
# Optical accompaniment, and fitting the soft fields

How to accompany a metric correction by a further, speaker-supported
one to allow the optical solve. Preparing the full metric effect
for the soft keyboard uses tapering and a special cutoff near
the wall.
-/

open ZoomCalc AxK Set
open scoped Matrix

open SlabFG Respond
open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table

variable [Zoom] {d : Day} {l : Dial d} {s : Site d}
variable {p q r : ℝ} {y : TS K} {x : KV 4} {H : Sheet} {W V : Key} {a u : Fan}

abbrev StageReel (d : Day) := d.booth.Reel d.ret

theorem Session.fast (v : Session s l) : s.r ≤ l.next :=
  (v.slow.trans (pitchRate_lt _)).le

theorem seat_ice (hy : y ∈ StageReel d) : d.booth.seat y ∈ Sun.ice d :=
  Booth.reel_ice hy

theorem high_yard (hx : x ∈ Yard) : High 0 (z x) :=
  (price_z_yard hx).high wallFee_pos

namespace Noon
variable [PorchTheory] (k : Noon d)
include k

theorem seat (hy : y ∈ StageReel d) : d.booth.seat y ∉ Yard := by
  intro c
  have p := (le_abs_self _).trans_lt (high_yard c).abs_lt_mon
  rw [mon_zero] at p
  exact p.not_ge (k.optics.plain.seat_z k.optics.abs_le hy).le

theorem near [ArcTheory] [ElemTheory] [IntegrationTheory]
    (hy : y ∈ StageReel d) : StageReel d ∈ nhdsZ y :=
  ⟨_, (k.optics.plain.cozy k.optics.abs_le le_rfl).sub hy⟩

end Noon

section
variable [Respond.Theory] [PorchTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  (k : Noon d)
include k

theorem Note.opt (h : Note l W) (hy : y ∈ StageReel d) :
    (l.play W).O 0 y = d.booth.kl (d.g + W.β) (d.seed.a + W.a)
      (clean (d.seed.loft + W.q)) y := by
  rw [(h.returns k).opt _ _ hy, Booth.kl, Booth.kl,
    Dial.play_g k (seat_ice hy), h.away k (seat_ice hy) (k.seat hy), Pi.add_apply]
  have e : (l.play W).a 0 =ᶠ[nhdsZ y] d.seed.a + W.a :=
    Filter.mem_of_superset (k.near hy) (fun _ => (h.gentle k).a 0 _)
  rw [gradTS, gradTS, funext (difZ_congr e)]

theorem Note.retake (h : Note l W) (j : Note l V) (hy : y ∈ StageReel d)
    (b : W.β (d.booth.seat y) = V.β (d.booth.seat y)) (ea : W.a = V.a) (eu : W.q = V.q) :
    (l.play W).O 0 y = (l.play V).O 0 y := by
  rw [h.opt k hy, j.opt k hy, ea, eu, Booth.kl, Booth.kl, Pi.add_apply, Pi.add_apply, b]

variable [Profile.Theory]

theorem Pianissimo.tune (w : Pianissimo l p W) (hy : y ∈ StageReel d) :
    difZ (fun t : K => (l.play (t • W)).O 0 y) 0 1 =
      Tor.tune d.seed.pact d.g W.β W.a (clean W.q) y := by
  refine difZ_congr ⟨0, fun t ht => ?_⟩ _
  have z : Price 0 t :=
    (show High 0 t from (sub_zero t) ▸ mem_disc.mp ht).price
  have n : Note l (t • W) :=
    ⟨(w.note.ordered.smul z).mono (zero_add _).ge, w.mute.smul t⟩
  change (l.play (t • W)).O 0 y =
    d.booth.kl (d.g + t • W.β) (d.seed.a + t • W.a) (clean d.seed.loft + t • clean W.q) y
  rw [n.opt k hy]
  have q : ∀ y, HolAt W.q y := fun _ =>
    (w.space.q.fixLeft (x := 0) trivial).holAt (Mesh.cozy_disc (fun _ _ _ _ => trivial)) trivial
  unfold Booth.kl Booth.klAlg Booth.target
  simp only [show (t • W).q = t • W.q from rfl]
  rw [clean_linear (fun x => ⟨_, k.good.ready.loft.hol x⟩) q
    (by exact (k.optics.well hy).crown.west.ne)]
  rfl

end

/-! ## Optical residual & rate of the metric-induced error -/

structure Wind (d : Day) (e : K) (r p : ℝ) (f : Fan) : Prop where
  fringe : Fringe (Mesh.disc r (d.booth.Reel e)).pad p f
  tile : TilesOn d.booth.trueOpt (d.booth.Reel e) f
  loft : Lofted (d.booth.Reel e) f

namespace Wind
variable {e : K} {f g : Fan}

theorem shrink (h : Wind d e r p f) {e' r'}
    (s : d.booth.Reel e' ⊆ d.booth.Reel e) (a : r ≤ r') (b : q ≤ p) :
    Wind d e' r' q f :=
  ⟨(h.fringe.restrict (Mesh.pad_mono (Mesh.disc_mono a s))).mono b,
    fun _ hv _ hy => h.tile hv (s hy),
    fun _ hy _ hc hy' => h.loft (s hy) hc (s hy')⟩

theorem sub (h : Wind d e r p f) (k : Wind d e r p g) :
    Wind d e r p (f-g) where
  fringe := h.fringe.sub k.fringe
  tile _ hv _ hy := by rw [Pi.sub_apply, Pi.sub_apply, h.tile hv hy, k.tile hv hy]
  loft _ hy _ hc hy' := by
    rw [Pi.sub_apply, Pi.sub_apply, h.loft hy hc hy', k.loft hy hc hy', smul_sub]

end Wind

/-- Let a metric correction speak at the optical seats; we can first
mask it near the wall to make it legitimate. -/
def masked (H : Sheet) : Sheet :=
  fun x => (1 - yardCurtain x) • H x

abbrev mic (H : Sheet) : Key := plug 0 (masked H) 0 0

abbrev Dial.opt (l : Dial d) (W : Key) : Fan := (l.play W).O 0

abbrev Installed (s : Site d) (l : Dial d) :=
  Suits d d.ret s.r l.trade

section
variable [ArcTheory] [SpoolTheory] [ElemTheory]
  (k : Noon d) (v : Session s l)

include k in
theorem masked_seat [PorchTheory] (hy : y ∈ StageReel d) :
    masked H (d.booth.seat y) = H (d.booth.seat y) := by
  have t := hem_yardCurtain (b := d.booth.toTicks) (e := d.ret) ⟨le_rfl, wallFee_pos.le⟩
  rw [masked, t.vanish (seat_ice hy) (k.seat hy), sub_zero, one_smul]

include v

theorem mask_suits (h : Installed s l H) : Installed s l (masked H) where
  fringe :=
    (((Fringe.const (Price.one (A := K))).sub
      (hem_yardCurtain (Rates.legal v.rates)).toFringe).smul h.fringe).mono (zero_add _).ge
  tiles t ht x hx := by
    rw [masked, masked, h.tiles ht hx, yardCurtain, yardCurtain, Slide.z ht]
  symm x hx := (h.symm x hx).smul _

include k

theorem mask_key (h : Installed s l H) : Keyboard l l.trade 1 0 (masked H) 0 0 :=
  ⟨.zero,
    ⟨suits_mono (mask_suits v h) v.fast le_rfl, fun x _ f => by
      rw [masked, yardCurtain_one (foam_mono (by norm_num) f), sub_self, zero_smul]⟩,
    .zero, by keylevel k l, by norm_num⟩

end

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [PorchTheory] [Respond.Theory]
  (k : Noon d)
include k

theorem Note.wind (w : Note l W) (t : W.Tiled d) (a : W.a = 0) (u : W.q = 0)
    (hr : r ∈ Rates) (b : Fringe (Mesh.wall r (Sun.ice d)).pad r W.β) :
    Wind d d.ret r 0 (l.opt W) := by
  have e := k.optics
  have h := w.returns k
  have hz : W.Lofty d := by
    unfold Cmd.Lofty
    rw [a]
    exact fun _ _ _ _ _ => (smul_zero _).symm
  exact {
    fringe := by
      have seat := e.plain.seat_map_ice e.abs_le (Rates.pos hr).le
      refine (e.eval (u := fun _ => 0) (by rarith [hr.1]) Fringe.zero .id
        (b.comp seat) Fringe.zero).congr ?_
      intro y hy
      dsimp only [Dial.opt]
      rw [w.opt k hy, a, u, add_zero, Booth.kl, Pi.add_apply, add_zero, add_zero]
    tile := fun _ ht _ _ => congrArg Prod.snd ((h.tiled t).reel 0 ht _)
    loft := fun _ hy _ hc hm => congrArg Prod.snd (h.lofty hz 0 hy hc hm)
  }

variable [Profile.Theory] [SpoolTheory]

theorem mic_wind (v : Session s l) (h : Installed s l H) :
    Wind d d.ret s.r l.seat (l.opt 0 - l.opt (mic H)) := by
  have p := mask_key k v h
  have a := Note.zero.wind (l := l) k tiled_zero rfl rfl v.rates .zero
  have hi : s.r ≤ l.trade := v.rates.2.trans (by keylevel k l)
  have b := p.soft.note.wind k p.tiled rfl rfl v.rates ((mask_suits v h).fringe.mono hi)
  have w := a.sub b
  exact {
    fringe := w.fringe.reprice fun y hy => by
      rw [Pi.sub_apply, ← neg_sub]
      exact ((p.soft.price_O k hy).mono (by keylevel k l)).neg
    tile := w.tile
    loft := w.loft
  }

end

/-! ## Speaker control -/

theorem Bellows.of [ArcTheory] [PorchTheory] (k : Noon d)
    (v : Session s l)
    (h : Stored p s.r d.booth.optPer a)
    (g : Stored p s.r d.booth.optPer u) :
    Bellows l p (rehom a) u where
  flow := by
    have e : Fringe (Mesh.disc s.r TS.water).pad p a :=
      h.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))
    have j : Fringe (Mesh.disc s.r TS.water).pad p (rehom a) :=
      ((e.right (Q := Profile.soloPad)).rehom_right
        (Rates.pos v.rates).le).fixLeft (x := 0) trivial
    exact j.restrict (Mesh.pad_mono (Mesh.disc_mono v.fast (fun _ => k.optics.well)))
  loft := g.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono v.fast .rfl))
  tiles :=
    (Tiles.rehom (fun _ ht => h.tile (d.booth.opt_true.trans ht))).on
  tile := fun _ ht => g.tile (d.booth.opt_true.trans ht)
  dummy := g.tile
  lofty := fun _ _ _ hc _ => rehom_rise _ _ hc.ne'

theorem Shout.mute_yard (g : Shout d r p H) (hx : x ∈ Yard) : H x = 0 :=
  by_contra fun b =>
    (g.cone x (yard_subset_ice hx) b).1 (.inr (by rw [sub_zero]; exact high_yard hx))

structure Voice (s : Site d) (l : Dial d) (C : Sheet) (a u : Fan) : Prop where
  shout : Shout d s.r l.shout C
  keyboard : Keyboard l l.shout 1 0 C a u

theorem Voice.of [ArcTheory] [Bell.WindowTheory] [PorchTheory] [SpoolTheory]
    (k : Noon d) (v : Session s l) {C : Sheet}
    (g : Tor.Control d.booth.toTicks l.shout s.r d.g d.fleet.speaker C)
    (h : Stored l.shout s.r d.booth.optPer a)
    (j : Stored l.shout s.r d.booth.optPer u) :
    Voice s l C (rehom a) u := by
  have t : Shout d s.r l.shout C := {
    fringe := g.stored.fringe_disc.restrict
      (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))
    tile := g.stored.tile.on
    symm := fun _ _ => g.symm _
    trace := fun _ _ => g.trace _
    cone := fun x hx hn => by
      obtain ⟨m, _, hi, he⟩ := g.support x hn
      exact k.spotlight hx m.2 hi he
  }
  have b : Tongue l l.shout 1 C :=
    ⟨⟨g.stored.fringe_cord v.fast, t.tile, t.symm⟩, fun _ hx f =>
      t.mute_yard (ice_foam_yard ⟨hx, foam_mono (by norm_num) f⟩)⟩
  exact ⟨t, .zero, b, .of k v h j, by keylevel k l, by norm_num⟩

abbrev sing (H C : Sheet) (a u : Fan) : Key := mic H + plug 0 C a u

/-- Accompany H, also canceling f in the optical equation. -/
structure Duet (s : Site d) (l : Dial d) (f : Fan) (H C : Sheet)
    (a u : Fan) : Prop extends Voice s l C a u where
  note : Note l (sing H C a u)
  price : ∀ y ∈ d.booth.Reel s.e',
    Price l.finish (f y + (l.opt (sing H C a u) y - l.opt 0 y))

theorem Aperture.reel {e : K} (b : Aperture d e) :
    d.booth.Reel e ⊆ StageReel d :=
  Booth.reel_mono b.ground.ticks b.bound.1

variable {C : Sheet} {f : Fan}

section
variable [ArcTheory] [ElemTheory] [PorchTheory] [IntegrationTheory]
  [Profile.Theory] [Respond.Theory] [SpoolTheory]
  (k : Noon d) (v : Session s l)
include k v

omit [Profile.Theory] in
theorem Duet.retake {β : Sheet} {μ : Pot}
    (g : Duet s l f H C a u) (j : Note l (plug μ β a u)) (hy : y ∈ d.booth.Reel s.e')
    (b : β (d.booth.seat y) = (H + C) (d.booth.seat y)) :
    Price l.finish (f y + (l.opt (plug μ β a u) y - l.opt 0 y)) := by
  have r := v.bot.reel hy
  unfold Dial.opt
  rw [j.retake k g.note r _ (zero_add a).symm (zero_add u).symm]
  · exact g.price y hy
  · exact b.trans (congr_arg (· + _) (masked_seat k r).symm)

theorem duet [Bell.WindowTheory] (t : Tor.Plays d.toStage)
    (h : Installed s l H) (g : Wind d s.e s.r l.seat f) :
    ∃ C a u, Duet s l f H C a u := by
  have m := (mic_wind k v h).shrink v.top.reel le_rfl le_rfl
  have w := m.sub g
  obtain ⟨C, a, u, gc, ga, gu, play⟩ := t.playable _ _ _ k.ground d.k k.opt s.e s.e'
    v.ret v.step v.last v.gap s.r l.seat d.fleet.speaker v.rates _
    w.fringe w.tile w.loft
  have b := Voice.of k v gc ga gu
  have j := b.keyboard.soft
  have p : Pianissimo l l.shout (mic H) :=
    (mask_key k v h).soft.mono (by keylevel k l) j.lt
  refine ⟨_, _, _, b, p.note.add j.note, ?_⟩
  intro y hy
  have r := v.bot.reel hy
  have z := p.correct_O k j r
  rw [j.tune k r] at z
  change Price _ (l.opt (sing H C (rehom a) u) y - l.opt (mic H) y -
    Tor.tune d.seed.pact d.g C (rehom a) (clean u) y) at z
  have z' := play y hy
  rw [Pi.sub_apply, Pi.sub_apply] at z'
  convert (z.mono (q := l.finish) (by keylevel k l)).add (z'.mono (by keylevel k l)) using 1
  abel

end

/-! ## Install the metric correction -/

theorem install [SpoolTheory] [ArcTheory] [ElemTheory]
    (v : Session s l) (h : Suits d s.e s.r l.trade H) :
    ∃ G, Installed s l G ∧ EqOn G H s.V := by
  have g := v.ground.ticks
  have f := v.ground.frugal
  have i := v.top.range
  have j := v.bot.range
  have r := Rates.legal v.rates
  have t := hem_iceGate g f i j v.step v.gap r v.ap.range
  let G : Sheet := fun x => d.booth.iceGate s.e s.e' x • H x
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (t.smul_cut (h.fringe.restrict
      (fun _ hy => ⟨hy.plot, fun _ ht => (hy.maps ht).2⟩))
      (sat_ice g f r i).still).toFringe.mono (zero_add _).ge
  · intro w hw x hx
    have e : d.booth.iceGate s.e s.e' (x+w) = d.booth.iceGate s.e s.e' x := by
      rw [Ticks.iceGate, Ticks.iceGate, Slide.srad hw]
    unfold G
    rw [e]
    by_cases m : x ∈ s.U
    · rw [h.tiles hw m]
    · rw [t.vanish hx m, zero_smul, zero_smul]
  · intro x hx
    by_cases m : x ∈ s.U
    · exact (h.symm x m).smul _
    · unfold G; rw [t.vanish hx m, zero_smul]; exact Matrix.isSymm_zero
  · intro x hx
    unfold G; rw [iceGate_one g f j v.step v.gap hx, one_smul]

structure Patch (s : Site d) (l : Dial d) (F : Sheet) (μ : Pot) (H T : Sheet) : Prop where
  load : Print l μ
  suits : Installed s l H
  prints : Prints d μ H
  target : Audience s l .flat T
  balance : ∀ x ∈ s.V, Price (l.level 0.50) (F x + vary d H x - T x)

variable {F T : Sheet} {μ : Pot}

theorem patch [Profile.Theory] [Respond.Theory] [SpoolTheory] [ArcTheory] [PorchTheory]
    [Drums.FrameTheory] [Drums.Theory] [Silk.Ward] [Cal.ZoomTheory]
    [Bell.WindowTheory] [ElemTheory]
    (k : Noon d) (v : Session s l)
    (t : Trade d s.e s.r l.base F μ) :
    ∃ G T, Patch s l F μ G T := by
  have a := (Wire.of t.stored v.fast).print k
  obtain ⟨H, T, h, p, b, e⟩ := t.output a.markable
  obtain ⟨G, g, j⟩ := install v h
  have germ x (hx : x ∈ s.V) : G =ᶠ[nhdsZ x] H :=
    ⟨_, fun _ hy => j (v.bot.disc_sub hx hy)⟩
  refine ⟨G, T, a, g, ?_, slab_audience v b, ?_⟩
  · intro x hx n hn
    rw [← p x hx n hn]
    exact iterZ_congr (germ x (wall_ice hx)) n _
  · intro x hx
    rw [vary_congr d (v.ap.hol v.rates g x (v.bot.sub hx)) (germ x hx)]
    exact e x (ice_mono v.ground.ticks v.step.le hx)

/-! ## The wall maneuver -/

/-- Response to ink, silent on Einstein in the foam core. -/
def Padded (d : Day) (R : Receiver) :=
  ∀ w x, x ∈ Sun.ice d → x ∈ Foam 1 → R.E w x = 0

/-- A candidate metric channel which still needs to be cut off. -/
structure Spec (s : Site d) (l : Dial d) (F : Sheet) (μ : Pot) (H C : Sheet)
    (R : Receiver) (w : Ink) (D : Sheet) : Prop where
  suits : Suits d d.ret l.next l.reserve D
  jets : ∀ x, z x = 0 → ∀ n ≤ 3, inwardJet n D x = 0
  seat : ∀ y ∈ StageReel d, D (d.booth.seat y) = (H+C) (d.booth.seat y)
  balance : ∀ x ∈ s.V, 0 ≤ z x →
    Price l.result (F x + (vary d (l.shadow μ) x + vary d D x) - R.E w x)

variable {R : Receiver} {w : Ink} {D : Sheet}

section
variable [Respond.Theory] [Profile.Theory] [SpoolTheory] [PorchTheory] [ArcTheory]
  [Cal.ZoomTheory]
  (k : Noon d) (v : Session s l)
  (g : Patch s l F μ H T)
  (j : Voice s l C a u)
include k v g j

theorem propose {G} (pair : Pairing l R w G)
    (hear : ∀ x ∈ s.V, 0 ≤ z x →
      Price l.result (R.E w x - vary d G x - (T + vary d C) x)) :
    Spec s l F μ H C R w (H - l.shadow μ + G + C) := by
  have hH := suits_mono g.suits v.fast (q := l.reserve) (by keylevel k l)
  have sh := g.load.suits
  have hG := pair.back.toSuits
  have hC := suits_mono j.keyboard.tongue.toSuits le_rfl
    (q := l.reserve) (by keylevel k l)
  have h := suits_sub hH sh
  have m := suits_add h hG
  have hol := fun {A} (s : Suits d d.ret l.next l.reserve A) {x} => v.ap.hol l.rate s x
  refine ⟨suits_add m hC, ?_, ?_, ?_⟩
  · intro x hx n hn
    have hx' : x ∈ Sun.ice d := wall_ice hx
    have c : C =ᶠ[nhdsZ x] 0 := (wall_collar hx).mono fun _ hy => j.shout.mute_yard hy.1
    have L := jet_here x n
    rw [L.add (hol m hx') (hol hC hx'), L.add (hol h hx') (hol hG hx'),
      L.sub (hol hH hx') (hol sh hx'), jet_zero c, pair.back.jets hx n hn,
      g.prints x hx n hn, g.load.prints x hx n hn, sub_self, add_zero, add_zero]
  · intro y hy
    have r := seat_ice hy
    have e : l.shadow μ (d.booth.seat y) = 0 :=
      g.load.keyboard.soft.note.away k r (k.seat hy)
    rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, e, pair.back.quiet r (k.seat hy),
      sub_zero, add_zero, Pi.add_apply]
  · intro x hx hz
    have r := v.bot.sub hx
    have L := vary_here d x
    rw [L.add (hol m r) (hol hC r), L.add (hol h r) (hol hG r), L.sub (hol hH r) (hol sh r)]
    have e := hear x hx hz
    rw [Pi.add_apply] at e
    convert ((g.balance x hx).mono (q := l.result) (by keylevel k l)).sub e using 1
    abel

end

structure Linings (s : Site d) (h h' : K) (F : Sheet) : Prop where
  first : 1/2 ≤ h'
  step : h' < h
  last : h ≤ 1
  low : Low 0 (h-h')
  quiet : ∀ x ∈ s.V, x ∈ Foam h → F x = 0

/-- A usable metric channel, subject now to the soft price. -/
structure Ready (s : Site d) (l : Dial d) (F : Sheet) (μ : Pot) (H C : Sheet)
    (R : Receiver) (w : Ink) (h' : K) (β : Sheet) : Prop where
  tongue : Tongue l l.playSoft h' β
  seat : ∀ y ∈ StageReel d, β (d.booth.seat y) = (H+C) (d.booth.seat y)
  balance : ∀ x ∈ s.V, 0 ≤ z x →
    Price l.finish (F x + (vary d (l.shadow μ) x + vary d β x) - R.E w x)

variable {h h' : K}

theorem Spec.cut [PorchTheory] [Cal.ZoomTheory] [SpoolTheory]
    (k : Noon d) (v : Session s l)
    (b : Linings s h h' F) (ag : Agent d) (rp : Padded d R) (m : Print l μ)
    (t : Spec s l F μ H C R w D) :
    ∃ β, Ready s l F μ H C R w h' β := by
  have yard : Sun.ice d ∩ Foam h ⊆ Yard :=
    fun _ hx => ice_foam_yard ⟨hx.1, foam_mono (b.last.trans (by norm_num)) hx.2⟩
  have local_bound x (hx : x ∈ Sun.ice d) (hf : x ∈ Foam h) (hz : 0 ≤ z x) :
      Price l.result (vary d D x) := by
    have hv : x ∈ s.V := yard_subset_ice (yard ⟨hx, hf⟩)
    have r := t.balance x hv hz
    have f := foam_mono b.last hf
    rw [b.quiet x hv hf, rp w x hx f, zero_add, sub_zero] at r
    have u := r.sub ((m.residual x hx f).mono (by keylevel k l))
    rwa [add_sub_cancel_left] at u
  obtain ⟨β, suits, foam, agree, small⟩ := ag.cut v.ap.bound
    b.first b.step b.last b.low l.rate t.suits t.jets local_bound
  refine ⟨β, ⟨suits_mono suits le_rfl (by keylevel k l), foam⟩,
    fun y hy => (agree _ (seat_ice hy)
      (fun f => k.seat hy (yard ⟨seat_ice hy, f⟩))).trans (t.seat y hy), ?_⟩
  intro x hx hz
  have hy := v.bot.sub hx
  have r := small x hy hz
  rw [(vary_here d x).sub (v.ap.hol l.rate suits x hy) (v.ap.hol l.rate t.suits x hy)] at r
  convert ((t.balance x hx hz).mono (q := l.finish) (by keylevel k l)).add
    (r.mono (by keylevel k l)) using 1
  abel

/-! ## Both cancellations -/

structure Chorus (s : Site d) (l : Dial d) (h' : K) (F : Sheet) (f : Fan)
    (R : Receiver) (w : Ink) (μ : Pot) (β : Sheet) (a u : Fan) : Prop where
  keys : Keyboard l l.playSoft h' μ β a u
  ink : Usable d l.i l.reserve w
  ein : ∀ x ∈ s.V,
    Price l.finish (F x + ((l.play (plug μ β a u)).E 0 x -
      (l.play 0).E 0 x) - R.E w x)
  opt : ∀ y ∈ d.booth.Reel s.e',
    Price l.finish (f y + (l.opt (plug μ β a u) y - l.opt 0 y) - R.O w y)

section
variable [Respond.Theory] [Profile.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [PorchTheory] [SpoolTheory] [Cal.ZoomTheory]
  (k : Noon d) (v : Session s l)
  (b : Linings s h h' F) (rp : Padded d R)
include k v b rp

theorem perform (m : Print l μ) (j : Duet s l f H C a u) {G}
    (pair : Pairing l R w G) {β} (t : Ready s l F μ H C R w h' β) :
    Chorus s l h' F f R w μ β a u := by
  have hw : h' ∈ Icc (1/4) 1 :=
    ⟨(by norm_num : (1 : K)/4 ≤ 1/2).trans b.first, b.step.le.trans b.last⟩
  have i : Keyboard l l.playSoft h' μ β a u :=
    ⟨m.keyboard.wire.mono (by keylevel k l), t.tongue,
      j.keyboard.bellows.mono (by keylevel k l), k.soft l, hw⟩
  refine ⟨i, pair.usable, ?_, ?_⟩
  · intro x hx
    have r := v.bot.sub hx
    rcases le_total (z x) 0 with hz|hz
    · have e : x ∈ Foam h' := mem_foam (hz.trans (mul_nonneg
        ((by norm_num : (0 : K) ≤ 1/4).trans hw.1) wallUnit_pos.le))
      have f := foam_mono hw.2 e
      rw [b.quiet x hx (foam_mono b.step.le e),
          (i.through k).E _ x r e, (through_zero k).E _ x r f, rp w x r f,
          sub_self, add_zero, sub_self]
      exact .zero
    · convert (t.balance x hx hz).add
        ((i.correct_E k m r).mono (by keylevel k l)) using 1
      abel
  · intro y hy
    rw [pair.hush y (v.bot.reel hy), sub_zero]
    exact j.retake k v i.soft.note hy (t.seat y (v.bot.reel hy))

/-- Finish after the slab repair step. -/
theorem chorus [Drums.FrameTheory] [Drums.Theory] [Silk.Ward] [Bell.WindowTheory]
    (ag : Agent d) (tor : Tor.Plays d.toStage)
    (rr : Responsive l R)
    (trade : Trade d s.e s.r l.base F μ)
    (opt : Wind d s.e s.r l.seat f) :
    ∃ w β a u, Chorus s l h' F f R w μ β a u := by
  obtain ⟨H, T, g⟩ := patch k v trade
  obtain ⟨C, a, u, j⟩ := duet k v tor g.suits opt
  obtain ⟨w, G, pair, hear⟩ :=
    Heard.add v.bot (rr.reply v g.target) (rr.shout ag v (by keylevel k l) j.shout)
  have spec := propose k v g j.toVoice pair hear
  obtain ⟨β, t⟩ := spec.cut k v b ag rp g.load
  exact ⟨w, β, a, u, perform k v b rp g.load j pair t⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
