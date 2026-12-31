module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellSingles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Regularity of the phase ingredients

Work on a radially filled aperture with ordinary widths,
so as to get ordinary widths for the lens.

Using low derivatives of the ruling chart we work with fields
having the property that paths in that width vary by less than
that width (`Tor.Star`). This gives derivative estimates without
width loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped KArith RealArith

open Bell ZoomCalc Set AxK
open scoped FastAdd FastOrder Matrix

variable [Zoom]

/-! ## Aperture -/

namespace Day

/-- ICE through a slightly wider side of the wall. -/
def parlor (d : Day) : Set (KV 4) :=
  {x | Haze 0 (d.booth.laneLow d.ret) (srad x) ∧ Haze σG 0 (z x)}

abbrev lounge (d : Day) := Mesh.disc σG d.parlor

theorem parlor_round (d : Day) : Porch.Round d.parlor :=
  fun _ _ hx e => by simpa only [parlor, mem_ofPred, z, e] using hx

namespace Sound

variable {d : Day} (h : d.Sound)

theorem lounge_cozy [SpoolTheory] : d.lounge.Cozy := by
  apply Mesh.cozy_disc
  intro x hx y hy
  have hz := z_high_sub hy
  have hr : High 0 (srad x - srad y) := by
    rw [z, z, sub_sub_sub_cancel_left] at hz
    exact hz.mono (by positivity)
  exact ⟨hx.1.trans (.inr hr), hx.2.trans (.inr hz.sub_symm)⟩

include h
theorem mem_parlor_ret : d.ret ∈ Icc (-1) 1 :=
  ⟨(by karith : (-1 : K) ≤ 0).trans h.ground.mem.1, h.ground.mem.2⟩

theorem parlor_ice : d.booth.Ice d.ret ⊆ d.parlor := by
  rw [Set.subset_def]
  intro x hx
  obtain ⟨lo, hi⟩ := (ice_haze h.ground.ticks h.ground.frugal h.mem_parlor_ret).mp hx
  have a : High σG (8 * wallUnit) :=
    ((Price.ofNat 8).mul wallUnit_exact.price).high (by unfold wallFee; rarith)
  have i : Haze σG 0 (-(8 * wallUnit)) := .inr (by rw [zero_sub, neg_neg]; exact a)
  exact ⟨lo, i.trans (hi.mono (by unfold wallFee; rarith))⟩

theorem parlor_anchor [SpoolTheory] : 0 ∈ z '' d.parlor :=
  image_mono (yard_subset_ice.trans h.parlor_ice) (anchor_zero wallFee_pos)

private theorem sunny {x} (hx : x ∈ d.parlor) (p : 0 ≤ z x) :
    x ∈ d.booth.Ice d.ret := by
  apply (ice_haze h.ground.ticks h.ground.frugal h.mem_parlor_ret).mpr
  exact ⟨hx.1, .inl (by karith [p, wallUnit_pos])⟩

omit h in
private theorem shady {x} (hx : x ∈ d.parlor) (p : ¬0 ≤ z x) :
    High 0 (z x) := by
  have k := hx.2.resolve_left p
  rw [zero_sub] at k
  exact neg_neg (z x) ▸ k.neg.mono (by positivity)

variable [SpoolTheory]

theorem parlor_dom : d.parlor ⊆ d.booth.Dom d.ret := by
  have t := h.ground.ticks
  have e := h.ground.mem
  intro x hx
  by_cases p : 0 ≤ z x
  · exact ice_disc_dom t h.ground.frugal h.mem_parlor_ret (h.sunny hx p) e.2 mem_disc_self
  have a := (shady hx p).abs_lt (exact_lane_halo t h.ground.frugal).low
  rw [abs_of_pos t.halo_pos, z] at a
  have e1 : 8 + d.ret / 2 ≤ (9 : K) := by karith [e.2]
  have l : 3 + (8 + d.ret / 2) * d.booth.gap ≤ 4 := by
    karith [e1 * t.gap_pos, t.gap_le]
  exact ⟨by karith [t.m_pos*l, t.m_le, (abs_lt.mp a).2, t.halo_le, piHalf_mem.1],
    by karith [(abs_lt.mp a).1, e.2*t.halo_pos]⟩

theorem parlor_exact {x} (hx : x ∈ d.parlor) : ExactPrice 0 (srad x) := by
  by_cases p : 0 ≤ z x
  · exact (belt_ice h.ground.ticks h.ground.frugal ⟨wallFee_pos.le, le_rfl⟩ h.mem_parlor_ret).exact_srad
      (h.sunny hx p)
  have e : ExactPrice 0 (K.pi/2) :=
    ⟨(Price.ofNat 2).of_le (by karith [piHalf_mem.1]) piHalf_mem.2,
      ExactPrice.one.low.of_abs_le ((abs_of_pos zero_lt_one).trans_le
        (piHalf_mem.1.trans (le_abs_self _)))⟩
  simpa only [z, neg_sub, add_sub_cancel] using e.add (shady hx p).neg

theorem parlor_belt : Belt σG σG d.parlor where
  rate := ⟨by positivity, le_rfl⟩
  cozy := by rw [Mesh.cord_self]; exact lounge_cozy
  exact_srad := h.parlor_exact
  lower {x} hx := by
    rcases hx.2 with p|p
    · karith [p, mon_pos σG]
    · karith [(abs_lt.mp p.abs_lt_mon).2, mon_pos σG]
  fill {x y t} hx hy ht := by
    have xp := srad_pos_of_exact (h.parlor_exact hx)
    have yp := srad_pos_of_exact (h.parlor_exact hy)
    have lt : t < K.pi/2 :=
      ht.2.trans_lt (max_lt (sub_lt_self _ xp) (sub_lt_self _ yp))
    have e := z_setZ xp lt
    rw [← e] at ht
    constructor
    · rcases le_max_iff.mp ht.2 with k|k
      · exact hx.1.trans (.inl (sub_le_sub_iff_left _ |>.mp k))
      · exact hy.1.trans (.inl (sub_le_sub_iff_left _ |>.mp k))
    · rcases min_le_iff.mp ht.1 with k|k
      · exact hx.2.trans (.inl k)
      · exact hy.2.trans (.inl k)

theorem parlor_skin [PorchTheory] : Porch.Skin d.booth d.g d.fleet d.lounge :=
  h.ground.report.disc (by rarith) d.parlor_round h.parlor_dom

end Sound

end Day

namespace Bell
open Tor

variable {X X₀ Y Y₀ : Type}
  [Reps X X₀] [Reps Y Y₀]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  {r : ℝ} {S : Set X} {f : X → Y} [ArcTheory]

theorem star_speed (h : Tor.Star (Mesh.disc r S).pad r f)
    (c : (Mesh.disc r S).Cozy) {x} (hx : x ∈ S) (v) (hv : Price 0 v) :
    Price 0 (difZ f x v) := by
  have hv' := (Price.mon (- -r)).smul hv
  have m := mapsTo_line_disc x (hv'.mono (by simp : r ≤ _))
  have pp : (Mesh.disc r S).pad.Path (fun t => x + t • mon (- -r) • v) := by
    refine ⟨⟨.line _ _, ?_⟩, m.mono_right (c.sub hx)⟩
    simp only [zero_smul, add_zero]
    exact m
  have j : Price (r + -r) (difZ (fun y => f y - f x) x v) :=
    price_difZ_of_arc_scaled ((h.arc pp).sub (.const _)) (by
      intro t ht
      simpa only [zero_smul, add_zero] using (h.change pp ht).price)
  rwa [(h.fringe.holAt c hx).difZ_sub (.const _), difZ_const, sub_zero, add_neg_cancel] at j

theorem star_of_speed (h : Fringe (Mesh.disc r S).pad 0 f)
    (c : (Mesh.disc r S).Cozy)
    (k : ∀ x ∈ S, ∀ v, Price 0 v → Price 0 (difZ f x v)) :
    Tor.Star (Mesh.disc r S).pad r f where
  lift := h.lift
  arc := h.arc
  price := h.price
  change := by
    intro _ hg _ ht
    have a := hg.plot.2 ht
    simpa only [zero_add] using (show Hol f (disc r _) from h.hol c hg.zero).high_sub_of_difZ
      (fun _ hy => k _ (c.sub hg.zero hy)) a mem_disc_self (mem_disc.mp a)

theorem star_fast (h : Tor.Star (Mesh.disc r S).pad r f)
    (c : (Mesh.disc r S).Cozy) {x} (hx : x ∈ S) {s} (hr : r ≤ s) :
    MapsTo f (disc s x) (disc s (f x)) := by
  intro y hy
  rw [mem_disc, ← zero_add s]
  exact (show Hol f (disc r x) from h.fringe.hol c hx).high_sub_of_difZ
    (fun _ hy => star_speed h c (c.sub hx hy))
    (mem_disc.mpr ((mem_disc.mp hy).mono hr)) mem_disc_self (mem_disc.mp hy)

variable [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

theorem velvet {S T : Set (KV 4)} {f : KV 4 → Y} (s : S ⊆ T)
    (h : Tor.Star (Mesh.disc σG T).pad σG f)
    (c : (Mesh.disc σG T).Cozy) :
    Velvet S f where
  soft := h.fringe.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl s))
  slope v hv :=
    ((h.fringe.diff c hv).reprice (fun _ hx => star_speed h c hx v hv)).restrict
      (Mesh.pad_mono (Mesh.disc_mono le_rfl s))
  hol hx := h.fringe.hol c (s hx)
  map hr _ hx := star_fast h c (s hx) hr

variable {A A₀ : Type} [Reps A A₀] {P : Pad A}

theorem star_unit [IntegrationTheory] [GenericTheory] {u : A × K → Y}
    (h : Tor.Star (P.prod (Pad.loose unitZ.set)) r u) :
    Tor.Star P r (fun a => ∫ᶻ x, u (a, x) ∂unitZ) where
  lift := h.fringe.integral_unit.lift
  price := h.fringe.integral_unit.price
  arc := h.fringe.integral_unit.arc
  change := by
    intro g hg t ht
    let m := ∫ᶻ x, u (g 0, x) ∂unitZ
    have a := (h.fringe.integral_unit.arc hg).sub (.const m)
    have p (t) (ht : t ∈ delta) : Price r ((∫ᶻ x, u (g t, x) ∂unitZ) - m) := by
      unfold m
      rw [← integralZ_sub, ← zero_add r]
      exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
        ((h.fringe.fixLeft (hg.maps ht)).lift.sub (h.fringe.fixLeft hg.zero).lift)
        (fun x hx => (h.change (hg.pair (.const hx)) ht).price)
    simpa only [sub_sub_sub_cancel_right] using a.high_sub p ht zero_mem_delta

end Bell

namespace Bell

theorem oneKV {n : ℕ} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  exact .zero

theorem row_dot [ArcTheory] {f : KV 4 → K} {x} (h : HolAt f x) (v) :
    row f x ⬝ᵥ v = difZ f x v := by
  rw [dotProduct_comm]
  conv_rhs =>
    rw [← Mono.expandKV v, h.difZ_dir_sum]
    simp only [h.difZ_dir_smul]
  rfl

end Bell

namespace Tor.Star

variable {A A₀ : Type} [Reps A A₀] {P : Pad A} {r : ℝ} {n m : ℕ}
  {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [Sub B]
  {g : A → KMat n m}

theorem bell_congr {u v : A → B} (h : Star P r u) (e : EqOn u v P.s) : Star P r v where
  lift := h.lift.congr e
  arc hg := (h.arc hg).congr (fun _ ht => e (hg.maps ht))
  price hx := e hx ▸ h.price hx
  change hg _ ht := by rw [← e (hg.maps ht), ← e hg.zero]; exact h.change hg ht

theorem bell_matrix (h : ∀ i j, Star P r (fun x => g x i j)) : Star P r g :=
  Star.pi (F := fun x i j => g x i j) fun i => .pi (h i)

theorem bell_row (h : Star P r g) (i) : Star P r (fun x => g x i) :=
  Star.apply (F := fun x i j => g x i j) h i

theorem bell_smul {c : A → K} (h : Star P r c) (k : Star P r g) :
    Star P r (fun x => c x • g x) :=
  bell_matrix fun i j => h.mul ((k.bell_row i).apply j)

theorem bell_sum {ι : Type} {s : Finset ι} {u : A → ι → K}
    (h : ∀ i, Star P r (fun x => u x i)) :
    Star P r (fun x => ∑ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h i).add ih

theorem bell_dot {u v : A → KV m} (h : Star P r u) (k : Star P r v) :
    Star P r (fun x => u x ⬝ᵥ v x) :=
  bell_sum fun i => (h.apply i).mul (k.apply i)

theorem bell_mv {v : A → KV m} (h : Star P r g) (k : Star P r v) :
    Star P r (fun x => g x *ᵥ v x) :=
  Star.pi fun i => (h.bell_row i).bell_dot k

end Tor.Star

namespace Day.Sound

open Tor

variable [SpoolTheory] [PorchTheory] [ArcTheory] {d : Day}
  (h : d.Sound)
include h

omit [PorchTheory] [ArcTheory] h in
private theorem zero_ap : (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).Cozy :=
  Mesh.cozy_disc fun x hx y hy => by
    have u := z_high_sub hy
    rw [z, z, sub_sub_sub_cancel_left] at u
    simpa only [mem_ofPred, add_sub_cancel] using (ExactPrice.add hx u.sub_symm)

omit [PorchTheory] in
theorem drStar : Tor.Star d.lounge.pad σG dr :=
  Light.id.evaluate (by positivity) (fun _ hx => h.parlor_exact hx)
    fringe_dr zero_ap

theorem metricStar : Tor.Star d.lounge.pad σG d.g :=
  star_of_speed h.parlor_skin.metric lounge_cozy fun _ hx v hv =>
    (h.parlor_skin.dg v hv).price hx

/-- Inverse identity for differences. -/
theorem invStar : Tor.Star d.lounge.pad σG d.soloG where
  lift := h.parlor_skin.inv.lift
  price := h.parlor_skin.inv.price
  arc := h.parlor_skin.inv.arc

  change := by
    intro _ hg _ ht
    have a := h.ground.report.metric (h.parlor_dom hg.zero)
    have b := h.ground.report.metric (h.parlor_dom (hg.maps ht))
    have c := (b.inv.mul_high (h.metricStar.change hg ht).sub_symm).mul_price a.inv
    rwa [add_zero, zero_add, mul_sub, sub_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.det.ne_zero),
      mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr b.det.ne_zero), one_mul] at c

/-! ## Chart stars -/

variable (t : Tilt) (s : Bool)

omit [ArcTheory] in
theorem PLight : Light d.lounge.pad σG ((d.fleet.pen t).P s) :=
  (light_map_iff.mp (h.parlor_skin.texture t s).P).1

omit [ArcTheory] in
theorem QLight : Light d.lounge.pad σG ((d.fleet.pen t).Q s) :=
  (light_map_iff.mp (h.parlor_skin.texture t s).Q).1

omit [SpoolTheory] [PorchTheory] [ArcTheory] in
private theorem recv : Fringe d.lounge.pad 0 (d.fleet.pen t).recv :=
  (h.ground.fleet.recv t).fringe_disc.restrict
    (Mesh.pad_mono (Mesh.disc_mono (by rarith) (subset_univ _)))

omit [PorchTheory] in
theorem dQStar {v} (p : Price 0 v) :
    Tor.Star d.lounge.pad σG (fun x => difZ ((d.fleet.pen t).Q s) x v) := by
  have dstar : Tor.Star d.lounge.pad σG (fun x => difZ (d.fleet.pen t).recv x v) := by
    have j := h.ground.fleet.calm_recv t
    apply star_of_speed ((h.recv t |>.diff lounge_cozy p).reprice _) lounge_cozy
    · intro x _ w q
      exact j (n := 2) (by decide) x (v := ![w, v]) (by intro i; fin_cases i; exact q; exact p)
    · intro x _
      exact j (n := 1) (by decide) x (v := fun _ => v) (fun _ => p)
  apply Tor.Star.pi
  intro i
  refine (((dstar.apply s).apply i).add (.const (p.apply i))).bell_congr ?_
  intro x hx
  have qeq : (d.fleet.pen t).Q s = fun x => (d.fleet.pen t).recv x s + x :=
    funext fun _ => (sub_add_cancel _ _).symm
  have j := (h.recv t).holAt lounge_cozy hx
  dsimp only
  rw [qeq, (j.apply s).difZ_add .id, j.difZ_apply, difZ_id, Pi.add_apply]

omit [SpoolTheory] [PorchTheory] [ArcTheory] in
theorem QHol (x) : HolAt ((d.fleet.pen t).Q s) x := by
  have qeq : (d.fleet.pen t).Q s = fun x => (d.fleet.pen t).recv x s + x :=
    funext fun _ => (sub_add_cancel _ _).symm
  rw [qeq]
  exact ((show HolAt _ x from ⟨_, (h.ground.fleet.recv t).hol x⟩).apply s).add .id

omit [PorchTheory] in
theorem dqStar : Tor.Star d.lounge.pad σG ((d.fleet.pen t).dq s) :=
  .pi fun i =>
    ((h.dQStar t s (oneKV i)).apply 0).bell_congr
      fun x _ => ((h.QHol t s x).difZ_apply 0 _).symm

theorem speedStar : Tor.Star d.lounge.pad σG ((d.fleet.pen t).speed d.g s) :=
  h.drStar.bell_dot (h.invStar.bell_mv (h.dqStar t s))

omit h [PorchTheory] [ArcTheory] in
private theorem hsdir (i : Fin 3) : Fringe
    (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).pad 0 (fun x => sdir x i) :=
  fringe_dr.apply i.succ

theorem yStar : Tor.Star d.lounge.pad σG ((d.fleet.pen t).y s) :=
  star_of_speed (h.parlor_skin.texture t s).y lounge_cozy fun _ hx v hv =>
    ((h.parlor_skin.texture t s).dy v hv).price hx

theorem dyStar (i : Fin 3) :
    Tor.Star d.lounge.pad σG (row (fun x => (d.fleet.pen t).y s x i)) := by
  let f := fun x => sdir x i
  let Q := (d.fleet.pen t).Q s
  have mp : MapsTo Q d.lounge.pad.s {x | ExactPrice 0 (srad x)} :=
    fun _ hx => h.parlor_exact ((h.parlor_skin.texture t s).Q.maps hx)
  have e : Tor.Star d.lounge.pad σG (fun x => row f (Q x)) :=
    (h.QLight t s).evaluate (by positivity) mp
      (.pi fun j => ((hsdir i).diff zero_ap (oneKV j)).mono (sub_zero _).ge) zero_ap
  apply Tor.Star.pi
  intro j
  refine (e.bell_dot (h.dQStar t s (oneKV j))).bell_congr ?_
  intro x hx
  change (row f (Q x) ⬝ᵥ _) = difZ (fun x => f (Q x)) x _
  have a : HolAt f (Q x) := (hsdir i).holAt zero_ap (mp hx)
  rw [row_dot a, a.difZ_comp (h.QHol t s x)]

theorem transverseStar :
    Tor.Star d.lounge.pad σG (transverse d.g (d.fleet.pen t) s) :=
  .bell_matrix fun i j =>
    (h.dyStar t s i).bell_dot (h.invStar.bell_mv (h.dyStar t s j))

/-! ## Radial primitive -/

omit h [SpoolTheory] [PorchTheory] [ArcTheory] in
private theorem denom_low (x : K) : Low 0 (x^2 + K.smoothTransition (2-8*x^2)) := by
  intro n
  have a := (((Price.ofNat 8).mul_high n).mono (zero_add _).ge).abs_lt_mon
  rw [mon_zero] at a
  have j := (abs_lt.mp a).2
  change 8*_ < _ at j
  have l : 1 ≤ 2-8*x^2 := by karith [j, K.smoothTransition.nonneg (2-8*x^2)]
  rw [K.smoothTransition.one_of_one_le l] at j
  karith [j, sq_nonneg x]

/-- Integrand for draw in ruling coordinates (increasing z). -/
def layer (d : Day) (t : Tilt) (s : Bool) (u : KV 4) : KMat 3 3 :=
  let p := d.fleet.pen t
  let y := p.P s u
  (safeRecip (p.speed d.g s y) / 2) • transverse d.g p s y

variable [ElemTheory]

theorem layerStar : Tor.Star d.lounge.pad σG (layer d t s) := by
  have a := h.speedStar t s
  have m := (h.parlor_skin.texture t s).P
  let two : Tor.Star d.lounge.pad σG (fun _ => (2 : K)) := .const (.ofNat 2)
  let b := a.pow 2
  let c := (two.sub ((Tor.Star.const (.ofNat 8)).mul b)).toLight.smoothTransition (by positivity)
  let r := a.div (b.add c) (by positivity) (fun _ _ => denom_low _)
  let k := r.div two (by positivity) (fun _ _ => ExactPrice.one.low.of_abs_le
    (by rw [abs_one]; karith [le_abs_self (2 : K)]))
  exact (k.bell_smul (h.transverseStar t s)).comp m

variable [IntegrationTheory] [GenericTheory]

theorem drawStar : Tor.Star d.lounge.pad σG (draw 0 (layer d t s)) := by
  have j := h.parlor_belt
  have m := j.map_sweep h.parlor_anchor
  rw [Mesh.cord_self, ← unitZ_set_k] at m
  let f := h.layerStar t s
  have k := star_unit (f.comp m)
  have a : Tor.Star d.lounge.pad σG z := by
    have u := Light.id.evaluate (by positivity : 0 ≤ σG)
      (S := {x | ExactPrice 0 (srad x)})
      (fun _ (hx : _ ∈ d.parlor) => h.parlor_exact hx) fringe_srad zero_ap
    have p : Price 0 (K.pi/2) :=
      (Price.ofNat 2).of_le (by karith [piHalf_mem.1]) piHalf_mem.2
    exact (Tor.Star.const p).sub u
  refine ((a.sub .zero).bell_smul k).bell_congr ?_
  exact fun _ hx => (j.draw_sweep h.parlor_anchor hx f.lift).symm

omit h [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] [GenericTheory] in
private theorem flip (a b : K) (f : K → KMat 3 3) (hf : LiftsOn f (uIcc 0 (a-b))) :
    (∫ᶻ t in a..b, -f (a-t)) = ∫ᶻ t in 0..(a-b), f t := by
  have m : MapsTo (fun t => a-t) (uIcc a b) (uIcc 0 (a-b)) := by
    intro t ht
    rw [mem_uIcc] at *
    rcases ht with ⟨l, u⟩|⟨l, u⟩
    · exact .inr ⟨by karith [u], by karith [l]⟩
    · exact .inl ⟨by karith [u], by karith [l]⟩
  have k := hf.comp ((LiftsOn.const a).sub .id) m
  rw [← boxZ_set_k] at hf k
  have e (t) : a - Cart.boxMap a b t = Cart.boxMap 0 (a-b) t := by
    show a - (a + (b-a)*t) = 0 + (a-b-0)*t
    rw [sub_zero, zero_add, ← neg_sub b a, neg_mul]
    abel
  rw [integralZ_neg, boxZ_eq_unitZ k, boxZ_eq_unitZ hf]
  simp only [e, Cart.content_k, sub_zero, ← neg_smul, neg_sub]

omit h [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] in
private theorem along (x : KV 4) (hx : 0 < srad x) (r : K) :
    setZ (K.pi/2-r) x = ktx (x 0) (r • sdir x) := by
  rw [setZ, z, sub_sub_sub_cancel_left, dr]
  have e : x = ktx (x 0) (ksp x) := by ext i; fin_cases i <;> rfl
  nth_rw 1 [e]
  rw [← ktx_smul, ← ktx_add, mul_zero, add_zero,
    sub_smul, smul_inv_smul₀ hx.ne', add_sub_cancel]
  rfl

omit [GenericTheory] in
theorem lens_eq {x} (hx : x ∈ d.parlor) :
    lens d.g (d.fleet.pen t) s x =
      draw 0 (layer d t s) ((d.fleet.pen t).Q s x) := by
  have k := h.parlor_belt
  have q := (h.parlor_skin.texture t s).Q.maps hx
  have e : z ((d.fleet.pen t).Q s x) = K.pi/2 - srad x := by
    rw [z, (h.ground.report.chart t s).Q_rad _ (h.parlor_dom hx)]
  have j := (k.lift_set q (h.layerStar t s).lift).mono
    (k.seg h.parlor_anchor (mem_image_of_mem z q))
  rw [e] at j
  rw [draw, e, ← flip _ _ _ j]
  unfold lens
  apply integralZ_congr
  intro r _
  simp only [along _ (k.pos q), neg_div, neg_smul]
  rfl

theorem lensStar : Tor.Star d.lounge.pad σG (lens d.g (d.fleet.pen t) s) :=
  ((h.drawStar t s).comp (h.parlor_skin.texture t s).Q).bell_congr
    fun _ hx => (h.lens_eq t s hx).symm

omit h [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] in
private theorem safe_mul (i : Bool) {x : K} (hx : |x+legSign i| ≤ 1/2) (n : x ≠ 0) :
    x * safeRecip x = 1 := by
  have k : (1/2 : K)^2 ≤ x^2 := by
    rw [← sq_abs x]
    apply pow_le_pow_left₀ (by positivity)
    cases i with
    | false =>
      change |x+ -1| ≤ _ at hx
      karith [(abs_le.mp hx).1, le_abs_self x]
    | true =>
      change |x+1| ≤ _ at hx
      karith [(abs_le.mp hx).2, neg_le_abs x]
  rw [safeRecip, K.smoothTransition.zero_of_nonpos (by karith [k]), add_zero,
    ← mul_div_assoc, ← sq, div_self (pow_ne_zero _ n)]

theorem ruling {x} (hx : x ∈ d.parlor)
    (k : d.booth.Close d.ret ((d.fleet.pen t).q s x)) :
    difZ (lens d.g (d.fleet.pen t) s) x ((d.fleet.pen t).ray d.g s x) =
      (-1/2 : K) • transverse d.g (d.fleet.pen t) s x := by
  have xd := h.parlor_dom hx
  have day := h.ground.report
  have q := (h.parlor_skin.texture t s).Q.maps hx
  have hol := (h.drawStar t s).fringe.holAt lounge_cozy q
  have v := day.ray xd k
  have b := (h.layerStar t s).fringe
  change Fringe (Mesh.disc _ _).pad _ _ at b
  rw [← Mesh.cord_self] at b

  have diff := b.difZ_draw h.parlor_belt h.parlor_anchor q
  rw [hol.difZ_dir_neg, neg_eq_iff_eq_neg] at diff
  have k0 : d.booth.slack^4 ≤ 1/2 :=
    (pow_le_pow_left₀ h.ground.ticks.slack_pos.le h.ground.ticks.slack_le _).trans (by norm_num)
  have sr := safe_mul s (v.speed_bound.trans k0) v.speed.ne_zero
  rw [difZ_congr (g := fun y => draw 0 (layer d t s) ((d.fleet.pen t).Q s y)) _,
    hol.difZ_comp (h.QHol t s x), v.Q, hol.difZ_dir_smul, diff]
  · simp only [layer, (day.chart t s).PQ _ xd, ← neg_smul, smul_smul, mul_neg,
      ← mul_div_assoc, sr, neg_div]
  exact eventually_nhdsZ_iff.mpr
    ⟨1, fun _ hy => h.lens_eq t s (lounge_cozy.sub hx (hy.high (by rarith : σG < 1)))⟩

omit [ElemTheory] [IntegrationTheory] [GenericTheory] in
theorem UStar [WindowTheory] :
    Tor.Star d.lounge.pad σG (d.through (d.fleet.pen t) s) :=
  let w := WindowTheory.rules h.ground.ticks
  ((h.QLight t s).apply 0).evaluate (by positivity) (mapsTo_univ ..)
    (.mesh w.u_lifts (fun _ _ => w.u_price _) (fun _ _ => w.u_hol _))
    (Mesh.cozy_disc fun _ _ _ _ => trivial)

omit [SpoolTheory] [PorchTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] in
theorem dU [WindowTheory] {x}
    (k : d.booth.Close d.ret ((d.fleet.pen t).q s x)) :
    row (d.through (d.fleet.pen t) s) x = (d.fleet.pen t).dq s x := by
  let w := WindowTheory.rules h.ground.ticks
  let q := (d.fleet.pen t).q s
  have eq : EqOn d.booth.u (fun y => d.booth.u (q x) + (y - q x)) (disc 0 (q x)) :=
    fun _ hy => w.u_affine ((by karith : (-10 : K) ≤ 0).trans h.ground.mem.1) k _ hy
  funext i
  have a : HolAt d.booth.u (q x) := ⟨0, w.u_hol _⟩
  have b : HolAt q x := (h.QHol t s x).apply 0
  change difZ (fun x => d.booth.u (q x)) x _ = _
  rw [a.difZ_comp b, difZ_congr (g := fun y => d.booth.u (q x) + (y - q x)) _]
  · rw [(HolAt.const _).difZ_add (.sub .id (.const _)),
      HolAt.id.difZ_sub (.const _), difZ_id, difZ_const, difZ_const, sub_zero, zero_add]
    rfl
  exact eventually_nhdsZ_iff.mpr ⟨1, fun _ hy => eq (hy.high zero_lt_one)⟩

end Day.Sound

/-! ## True periods -/

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

variable (t : Tilt) (s : Bool) {v} (hv : Slides d.booth.trueSpace v)
include hv

omit h in
theorem shift_time : ∃ i, IntK i ∧ v 0 = i * d.booth.period := hv 0

omit h in
theorem spatial_zero : ksp v = 0 := by
  obtain ⟨_, _, rfl⟩ := d.booth.slides_trueSpace.mp hv
  funext i; fin_cases i <;> rfl

omit h in
theorem radial_shift (x) : srad (x+v) = srad x := by
  rw [srad, ksp_add, spatial_zero hv, add_zero]; rfl

omit h in
theorem dr_shift (x) : dr (x+v) = dr x := by
  rw [dr, ksp_add, spatial_zero hv, add_zero, radial_shift hv]; rfl

omit h in
theorem atWall_shift (x) : atWall (x+v) = atWall x + v := by
  rw [atWall, setZ, z, radial_shift hv, dr_shift hv, add_right_comm]
  rfl

theorem P_shift (x) : (d.fleet.pen t).P s (x+v) = (d.fleet.pen t).P s x + v := by
  have k := congrFun ((h.fleet.send t).tile (d.booth.space_true.trans hv) x) s
  dsimp only [Pencil.send] at k
  rw [sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at k
  exact k

theorem Q_shift (x) : (d.fleet.pen t).Q s (x+v) = (d.fleet.pen t).Q s x + v := by
  have k := congrFun ((h.fleet.recv t).tile (d.booth.space_true.trans hv) x) s
  dsimp only [Pencil.recv] at k
  rw [sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at k
  exact k

theorem q_shift (x) : (d.fleet.pen t).q s (x+v) = (d.fleet.pen t).q s x + v 0 :=
  congrFun (h.Q_shift t s hv x) 0

theorem y_shift (x) : (d.fleet.pen t).y s (x+v) = (d.fleet.pen t).y s x := by
  rw [Pencil.y, h.Q_shift t s hv, sdir, radial_shift hv, ksp_add, spatial_zero hv, add_zero]
  rfl

theorem g_shift (x) : d.g (x+v) = d.g x :=
  h.ground.stored.tile (d.booth.space_true.trans hv) x

theorem transverse_shift (x) :
    transverse d.g (d.fleet.pen t) s (x+v) = transverse d.g (d.fleet.pen t) s x := by
  have e (i w) : difZ (fun x => (d.fleet.pen t).y s x i) (x+v) w =
      difZ (fun x => (d.fleet.pen t).y s x i) x w :=
    difZ_congr_line (.of_forall fun _ => by rw [add_right_comm, h.y_shift t s hv])
  simp only [transverse, h.g_shift hv, e]

variable [ArcTheory]

theorem dq_shift (x) : (d.fleet.pen t).dq s (x+v) = (d.fleet.pen t).dq s x := by
  have q : HolAt ((d.fleet.pen t).q s) x := (h.QHol t s x).apply _
  funext i
  dsimp only [Pencil.dq]
  rw [difZ_congr_line (y := x) (w := Pi.single i 1)
        (g := fun z => (d.fleet.pen t).q s z + v 0) _,
    q.difZ_add (.const _), difZ_const, add_zero]
  exact .of_forall (fun _ => by rw [add_right_comm, h.q_shift t s hv])

theorem ray_shift (x) : (d.fleet.pen t).ray d.g s (x+v) = (d.fleet.pen t).ray d.g s x := by
  rw [Pencil.ray, h.dq_shift t s hv, h.g_shift hv]; rfl

theorem speed_shift (x) :
    (d.fleet.pen t).speed d.g s (x+v) = (d.fleet.pen t).speed d.g s x := by
  rw [Pencil.speed, h.ray_shift t s hv, dr_shift hv]; rfl

theorem lens_shift (x) : lens d.g (d.fleet.pen t) s (x+v) = lens d.g (d.fleet.pen t) s x := by
  have e (a : K) (b : KV 3) : ktx (a + v 0) b = ktx a b + v := by
    have k : ktx (v 0) 0 = v := by rw [← spatial_zero hv]; ext i; fin_cases i <;> rfl
    nth_rw 2 [← k]
    rw [← ktx_add, add_zero]
  simp only [lens, h.q_shift t s hv, h.y_shift t s hv, radial_shift hv, e,
    h.P_shift t s hv, h.speed_shift t s hv, h.transverse_shift t s hv]

end Day.Sound

/-! ## Wall traces and conclusion -/

namespace Day.Sound

variable {d : Day} (h : d.Sound)
  (t : Tilt) (s : Bool) {x : KV 4}
include h

theorem Qwall (hx : z x = 0) : (d.fleet.pen t).Q s x =
    ktx ((d.booth.leaning t).qWall x) (srad x • d.booth.yWall x) :=
  sub_eq_zero.mp ((h.fleet.score t).wall s x (sub_eq_zero.mp hx).symm)

theorem qwall (hx : z x = 0) :
    (d.fleet.pen t).q s x = d.booth.qWall x + t.amount (d.booth.yWall x) := by
  rw [Pencil.q, h.Qwall t s hx]
  exact (add_assoc ..).symm

theorem wall_in (hx : z x = 0) : x ∈ d.parlor :=
  h.parlor_ice (yard_subset_ice (mem_yard (by
    rw [hx, abs_zero]; exact mul_nonneg (by positivity) (mon_pos _).le)))

variable [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [WindowTheory]

theorem makePlump : d.Plump where
  q_tilt i b := h.qwall i b
  q_wall b x hx := by
    have e : (Tilt.flat).ell = 0 := rfl
    rw [show d.pencil = d.fleet.pen .flat from rfl, h.qwall _ _ hx, Tilt.amount, e,
      zero_dotProduct, mul_zero, add_zero]
  cushion i b := by
    have s := h.parlor_ice
    have rad := (h.ground.report.chart i b).Q_rad
    have w := WindowTheory.rules h.ground.ticks
    have op (j a) (x) : d.booth.Opal j a ((d.fleet.pen i).q b x) ↔
        d.booth.Opal j a (d.pencil.q b x) := by
      apply w.opal_stable
      rw [div_eq_mul_inv]
      exact ((((h.fleet.near i).Q b x).apply 0).mul h.ground.frugal.pitch).high (by norm_num)
    refine {
      lens_soft := velvet s (h.lensStar i b) lounge_cozy
      U_soft := velvet s (h.UStar i b) lounge_cozy
      y_soft := velvet s (h.yStar i b) lounge_cozy
      lens_period := fun _ hv => h.lens_shift i b hv
      U_period := ?_
      y_period := fun _ hv => h.y_shift i b hv
      lens_wall := ?_
      y_wall := ?_
      opal := op
      listen := ?_
      ruling := fun hx => h.ruling i b (s hx)
      row_U := fun _ => h.dU i b
    }
    · intro v hv x
      obtain ⟨n, k, e⟩ := shift_time hv
      rw [through, h.q_shift i b hv, e, w.u_period _ k]
    · intro x hx
      have j := h.wall_in hx
      have e : z ((d.fleet.pen i).Q b x) = 0 := by
        rw [z, rad _ (h.parlor_dom j)]; exact hx
      rw [h.lens_eq i b j, h.parlor_belt.draw_sweep h.parlor_anchor
        ((h.parlor_skin.texture i b).Q.maps j) (h.layerStar i b).lift,
        e, sub_zero, zero_smul]
    · intro x hx
      have j := h.wall_in hx
      rw [Pencil.y, sdir, rad _ (h.parlor_dom j), h.Qwall i b hx, ksp_ktx,
        inv_smul_smul₀ (h.parlor_exact j).ne_zero]
    · intro j x hj hx
      exact w.close hj (w.opal_near (d' := 1) (by karith)
        ((op ..).mpr hx)) (by karith [h.ground.mem.2])

end Day.Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
