module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Sweeping out optical windows

Light calculus with different scales for time and longitude.
In particular we can move by the round-sphere flow, leading shift,
foot projection and longitude rotation, preserving rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace Tor

variable {τ φ w : ℝ} {z z' : TS K} {S T : Set (TS K)}

structure Rates (τ φ w : ℝ) : Prop where
  nonneg : 0 ≤ w
  t : τ ≤ w
  lon : φ ≤ w

omit [Zoom] in
theorem Rates.same (hw : 0 ≤ w) : Rates w w w := ⟨hw,le_rfl,le_rfl⟩

theorem Narrow.of_high (a : τ ≤ w) (b : φ ≤ w) (h : High w z) :
    Narrow τ φ w z :=
  ⟨h.fst.mono a, (h.snd.fst.apply 0).mono b, h.snd.fst.apply 1,
    h.snd.fst.apply 2, h.snd.snd⟩

theorem Narrow.high (h : Narrow w w w z) : High w z :=
  h.t.pair ((high_pi_iff.mpr (TS.three h.lon h.r h.lat)).pair h.p)

theorem Narrow.sub_symm (h : Narrow τ φ w (z'-z)) : Narrow τ φ w (z-z') :=
  ⟨h.t.sub_symm, h.lon.sub_symm, h.r.sub_symm, h.lat.sub_symm, h.p.sub_symm⟩

theorem Narrow.sub_trans {y} (h : Narrow τ φ w (y-z')) (k : Narrow τ φ w (z'-z)) :
    Narrow τ φ w (y-z) :=
  ⟨h.t.sub_trans k.t, h.lon.sub_trans k.lon, h.r.sub_trans k.r,
    h.lat.sub_trans k.lat, h.p.sub_trans k.p⟩

theorem sweep_cozy (g : Rates τ φ w)
    (s : ∀ x ∈ S, ∀ y, Narrow τ φ w (y-x) → y ∈ S) : (sweep τ φ w S).Cozy where
  sub h _ := s _ h _
  eq _ hy := Set.ext fun _ =>
    ⟨fun h => Narrow.sub_trans h hy, fun h => Narrow.sub_trans h (Narrow.sub_symm hy)⟩
  disc _ _ h := Narrow.of_high g.t g.lon (mem_disc.mp h)

theorem sweep_mono (k : S ⊆ T) : sweep τ φ w S ≤ sweep τ φ w T :=
  ⟨k, fun _ _ => subset_rfl⟩

theorem sweep_disc (w) (S) : sweep w w w S = Mesh.disc w S := by
  unfold sweep Mesh.disc
  congr 1
  exact funext fun _ => Set.ext fun _ =>
    by rw [mem_disc]; exact ⟨Narrow.high,Narrow.of_high le_rfl le_rfl⟩

end Tor
open Tor

namespace Booth

variable [ArcTheory] [ElemTheory] {b : Booth K} {e : K} {m : Bool} {j : Span}
  {z z' : TS K} {s τ φ w : ℝ}

theorem Thick.nudge (h : b.Thick e m j z) (l : b.Look e s w)
    (r : High w (z'.2.1 1-z.2.1 1)) (y : High w (z'.2.1 2-z.2.1 2))
    (p : High w (z'.2.2-z.2.2)) : b.Thick e m j z' := by
  let d := TS.slide (z'.1-z.1) (z'.2.1 0-z.2.1 0)
  have g : d.Drift := TS.slide_drift ..
  apply (h.drift g).near l
  apply High.pair _ (High.pair _ _)
  · change High w (z'.1-(z.1+(z'.1-z.1)))
    rw [add_sub_cancel,sub_self]; exact .zero
  · apply high_pi_iff.mpr
    change ∀ i, High w (z'.2.1 i-(z+d).2.1 i)
    apply TS.three
    · change High w (z'.2.1 0-(z.2.1 0+(z'.2.1 0-z.2.1 0)))
      rw [add_sub_cancel,sub_self]; exact .zero
    · rwa [g.add_r]
    · rwa [g.add_y]
  · rwa [g.add_p]

theorem Look.sweep (l : b.Look e s w) (g : Rates τ φ w) :
    (sweep τ φ w (Set.ofPred (b.Thick e m j))).Cozy :=
  sweep_cozy g fun _ h _ k => Thick.nudge h l k.r k.lat k.p

end Booth

namespace Tor

variable {A A' : Type} [Reps A A'] {P : Pad A}
  {τ φ w : ℝ} {S : Set (TS K)} {z v : A → TS K}

/-- Coordinates moving at sweep rates on pad paths. -/
structure Fee (P : Pad A) (τ φ w : ℝ) (z : A → TS K) : Prop extends Sightline P w z where
  t : Light P τ (fun x => (z x).1)
  lon : Light P φ (fun x => (z x).2.1 0)

theorem Light.fee (h : Light P w z) (g : Rates τ φ w) :
    Fee P τ φ w z :=
  ⟨h.sightline,h.fst.mono g.t,(h.snd.fst.apply 0).mono g.lon⟩

namespace Fee

theorem mono (h : Fee P τ φ w z) {τ' φ' w'}
    (a : τ' ≤ τ) (b : φ' ≤ φ) (c : w' ≤ w) : Fee P τ' φ' w' z :=
  ⟨h.toSightline.mono c,h.t.mono a,h.lon.mono b⟩

theorem light (h : Fee P w w w z) : Light P w z :=
  h.t.pair ((Light.pi (TS.three h.lon h.rad h.y)).pair h.p)

theorem coarse (h : Fee P τ φ w z) : Light P (min τ (min φ w)) z :=
  (h.mono (min_le_left ..) (min_le_of_right_le (min_le_left ..))
    (min_le_of_right_le (min_le_right ..))).light

theorem comp {C C' : Type} [Reps C C'] {Q : Pad C} {i : C → A}
    (h : Fee P τ φ w z) (k : Q.Map P i) : Fee Q τ φ w (fun x => z (i x)) :=
  ⟨h.toSightline.comp k,h.t.comp k,h.lon.comp k⟩

theorem map (h : Fee P τ φ w z) (m : MapsTo z P.s S) :
    P.Map (sweep τ φ w S).pad z where
  lift := h.coarse.lift
  path k :=
    ⟨⟨h.coarse.arc k, fun _ ht => ⟨h.t.change k ht, h.lon.change k ht,
      h.rad.change k ht, h.y.change k ht, h.p.change k ht⟩⟩, m.comp k.maps⟩

theorem id : Fee (sweep τ φ w S).pad τ φ w (fun x => x) where
  t := ⟨LiftsOn.id.fst, fun k => k.plot.1.fst, fun k _ ht => (k.plot.2 ht).t⟩
  lon := ⟨LiftsOn.id.snd.fst.apply _, fun k => k.plot.1.snd.fst.apply _,
    fun k _ ht => (k.plot.2 ht).lon⟩
  rad := ⟨LiftsOn.id.snd.fst.apply _, fun k => k.plot.1.snd.fst.apply _,
    fun k _ ht => (k.plot.2 ht).r⟩
  y := ⟨LiftsOn.id.snd.fst.apply _, fun k => k.plot.1.snd.fst.apply _,
    fun k _ ht => (k.plot.2 ht).lat⟩
  p := ⟨LiftsOn.id.snd.snd, fun k => k.plot.1.snd.snd,
    fun k _ ht => (k.plot.2 ht).p⟩

theorem slide {t a : A → K} (ht : Light P τ t) (ha : Light P φ a) :
    Fee P τ φ w (fun x => TS.slide (t x) (a x)) :=
  ⟨⟨.const _, .const _, .const _⟩, ht, ha⟩

theorem add (h : Fee P τ φ w z) (k : Fee P τ φ w v) :
    Fee P τ φ w (fun x => z x + v x) :=
  ⟨⟨h.rad.add k.rad, h.y.add k.y, h.p.plus k.p⟩, h.t.add k.t, h.lon.add k.lon⟩

theorem sub (h : Fee P τ φ w z) (k : Fee P τ φ w v) :
    Fee P τ φ w (fun x => z x - v x) :=
  ⟨⟨h.rad.sub k.rad, h.y.sub k.y, h.p.minus k.p⟩, h.t.sub k.t, h.lon.sub k.lon⟩

theorem foot (h : Fee P τ φ w z) :
    Fee P τ φ w (fun x => (z x).foot) :=
  ⟨⟨.const 3, h.y, (h.p.apply 0).vector (.const 0) (h.p.apply 2)⟩, h.t, h.lon⟩

theorem slideR (h : Fee P τ φ w z) {a : A → K} (k : Light P w a) :
    Fee P τ φ w (fun x => (z x).slideR (a x)) :=
  ⟨⟨h.rad.add k,h.y,h.p⟩,h.t,h.lon⟩

end Fee
end Tor

namespace TS

/-- Set time and longitude to zero. -/
def mute (z : TS K) : TS K := (0,vec3 0 (z.2.1 1) (z.2.1 2),z.2.2)

theorem mute_add (z : TS K) : z.mute + slide z.1 (z.2.1 0) = z :=
  same (zero_add _) (zero_add _) (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)

theorem mute_eq (z : TS K) : z.mute = z + -slide z.1 (z.2.1 0) :=
  (eq_sub_of_add_eq z.mute_add).trans (sub_eq_add_neg _ _)

theorem Crown.mute {z : TS K} (h : z.Crown) : z.mute.Crown :=
  ⟨h.lat,h.west,h.unit,h.c_low⟩

end TS

theorem Booth.Thick.mute {b : Booth K} {e m j} {z}
    (h : b.Thick e m j z) : b.Thick e m j z.mute := by
  rw [TS.mute_eq]
  exact h.drift (TS.slide_drift ..).neg

namespace Tor

variable {A A' : Type} [Reps A A'] {P : Pad A}
  {τ φ w : ℝ} {z : A → TS K}

theorem Sightline.mute (h : Sightline P w z) : Light P w (fun x => (z x).mute) :=
  (Light.const 0).pair (((Light.const 0).vector h.rad h.y).pair h.p)

variable [ArcTheory] [ElemTheory]

namespace Fee

theorem rotor {j k : A → K}
    (h : Fee P τ φ w z) (g : Rates τ φ w) (c : ∀ x ∈ P.s, (z x).Crown)
    (hj : Light P w j) (hk : Light P φ k) :
    Fee P τ φ w (fun x => (z x).rotor (j x) (k x)) := by
  have d := h.mute
  have a := d.rotor (d.sky g.nonneg fun x hx => (c x hx).mute) hj (.const 0)
  have f := (a.fee g).add (.slide h.t h.lon)
  simp only [← (TS.slide_drift ..).rotor_add, TS.mute_add] at f
  simpa only [← TS.rotor_lon, zero_add] using f.add (.slide (.const 0) hk)

omit [ElemTheory] in
theorem west (h : Fee P τ φ w z) (g : Rates τ φ w)
    (c : ∀ x ∈ P.s, (z x).Well) :
    Fee P τ φ w (fun x => (z x).west) := by
  have a := h.mute.west g.nonneg (fun x hx =>
    ⟨(c x hx).crown.mute,(c x hx).r,(c x hx).pr⟩)
  exact ⟨⟨h.rad,h.y,a.snd.snd⟩,h.t,h.lon⟩

end Fee

namespace Sightline
open scoped KArith

variable {b : Booth K} {e : K} {s : ℝ}

theorem offset (h : Sightline P w z) (l : b.Look e s w)
    (c : ∀ x ∈ P.s, (z x).Well) :
    Light P w (fun x => b.offset (z x)) :=
  (l.light.comp (h.y.map fun _ hx => Fog.of_le (by karith [(c _ hx).crown.lat, TS.pi_bounds.2]))).sub
    ((h.sky l.openRate c).c.const_mul l.price)

end Sightline

namespace Fee
variable {b : Booth K} {e : K} {s : ℝ}

theorem east (h : Fee P τ φ w z) (l : b.Look e s w)
    (c : ∀ x ∈ P.s, (z x).Well) : Fee P τ φ w (fun x => b.east (z x)) :=
  h.slideR (h.offset l c)

theorem back (h : Fee P τ φ w z) (l : b.Look e s w)
    (c : ∀ x ∈ P.s, (z x).Well) : Fee P τ φ w (fun x => b.back (z x)) :=
  h.slideR (h.offset l c).neg

end Fee
end Tor

namespace Fringe

variable [ArcTheory]
variable {X X₀ B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B]
  [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀] {p : ℝ}

theorem diff_const_rate [Reps X X₀] [Prices X] [Arcs X]
    [AddCommGroup X] [Module K X] [Cart X]
    [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    {M : Mesh X} {f : X → B} (h : Fringe M.pad p f) (c : M.Cozy)
    {v : X} {q : ℝ} (k : ∀ x ∈ M.s, ∀ a : K, High q a → x + a • v ∈ M.hood x) :
    Fringe M.pad (p-q) (fun x => difZ f x v) := by
  have i (x) (hx : x ∈ M.s) (t) (ht : t ∈ delta) :
      x + t • mon (- -q) • v ∈ M.hood x := by
    rw [neg_neg, smul_smul]
    exact k x hx _ ((High.mul_price ht (Price.mon _)).mono (zero_add _).ge)
  refine diff_of_lines (fun t ht => ?_) (fun x hx => ?_)
  · obtain ⟨_,a⟩ := exists_price (t • mon (- -q) • v)
    exact h.comp (Pad.Map.id.move_add c (.const a) fun x hx => i x hx t ht)
  · exact h.arc (c.path hx (Arc.line ..) fun _ ht => i x hx _ ht)

variable {τ φ w : ℝ} {S : Set (TS K)} {f : TS K → B}

theorem tick (h : Fringe (sweep τ φ w S).pad p f) (c : (sweep τ φ w S).Cozy) :
    Fringe (sweep τ φ w S).pad (p-τ) (fun z => difZ f z TS.tick) := by
  refine h.diff_const_rate c (fun x _ a ha => ?_)
  change Narrow _ _ _ (_ - x)
  rw [add_sub_cancel_left]
  constructor <;> simp [TS.tick,ha,High.zero]

theorem lon (h : Fringe (sweep τ φ w S).pad p f) (c : (sweep τ φ w S).Cozy) :
    Fringe (sweep τ φ w S).pad (p-φ) (fun z => difZ f z TS.Z) := by
  refine h.diff_const_rate c (fun x _ a ha => ?_)
  change Narrow _ _ _ (_ - x)
  rw [add_sub_cancel_left]
  constructor <;> simp [TS.Z,TS.of,vec3,ha,High.zero]
  have e : (vec3 0 0 0 : KV 3) = 0 := funext (TS.three rfl rfl rfl)
  rw [e,smul_zero]; exact .zero

end Fringe

/-! ## Grouping working parameters -/

omit [Zoom] in
theorem Mesh.Cozy.around {X : Type} [Prices X] [Sub X] {N : Mesh X} (c : N.Cozy)
    {x} (hx : x ∈ N.s) : N.s ∈ nhdsZ x :=
  Filter.mem_of_superset (c.nhds hx) (c.sub hx)

theorem Fringe.link [ArcTheory] {N : Mesh (TS K)} {p f}
    (h : Fringe N.pad p f) (c : N.Cozy)
    {m : Motion} {k : K} (l : m.Law N.s k f)
    {z} (x : z ∈ N.s) (y : m.act z ∈ N.s) :
    m.Link k f f z :=
  l.link (c.around x) (c.around y) (h.holAt c x) (h.holAt c y)

namespace Tor

/-- Working parameters grouped to manipulate fields on a window. -/
structure Desk where
  b : Booth K
  e : K
  s : ℝ
  τ : ℝ
  φ : ℝ
  w : ℝ
  look : b.Look e s w
  rates : Rates τ φ w

namespace Desk

variable (D : Desk)

abbrev At := D.b.Thick D.e
abbrev Deep := D.b.Deep D.e
abbrev Hole := D.b.Hole D.e
abbrev Flat := D.b.Flat D.e
abbrev Long := D.b.Long D.e

abbrev grid (m j) := sweep D.τ D.φ D.w (Set.ofPred (D.At m j))
abbrev pool (m j) := (D.grid m j).pad
abbrev deep := D.pool false .short
abbrev hole := D.pool true .short
abbrev flat := D.pool false .wide
abbrev long := D.pool false .long

variable {m : Bool} {j : Booth.Span}

theorem fee : Fee (D.pool m j) D.τ D.φ D.w (fun z => z) := .id

theorem box {z} (h : z ∈ (D.pool m j).s) : z.Box := Booth.Thick.box D.look h

theorem crown {z} (h : z ∈ (D.pool m j).s) : z.Crown := Booth.Thick.crown h

theorem well : ∀ z ∈ (D.pool m j).s, z.Well :=
  fun _ h => (D.box h).well

theorem sky : Sky (D.pool m j) D.w (fun z => z) :=
  D.fee.sky D.rates.nonneg D.well

theorem r : Fringe (D.pool m j) D.s (fun z => z.2.1 1 - 3) :=
  (D.fee.rad.sub (.const 3)).fringe (fun _ h => Booth.Thick.price_r D.look h)

theorem p : Fringe (D.pool m j) D.s (fun z => z.2.2 1) :=
  (D.fee.p.apply 1).fringe (fun _ h => Booth.Thick.price_pr D.look h)

theorem normal : Fringe (D.pool m j) D.s (fun z => z-z.foot) :=
  (D.fee.sub D.fee.foot).coarse.fringe (fun _ h => Booth.Thick.price_foot D.look h)

theorem foot {k} : (D.pool m j).Map (D.pool false k) TS.foot :=
  D.fee.foot.map (fun _ h => Booth.Thick.lower h D.look.aperture k)

theorem short_flat : D.pool m .short ≤ D.flat :=
  Mesh.pad_mono (sweep_mono (fun _ h => Booth.Thick.flat D.look h))

theorem wide_long {n} : D.pool m .wide ≤ D.pool n .long :=
  Mesh.pad_mono (sweep_mono (fun _ h => Booth.Thick.longer D.look h n))

theorem deep_long : D.deep ≤ D.long :=
  D.short_flat.trans D.wide_long

theorem to_long : D.pool false j ≤ D.long := by
  cases j
  · exact D.deep_long
  · exact D.wide_long
  · exact le_rfl

variable [ArcTheory] [ElemTheory]

theorem cozy : (D.grid m j).Cozy :=
  D.look.sweep D.rates

theorem east : (D.pool true j).Map (D.pool false j) D.b.east :=
  (D.fee.east D.look D.well).map (fun _ => Booth.Thick.east)

theorem back : (D.pool false j).Map (D.pool true j) D.b.back :=
  (D.fee.back D.look D.well).map (fun _ => Booth.Thick.back)

theorem east_long : D.flat.Map D.long D.b.east :=
  D.east.mono_left D.wide_long

theorem I : Star (D.pool m j) D.w TS.I := D.sky.I
theorem c : Star (D.pool m j) D.w TS.c := D.sky.c

theorem invI : Star (D.pool m j) D.w (fun z => z.I⁻¹) :=
  D.I.inv D.rates.nonneg (fun _ h => (D.crown h).I_exact.low)

theorem offset : Fringe (D.pool m j) D.s D.b.offset :=
  (D.fee.offset D.look D.well).fringe (fun _ h =>
    (((Price.ofNat 2).mul D.look.val.price).mono (zero_add _).ge).of_abs_le
      ((D.look.offset_bound (D.crown h)).trans (le_abs_self _)))

theorem initialA : Fringe (D.pool m j) (D.s+D.s) D.b.initialA :=
  D.offset.mul D.p

end Desk
end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
