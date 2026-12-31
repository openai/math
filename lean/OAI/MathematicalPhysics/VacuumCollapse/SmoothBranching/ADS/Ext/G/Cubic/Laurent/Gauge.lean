module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CubicLaurentThrough

/-!
# Gauge straightening

We develop a lemma for putting certain oscillatory metrics in a
convenient gauge.

In the first part of this file we set up an invariant for this,
on actual fields across all samples and packets. In the second part
(`Wind.straighten`), we gauge-fix by applying drives (vector fields with
regularity and support guarantees). Each step in a finite iteration uses
order calculus to improve the leading amplitude, and the wall grade
ensures we can harmlessly modify the generator to vanish at the wall.

## Ringing fields

An invariant for the gauge construction, and its calculus.
We work directly at samples and uniformly across packets for a fixed day.
`Rings φ m q c f` keeps track of:

* order m of the amplitude with respect to phase φ,
* wall grade q, with leading terms synchronized across twin packets
  (those that differ essentially just in wave number),
* price c, liftability and periodicity.

Includes division through the wall, and trimming (extending the wall
value, respecting the oscillation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith
open scoped FastAdd
section

open ZoomCalc

variable [Zoom]

open Set
open scoped Matrix

variable {d : Day}

abbrev Signal (d : Day) (A : Type) := Packet d → K → KV 4 → A

abbrev stage (d : Day) := d.booth.Ice d.ret
abbrev solo (d : Day) := Probe.Band.solo.space (stage d)

abbrev roster (d : Day) :=
  {u : Index | Eligible d u} ×ˢ d.now.dilations.set

/-- Test family for joint lift conditions. -/
structure Loop (d : Day) where
  pick : Index → Packet d
  index : ∀ u, Eligible d u → (pick u).idx = u
  lift : Probe.Triad.Lift d (roster d) (fun a => (pick a.1).r a.2)

section
variable {A A₀ : Type} [Reps A A₀]

def Loop.take (l : Loop d) (f : Signal d A) (a : (Index × K) × KV 4) :=
  f (l.pick a.1.1) a.1.2 a.2

def Tracks (f : Signal d A) :=
  ∀ l : Loop d, LiftsOn (l.take f) (roster d ×ˢ stage d)

variable [Prices A] [Arcs A] [SMul K A] [SMul KC A]

def Tie (φ : Signal d K) (q : ℤ) (f : Signal d A) : Prop :=
  ∀ p : Packet d, ∀ x, z x = 0 →
    ∃ g, ∀ p' : Packet d, p.Twins p' →
      Shows p'.S lensMesh.pad q (rebase p'.S x (φ p') (f p')) g

/-- A working invariant in the gauge construction:

* order m with given phase, in each packet (amplitude meromorphic);
* wall grade q; leading zoom shared between twin packets;
* actual price c; tiling and tracking (joint lift).
-/
structure Rings (φ : Signal d K) (m q : ℤ) (c : ℝ) (f : Signal d A) : Prop where
  sings (p : Packet d) : Sings p.S p.ice.pad m (φ p) (f p)
  tie : Tie φ q f
  track : Tracks f
  price {p : Packet d} {j x} : j ∈ p.S.set → x ∈ stage d → Price c (f p j x)
  tile {p : Packet d} {j} : j ∈ p.S.set → TilesOn d.booth.trueSpace (stage d) (f p j)

end

/-- Phase hypotheses e.g. for differentiation.

We use `Tempo` with twin principal to transport wall ties for
the rewinding operation (extending the modulated wall value). -/
structure Tone (φ : Signal d K) : Prop where
  tempo (p : Packet d) : ∃ θ, ∀ p', p.Twins p' → Tempo p'.S p'.ice.pad (φ p') θ
  track : Tracks φ
  price {p : Packet d} {j x} : j ∈ p.S.set → x ∈ stage d → Price (-1) (φ p j x)
  dprice {p : Packet d} {j x v} :
    j ∈ p.S.set → x ∈ stage d → Price 0 v → Price (-1) (difZ (φ p j) x v)
  tile {p : Packet d} {j} : j ∈ p.S.set → TilesOn d.booth.trueSpace (stage d) (φ p j)

variable {φ ψ : Signal d K} {m n q r : ℤ} {c c' : ℝ}

variable {p p' : Packet d} {j : K} {x : KV 4}

/-! ## Ancillary -/

theorem twin_self (p : Packet d) : p.Twins p := ⟨rfl,rfl,rfl,rfl⟩

section
open AxK
variable {v : KV 4}

theorem slide_space (h : Slides d.booth.trueSpace v) (x) :
    ksp (x+v) = ksp x := by
  funext i
  have e : v i.succ = 0 := by
    fin_cases i
    · exact (h 1).eq_zero
    · exact (h 2).eq_zero
    · exact (h 3).eq_zero
  exact (add_eq_left.mpr e)

theorem slide_srad (h : Slides d.booth.trueSpace v) (x) : srad (x+v) = srad x := by
  unfold srad; rw [slide_space h]

theorem slide_dr (h : Slides d.booth.trueSpace v) (x) : dr (x+v) = dr x := by
  unfold dr; rw [slide_srad h, slide_space h]

theorem slide_omega (h : Slides d.booth.trueSpace v) (x) : omega (x+v) = omega x :=
  congrArg K.cos (slide_srad h x)

theorem slide_z (h : Slides d.booth.trueSpace v) (x) : z (x+v) = z x :=
  congrArg (K.pi/2 - ·) (slide_srad h x)

theorem slide_wall (h : Slides d.booth.trueSpace v) (x) :
    atWall (x+v) = atWall x + v := by
  rw [atWall, setZ, slide_z h, slide_dr h, add_right_comm]
  rfl

theorem slide_mem (h : Slides d.booth.trueSpace v) (hx : x ∈ stage d) : x+v ∈ stage d := by
  simp only [stage, Ticks.Ice, Ticks.Lane, Yard, YardAt, mem_union, mem_ofPred_eq,
    slide_srad h, slide_z h]
  exact hx

end

theorem ice_of_wall (hx : z x = 0) : x ∈ stage d := yard_subset_ice (yard_wall hx)

theorem stage_anchor [SpoolTheory] : 0 ∈ z '' stage d :=
  image_mono yard_subset_ice (anchor_zero wallFee_pos)

theorem stage_near [SpoolTheory] (p : Packet d) (hx : x ∈ stage d) : stage d ∈ nhdsZ x :=
  let a := (p.ice_belt Packet.solo_mem).cozy
  Filter.mem_of_superset (a.nhds hx) (a.sub hx)

theorem tile_diff {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {u : KV 4 → A} [SpoolTheory] (p : Packet d)
    (h : TilesOn d.booth.trueSpace (stage d) u) (w : KV 4) :
    TilesOn d.booth.trueSpace (stage d) (fun x => difZ u x w) := by
  intro v hv x hx
  calc
    _ = difZ (fun y => u (y+v)) x w :=
      difZ_congr_line (Filter.Eventually.of_forall fun _ => congrArg _ (add_right_comm ..))
    _ = _ := difZ_congr (Filter.eventually_of_mem (stage_near p hx) (fun _ hy => h hv hy)) _

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] {f g : Signal d A}

abbrev box (d : Day) := (Pad.loose (roster d)).prod (solo d).pad

theorem Tracks.fringe [Catalyst.Theory] (h : Tracks f)
    (k : ∀ (p : Packet d) j, j ∈ p.S.set → Fringe p.ice.pad c (f p j)) (l : Loop d) :
    Fringe (box d) c (l.take f) where
  lift := h l
  price hx := (k _ _ hx.1.2).price hx.2
  arc {u} hu :=
    (((k _ _ (hu.maps zero_mem_delta).1.2).restrict
      (Mesh.pad_mono (Packet.solo_ice_le (l.pick (u 0).1.1)))).arc hu.snd).congr
      fun t ht => congrArg (fun b => l.take f (b, (u t).2)) (hu.plot.1 _ ht).symm

/-! ## Tone -/

namespace Tone

theorem zero : Tone (0 : Signal d K) where
  tempo _ := ⟨_, fun _ _ => .zero⟩
  track _ := .const _
  price _ _ := .zero
  dprice _ _ _ := by change Price _ (difZ (fun _ => 0) _ _); rw [difZ_const]; exact .zero
  tile _ _ _ _ _ := rfl

theorem order (h : Tone φ) (p) : Order p.S p.ice.pad (-2) (φ p) :=
  let ⟨_,h⟩ := h.tempo p
  (h p (twin_self p)).order

theorem fringe (h : Tone φ) (hj : j ∈ p.S.set) : Fringe p.ice.pad (-1) (φ p j) :=
  let ⟨_,k⟩ := (h.order p).fringe hj
  k.reprice fun _ => h.price hj

variable [Catalyst.Theory]

theorem joint (h : Tone φ) (l : Loop d) : Fringe (box d) (-1) (l.take φ) :=
  h.track.fringe (fun _ _ hj => h.fringe hj) l

variable [SpoolTheory]

theorem holAt (h : Tone φ) (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    HolAt (φ p j) x :=
  (h.fringe hj).holAt p.beltIce.cozy hx

theorem add [ArcTheory] (h : Tone φ) (k : Tone ψ) : Tone (φ+ψ) where
  tempo p :=
    let ⟨_,u⟩ := h.tempo p
    let ⟨_,v⟩ := k.tempo p
    ⟨_, fun _ e => (u _ e).add (v _ e)⟩
  track l := (h.track l).add (k.track l)
  price hj hx := (h.price hj hx).add (k.price hj hx)
  dprice hj hx hv := by
    simp only [Pi.add_def]
    rw [(h.holAt hj hx).difZ_add (k.holAt hj hx)]
    exact (h.dprice hj hx hv).add (k.dprice hj hx hv)
  tile hj _ ht _ hx := congrArg₂ (· + ·) (h.tile hj ht hx) (k.tile hj ht hx)

theorem neg [ArcTheory] (h : Tone φ) : Tone (-φ) where
  tempo p :=
    let ⟨_,u⟩ := h.tempo p
    ⟨_, fun _ e => (u _ e).neg⟩
  track l := (h.track l).neg
  price hj hx := (h.price hj hx).neg
  dprice hj hx hv := by
    simp only [Pi.neg_def]
    rw [(h.holAt hj hx).difZ_neg]
    exact (h.dprice hj hx hv).neg
  tile hj _ ht _ hx := congrArg Neg.neg (h.tile hj ht hx)

end Tone

/-! ## Rings -/

namespace Rings

section
variable [SMul K A] [SMul KC A]

theorem congr [Catalyst.Theory] [SpoolTheory] (h : Rings φ m q c f)
    (e : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x ∈ stage d, f p j x = g p j x) :
    Rings φ m q c g where
  sings p := (h.sings p).congr (e p)
  tie p x hx :=
    let ⟨_,u⟩ := h.tie p x hx
    ⟨_, fun p' k => (u p' k).congr_left fun _ hj _ hξ => congrArg _
      (e p' _ hj _ (p'.wideIce.zoom_mem (ice_of_wall hx) hj hξ))⟩
  track l := (h.track l).congr fun _ ha => e _ _ ha.1.2 _ ha.2
  price hj hx := (e _ _ hj _ hx) ▸ h.price hj hx
  tile hj _ ht _ hx := by rw [← e _ _ hj _ (slide_mem ht hx), h.tile hj ht hx, e _ _ hj _ hx]

theorem tune (h : Rings φ m q c f) (e : φ = ψ) : Rings ψ m q c f := e ▸ h

theorem upgrade (h : Rings φ m q c f)
    (s : ∀ p, Sings p.S p.ice.pad n (φ p) (f p)) : Rings φ n q c f :=
  { h with sings := s }

end

/-! Components -/

section
variable [SMul K A] [SMul KC A]
variable {ι κ : Type} {v : Signal d (ι → A)} {w : Signal d (Matrix ι κ A)}

theorem apply (h : Rings φ m q c v) (i) :
    Rings φ m q c (fun p j x => v p j x i) where
  sings p := (h.sings p).apply i
  tie p x hx :=
    let ⟨_,u⟩ := h.tie p x hx
    ⟨_, fun _ k => (u _ k).apply i⟩
  track l := (h.track l).apply i
  price hj hx := (h.price hj hx).apply i
  tile hj _ ht _ hx := congrFun (h.tile hj ht hx) i

theorem pi [Finite ι] (h : ∀ i, Rings φ m q c (fun p j x => v p j x i)) :
    Rings φ m q c v where
  sings p := .pi fun i => (h i).sings p
  tie p x hx := by
    choose g u using fun i => (h i).tie p x hx
    exact ⟨fun y i => g i y, fun _ k => .pi fun i => u i _ k⟩
  track l := .pi fun i => (h i).track l
  price hj hx := price_pi_iff.mpr fun i => (h i).price hj hx
  tile hj _ ht _ hx := funext fun i => (h i).tile hj ht hx

theorem entry (h : Rings φ m q c w) (i k) :
    Rings φ m q c (fun p j x => w p j x i k) :=
  (apply (A := κ → A) (v := w) h i).apply k

theorem matrix [Finite ι] [Finite κ] (h : ∀ i k, Rings φ m q c (fun p j x => w p j x i k)) :
    Rings φ m q c w :=
  pi (A := κ → A) (v := w) fun i => .pi fun k => h i k

end

/-! Additive structure -/

variable [AddCommGroup A] [Module K A] [Cart A] [Module KC A]

theorem zero : Rings φ m q c (fun _ _ _ => (0:A)) where
  sings _ := .zero
  tie _ _ _ := ⟨_, fun _ _ => Shows.zero.congr_left fun _ _ _ _ => (smul_zero _).symm⟩
  track _ := .const _
  price _ _ := .zero
  tile _ _ _ _ _ := rfl

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem mono (h : Rings φ m q c f) (a : n ≤ m) (b : r ≤ q) (e : c' ≤ c) :
    Rings φ n r c' f where
  sings p := (h.sings p).mono a
  tie p x hx := by
    obtain ⟨g,u⟩ := h.tie p x hx
    rcases b.eq_or_lt with rfl | b
    · exact ⟨_,u⟩
    · exact ⟨_, fun _ k => (u _ k).order.lower b⟩
  track := h.track
  price hj hx := (h.price hj hx).mono e
  tile hj := h.tile hj

theorem add (h : Rings φ m q c f) (k : Rings φ m q c g) :
    Rings φ m q c (fun p j x => f p j x + g p j x) where
  sings p := (h.sings p).add (k.sings p)
  tie p x hx :=
    let ⟨_,u⟩ := h.tie p x hx
    let ⟨_,v⟩ := k.tie p x hx
    ⟨_, fun _ e => ((u _ e).add (v _ e)).congr_left fun _ _ _ _ => (smul_add _ _ _).symm⟩
  track l := (h.track l).add (k.track l)
  price hj hx := (h.price hj hx).add (k.price hj hx)
  tile hj _ ht _ hx := congrArg₂ (· + ·) (h.tile hj ht hx) (k.tile hj ht hx)

theorem neg (h : Rings φ m q c f) :
    Rings φ m q c (fun p j x => -f p j x) where
  sings p := (h.sings p).neg
  tie p x hx :=
    let ⟨_,u⟩ := h.tie p x hx
    ⟨_, fun _ e => (u _ e).neg.congr_left fun _ _ _ _ => (smul_neg _ _).symm⟩
  track l := (h.track l).neg
  price hj hx := (h.price hj hx).neg
  tile hj _ ht _ hx := congrArg Neg.neg (h.tile hj ht hx)

theorem sub (h : Rings φ m q c f) (k : Rings φ m q c g) :
    Rings φ m q c (fun p j x => f p j x - g p j x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {v : Packet d → K → KV 4 → ι → A}
    (h : ∀ i ∈ s, Rings φ m q c (fun p j x => v p j x i)) :
    Rings φ m q c (fun p j x => ∑ i ∈ s, v p j x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ a => h _ (Finset.mem_insert_of_mem a))

section
variable [Catalyst.Theory] [SpoolTheory]

omit [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem fixed {b : KV 4 → A}
    (a : ∀ p : Packet d, Fringe p.ice.pad c b)
    (k : TilesOn d.booth.trueSpace (stage d) b) :
    Rings (d := d) 0 0 0 c (fun _ _ x => b x) where
  sings p := Sings.zero_phase.mpr (.fixed (a p))
  tie _ x hx :=
    ⟨_, fun p _ =>
      ((Shows.fixed (a p)).on_lens p.wideIce (ice_of_wall hx)).congr_left
        fun _ _ _ _ => by simp only [rebase, Pi.zero_apply, neg_zero,
          KC.wave_zero, one_smul]⟩
  track l :=
    (a (l.pick 0)).lift.comp LiftsOn.id.snd (fun _ h => h.2)
  price {p} _ _ _ hx := (a p).price hx
  tile _ := k

theorem const {b : A} (a : Price c b) : Rings 0 0 0 c (fun _ : Packet d => fun _ _ => b) :=
  fixed (fun _ => .const a) (fun _ _ _ _ => rfl)

end

omit [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem plain_order (h : Rings 0 m q c f) (p) : Order p.S p.ice.pad m (f p) :=
  Sings.zero_phase.mp (h.sings p)

theorem fringe (h : Rings 0 m q c f) (hj : j ∈ p.S.set) : Fringe p.ice.pad c (f p j) :=
  let ⟨_,u⟩ := (h.plain_order p).fringe hj
  u.reprice fun _ => h.price hj

theorem joint [Catalyst.Theory] (h : Rings 0 m q c f) (l : Loop d) :
    Fringe (box d) c (l.take f) :=
  h.track.fringe (fun _ _ hj => h.fringe hj) l

def zoomAt (p : Packet d) (x : KV 4) (f : Signal d A) (j : K) (ξ : KV 4) :=
  f p j (zoom p.S x j ξ)

omit [Prices A] [Arcs A] [Module K A] [Cart A] in
theorem base_zero (p : Packet d) (x : KV 4) :
    rebase p.S x 0 (f p) = zoomAt p x f := by
  funext j ξ
  rw [rebase, Pi.zero_apply, Pi.zero_apply, neg_zero, KC.wave_zero, one_smul]
  rfl

omit [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem tie_zero : Tie 0 q f ↔
    ∀ (p : Packet d) x, z x = 0 → ∃ h, ∀ p', p.Twins p' →
      Shows p'.S lensMesh.pad q (zoomAt p' x f) h := by
  simp only [Tie, Pi.zero_apply, base_zero]

variable [PriceSMul KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]

variable [SMul ℂ A₀] [RepsSMul KC ℂ A A₀]

theorem smul {u : Signal d KC}
    (h : Rings φ m q c u) (k : Rings ψ n r c' f) :
    Rings (φ+ψ) (m+n) (q+r) (c+c') (fun p j x => u p j x • f p j x) where
  sings p := (h.sings p).smul (k.sings p)
  tie p x hx := by
    obtain ⟨_,a⟩ := h.tie p x hx
    obtain ⟨_,b⟩ := k.tie p x hx
    refine ⟨_, fun _ e => ((a _ e).smul (b _ e)).congr_left fun _ _ _ _ => ?_⟩
    simp only [rebase, Pi.add_apply, neg_add, KC.wave_add, smul_smul, smul_eq_mul]
    rw [mul_right_comm]
  track l := (h.track l).smul (k.track l)
  price hj hx := (h.price hj hx).smul (k.price hj hx)
  tile hj _ ht _ hx := congrArg₂ (· • ·) (h.tile hj ht hx) (k.tile hj ht hx)

theorem mul {u v : Signal d KC} (h : Rings φ m q c u) (k : Rings ψ n r c' v) :
    Rings (φ+ψ) (m+n) (q+r) (c+c') (fun p j x => u p j x * v p j x) :=
  h.smul k

section
variable {ι κ ν : Type} [Fintype κ]
variable {u : Signal d (Matrix ι κ KC)} {v : Signal d (κ → KC)}
variable {w : Signal d (Matrix κ ν KC)}

theorem dot {w : Signal d (κ → KC)}
    (h : Rings φ m q c v) (k : Rings ψ n r c' w) :
    Rings (φ+ψ) (m+n) (q+r) (c+c') (fun p j x => v p j x ⬝ᵥ w p j x) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

variable [Finite ι]

theorem mulVec (h : Rings φ m q c u) (k : Rings ψ n r c' v) :
    Rings (φ+ψ) (m+n) (q+r) (c+c') (fun p j x => u p j x *ᵥ v p j x) :=
  .pi fun _ => .sum fun _ _ => (h.entry _ _).mul (k.apply _)

theorem matMul [Finite ν] (h : Rings φ m q c u) (k : Rings ψ n r c' w) :
    Rings (φ+ψ) (m+n) (q+r) (c+c') (fun p j x => u p j x * w p j x) :=
  .matrix fun _ _ => .sum fun _ _ => (h.entry _ _).mul (k.entry _ _)

end

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

/-! ## Modulation -/

theorem wave (t : Tone φ) : Rings φ 0 0 0 (fun p j x => KC.wave (φ p j x)) where
  sings _ := .wave _
  tie p x hx := by
    obtain ⟨_,u⟩ := t.tempo p
    refine ⟨_, fun p' k => ((u p' k).wave_lens p'.wideIce (ice_of_wall hx)).congr_left
      fun _ _ _ _ => ?_⟩
    rw [rebase, smul_eq_mul, ← KC.wave_add, sub_eq_neg_add]
  track l := (t.track l).wave
  price _ _ := .wave _
  tile hj _ ht _ hx := congrArg _ (t.tile hj ht hx)

theorem modulate (h : Rings 0 m q c f) (t : Tone φ) :
    Rings φ m q c (fun p j x => KC.wave (φ p j x) • f p j x) := by
  simpa only [add_zero, zero_add] using (wave t).smul h

theorem amplitude (h : Rings φ m q c f) (t : Tone φ) :
    Rings 0 m q c (fun p => amp (φ p) (f p)) := by
  simpa only [neg_add_cancel, zero_add] using! (wave t.neg).smul h

/-! ## Differentiation -/

variable {v : KV 4}

omit [SMul ℂ A₀] [RepsSMul KC ℂ A A₀] [PriceSMul KC A] in
theorem holAt (h : Rings φ m q c f) (t : Tone φ) (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    HolAt (f p j) x :=
  (h.sings p).holAt p.beltIce.cozy (t.order p) hj hx

omit [Catalyst.Theory] [ArcTheory] [ElemTheory] in
theorem loop_cozy (l : Loop d) : (solo d).Cozy :=
  ((l.pick 0).ice_belt Packet.solo_mem).cozy

theorem diff (h : Rings φ m q c f) (t : Tone φ) (hv : Price 0 v) :
    Rings φ (m-2) (q-2) (c-1) (fun p j x => difZ (f p j) x v) := by
  let u (p) := amp (φ p) (f p)
  have a : Rings 0 m q c u := h.amplitude t
  let i := KC.I * (2 * K.pi : KC)
  have eq (p : Packet d) j (hj : j ∈ p.S.set) x (hx : x ∈ stage d) :
      KC.wave (φ p j x) • ((i * difZ (φ p j) x v) • u p j x + difZ (u p j) x v)
        = difZ (f p j) x v := by
    unfold u i
    rw [← (h.sings p).diff_eq p.beltIce.cozy (t.order p) hj hx v, smul_smul,
      ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]
  constructor
  · intro p; exact (h.sings p).diff p.beltIce.cozy (t.order p) _
  · intro p x hx
    obtain ⟨_,k⟩ := h.tie p x hx
    exact ⟨_, fun _ e => (k _ e).rebase_diff_lower v⟩
  · intro l
    have lc := loop_cozy l
    have d := (t.joint l).diff_right lc hv
    have b := ((LiftsOn.const i).mul d.lift.ofK).smul (a.track l)
    exact ((t.track l).wave.smul (b.add ((a.joint l).diff_right lc hv).lift)).congr
      fun _ hx => eq _ _ hx.1.2 _ hx.2
  · intro p j x hj hx
    rw [← eq p j hj x hx]
    rw [← zero_add (c-1)]
    apply (Price.wave _).smul
    apply Price.add
    · exact (((Price.I.mul ((Price.ofNat 2).mul Price.pi_const.ofK)).mul
        (t.dprice hj hx hv).ofK).smul (a.price hj hx)).mono (le_of_eq (by ring))
    · exact (((a.fringe hj).diff p.beltIce.cozy hv).price hx).mono
        (sub_le_sub_left (show wallFee ≤ 1 by unfold wallFee; rarith) _)
  · intro p _ hj
    exact tile_diff p (h.tile hj) _

end Rings

/-! ## Division across the wall -/

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

omit [ArcTheory] [ElemTheory] in
theorem Packet.wall_stage (p : Packet d) (hx : x ∈ stage d) : z (atWall x) = 0 :=
  p.beltIce.z_set hx stage_anchor

theorem Packet.zoom_omega (p : Packet d) (hx : z x = 0) :
    Shows p.S lensMesh.pad 2 (fun j ξ => omega (zoom p.S x j ξ)) (difZ omega x) :=
  ((Shows.fixed p.beltIce.fringe_omega).lens_sub p.wideIce (ice_of_wall hx)).congr_left
    fun _ _ _ _ => by rw [omega_eq x, hx, K.sin_zero, sub_zero]

open AxK in
private def recover (x : KV 4) (g : KV 4 → A) (ξ : KV 4) : A := by
  classical
  exact if difZ omega x ξ = 0 then difZ g ξ (-dr x)
    else (difZ omega x ξ)⁻¹ • g ξ

open AxK in
private theorem recover_value (hx : z x = 0) {u : K → KV 4 → A} {h g : KV 4 → A}
    (a : Shows p.S lensMesh.pad q u h)
    (b : Shows p.S lensMesh.pad (2+q) (fun j ξ => omega (zoom p.S x j ξ) • u j ξ) g)
    {ξ : KV 4} (hξ : ξ ∈ lensMesh.s) :
    h ξ = recover x g ξ := by
  have eq : EqOn (fun η => difZ omega x η • h η) g lensMesh.s :=
    ((p.zoom_omega hx).smul a).unique b
  unfold recover
  split
  · rename_i e
    have hx' := ice_of_wall (d := d) hx
    have hh := p.beltIce.fringe_omega.holAt p.wideIce.cozy hx'
    have dw : HasDifZ (difZ omega x) ξ (-dr x) 1 := by
      refine (HasDifZ.id (x := difZ omega x ξ) (v := 1)).congr_line
        (Filter.Eventually.of_forall fun t => ?_)
      rw [hh.difZ_dir_add, hh.difZ_dir_smul, (p.beltIce.hasDifZ_omega_rad hx').difZ,
        hx, K.cos_zero]
    have k := ((dw.smul ((a.holAt lensCozy hξ).hasDifZ _)).congr (g := g)
      (Filter.eventually_of_mem (lensCozy.nhds hξ) (fun _ h => eq (lensCozy.sub hξ h)))).difZ
    rw [k, e, one_smul, zero_smul, add_zero]
  · rename_i e
    rw [← eq hξ, inv_smul_smul₀ e]

private theorem Order.uncover (hx : z x = 0) {u : K → KV 4 → A} {g : KV 4 → A}
    (a : Order p.S lensMesh.pad m u)
    (b : Shows p.S lensMesh.pad q (fun j ξ => omega (zoom p.S x j ξ) • u j ξ) g) :
    Shows p.S lensMesh.pad (q-2) u (recover x g) := by
  have c : Order p.S lensMesh.pad (q-2) u := by
    refine a.raise_to fun i _ hi _ h _ hξ => ?_
    rw [recover_value hx h (b.order.lower (by omega)) hξ]
    simp only [recover, smul_zero, difZ_const, ite_self]
  obtain ⟨_,h⟩ := c
  exact h.congr_right (fun _ => recover_value hx h (by rw [show 2+(q-2)=q by omega]; exact b))

section
variable [IntegrationTheory] [GenericTheory]

theorem Order.through {u : K → KV 4 → A} (h : Order p.S p.ice.pad m u) :
    Order p.S p.ice.pad m (fun j => throughOmega (u j)) := by
  obtain ⟨_,_,v,e,_⟩ := h
  have c := p.beltIce.cozy
  refine Extends.order (F := fun t => throughOmega (v t)) ⟨
    e.fringe.throughOmega_right p.beltIce wallFee_pos stage_anchor, ?_⟩
  intro j hj x hx
  have k := e.fix (p.S.mem hj)
  obtain ⟨_,l⟩ := e.order.fringe hj
  refine p.beltIce.cancel_omega wallFee_pos hx
    ((l.throughOmega p.beltIce wallFee_pos stage_anchor).holAt c hx)
    ((HolAt.const _).smul ((k.throughOmega p.beltIce wallFee_pos stage_anchor).holAt c hx))
    (Filter.eventually_of_mem (stage_near p hx) fun y hy => ?_)
  rw [l.omega_smul_through p.beltIce wallFee_pos stage_anchor hy,
    smul_comm, k.omega_smul_through p.beltIce wallFee_pos stage_anchor hy,
    e.sample hj hy, e.sample hj (p.beltIce.setZ_mem hy stage_anchor), smul_sub]

variable [Module KC A]

namespace Rings

theorem through_plain (h : Rings 0 m q c f)
    (w : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x, z x = 0 → f p j x = 0) :
    ∃ g, Rings 0 m (q-2) (c-wallFee) g ∧
      ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x ∈ stage d, f p j x = omega x • g p j x := by
  let g p j := throughOmega (f p j)
  have a (p : Packet d) : Order p.S p.ice.pad m (g p) := (h.plain_order p).through
  have eq (p : Packet d) j (hj : j ∈ p.S.set) x (hx : x ∈ stage d) :
      f p j x = omega x • g p j x := by
    rw [(h.fringe hj).omega_smul_through p.beltIce wallFee_pos stage_anchor hx,
      w p j hj _ (p.wall_stage hx), sub_zero]
  refine ⟨g, ?_, eq⟩
  constructor
  · exact fun p => Sings.zero_phase.mpr (a p)
  · refine tie_zero.mpr fun p x hx => ?_
    obtain ⟨_,t⟩ := tie_zero.mp h.tie p x hx
    exact ⟨_, fun p' k =>
      ((a p').on_lens p'.wideIce (ice_of_wall hx)).uncover hx
        ((t _ k).congr_left fun _ hj _ hξ =>
          eq _ _ hj _ (p'.wideIce.zoom_mem (ice_of_wall hx) hj hξ))⟩
  · intro l
    exact ((h.joint l).throughOmega_right ((l.pick 0).ice_belt Packet.solo_mem)
      wallFee_pos stage_anchor).lift
  · intro p _ _ hj hx
    exact ((h.fringe hj).throughOmega p.beltIce wallFee_pos stage_anchor).price hx
  · intro p j hj v hv x hx
    have hxv := slide_mem hv hx
    by_cases b : z x = 0
    · unfold g
      rw [throughOmega_wall p.beltIce hxv ((slide_z hv x).trans b),
        throughOmega_wall p.beltIce hx b, slide_dr hv]
      exact tile_diff p (h.tile hj) _ hv hx
    · apply smul_right_injective _ (p.beltIce.omega_ne wallFee_pos hx b)
      dsimp only
      rw [← eq _ _ hj _ hx, ← slide_omega hv x, ← eq _ _ hj _ hxv, h.tile hj hv hx]

variable [PriceSMul KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
variable [SMul ℂ A₀] [RepsSMul KC ℂ A A₀]

theorem through (h : Rings φ m q c f) (t : Tone φ)
    (w : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x, z x = 0 → f p j x = 0) :
    ∃ g, Rings φ m (q-2) (c-wallFee) g ∧
      ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x ∈ stage d, f p j x = omega x • g p j x := by
  obtain ⟨g,k,e⟩ := (h.amplitude t).through_plain (fun _ _ hj _ hx => by
    rw [amp, w _ _ hj _ hx, smul_zero])
  refine ⟨_, k.modulate t, fun _ _ hj _ hx => ?_⟩
  rw [smul_comm, ← e _ _ hj _ hx, wave_amp]

end Rings
end

/-! ## Wall value and its extension -/

variable [Module KC A]

def wallTrace (f : Signal d A) : Signal d A :=
  fun p j x => f p j (atWall x)

namespace Rings

omit [ElemTheory] in
theorem trace_plain (h : Rings 0 m q c f) :
    Rings 0 q q c (wallTrace f) := by
  have point (p : Packet d) (x) (hx : z x = 0) :
      ∃ a, ∀ p', p.Twins p' → PointShows p'.S q (fun j => f p' j x) a := by
    obtain ⟨_,k⟩ := tie_zero.mp h.tie p x hx
    have h0 : 0 ∈ lensMesh.s := mem_disc_self
    exact ⟨_, fun _ e => ((k _ e).point h0).congr_left fun _ _ _ _ => by
      simp only [zoomAt, zoom_zero]⟩
  have ord (p : Packet d) : Order p.S p.ice.pad q (wallTrace f p) :=
    ((h.plain_order p).comp (p.beltIce.map_setZ stage_anchor)).of_point fun _ hx =>
      let ⟨_,k⟩ := point p _ (p.wall_stage hx)
      (k p (twin_self p)).order
  constructor
  · exact fun p => Sings.zero_phase.mpr (ord p)
  · refine tie_zero.mpr fun p x hx => ?_
    obtain ⟨a,k⟩ := point p x hx
    refine ⟨fun _ => a, fun p' e => ?_⟩
    obtain ⟨g,hg⟩ := ord p'
    have hy := ice_of_wall (d := d) hx
    have eq := (hg.point hy).unique ((k p' e).congr_left fun _ _ _ _ => by
      simp only [wallTrace, wall_fixed hx]) (mem_univ ())
    exact (hg.on_lens p'.wideIce hy).congr_right fun _ _ => eq
  · intro l
    have b := (l.pick 0).ice_belt Packet.solo_mem
    exact ((h.joint l).comp (.pair .left ((b.map_setZ stage_anchor).comp .right))).lift
  · intro p _ _ hj hx
    exact h.price hj (ice_of_wall (p.wall_stage hx))
  · intro p _ hj _ hv _ hx
    rw [wallTrace, wallTrace, slide_wall hv, h.tile hj hv (ice_of_wall (p.wall_stage hx))]

theorem curtain :
    Rings (d := d) 0 0 0 0 (fun _ _ x => (yardCurtain x : KC)) :=
  fixed (fun p => (hem_yardCurtain p.rate_mem).toFringe.ofK) (by
    intro _ hv _ _
    unfold yardCurtain
    simp only [slide_z hv])

end Rings

/-- Extend the value of the amplitude at the wall, and remodulate. -/
def trim (φ : Signal d K) (f : Signal d A) : Signal d A :=
  fun p j x => (yardCurtain x : KC) • KC.wave (φ p j x) • amp (φ p) (f p) j (atWall x)

omit [Prices A] [Arcs A] [Module K A] [Cart A] [Catalyst.Theory] [SpoolTheory]
  [ArcTheory] [ElemTheory] in
theorem trim_wall (hx : z x = 0) : trim φ f p j x = f p j x := by
  have k := foam_mono (by norm_num : (1/4 : K) ≤ 2) (foam_wall hx)
  rw [trim, yardCurtain_one k, wall_fixed hx, wave_amp, KC.ofK_one, one_smul]

variable [PriceSMul KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
variable [SMul ℂ A₀] [RepsSMul KC ℂ A A₀]

theorem Rings.trim (h : Rings φ m q c f) (t : Tone φ) :
    Rings φ q q c (trim φ f) := by
  simpa only [zero_add] using! curtain.smul ((h.amplitude t).trace_plain.modulate t)

/-! ## Scaling -/

omit [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory] in
theorem Rings.monomial (q : ℤ) :
    Rings (d := d) 0 q q (q*(1/2)) (fun p j _ => ((p.S.a j ^ q : K) : KC)) where
  sings _ := Sings.zero_phase.mpr (Order.monomial q).ofK
  tie := tie_zero.mpr fun _ _ _ => ⟨_, fun _ _ => (Shows.monomial q).ofK⟩
  price {p} _ _ hj _ := (p.S.zpow_price hj q).price.ofK
  track l := (((l.pick 0).S.zpow_lift q).comp LiftsOn.id.fst.snd (fun _ h => h.1.2)).ofK
  tile _ _ _ _ _ := rfl

omit [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory] in
theorem Rings.sq :
    Rings (d := d) 0 2 2 1 (fun p j _ => ((p.S.a j ^ 2 : K) : KC)) := by
  simpa [zpow_ofNat] using monomial (d := d) 2

omit [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory] in
theorem Rings.scale (h : Rings φ m q c f) :
    Rings φ (m+2) (q+2) (c+1) (fun p j x => p.S.a j ^ 2 • f p j x) := by
  have eq (a : K) (x : A) : (a : KC) • x = a • x := IsScalarTower.algebraMap_smul _ _ _
  simpa only [zero_add, eq, add_comm (2:ℤ), add_comm (1:ℝ)] using sq.smul h

theorem Rings.omega :
    Rings (d := d) 0 0 2 0 (fun _ _ x => (omega x : KC)) :=
  { fixed (d := d) (fun p => p.beltIce.fringe_omega.ofK)
      (fun _ hv _ _ => congrArg _ (slide_omega hv _)) with
    tie := tie_zero.mpr fun _ _ hx => ⟨_, fun p _ => (p.zoom_omega hx).ofK⟩ }

end

/-!
# Straightening lemma

The action of a drive on the metric, then tapping (contracting against
the given T). The straightening lemma lets us use that to shift away
unwanted terms of strictly lower order than the wall grade. It assumes
a natural symbol condition; we also give an algebraic lemma for obtaining
this from non-characteristicity.

* `Mask`, `Kept`: support.
* `Drives`: regularity for the generator; `Drives.act`, `Drives.shift`
* Computation of principal action (`kick`), leading order.
* `Wind`: the symbol condition
* `Wind.improve`, `Wind.straighten`
* `kick_uncurl`
-/

open ZoomCalc

variable [Zoom]

open WAction
open scoped Matrix

open Filter

abbrev Mask (d : Day) := Packet d → KV 4 → Prop

def Kept {A : Type} [Zero A] {d : Day} (M : Mask d) (f : Signal d A) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃j x⦄, j ∈ p.S.set → x ∈ stage d → ¬ M p x → f p j x = 0

def Quiet {d : Day} (M : Mask d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃x⦄, x ∈ stage d → ¬ M p x → ∀ᶠ y in nhdsZ x, ¬ M p y

def Plumb {d : Day} (M : Mask d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃x⦄, x ∈ Yard → M p (atWall x) → M p x

abbrev Note := Col 4 KC
abbrev Form := Sq 4 KC

def sheet (d : Day) : KV 4 → Form := Tint.wash d.g
def fork (d : Day) : KV 4 → Note := Tint.wash d.booth.T

structure Drive (d : Day) where
  X : Signal d Note
  a : Signal d KC

variable {d : Day}

def Drive.act (D : Drive d) (h : Signal d Form) : Signal d Form :=
  fun p j => wLie .ric (D.X p j) (D.a p j) (h p j)

def Drive.shift (D : Drive d) := D.act fun _ _ => sheet d

def tap (h : Signal d Form) : Signal d Note :=
  fun p j x => h p j x *ᵥ fork d x

def Drive.poke (D : Drive d) (r : Signal d Note) :=
  r + tap D.shift

structure Drives (M : Mask d) (φ : Signal d K) (m q : ℤ) (c : ℝ)
    (D : Drive d) : Prop where
  quiet : Quiet M
  tone : Tone φ
  x : Rings φ (m+2) (q+2) (c+1) D.X
  a : Rings φ (m+2) q c D.a
  keeps : Kept M D.X
  eqn {p : Packet d} {j y} : j ∈ p.S.set → y ∈ stage d →
    D.X p j y ⬝ᵥ dz KC omega y = omega y • D.a p j y

variable {M : Mask d} {φ ψ : Signal d K} {m n q q' : ℤ} {c c' : ℝ} {D E : Drive d}
variable {p : Packet d} {j : K} {x : KV 4}

namespace Kept

section
variable {A : Type} {f g : Signal d A}

theorem mono [Zero A] (h : Kept M f) {N : Mask d} (e : ∀ p x, M p x → N p x) :
    Kept N f :=
  fun _ _ _ hj hx k => h hj hx (mt (e _ _) k)

theorem zero [Zero A] : Kept M (0 : Signal d A) := fun _ _ _ _ _ _ => rfl

theorem germ [Zero A] [SpoolTheory] (h : Kept M f) (a : Quiet M)
    (hj : j ∈ p.S.set) (hx : x ∈ stage d) (k : ¬ M p x) :
    f p j =ᶠ[nhdsZ x] 0 :=
  (show ∀ᶠ y in nhdsZ x, y ∈ stage d from stage_near p hx).mp
    ((a hx k).mono fun _ ky hy => h hj hy ky)

theorem add [AddZeroClass A] (h : Kept M f) (k : Kept M g) :
    Kept M (f + g) := by
  intro _ _ _ hj hx a
  simp only [Pi.add_apply, h hj hx a, k hj hx a, add_zero]

theorem trim [AddCommGroup A] [Module KC A] [SpoolTheory] [ArcTheory] [ElemTheory]
    (h : Kept M f) (a : Plumb M) (φ) : Kept M (trim φ f) := by
  intro p j x hj hx k
  unfold Laurent.trim
  by_cases e : x ∈ Yard
  · rw [amp, h hj (ice_of_wall (wall_land e)) (mt (a e) k)]
    simp only [smul_zero]
  · rw [(hem_yardCurtain Packet.solo_mem).vanish hx e, KC.ofK_zero, zero_smul]

end

theorem tap {h : Signal d Form} (a : Kept M h) : Kept M (tap h) := by
  intro _ _ _ hj hx k
  rw [Laurent.tap, a hj hx k, Matrix.zero_mulVec]

end Kept

/-! ## Constant objects -/

theorem price_axis (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) :=
  price_pi_iff.mpr fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne h]; exact .zero

theorem Packet.fringe_sheet [Catalyst.Theory] (p : Packet d) :
    Fringe p.ice.pad 0 (sheet d) :=
  p.fringe_g.via_wash

theorem Packet.fringe_fork [Catalyst.Theory] (p : Packet d) :
    Fringe p.ice.pad 0 (fork d) :=
  p.fringe_T.via_wash

theorem Rings.ofPacket {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [SMul K A] [SMul KC A]
    {f : Signal d A} (h : Packet d → Rings φ m q c f) :
    Rings φ m q c f where
  sings p := (h p).sings p
  tie p := (h p).tie p
  price {p} := (h p).price
  track l := (h (l.pick 0)).track l
  tile {p} := (h p).tile

section
variable [Catalyst.Theory] [SpoolTheory]

theorem rings_sheet : Rings (d := d) 0 0 0 0 (fun _ _ => sheet d) :=
  Rings.ofPacket fun p => Rings.fixed Packet.fringe_sheet fun _ hv x _ =>
    congrArg Tint.wash (p.sound.ground.stored.tile (d.booth.space_true.trans hv) x)

theorem rings_fork : Rings (d := d) 0 0 0 0 (fun _ _ => fork d) :=
  Rings.ofPacket fun p => Rings.fixed Packet.fringe_fork fun _ hv x _ =>
    congrArg Tint.wash (p.sound.ground.T.tile (d.booth.space_true.trans hv) x)

theorem Rings.tap {h : Signal d Form} (a : Rings φ m q c h) : Rings φ m q c (tap h) := by
  simpa only [add_zero] using! a.mulVec rings_fork

theorem rings_dz [ArcTheory] [ElemTheory] :
    Rings (d := d) 0 0 0 (0-wallFee) (fun _ _ => dz KC omega) := by
  refine .pi fun i => .ofPacket (fun p => .fixed (fun p =>
    p.beltIce.fringe_omega.ofK.diff p.beltIce.cozy (price_axis i)) ?_)
  exact tile_diff (u := fun x => (omega x : KC)) p
    (fun _ hv _ _ => congrArg (fun a : K => (a : KC)) (slide_omega hv _)) _

end

/-! ## Acting by Lie derivatives -/

theorem wLie_eq (X : KV 4 → Note) (a : KV 4 → KC) (h : KV 4 → Form) (x i k) :
    wLie .ric X a h x i k =
      (∑ l, (X x l * Cal.D l (fun y => h y i k) x
        + Cal.D i (fun y => X y l) x * h x l k
        + Cal.D k (fun y => X y l) x * h x i l))
      - 2 * a x * h x i k := rfl

theorem Drive.act_ik (D : Drive d) (h : Signal d Form) (i k) :
    (fun p j x => D.act h p j x i k) = fun p j x =>
      (∑ l, (D.X p j x l * Cal.D l (fun y => h p j y i k) x
        + Cal.D i (fun y => D.X p j y l) x * h p j x l k
        + Cal.D k (fun y => D.X p j y l) x * h p j x i l))
      - 2 * D.a p j x * h p j x i k := rfl

theorem wLie_zero_left {X : KV 4 → Note} {a : KV 4 → KC}
    (hx : X =ᶠ[nhdsZ x] 0) (ha : a x = 0) (h) :
    wLie .ric X a h x = 0 := by
  have hd i k : Cal.D i (fun y => X y k) x = 0 :=
    (difZ_congr (g := fun _ => 0) (hx.mono fun _ hy => congrFun hy k) _).trans
      (difZ_const ..)
  obtain ⟨_,hx⟩ := hx
  have e : X x = 0 := hx mem_disc_self
  ext i k : 1
  simp only [wLie_eq, e, ha, hd, Pi.zero_apply, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero, sub_zero, Matrix.zero_apply]

theorem wLie_add_left [ArcTheory] {X Y : KV 4 → Note} (a b h)
    (hx : HolAt X x) (hy : HolAt Y x) :
    wLie .ric (X+Y) (a+b) h x = wLie .ric X a h x + wLie .ric Y b h x := by
  have hd i k : Cal.D i (fun y => (X+Y) y k) x =
      Cal.D i (fun y => X y k) x + Cal.D i (fun y => Y y k) x :=
    (hx.apply k).difZ_add (hy.apply k) _
  ext i k : 1
  rw [Matrix.add_apply]
  simp only [wLie_eq, hd]
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  abel

/-! ## Operations on drives -/

instance : Add (Drive d) := ⟨fun D E => ⟨D.X+E.X,D.a+E.a⟩⟩
instance : Zero (Drive d) := ⟨⟨0,0⟩⟩

namespace Drives

theorem zero (k : Quiet M) (t : Tone φ) : Drives M φ m q c 0 :=
  ⟨k,t,Rings.zero,Rings.zero,.zero, fun _ _ => (zero_dotProduct _).trans (smul_zero _).symm⟩

theorem add (b : Drives M φ m q c D) (e : Drives M φ m q c E) :
    Drives M φ m q c (D+E) := by
  refine ⟨b.quiet,b.tone,b.x.add e.x,b.a.add e.a,b.keeps.add e.keeps, fun hj hx => ?_⟩
  exact (add_dotProduct ..).trans
    ((congrArg₂ (· + ·) (b.eqn hj hx) (e.eqn hj hx)).trans (smul_add ..).symm)

theorem lower (b : Drives M φ m q c D) (k : n ≤ m) : Drives M φ n q c D :=
  { b with x := b.x.mono (by omega) le_rfl le_rfl, a := b.a.mono (by omega) le_rfl le_rfl }

variable [ArcTheory] [ElemTheory] [SpoolTheory] [Catalyst.Theory]

theorem act_add (b : Drives M φ m q c D) (e : Drives M φ m q c E)
    (hj : j ∈ p.S.set) (hx : x ∈ stage d) (h) :
    (D+E).act h p j x = D.act h p j x + E.act h p j x :=
  wLie_add_left _ _ _ (b.x.holAt b.tone hj hx) (e.x.holAt e.tone hj hx)

theorem keeps_a (b : Drives M φ m q c D) : Kept M D.a := by
  intro p j x hj hx k
  refine p.beltIce.cancel_omega wallFee_pos hx (b.a.holAt b.tone hj hx)
    (HolAt.const 0) (((b.keeps.germ b.quiet hj hx k).and (stage_near p hx)).mono ?_)
  rintro y ⟨e,hy⟩
  rw [← b.eqn hj hy, e, Pi.zero_apply, zero_dotProduct, smul_zero]

theorem keeps_act (b : Drives M φ m q c D) (h) : Kept M (D.act h) :=
  fun _ _ _ hj hx k =>
    wLie_zero_left (b.keeps.germ b.quiet hj hx k) (b.keeps_a hj hx k) _

theorem keeps_shift (b : Drives M φ m q c D) : Kept M D.shift := b.keeps_act _

theorem act (b : Drives M φ m q c D) {h : Signal d Form}
    (s : Rings ψ n q' c' h) (t : Tone ψ) :
    Rings (φ+ψ) (m+n) (q+q') (c+c') (D.act h) := by
  have dx (l i) : Rings φ m q c (fun p j => Cal.D i (fun y => D.X p j y l)) := by
    simpa only [add_sub_cancel_right] using!
      (b.x.apply l).diff b.tone (price_axis i)
  have da : Rings φ m q c (fun p j x => 2 * D.a p j x) := by
    simpa only [zero_add] using
      (Rings.const (Price.ofNat 2)).mul (b.a.mono (n := m) (by omega) le_rfl le_rfl)
  refine .matrix fun i k => ?_
  rw [D.act_ik]
  refine Rings.sub (.sum fun l _ => ?_) (da.mul (s.entry i k))
  refine Rings.add (.add ?_ ((dx _ _).mul (s.entry _ _))) ((dx _ _).mul (s.entry _ _))
  exact ((b.x.apply l).mul ((s.entry _ _).diff t (price_axis l))).mono
    (by omega) (by omega) (le_of_eq (by ring))

theorem shift (b : Drives M φ m q c D) : Rings φ m q c D.shift := by
  simpa only [add_zero] using! b.act rings_sheet .zero

/-- A generator can be completed to a drive if it vanishes at the wall. -/
theorem of_x [IntegrationTheory] [GenericTheory] (k : Quiet M) (t : Tone φ)
    {X : Signal d Note} (h : Rings φ (m+2) (q+2) (c+1) X) (w : Kept M X)
    (wall : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ y, z y = 0 → X p j y = 0) :
    ∃ D, Drives M φ m q c D ∧ D.X = X := by
  have r := h.dot rings_dz
  rw [add_zero, add_zero, add_zero] at r
  obtain ⟨a,s,e⟩ := r.through t (fun _ _ hj _ hy => by rw [wall _ _ hj _ hy, zero_dotProduct])
  have hc : c ≤ c+1 + (0-wallFee) - wallFee := by
    have b : wallFee ≤ 1/2 := by unfold wallFee; rarith
    linarith only [b]
  exact ⟨⟨X,a⟩, ⟨k,t,h,s.mono le_rfl (by omega) hc,w,fun hj hx => e _ _ hj _ hx⟩, rfl⟩

end Drives

/-! ## Leading action of a drive -/

def beat (θ : KV 4 → K) (x : KV 4) : Note :=
  fun i => KC.I * (2 * K.pi : KC) * Cal.D i θ x

def kick (g : Form) (b v : Note) : Form :=
  Matrix.of fun i k => ∑ l, (b i * v l * g l k + b k * v l * g i l)

section

-- For succinctness in taking the principal part.

private def Lead (p : Packet d) (φ : Signal d K) (m : ℤ) (f : K → KV 4 → KC)
    (v : KV 4 → KC) :=
  Shows p.S p.ice.pad m (amp (φ p) f) v

variable {f g : K → KV 4 → KC} {u v : KV 4 → KC}

private theorem Lead.add (h : Lead p φ m f u) (k : Lead p φ m g v) :
    Lead p φ m (fun j x => f j x + g j x) (fun x => u x + v x) :=
  (Shows.add h k).congr_left fun _ _ _ _ => (smul_add ..).symm

private theorem Lead.minus (h : Lead p φ m f u) (k : Lead p φ m g (fun _ => 0)) :
    Lead p φ m (fun j x => f j x - g j x) u :=
  (Shows.sub h k).congr (fun _ _ _ _ => (smul_sub ..).symm) (fun _ _ => sub_zero _)

private theorem Lead.plus (h : Lead p φ m f (fun _ => 0)) (k : Lead p φ m g v) :
    Lead p φ m (fun j x => f j x + g j x) v := by
  simpa only [zero_add] using h.add k

private theorem Lead.mul (h : Lead p φ m f u) (k : Fringe p.ice.pad c v) :
    Lead p φ m (fun j x => f j x * v x) (fun x => u x * v x) :=
  ((add_zero m) ▸ Shows.mul h (Shows.fixed k) :
    Shows _ _ m (fun j x => amp (φ p) f j x * v x) _).congr_left
    fun _ _ _ _ => mul_assoc _ _ _

private theorem Lead.null_mul (h : Lead p φ m f (fun _ => 0)) (k : Fringe p.ice.pad c v) :
    Lead p φ m (fun j x => f j x * v x) (fun _ => 0) := by
  simpa only [zero_mul] using h.mul k

private theorem Lead.twice (h : Lead p φ m f (fun _ => 0)) :
    Lead p φ m (fun j x => 2 * f j x) (fun _ => 0) := by
  simpa only [two_mul, add_zero] using h.add h

private theorem Lead.sum {F : K → KV 4 → Note} {V : KV 4 → Note}
    (h : ∀ i, Lead p φ m (fun j x => F j x i) (fun x => V x i)) :
    Lead p φ m (fun j x => ∑ i, F j x i) (fun x => ∑ i, V x i) :=
  (Shows.sum (G := amp (φ p) F) (fun i _ => h i)).congr_left
    fun _ _ _ _ => by simp only [amp, Finset.smul_sum, Pi.smul_apply]

end

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem Drives.leading (b : Drives M φ m q c D) {θ : KV 4 → K} {v : KV 4 → Note}
    (t : Shows p.S p.ice.pad (-2) (φ p) θ)
    (h : Shows p.S p.ice.pad (m+2) (amp (φ p) (D.X p)) v) :
    Shows p.S p.ice.pad m (amp (φ p) (D.shift p)) (fun x => kick (sheet d x) (beat θ x) (v x)) := by
  have dx i l : Lead p φ m (fun j => Cal.D i (fun y => D.X p j y l))
      (fun x => beat θ x i * v x l) := by
    have a : Shows _ _ _ (amp (φ p) (fun j x => D.X p j x l)) _ := h.apply l
    have z := a.amp_diff p.beltIce.cozy t (Pi.single i 1)
    rw [add_sub_cancel_right] at z
    exact z
  have xx l : Lead p φ m (fun j x => D.X p j x l) (fun _ => 0) :=
    (h.apply l).order.lower (by omega)
  have aa : Lead p φ m (D.a p) (fun _ => 0) :=
    (b.a.sings p).order.lower (by omega)
  have g := p.fringe_sheet
  refine Shows.matrix fun i k => ?_
  change Lead p φ m (fun j x => wLie .ric _ _ _ x i k)
    (fun x => ∑ l, (beat θ x i * v x l * sheet d x l k + beat θ x k * v x l * sheet d x i l))
  simp only [wLie_eq]
  exact Lead.minus
    (.sum fun l => (((xx l).null_mul ((g.entry _ _).diff p.beltIce.cozy (price_axis l))).plus
      ((dx _ l).mul (g.entry _ _))).add ((dx _ l).mul (g.entry _ _)))
    (aa.twice.null_mul (g.entry _ _))

/-! ## Straightening -/

/-- Symbol condition for straightening.
On the active set M the principal action has a negative right inverse.
The inverse matrices have a regular extension, independent of dilation. -/
structure Wind (M : Mask d) (φ : Signal d K) : Prop where
  tone : Tone φ
  quiet : Quiet M
  plumb : Plumb M
  inverse : ∃ W : Packet d → KV 4 → Form,
    Rings 0 0 0 0 (fun p _ => W p) ∧
    ∀ p, ∃ θ, Shows p.S p.ice.pad (-2) (φ p) θ ∧
      ∀ x ∈ stage d, M p x → ∀ u,
        kick (sheet d x) (beat θ x) (W p x *ᵥ u) *ᵥ fork d x = -u

variable {r : Signal d Note}

namespace Wind

private theorem lift_poke (b : Drives M φ m q c D) {θ : KV 4 → K} {u v : KV 4 → Note}
    (t : Shows p.S p.ice.pad (-2) (φ p) θ)
    (h : Shows p.S p.ice.pad m (amp (φ p) (r p)) u)
    (k : Shows p.S p.ice.pad (m+2) (amp (φ p) (D.X p)) v)
    (eq : ∀ x ∈ stage d, kick (sheet d x) (beat θ x) (v x) *ᵥ fork d x = -u x) :
    Sings p.S p.ice.pad (m+1) (φ p) (D.poke r p) := by
  have j := (b.leading t k).mulVec (Shows.fixed p.fringe_fork)
  rw [add_zero] at j
  refine Order.congr ((h.add j).raise (fun x hx => by rw [eq x hx, add_neg_cancel]))
    (fun _ _ _ _ => ?_)
  simp only [amp, Drive.poke, tap, Pi.add_apply, smul_add, Matrix.smul_mulVec]

variable [IntegrationTheory] [GenericTheory]

/-- Raise the order of r at least once. -/
theorem improve (w : Wind M φ) (h : Rings φ m q c r) (k : Kept M r) (mq : m < q) :
    ∃ D, Drives M φ m q c D ∧ Rings φ (m+1) q c (D.poke r) := by
  obtain ⟨W,e,ok⟩ := w.inverse
  have h0 := h.trim w.tone
  -- Subtract the trimmed field to arrange vanishing at the wall
  -- without changing the leading amplitudes.
  let X (p : Packet d) (j : K) (x : KV 4) :=
    p.S.a j ^ 2 • W p x *ᵥ (r p j x - trim φ r p j x)
  have hX : Rings φ (m+2) (q+2) (c+1) X := by
    have g := e.mulVec (h.sub (h0.mono mq.le le_rfl le_rfl))
    simp only [zero_add] at g
    exact g.scale
  have kX : Kept M X := by
    intro p j x hj hx a
    unfold X
    rw [k hj hx a, k.trim w.plumb _ hj hx a, sub_zero, Matrix.mulVec_zero, smul_zero]
  obtain ⟨D,b,DX⟩ := Drives.of_x w.quiet w.tone hX kX (fun _ _ _ _ hx => by
    unfold X
    rw [trim_wall hx, sub_self, Matrix.mulVec_zero, smul_zero])
  refine ⟨D,b,(h.add b.shift.tap).upgrade fun p => ?_⟩
  obtain ⟨θ,t,inv⟩ := ok p
  obtain ⟨u,g⟩ := h.sings p
  refine lift_poke (v := fun x => W p x *ᵥ u x) b t g ?_ ?_
  · rw [DX, add_comm m]
    have d := g.sub ((h0.sings p).order.lower mq)
    simp only [sub_zero] at d
    have a := (Shows.fixed (e.fringe (p := p) p.slot.dilation)).mulVec d
    rw [zero_add] at a
    refine (a.scale 2).congr_left fun _ _ _ _ => ?_
    rw [amp, amp, amp, ← smul_sub, Matrix.mulVec_smul, zpow_ofNat, smul_comm]
  · intro x hx
    by_cases a : M p x
    · exact inv x hx a _
    · have eu := g.vanish hx (fun _ hj => by rw [amp, k hj hx a, smul_zero])
      have z (b G) : kick G b 0 = 0 := by ext i l : 1; simp [kick]
      rw [eu, Matrix.mulVec_zero, z, Matrix.zero_mulVec, neg_zero]

/-- Straightening lemma. By a drive one can make r (typically `tap h`
for a ringing two-tensor h) of order at least the wall grade. -/
theorem straighten (w : Wind M φ) (h : Rings φ m q c r) (k : Kept M r) :
    ∃ D, Drives M φ m q c D ∧ Rings φ q q c (D.poke r) := by
  have base : ∃ D, Drives M φ m q c D ∧ Rings φ m q c (D.poke r) :=
    let b := Drives.zero (m := m) (q := q) (c := c) w.quiet w.tone
    ⟨_, b, h.add b.shift.tap⟩
  have step (i : ℤ) (lo : m ≤ i) (hi : i ≤ q) :
      ∃ D, Drives M φ m q c D ∧ Rings φ i q c (D.poke r) := by
    induction i, lo using Int.leInduction with
    | base => exact base
    | succ i lo ih =>
      obtain ⟨D,b,g⟩ := ih (by omega)
      obtain ⟨E,e,u⟩ := w.improve g (k.add b.keeps_shift.tap) (by omega)
      refine ⟨_, b.add (e.lower lo), u.congr fun _ _ hj _ hx => ?_⟩
      simp only [Drive.poke, tap, Drive.shift, Pi.add_apply]
      rw [b.act_add (e.lower lo) hj hx, Matrix.add_mulVec, add_assoc]
  rcases le_total m q with lo | hi
  · exact step q lo le_rfl
  · obtain ⟨D,b,g⟩ := base
    exact ⟨D,b,g.mono hi le_rfl le_rfl⟩

end Wind

/-! ## Symbol condition via a noncharacteristic covector -/

section
omit [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

open Matrix

/-- Inverting the symbol, given the inverse metric g' and the
reciprocal a of the longitudinal frequency. -/
def uncurl (g' : Form) (T b : Note) (a : KC) : Form :=
  g' * ((-a) • (1 - ((2:KC)⁻¹ * a) • vecMulVec b T))

variable {g g' : Form} {T b : Note} {a : KC}

theorem kick_eq (s : g.IsSymm) (b v) :
    kick g b v = vecMulVec b (g *ᵥ v) + vecMulVec (g *ᵥ v) b := by
  ext i k : 1
  simp only [kick, of_apply, Matrix.add_apply, vecMulVec_apply, mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [s.apply k l]
  ring

private theorem vv (b u v : Note) :
    vecMulVec b u *ᵥ v = (u ⬝ᵥ v) • b := by
  rw [vecMulVec_mulVec]
  funext i; exact mul_comm _ _

theorem kick_uncurl (s : g.IsSymm) (gi : g * g' = 1) (ab : a * (b ⬝ᵥ T) = 1) (u) :
    kick g b (uncurl g' T b a *ᵥ u) *ᵥ T = -u := by
  rw [kick_eq s, add_mulVec, vv, vv, mulVec_mulVec, uncurl, ← mul_assoc, gi, one_mul,
    smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, vv,
    smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm T u]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (a * (u ⬝ᵥ T) * b i - u i) * ab

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
