module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.BridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Address
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic

/-!
# Following the generators

The early CH has three stages. A `Ride` models one stage.
The markers there are parametrized by rays with a fixed
time interval. We're chasing limit specks backwards. We use
the fact that the stain is asymptotically supported on at
most **one** ray: it can't touch rays that lead to visible
destinations. `Ride.Safe` records this cleanliness away from
one bad angle; `Ride.Rolling`, that we've caught limit specks
along the ray at this angle.

Using `Stitch`, it's enough to have specks arriving at the
end on the **next** side of the seam. We can then keep going,
including across the next seam.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions

set_option genSizeOf false
set_option genInjectivity false

structure Ride (F : Film) where
  o : Objective F
  T : Set ℝ
  top : ℝ
  side : Set (V 4)
  gate : V 4 → ℝ
  ray : ℕ → V 3 → ℝ → V 4
  bad : V 3

namespace Ride
variable {F : Film} (r : Ride F)

/-- Geometry for a stage ending on a seam `gate = 0`. The interval
needn't be bounded below. -/
structure Sound : Prop where
  interval : r.T.OrdConnected
  last : IsGreatest r.T r.top
  unit : rad r.bad = 1
  bij (i) : BijOn (Function.uncurry (r.ray i)) ({m | rad m = 1} ×ˢ r.T) (r.o.mark i)
  cont : ContinuousOn (Function.uncurry (r.ray 0)) ({m | rad m = 1} ×ˢ r.T)
  causal {m} : rad m = 1 → (r.o.met 0).CausalOn (r.ray 0 m) r.T
  along {a u m t} :
    Tendsto a beam (𝓝 m) → Tendsto u beam (𝓝 t) → rad m = 1 → t ∈ r.T →
    (∀ᶠ i in beam, rad (a i) = 1 ∧ u i ∈ r.T) →
    Tendsto (fun i => r.ray i (a i) (u i)) beam (𝓝 (r.ray 0 m t))
  proper {j : ℕ → ℕ} {a : ℕ → V 3} {u : ℕ → ℝ} {p} :
    (∀ᶠ i in beam, rad (a i) = 1 ∧ u i ∈ r.T) →
    Tendsto (fun i => r.ray (j i) (a i) (u i)) beam (𝓝 p) →
    ∃ t ∈ r.T, Tendsto u beam (𝓝 t)
  end_val {m} : rad m = 1 → r.gate (r.ray 0 m r.top) = 0
  end_neg {m t} : rad m = 1 → t ∈ r.T → t < r.top → r.gate (r.ray 0 m t) < 0
  cap {m} : rad m = 1 → ∀ᶠ p in 𝓝 (r.ray 0 m r.top), p ∈ r.side ↔ r.gate p ≤ 0
  midst {m t} : rad m = 1 → t ∈ interior r.T → r.side ∈ 𝓝 (r.ray 0 m t)
  good {i p} : p ∈ r.o.mark i → r.o.Good r.side i p
  fits {p} : p ∈ r.o.mark 0 → r.o.Fits p r.side
  look {p} : p ∈ r.o.mark 0 → r.o.Converges p

/-- When also starting on a seam. -/
structure Launch (bot a : ℝ) : Prop where
  first : IsLeast r.T bot
  lt : bot < r.top
  val : r.ray 0 r.bad bot 0 = a
  base : ∀ᶠ p in 𝓝 (r.ray 0 r.bad bot), p ∈ r.side ↔ a ≤ p 0

def Safe : Prop :=
  ∀ U ∈ 𝓝 r.bad, ∀ᶠ i in beam, ∀ m, rad m = 1 → m ∉ U →
    ∀ t ∈ r.T, r.ray i m t ∈ r.o.clean i

def Rolling : Prop :=
  ∀ t ∈ r.T, t < r.top → r.ray 0 r.bad t ∈ trace r.o.speck

end Ride

namespace Objective
variable {F : Film} {o : Objective F} {x : V 4} {s t : Set (V 4)}

private lemma Good.side {i} (h : o.Good s i x) (eq : ∀ᶠ y in 𝓝 x, y ∈ s ↔ y ∈ t) :
    o.Good t i x where
  here := h.here
  side_mem := eq.self_of_nhds.mp h.side_mem
  maps := h.maps
  cd := h.cd
  det := h.det
  dense := h.dense
  nbd m := eventually_nhdsWithin_iff.mpr
    ((eq.and (eventually_nhdsWithin_iff.mp (h.nbd m))).mono fun _ ⟨e, n⟩ ht => n (e.mpr ht))

private lemma Focused.side (h : o.Focused x s) (eq : ∀ᶠ y in 𝓝 x, y ∈ s ↔ y ∈ t) :
    o.Focused x t :=
  { h with
    anchor := h.anchor.side eq
    fits := fun y hy m =>
      ((h.fits y hy m).and (hy.eventually eq.eventually_nhds)).mono
        fun _ z => z.1.side z.2 }

/-- For checking the density requirement: it's enough inside the arcs. -/
lemma dense_ends {I : Set ℝ} {p : ℝ → V 4} {i} (endpoints : I ⊆ closure (interior I))
    (ct : ContinuousOn p I)
    (inside : ∀ t ∈ interior I, p t ∈ closure (o.pre i)) :
    ∀ t ∈ I, p t ∈ closure (o.pre i) :=
  fun _ ht => isClosed_closure.closure_subset
    (((ct _ ht).mono interior_subset).mem_closure (endpoints ht) (fun _ m => inside _ m))

end Objective

namespace Ride
variable {F : Film} {r : Ride F} {m : V 3} {t : ℝ}

private lemma Sound.mark (h : r.Sound) (i : ℕ) (hm : rad m = 1) (ht : t ∈ r.T) :
    r.ray i m t ∈ r.o.mark i :=
  (h.bij i).mapsTo (mk_mem_prod hm ht)

/-! ## Visibility in stage limits -/

private lemma Safe.bad_tend (hs : r.Safe) {a : ℕ → V 3} {u : ℕ → ℝ}
    (m : ∀ᶠ i in beam, rad (a i) = 1 ∧ u i ∈ r.T)
    (stain : ∀ᶠ i in beam, r.ray i (a i) (u i) ∈ r.o.stain i) :
    Tendsto a beam (𝓝 r.bad) := by
  refine tendsto_def.mpr fun U hu => ?_
  filter_upwards [hs U hu, stain, m] with i clean st w using
    not_not.mp fun no => (clean _ w.1 no _ w.2).2 st.2

namespace Sound
variable (h : r.Sound)
include h

private lemma lift {p : V 4} {y : ℕ → V 4} (hy : Tendsto y beam (𝓝 p))
    (m : ∀ᶠ i in beam, y i ∈ r.o.mark i) :
    ∃ a : ℕ → V 3, ∃ u : ℕ → ℝ,
      (∀ᶠ i in beam, rad (a i) = 1 ∧ u i ∈ r.T) ∧
      (∀ᶠ i in beam, r.ray i (a i) (u i) = y i) ∧
      ∃ n, rad n = 1 ∧ Tendsto a beam (𝓝 n) ∧
        ∃ t ∈ r.T, r.ray 0 n t = p := by
  obtain ⟨z, hz⟩ := select (m.mono fun i w => (h.bij i).surjOn w)
  have zm : ∀ᶠ i in beam, rad (z i).1 = 1 ∧ (z i).2 ∈ r.T := hz.mono fun _ => And.left
  have eq : (fun i => r.ray i (z i).1 (z i).2) =ᶠ[beam] y := hz.mono fun _ => And.right
  have hzy := hy.congr' eq.symm
  obtain ⟨t, ht, ty⟩ := h.proper zm hzy
  obtain ⟨n, hn, ny⟩ := beam_limit (u := fun i => (z i).1) (isCompact_rad_eq 1)
    (zm.mono fun _ => And.left)
  exact ⟨fun i => (z i).1, fun i => (z i).2, zm, eq, n, hn, ny, t, ht,
    tendsto_nhds_unique (h.along ny ty hn ht zm) hzy⟩

private lemma clean (hs : r.Safe) (hm : rad m = 1) (ht : t ∈ r.T) :
    r.ray 0 m t ∈ trace r.o.clean := by
  have away {n} (hn : rad n = 1) (ne : n ≠ r.bad) :
      r.ray 0 n t ∈ trace r.o.clean :=
    ⟨fun i => r.ray i n t,
      h.along tendsto_const_nhds tendsto_const_nhds hn ht (.of_forall fun _ => ⟨hn, ht⟩),
      (hs {n}ᶜ (isOpen_compl_singleton.mem_nhds ne.symm)).mono
        fun _ k => k n hn (fun no => no rfl) t ht⟩
  by_cases ne : m ≠ r.bad
  · exact away hm ne
  obtain rfl := not_not.mp ne
  by_contra no
  have u := (isClosed_trace _).isOpen_compl.mem_nhds no
  have near := eventually_nhdsWithin_iff.mp ((h.cont _ (mk_mem_prod hm ht)).eventually u)
  obtain ⟨n, ⟨ne, hn⟩, out⟩ := ((frequently_angle hm).and_eventually
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually near)).exists
  exact out (mk_mem_prod hn ht) (away hn ne)

private lemma stain (hs : r.Safe) {p} (hp : p ∈ trace r.o.stain) :
    ∃ t ∈ r.T, r.ray 0 r.bad t = p := by
  obtain ⟨y, hy, m⟩ := hp
  obtain ⟨a, u, mem, eq, n, _, ny, reached⟩ := h.lift hy (m.mono fun _ => And.left)
  obtain rfl := tendsto_nhds_unique ny (hs.bad_tend mem ((m.and eq).mono
    fun _ ⟨w, e⟩ => e.symm ▸ w))
  exact reached

private lemma focus (hs : r.Safe) (hm : rad m = 1) (ht : t ∈ r.T) :
    r.o.Focused (r.ray 0 m t) r.side := by
  have p := h.mark 0 hm ht
  refine
    { fits := h.fits p
      center := ?_
      anchor := h.good p
      zero := p
      conv := h.look p
      clear := .of_forall fun _ w => ?_ }
  · obtain ⟨_, hy, clean⟩ := h.clean hs hm ht
    exact ⟨_, hy, clean.mono fun _ => And.left⟩
  · obtain ⟨_, hy, m⟩ := w
    obtain ⟨_, _, _, _, _, hn, _, _, hu, rfl⟩ := h.lift hy m
    exact h.clean hs hn hu

/-! ## Rolling back -/

/-- Properness of the chart of generators implies that stains near an anchor point
are nearby in time on the bad generator. -/
private lemma near (hs : r.Safe) (hm : rad m = 1) (ht : t ∈ r.T) {I : Set ℝ} (hi : I ∈ 𝓝 t) :
    ∀ᶠ p in 𝓝 (r.ray 0 m t), p ∈ trace r.o.stain →
      ∃ u ∈ r.T ∩ I, r.ray 0 r.bad u = p := by
  by_contra! freq
  let P (p) := ∃ u ∈ r.T, r.ray 0 r.bad u = p ∧ u ∉ I
  have f : ∃ᶠ p in 𝓝 (r.ray 0 m t), P p := by
    refine freq.mono ?_
    rintro p ⟨sp, no⟩
    obtain ⟨u, hu, rfl⟩ := h.stain hs sp
    exact ⟨u, hu, rfl, fun w => no u ⟨hu, w⟩ rfl⟩
  obtain ⟨y, hy, w⟩ := select_near (P := fun _ => P)
    (fun _ v => .of_forall fun _ => by
      obtain ⟨_, p, m⟩ := (f.and_eventually v).exists
      exact ⟨_, m, p⟩)
  obtain ⟨u, hu⟩ := select w
  have eq : (fun i => r.ray 0 r.bad (u i)) =ᶠ[beam] y := hu.mono fun _ z => z.2.1
  have hy' := hy.congr' eq.symm
  obtain ⟨s, hst, us⟩ := h.proper (hu.mono fun _ z => ⟨h.unit, z.1⟩) hy'
  have cu : Tendsto u beam (𝓝[r.T] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨us, hu.mono fun _ z => z.1⟩
  have same := tendsto_nhds_unique
    (((h.causal h.unit).continuousOn _ hst).tendsto.comp cu) hy'
  have pair : (r.bad, s) = (m, t) :=
    (h.bij 0).injOn (mk_mem_prod h.unit hst) (mk_mem_prod hm ht) same
  have st : s = t := congrArg Prod.snd pair
  obtain ⟨_, z, w⟩ := (hu.and (us.eventually (st.symm ▸ hi))).exists
  exact z.2.2 w

private lemma fw (ht : t ∈ r.T) {U : Set (V 4)} (v : U ∈ 𝓝 (r.ray 0 r.bad t)) :
    ∀ᶠ s in 𝓝 t, s ∈ r.T → t ≤ s →
      (r.o.met 0).Causal U (r.ray 0 r.bad t) (r.ray 0 r.bad s) := by
  have c := h.causal h.unit
  obtain ⟨_, u, tu, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp ((c.continuousOn _ ht).eventually v))
  filter_upwards [gt_mem_nhds tu.2] with s su
  intro hs ts
  have st := h.interval.out ht hs
  exact (c.mono st).causal ts fun _ hp =>
    sub ⟨tu.1.trans_le hp.1, hp.2.trans_lt su⟩ (st hp)

end Sound

lemma Launch.head {bot a : ℝ} (l : r.Launch bot a) (h : r.Sound)
    (hs : r.Safe) (hr : r.Rolling) :
    r.o.Head (r.ray 0 r.bad bot) a where
  base := l.val
  focus := (h.focus hs h.unit l.first.1).side l.base
  hit := hr _ l.first.1 l.lt
  forward U v := by
    filter_upwards [h.near hs h.unit l.first.1 (h.fw l.first.1 v)] with p near
    intro stain
    obtain ⟨s, ⟨st, fw⟩, rfl⟩ := near stain
    exact fw st (l.first.2 st)

private lemma sparse (h : r.Sound) (hs : r.Safe) (m : V 3) :
    ∀ᶠ p in 𝓝 (r.ray 0 m r.top), p ∈ trace r.o.stain →
      p ≠ r.ray 0 m r.top → r.gate p < 0 := by
  have avoid : ∀ᶠ p in 𝓝 (r.ray 0 m r.top), p = r.ray 0 r.bad r.top → p = r.ray 0 m r.top := by
    by_cases eq : r.ray 0 m r.top = r.ray 0 r.bad r.top
    · exact .of_forall fun _ e => e.trans eq.symm
    filter_upwards [isOpen_compl_singleton.mem_nhds eq] with p hp using fun e => (hp e).elim
  filter_upwards [avoid] with p e
  intro stain ne
  obtain ⟨t, ht, rfl⟩ := h.stain hs stain
  exact h.end_neg h.unit ht ((h.last.2 ht).lt_of_ne (by rintro rfl; exact ne (e rfl)))

variable [Lor.PathTheory] [Lor.PushAPI] [Barrier.LocalAPI]

/-- Roll back through the whole stage from specks caught
on the other side of the seam. -/
lemma Sound.roll {R : Objective F} {a : ℝ} {x : V 4}
    (h : r.Sound) (hv : F.Valid) (hs : r.Safe)
    (link : r.o.Link R r.gate a (r.ray 0 m r.top) x)
    (hm : rad m = 1) (head : R.Head x a) :
    r.Rolling := by
  intro b hb lt
  -- Step from the seam back to somewhere in the interval.
  have freq := link.back hv ((h.focus hs hm h.last.1).side (h.cap hm))
    head (sparse h hs m)
  obtain ⟨p, ⟨stain, sp, neg⟩, near⟩ := (freq.and_eventually
    (h.near hs hm h.last.1 (lt_mem_nhds lt))).exists
  obtain ⟨w, ⟨hw, bw⟩, rfl⟩ := near stain
  have wt : w < r.top :=
    (h.last.2 hw).lt_of_ne (by rintro rfl; exact neg.ne (h.end_val h.unit))
  -- Look for earliest specks.
  have sub := h.interval.out hb h.last.1
  let X := Icc b r.top ∩ r.ray 0 r.bad ⁻¹' trace r.o.speck
  have hk : IsCompact X :=
    isCompact_Icc.of_isClosed_subset
      (((h.causal h.unit).continuousOn.mono sub).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_trace _)) inter_subset_left
  have wx : w ∈ X := ⟨⟨bw.le, wt.le⟩, sp⟩
  obtain ⟨u, hu, min⟩ := hk.exists_isLeast ⟨w, wx⟩
  rcases hu.1.1.eq_or_lt with rfl | bu
  · exact hu.2
  -- Can't have an interior minimum: there wouldn't be room to splay.
  have mid : u ∈ interior r.T :=
    mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Icc_mem_nhds bu ((min wx).trans_lt wt)) sub)
  have ut := sub hu.1
  have f : r.o.Focused (r.ray 0 r.bad u) univ :=
    (h.focus hs h.unit ut).side
      (mem_of_superset (h.midst h.unit mid) fun _ v => iff_of_true v (mem_univ _))
  obtain ⟨U, uh, freq⟩ := f.splay hv hu.2
  have near := h.near hs h.unit ut
    (inter_mem (le_mem_nhds bu) (h.fw ut uh))
  obtain ⟨_, ⟨sp, stain, no⟩, here⟩ := (freq.and_eventually near).exists
  obtain ⟨v, ⟨vt, bv, fw⟩, rfl⟩ := here stain
  exact (no (fw vt (min ⟨⟨bv, h.last.2 vt⟩, sp⟩))).elim

end Ride

/-!
## The three stages

* `ferry`: through the pulse in P coordinates.
* `loft`: old future slab.
* `shaft`: the back of the chamber, E coordinates.

We ride them in this order, i.e. backwards in physical time.
Here we define the stages and set up common facts for
verifying their geometry.
-/

lemma Objective.converges_of_fixed {F : Film} {o : Objective F} {x : V 4} {s : Set (V 4)}
    (hv : F.Valid) (hg : o.Good s 0 x)
    (germ : ∀ i p, p ∈ o.cell i → (o.met 0).cone =ᶠ[𝓝 p] (o.met i).cone) :
    o.Converges x := by
  intro y hy hm
  obtain ⟨U, ux, hr⟩ := hg.regular hv
  have c := (Lor.goodOn_flat.mp hr.toGoodOn).2.continuousAt (hr.isOpen.mem_nhds ux)
  have t : Tracks (fun _ => o.met 0) y (o.met 0) x :=
    ⟨c.tendsto.comp hy, (hr.contDiffAt ux).tendsJet hy⟩
  exact t.congr (hm.mono fun _ => germ _ _) (.refl _ _)

namespace Bridge

open Pulse

/-! ### Finite stages with two bookends -/

def span (v : ℝ) (f : V 4 → ℝ) := {p | v ≤ p 0 ∧ f p ≤ 0}

/-- Order facts at a ray point. -/
structure Ends (v : ℝ) (f : V 4 → ℝ) (t : ℝ) (p : V 4) : Prop where
  here : p ∈ span v f
  bot : p 0 = v ↔ t = 0
  top : f p = 0 ↔ t = 1
  open_neg : f p < 0 → ∀ᶠ q in 𝓝 p, f q < 0

lemma dense01 : Icc (0:ℝ) 1 ⊆ closure (interior (Icc 0 1)) := by
  rw [interior_Icc, closure_Ioo zero_ne_one]

namespace Ends
variable {v t : ℝ} {f : V 4 → ℝ} {p : V 4}

lemma neg (h : Ends v f t p) (lt : t < 1) : f p < 0 :=
  h.here.2.lt_of_ne (fun e => lt.ne (h.top.mp e))

private lemma after (h : Ends v f t p) (pos : 0 < t) :
    ∀ᶠ q in 𝓝 p, v ≤ q 0 :=
  (continuous_apply _).continuousAt.eventually
    (le_mem_nhds (h.here.1.lt_of_ne (fun e => pos.ne' (h.bot.mp e.symm))))

lemma cap (h : Ends v f 1 p) :
    ∀ᶠ q in 𝓝 p, q ∈ span v f ↔ f q ≤ 0 :=
  (h.after one_pos).mono fun _ => and_iff_right

lemma base (h : Ends v f 0 p) :
    ∀ᶠ q in 𝓝 p, q ∈ span v f ↔ v ≤ q 0 :=
  (h.open_neg (h.neg zero_lt_one)).mono fun _ w => and_iff_left w.le

lemma midst (h : Ends v f t p) (mid : t ∈ interior (Icc 0 1)) :
    span v f ∈ 𝓝 p := by
  rw [interior_Icc] at mid
  exact (h.after mid.1).and ((h.open_neg (h.neg mid.2)).mono fun _ w => w.le)

end Ends

/-! ### Stages -/

variable (z : Bridge)

def ferry : Ride z.film where
  o :=
    { cell := fun i => (z.b i).earlyP ∩ Ferry.strip
      e := fun i => (z.u i).foot.pp }
  T := Icc 0 1
  top := 1
  side := span z.a.b.v (fun p => (z.b 0).toF p 0)
  gate p := (z.b 0).toF p 0
  ray i := (z.b i).ray
  bad := z.n

def loft : Ride z.film where
  o :=
    { cell := fun _ => z.a.b.late.K
      e := fun i => (z.u i).seat.future }
  T := Icc 0 1
  top := 1
  side := span 0 z.a.b.late.f
  gate := z.a.b.late.f
  ray _ := z.a.b.line z.a.f.G
  bad := (z.b 0).addr z.n

def shaft : Ride z.film where
  o :=
    { cell := fun _ => z.a.trim.ann
      e := fun i => (z.u i).rear }
  T := Iic 0
  top := 0
  side := {p | p 0 ≤ 0}
  gate p := p 0
  ray _ m t := z.a.c.h.cyl (t, m)
  bad := z.spot

lemma retained {S : Scene} {q : S.N} (h : q ∈ S.E ∩ S.W) : q ∈ S.R ↔ q ∈ S.E0 :=
  (and_iff_left h.2).trans (S.D_early h.1)

namespace OK
variable {z} (h : z.OK)
include h

/-! ## Safety via travel to the deck -/

open Setup.Input (zero01)

variable [Lor.PathTheory] [Lor.PushAPI] (lit : Lit z.deck z.n)
include lit

private lemma safe {r : Ride z.film} (s : r.Sound) (label : ℕ → V 3 → V 3)
    (onto : ∀ i, SurjOn (label i) Ferry.nr Ferry.nr)
    (tends : ∀ n, (∀ᶠ i in beam, rad (n i) = 1) → Tendsto n beam (𝓝 z.n) →
      Tendsto (fun i => label i (n i)) beam (𝓝 r.bad))
    (reach : ∀ i n, rad n = 1 → ∀ t ∈ r.T, (z.film.S i).h.Causal (z.u i).edge
      (r.o.e i (r.ray i (label i n) t)) ((z.deck i).edgeAt n)) :
    r.Safe := by
  intro U u
  obtain ⟨V, v, near⟩ := uniform (l := 𝓝 z.n) (P := fun i n => rad n = 1 → label i n ∈ U)
    (fun n hy => Ultrafilter.eventually_imp.mpr fun m => (tends n m hy).eventually u)
  filter_upwards [lit.safe, h.near.rare V v, near] with i ok win close
  intro m hm away t ht
  refine ⟨s.mark i hm ht, ?_⟩
  obtain ⟨n, hn, rfl⟩ := onto i hm
  rintro ⟨q, k, hit⟩
  have c := reach i n hn t ht
  rw [← (h.each i).incidence.eq_edge] at c
  exact ok n hn (win n hn (fun nv => away (close n nv hn)))
    ⟨q, k, (h.valid.retain i).outflow.pushUp.left hit (c.mono fun _ w => .inl w.1.2)⟩

lemma safety [Old.AddressAPI] (f : z.ferry.Sound) (l : z.loft.Sound) (s : z.shaft.Sound) :
    z.ferry.Safe ∧ z.loft.Safe ∧ z.shaft.Safe := by
  have ap (n) (m : ∀ᶠ i in beam, rad (n i) = 1) (t : Tendsto n beam (𝓝 z.n)) :
      Tendsto (fun i => (z.b i).addr (n i)) beam (𝓝 z.loft.bad) := by
    have rays := f.along t tendsto_const_nhds h.angle zero01 (m.mono fun _ w => ⟨w, zero01⟩)
    have b := (h.each 0).crossing h.angle
    have ct := (Old.cd_N (k := 1) b.hi.1.2.1).continuousAt.tendsto.comp rays
    rw [b.dir] at ct
    exact ct.congr' (m.mono fun i w => ((h.each i).crossing w).dir)
  refine ⟨h.safe lit f (fun _ => id) (fun _ => surjOn_id _) (fun _ _ => id)
      (fun i _ w _ => (h.each i).reachP w),
    h.safe lit l _ (fun i => (h.each i).foot.shape.addr_bij.surjOn) ap
      (fun i _ w _ => (h.each i).reachF w),
    h.safe lit s _ (fun i => (h.each i).onto_labels) ?_ (fun i _ w _ => (h.each i).reachE w)⟩
  intro n m t
  obtain ⟨c, p, b⟩ := (h.each 0).addr_iso.bounds
  have lip : LipschitzOnWith ⟨c, p.le⟩ z.a.foldAddr Ferry.nr :=
    .of_dist_le_mul fun _ u _ v => (b u v).1
  exact (lip.continuousOn _ l.unit).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ap n m t, m.mono fun i => (h.each i).ap_unit⟩)

end OK
end Bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
