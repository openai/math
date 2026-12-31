module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
Harvesting boundary data and joining the slabs.

# Reading boundary data

From a volume on an unfolded slab, we take the wall reading.
Rotor laws give TT to precision; early quiet makes this approximately
realizable by potential, via the shuttle.

Conversely, for realizing a global joined potential we will set
sail from its stress. This uses Markable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealLinear

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open Filter
variable {d : Day} {l : Lace} {s : Set (KV 4)} {x : KV 4}
  {p q r ℓ : ℝ} {f g k : Field4}

theorem Sheet.framed (h : Sheet d) : d.seed.drum.Framed :=
  have e : ExactPrice 0 d.seed.rate :=
    ⟨h.good.frugal.data 4, by zprice +sign [h.good.ticks.rate_mem.1]⟩
  ⟨e.ne_zero, e.price, e.inv.price.mono neg_zero.ge, h.good.frugal.data 5⟩

theorem Sheet.beat (h : Sheet d) {a : K} (ha : Slides d.booth.period a) :
    Silk.Beat d.seed.drum a := by
  obtain ⟨i, hi, rfl⟩ := ha
  rw [Silk.Beat, mul_left_comm, mul_div_assoc]
  exact hi.mul h.good.ticks.spin_int

/-! ## Jet facts -/

variable [Tools]

open Cal EE.Spot WAction

theorem jet_same (hf : HolAt f x) (e : f =ᶠ[nhdsZ x] g) : jet f x = jet g x := by
  have n := niceM_zoom.mpr hf
  rw [jet, jet, hood_self e, dm_congr n e, ddm_congr n e]

theorem jet_plus (hf : HolAt f x) (hg : HolAt g x) :
    jet (f+g) x = jet f x + jet g x := by
  have n := niceM_zoom.mpr hf
  have m := niceM_zoom.mpr hg
  rw [jet, show dm (f+g) x = _ from dm_add n m,
    show ddm (f+g) x = _ from ddm_add n m]
  rfl

theorem Brim.via_iso (h : Brim l s) (le : l.c ≤ r) :
    Brim (iso r) s where
  fit := cord_fit ⟨(h.fit.r0.trans h.fit.rc).trans le, le_rfl⟩
  exact := h.exact
  cl _ _ hx n := h.cl hx (Lace.disc_near n.high (h.fit.rc.trans le) le)

theorem Brim.fr_jet (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p-l.c-l.c) (jet f) :=
  have c0 := h.fit.r0.trans h.fit.rc
  (hf.mono (show p-l.c-l.c ≤ p by rlinear [c0])).pair
    (((h.fr_dm hf).mono (sub_le_self _ c0)).pair (h.fr_ddm hf))

theorem Brim.jet_zero (h : Brim l s) (hf : Fringe (l.pad s) p f)
    (hx : x ∈ s) (hz : z x = 0) :
    jet (coat 3 f) x = 0 := by
  refine zero_of_price fun q => ?_
  let c := max l.c (q-p)
  have b := (h.via_iso (le_max_left l.c (q-p))).pocket (le_refl c)
  have f₁ := hf.restrict (iso_lace (h.fit.rc.trans (le_max_left l.c (q-p)))
    (le_max_left ..) (show s ∩ SlabFG.pocket c ⊆ s from inter_subset_left))

  exact ((b.fr_jet (fr_coat' (b.fr_z.reprice (q := c) (fun _ y => y.2)) f₁ 3)).price
    ⟨hx, slot_pocket (wall_slot c hz)⟩).mono (by change _ ≤ _ - c - c; push_cast; dsimp [c]; rlinear)

open Drums (Kit cubic Canvas)

theorem cubic_plus (drum : Drum K) (hb : HolAt drum.blank x)
    (hf : HolAt f x) (hg : HolAt g x) :
    cubic drum (f+g) x = cubic drum f x + (6 : K)⁻¹ • inwardJet 3 g x := by
  have k : HolAt (f - drum.blank) x := hf.sub hb
  rw [cubic, cubic, Drums.inward, Drums.inward,
    show f+g-drum.blank = fun y => (f - drum.blank) y + g y by
      change _ = _ + g; abel,
    k.iterZ_add hg, smul_add]
  rfl

variable [Silk.Ward]

/-! ## First canvas: the working metric -/

namespace Sheet

def kit (d : Day) : Kit := ⟨d.seed.drum, d.seed.ink, d.y⟩

variable (h : Sheet d) (hz : z x = 0)
include h hz

omit [Silk.Ward] in
theorem ev_hall : ∀ᶠ y in nhdsZ x, y ∈ Day.hall :=
  ((h.roof.slot le_rfl).evs ⟨.inl (ice_wall hz), wall_slot _ hz⟩).mono
    fun _ k => hall (slot_pocket k.2)

theorem kit_wall : (kit d).WallAt (Wall.stress d.seed.drum d.seed.charge d.seed.pot) x := by
  obtain ⟨_, s, _⟩ := Silk.Ward.stress h.framed
  have pot : HolAt d.seed.pot x := ⟨_, h.good.ready.pot.hol _⟩
  refine {
    on := hz
    hol := s.holAt (Silk.around_of_wall hz) pot _
    cauchy := pot.eventually.mono fun _ f a =>
      ⟨Silk.Ward.stress_tt h.framed a _ f, h.cauchy _ a⟩
    loc := h.drum_wall hz
    ink := ⟨_, h.good.ready.ink.hol _⟩
    A := ⟨_, h.stored.hol _⟩
    skew := .of_forall h.skew
    det := ?_ }
  change (d.seed.drum.fabric d.y x).det ≠ 0
  rw [← h.fabric _ (of_eventually_nhdsZ (h.ev_hall hz))]
  exact (h.metric (.inl (ice_wall hz))).isUnit_det.ne_zero

omit [Silk.Ward] in
theorem kit_g : d.g =ᶠ[nhdsZ x] (kit d).g :=
  (h.ev_hall hz).mono fun _ k => h.fabric _ k

theorem g_jet : jet d.g x = jet d.seed.drum.blank x :=
  (jet_same (h.fr_g.holAt h.roof.cozy (.inl (ice_wall hz))) (h.kit_g hz)).trans
    ((h.kit_wall hz).jet (h.wave _ (of_eventually_nhdsZ (h.ev_hall hz))))

theorem g_tangent : cubic d.seed.drum d.g x *ᵥ dr x = 0 := by
  have w := h.kit_wall hz
  have c : cubic d.seed.drum d.g x = (kit d).cubic x := by
    rw [cubic, Drums.inward, Kit.cubic]
    apply congrArg ((6 : K)⁻¹ • ·)
    exact iterZ_congr ((h.kit_g hz).sub .rfl) _ _
  rw [c, w.cubic_eq ((h.ev_hall hz).mono fun _ k => h.wave _ k)]
  exact (of_eventually_nhdsZ w.cauchy hz).1.tangent

end Sheet

/-! ## Comparing two canvases -/

def tint (d : Day) (f : Field4) :=
  cubic d.seed.drum (d.g + coat 3 f) - cubic d.seed.drum d.g

section
open scoped TensorLinear
omit [Silk.Ward]

theorem Brim.disc_sub (h : Brim l s) (hx : x ∈ s) : disc l.c x ⊆ s :=
  fun _ hy => h.cl hx (Lace.disc_near hy h.fit.rc le_rfl)

theorem Brim.hol {A R : Type} [Prices A] [Arcs A] [Reps A R] {u : KV 4 → A}
    (h : Brim l s) (hu : Fringe (l.pad s) p u) (hx : x ∈ s) : Hol u (disc l.c x) :=
  (hu.hol h.cozy hx).mono (fun _ hy => Lace.disc_near hy h.fit.rc le_rfl)

omit [Tools] in
theorem dr_ker {a : Sq 4 K} : a *ᵥ inward x = 0 ↔ a *ᵥ dr x = 0 := by
  rw [inward, Matrix.mulVec_neg, neg_eq_zero]

omit [Tools] in
theorem trace_sub (d : Drum K) (f g : Field4) (x : KV 4) :
    d.wallTrace (f-g) x = d.wallTrace f x - d.wallTrace g x := by
  rw [Drum.wallTrace, Pi.sub_apply, mul_sub, Matrix.trace_sub]
  rfl

theorem div_sub_wall (d : Drum K) (hf : HolAt f x) (hg : HolAt g x) :
    d.wallDiv (f-g) x = d.wallDiv f x - d.wallDiv g x := by
  funext k
  simp only [Drum.wallDiv, Drum.nabla, Pi.sub_apply]

  simp_rw [show ∀ v, difZ (f-g) x v = _ from hf.difZ_sub hg]
  tensor_linear

end

namespace Reach

variable (h : Reach d l s) (hf : Fringe (l.pad s) p f)
include h

omit [Silk.Ward] in
theorem g_roll : Roll l s 0 d.g :=
  ⟨h.fr_g.restrict h.pad, fun _ hx => (h.metric (h.sub hx)).isSymm⟩

theorem canvas (hx : x ∈ s) (hz : z x = 0) : Canvas d.seed.drum d.g l.c x where
  framed := h.framed
  width := h.fit.r0.trans h.fit.rc
  depth := wall_slot _ hz
  hol := h.hol h.g_roll.fr hx
  price hy := h.g_roll.price (h.disc_sub hx hy)
  symm hy := h.g_roll.sym (h.disc_sub hx hy)
  jet _ := h.g_jet
  tangent _ := h.g_tangent

include hf

omit [Silk.Ward] in
theorem tinted (hx : x ∈ s) (hz : z x = 0) :
    cubic d.seed.drum (d.g + coat 3 f) x = cubic d.seed.drum d.g x + f x := by
  have lead : inwardJet 3 (coat 3 f) x = (6:K) • f x := by
    rw [← (show ((3 : ℕ).factorial : K) = 6 by norm_num [Nat.factorial])]
    exact jet_lead 3 h.toBrim hf (show EqOn (coat 3 f) _ s from fun _ _ => rfl) hx hz
  rw [cubic_plus _ ⟨_, h.framed.velvet.blank.hol (Silk.around_of_wall hz)⟩
    (h.g_roll.hol h.toBrim hx) ((fr_coat h.toBrim hf 3).holAt h.cozy hx),
    lead, smul_smul, inv_mul_cancel₀ (by karith : (6:K) ≠ 0), one_smul]

omit [Silk.Ward] in
theorem tint_eq (hx : x ∈ s) (hz : z x = 0) : tint d f x = f x := by
  rw [tint, Pi.sub_apply, h.tinted hf hx hz, add_sub_cancel_left]

variable (lev : Levelled s f)
include lev

theorem overlay (hp : 0 ≤ p) (hx : x ∈ s) (hz : z x = 0) :
    Canvas d.seed.drum (d.g + coat 3 f) l.c x := by
  have c := (lev.roll (hf.mono hp)).coated h.toBrim 3
  have a := h.g_roll.add c
  refine {
    framed := h.framed
    width := h.fit.r0.trans h.fit.rc
    depth := wall_slot _ hz
    hol := h.hol a.fr hx
    price := fun hy => a.price (h.disc_sub hx hy)
    symm := fun hy => a.sym (h.disc_sub hx hy)
    jet := fun hy hz => ?_
    tangent := fun hy hz => ?_ }
  · have m := h.disc_sub hx hy
    rw [jet_plus (h.g_roll.hol h.toBrim m) (c.hol h.toBrim m), h.jet_zero hf m hz,
      add_zero, h.g_jet hz]
  · have m := h.disc_sub hx hy
    rw [h.tinted hf m hz, Matrix.add_mulVec, h.g_tangent hz,
      dr_ker.mp (lev _ m).ker, zero_add]

variable [Drums.RotorTheory]

theorem tint_hol (hp : 0 ≤ p) (hx : x ∈ s) (hz : z x = 0) :
    Hol (tint d f) (disc l.c x) :=
  (h.overlay hf lev hp hx hz).made.cubic_hol.sub (h.canvas hx hz).made.cubic_hol

theorem tint_tt (hp : 2*l.fee < p) (le : q ≤ 2*(p-2*l.fee))
    (ok : Fringe (l.pad s) q (vary d (coat 3 f)))
    (hx : x ∈ s) (hz : z x = 0) :
    Price (q-4*l.c) (d.seed.drum.wallTrace (tint d f) x) ∧
      Price (q-4*l.c) (d.seed.drum.wallDiv (tint d f) x) := by
  have a := h.canvas hx hz
  have b := h.overlay hf lev (by rlinear [hp, h.fit.fee]) hx hz
  have vac (y) (hy : y ∈ disc l.c x) : B omega d.g y = 0 :=
    h.vac y (hall (((a.center hy).depth.mono (h.rate.trans h.fit.rc)).price))
  have m := (a.tune vac).stress hz
  have bh (y) (hy : y ∈ disc l.c x) : Price q (B omega (d.g+coat 3 f) y) := by
    have i := h.disc_sub hx hy
    have e := (h.quadratic (fr_coat h.toBrim hf 3) hp i).2
    rw [vac y hy, sub_zero] at e
    exact price_recover (ok.price i) (e.mono le)
  have n := b.paid bh
  rw [tint, trace_sub, div_sub_wall _ (b.made.cubic_hol.at_disc mem_disc_self)
    (a.made.cubic_hol.at_disc mem_disc_self), m.trace, m.div, sub_zero, sub_zero]
  exact ⟨n.trace hz, n.div hz⟩

variable {I : Set K}

theorem tint_ready (hp : 0 ≤ p) (m : Mosaic I) (sub : Silk.wall I ⊆ s) :
    Silk.Ready l.c I (tint d f) where
  width := h.fit.r0.trans h.fit.rc
  thick _ ht := (disc_anti (h.fit.r0.trans h.fit.rc)).trans (m ht)
  lifts := (hf.lift.mono sub).congr (fun _ hx => (h.tint_eq hf (sub hx) hx.1).symm)
  hol _ hx := h.tint_hol hf lev hp (sub hx) hx.1
  bounded := ⟨p, fun _ hx => by
    rw [h.tint_eq hf (sub hx) hx.1]
    exact hf.price (sub hx)⟩

theorem tint_nearly (hp : 2*l.fee < p) (le : q ≤ 2*(p-2*l.fee))
    (ok : Fringe (l.pad s) q (vary d (coat 3 f))) (sub : Silk.wall I ⊆ s) :
    Silk.Nearly d.seed.drum (q-4*l.c) I (tint d f) where
  symm _ hx := by rw [h.tint_eq hf (sub hx) hx.1]; exact (lev _ (sub hx)).symm
  tangent _ hx := by rw [h.tint_eq hf (sub hx) hx.1]; exact dr_ker.mp (lev _ (sub hx)).ker
  trace _ hx := (h.tint_tt hf lev hp le ok (sub hx) hx.1).1
  div _ hx := (h.tint_tt hf lev hp le ok (sub hx) hx.1).2

end Reach

/-! ## Projection to a wall potential -/

abbrev Pot := KV 4 → Potential K

def song (d : Day) : Pot → Field4 := Wall.stress d.seed.drum 0

variable {e : K}

theorem Volume.potential [Drums.RotorTheory] [Silk.Weave]
    (v : Volume d e r p q g k f) (w : Weather d e r)
    (hp : 2*r < p) (le : q ≤ 2*(p-2*r))
    (hole : Hush (itinerary d e r) r g) :
    ∃ μ : Pot,
      Fringe ((iso r).pad (itinerary d e r)) (p-r) μ ∧
      (∀ x, (μ x).2 = 0) ∧
      ∀ x ∈ itinerary d e r, z x = 0 → Price (q-14*r) (song d μ x - f x) := by
  have h := w.itinerary_reach.crop (w.itinerary_zone.slot (le_refl r)).toBrim inter_subset_left
  have ok : Fringe ((iso r).pad (itinerary d e r ∩ slot r)) q (vary d (coat 3 f)) :=
    (v.ok.restrict (Lace.pad_set inter_subset_left)).congr fun _ hx => by
      rw [Pi.add_apply, hole hx, Pi.zero_apply, zero_add,
        h.vary_eq (v.roll.crop inter_subset_left) v.inner hx]
  have fee : (iso r).fee = r := max_eq_left w.width.ok.1
  have sub : Silk.wall (plate d (-99) 99) ⊆ itinerary d e r ∩ slot r :=
    fun _ hx => ⟨⟨.inl (ice_wall hx.1), hx.2⟩, wall_slot r hx.1⟩
  have p0 : 0 ≤ p := by rlinear [w.width.ok.1, hp]
  have a := h.tint_ready v.sails.fr v.sails.lev p0 (plate_mosaic ..) sub
  obtain ⟨P, u⟩ := Silk.Weave.project w.framed

  refine ⟨P.pot (tint d f), ?_, u.soft _, ?_⟩
  · exact .mesh ((u.lifts a).mono (fun _ hx => hx.2))
      (fun _ hx => u.price a _ hx.2 fun y hy => by
        have i := sub (a := y) ⟨hy.1, (mem_singleton_iff.mp hy.2).symm ▸ hx.2⟩
        rw [h.tint_eq v.sails.fr i hy.1]
        exact v.sails.fr.price i)
      (fun _ hx => (u.hol a _ hx.2).mono (fun _ m => Lace.Near.high m))
  intro x hx hz
  obtain ⟨j, hj, xj⟩ := hx.2
  have sub' : Silk.wall (window d j (-99) 99) ⊆ itinerary d e r ∩ slot r :=
    fun _ hy => sub ⟨hy.1, j, hj, hy.2⟩
  have a' := h.tint_ready v.sails.fr v.sails.lev p0 (fun _ => disc_window) sub'
  have n := h.tint_nearly v.sails.fr v.sails.lev (by rwa [fee]) (by rwa [fee]) ok sub'
  have i : stamp d j-97 ∈ window d j (-99) (-95) :=
    mem_window ⟨by karith, by karith⟩
  have k : stamp d j-97 ∈ window d j (-99) 99 := window_mono le_rfl (by karith) i
  rw [← h.tint_eq v.sails.fr (sub' ⟨hz, xj⟩) hz]
  refine (u.slab a' n (L := 0) le_rfl k (fun _ t => window_seg k t) ?_ ?_ x ⟨hz, xj⟩).mono
    (by change _ ≤ q-4*r-10*r-0; rlinear)
  · intro t ht
    rw [neg_zero]
    have i := window_bound ht
    apply (Price.ofNat 200).of_abs_le
    rw [abs_of_pos (show (0:K)<200 by karith)]
    exact abs_le.mpr ⟨by karith [i.1], by karith [i.2]⟩
  · intro y hy
    have e := (mem_singleton_iff.mp hy.2).symm
    have m := sub' (a := y) ⟨hy.1, e ▸ k⟩
    rw [h.tint_eq v.sails.fr m hy.1, v.quiet ⟨m, j, hj, e ▸ i⟩]
    exact .zero

/-- A passage over all the unfolded slabs, with potential. -/
def path (d : Day) (e : K) := tube d e (-40) 40

structure Trek (d : Day) (e : K) (r p q : ℝ) (f k v : Field4) (μ : Pot) : Prop where
  roll : Roll (wall r) (path d e) p k
  ok : Fringe ((wall r).pad (path d e)) q (f + vary d k)
  sails : Sails d (wall r) (path d e ∩ slot r) p v
  inner : EqOn k (coat 3 v) (path d e ∩ slot r)
  pot : Fringe ((wall r).pad (path d e)) p μ
  soft : ∀ x ∈ path d e, (μ x).2 = 0
  song : ∀ x ∈ path d e, z x = 0 → Price q (song d μ x - v x)

omit [Tools] [Silk.Ward] in
theorem path_itinerary : path d e ⊆ itinerary d e r :=
  fun _ hx => tube_itinerary ⟨hx.1, plate_mono (by karith) (by karith) hx.2⟩

theorem Weather.trek [Drums.RotorTheory] [Silk.Weave] {e₀ : K} {u : ℝ} {f₀ : Field4}
    (w : Weather d e u) (base : σG ≤ r) (lt : r < u) (hp : d.k ≤ p)
    (pg : Paper d e₀ r (p-d.tickCost) g) (df : Draft d e r (p-d.tickCost) g f₀)
    (same : EqOn g f (path d e)) :
    ∃ k v μ, Trek d e u (p-4*d.tickCost) (p+0.54*d.k) f k v μ := by
  obtain ⟨k, v, b⟩ := w.recover base lt pg df
  obtain ⟨μ, mp, soft, j⟩ := b.potential w
    (by rlinear (expand := [Width, Day.tickCost]) [hp, w.width, w.high])
    (by rlinear (expand := [Width, Day.tickCost]) [hp, w.width, w.high])
    (fun _ hx => pg.at_slot (High.mono hx.2 lt.le))
  have sub : path d e ∩ slot u ⊆ itinerary d e u ∩ slot u := fun _ hx =>
    ⟨path_itinerary hx.1, hx.2⟩
  have pads {s t} (incl : s ⊆ t) : (wall u).pad s ≤ (iso u).pad t :=
    Lace.pad_le le_rfl le_rfl w.width.ok.2 incl
  have lo : p-4*d.tickCost ≤ p-3*d.tickCost := by rlinear (expand := [Day.tickCost]) [w.high]
  refine ⟨_, _, _, {
    roll := (b.roll.restrict (pads path_itinerary)).mono lo
    ok := (((b.ok.restrict (pads path_itinerary)).mono ?_).congr
      (fun _ hx => by rw [Pi.add_apply, Pi.add_apply, same hx]))
    sails := (b.sails.restrict (pads sub)).mono lo
    inner := b.inner.mono sub
    pot := (mp.restrict (pads path_itinerary)).mono ?_
    soft := fun _ _ => soft _
    song := fun _ hx hz => (j _ (path_itinerary hx) hz).mono ?_ }⟩
  all_goals rlinear (expand := [Width, Day.tickCost]) [w.width, w.high]

/-! ## Recording a potential globally from its wall value -/

variable {μ ν : Pot}

section

omit [Silk.Ward]

def veil (r : ℝ) : Dye :=
  fun x => K.smoothTransition (1 - (z x / mon r)^2)

section
omit [Tools]

theorem pocket_brim (rp : 0 < r) : Brim (iso r) (pocket r) where
  fit := cord_fit ⟨rp.le, le_rfl⟩
  exact _ hx := exact_wall (Price.high hx rp)
  cl _ _ hx n := n.price le_rfl le_rfl hx

theorem veil_wall (hz : z x = 0) (r : ℝ) : veil r x = 1 := by
  rw [veil, hz, zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact K.smoothTransition.one_of_one_le le_rfl

theorem veil_off (hx : x ∉ pocket r) : veil r x = 0 := by
  have i : mon r ≤ |z x| := le_of_not_gt fun lt =>
    hx ((Price.mon r).of_abs_le (lt.le.trans (le_abs_self _)))
  have j : 1 ≤ |z x / mon r| := by
    rw [abs_div, abs_of_pos (mon_pos r)]
    exact (one_le_div (mon_pos r)).mpr i
  exact K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((one_le_pow₀ j).trans_eq (sq_abs _)))

end

theorem veil_hem (rp : 0 < r) : Hem ((iso r).pad univ) (pocket r) 0 (veil r) := by
  refine ⟨⟨?_, fun _ => .smoothTransition _, ?_⟩, fun _ => veil_off⟩
  · exact ((LiftsOn.const _).sub (((lifts_z LiftsOn.id).div (.const _)
      (fun _ _ => (mon_pos r).ne')).pow _)).smoothTransition
  have b := pocket_brim rp
  have fr : Fringe ((iso r).pad (pocket r)) 0 (veil r) :=
    ((Fringe.const .one).sub
      ((((b.fr_z.reprice (q := r) (fun _ h => h)).div (.const (Price.mon r))
        (fun _ _ => (ExactPrice.mon r).low)).pow 2).mono (by rw [sub_self, mul_zero]))).smoothTransition
  intro a m
  by_cases i : a 0 ∈ pocket r
  · exact fr.arc ⟨m.plot, fun _ ht => b.cl i (m.plot.2 ht)⟩
  exact (Arc.const 0).congr fun _ ht =>
    (veil_off (fun k => i (b.cl k (Lace.Near.symm (m.plot.2 ht) le_rfl)))).symm

theorem pocket_anchor (rp : 0 < r) : Anchor (pocket r) 0 where
  price := .zero
  lt := half_pos K.pi_pos
  set _ hx := slot_pocket (wall_slot _ (z_setZ ((pocket_brim rp).pos hx) (half_pos K.pi_pos)))

theorem map_pocket_wall (rp : 0 < r) (d : Day) (e : K) :
    ((iso r).pad (pocket r)).Map ((wall r).pad (d.booth.Ice e)) atWall where
  lift := ((pocket_brim rp).map_set (pocket_anchor rp)).lift
  path m :=
    ⟨((pocket_brim rp).reset (pocket_anchor rp) (l' := wall r) le_rfl |>.path m).plot,
      fun _ ht => ice_wall ((pocket_brim rp).z_set (m.maps ht) (pocket_anchor rp))⟩

theorem record (rp : 0 < r)
    (pot : Fringe ((wall r).pad (d.booth.Ice e)) p μ)
    (soft : ∀ x ∈ d.booth.Ice e, (μ x).2 = 0)
    (loop : Loops d (d.booth.Ice e) μ) :
    ∃ ν : Pot, Stored p r d.booth.trueSpace ν ∧ (∀ x, (ν x).2 = 0) ∧
      (∀ x, z x = 0 → ν x = μ x) := by
  have k := pot.comp (map_pocket_wall rp d e)
  let ν := mask (veil r) (μ ∘ atWall)
  have hv : Fringe (Mesh.disc r univ).pad p ν :=
    ((veil_hem rp).smul_cut (k.restrict (Lace.pad_set inter_subset_right))
      ((pocket_brim rp).sat _).still).toFringe.zleft.restrict
      (Lace.from_disc le_rfl le_rfl Subset.rfl)
  have mem {x} (hx : x ∈ pocket r) : atWall x ∈ d.booth.Ice e :=
    ice_wall ((pocket_brim rp).z_set hx (pocket_anchor rp))
  have lv : Loops d univ ν := by
    intro a ha x _
    change veil r x • μ (atWall (shiftT a x)) = veil r x • _
    by_cases m : x ∈ pocket r
    · rw [← contract_zero, contract_shift, contract_zero]
      exact congrArg _ (loop ha (mem m))
    · rw [veil_off m, zero_smul, zero_smul]
  refine ⟨ν, hv.toStored (fun _ h x => lv.tiles h (mem_univ x)), fun x => ?_, fun x hz => ?_⟩
  · change veil r x • (μ (atWall x)).2 = _
    by_cases m : x ∈ pocket r
    · rw [soft _ (mem m), smul_zero]
    · rw [veil_off m, zero_smul]
  · change veil r x • μ (setZ 0 x) = _
    rw [veil_wall hz, one_smul, ← hz, setZ_self]

end

/-! ## Setting sail from a potential -/

section
omit [Silk.Ward]

omit [Tools] in
theorem Brim.velvet {A R : Type} [Prices A] [Arcs A] [Reps A R] {u : KV 4 → A}
    (h : Brim l s) (sub : s ⊆ Around) (v : Velvet u) :
    Fringe (l.pad s) 0 u :=
  .mesh (v.lift.mono sub) (fun _ hx => v.price (sub hx))
    (fun _ hx => (v.hol (sub hx)).mono (fun _ n => (Lace.Near.high n).mono h.fit.r0))

theorem Reach.word (h : Reach d l s) (sub : s ⊆ Around) (letters : List Silk.Letter)
    {a : Dye} (ha : Fringe (l.pad s) p a) :
    Fringe (l.pad s) (p-letters.length*l.c) (Silk.word d.seed.drum letters a) := by
  induction letters with
  | nil => simpa [Silk.word_nil]
  | cons i js ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
    have u := ih.diff_var h.cozy (h.velvet sub (i.velvet h.framed))
    rw [add_zero] at u
    exact u

omit [Tools] in
theorem leaf (v : Fringe (l.pad s) p μ) (i : Silk.Leaf) :
    Fringe (l.pad s) p (fun x => i.read 0 (μ x)) := by
  cases i with
  | softA => exact v.fst.fst
  | softB => exact v.fst.snd
  | hard i j => exact v.snd.entry i j
  | _ => exact .zero

theorem Reach.stroke (h : Reach d l s) (sub : s ⊆ Around) (v : Fringe (l.pad s) p μ)
    (t : Silk.Stroke) (order : t.order ≤ 4) :
    Fringe (l.pad s) (p-4*l.c) (t.eval d.seed.drum 0 μ) := by
  unfold Silk.Stroke.order at order
  have k : (t.letters.length : ℝ) ≤ 4 := by exact_mod_cast (show t.letters.length ≤ 4 by omega)
  exact (h.word sub t.letters (leaf v t.leaf)).mono (by
    gcongr; exact h.fit.r0.trans h.fit.rc)

end

theorem Reach.fr_song (h : Reach d l s) (sub : s ⊆ Around) (v : Fringe (l.pad s) p μ) :
    Fringe (l.pad s) (p-4*l.c) (song d μ) := by
  obtain ⟨t, j, _⟩ := Silk.Ward.stress h.framed
  have u : Fringe (l.pad s) (p-4*l.c)
      (fun x => ∑ i, (t.stroke i).eval d.seed.drum 0 μ x • t.coeff i x) :=
    .sum fun i _ => ((h.stroke sub v (t.stroke i) (j.order i)).smul
      (h.velvet sub (j.cheap i).toVelvet)).zright
  exact u.congr fun _ hx => (j.expand (sub hx) 0 (v.holAt h.cozy hx)).symm

omit [Tools] in
theorem Sheet.flat_song (h : Sheet d) (hz : z x = 0) (v : HolAt μ x) :
    Flat (inward x) (song d μ x) :=
  let i := Silk.Ward.stress_tt h.framed hz 0 v
  ⟨i.symm, dr_ker.mpr i.tangent⟩

theorem Sheet.song_eq (h : Sheet d) (hz : z x = 0)
    (v : HolAt μ x) (w : HolAt ν x)
    (e : ∀ᶠ y in nhdsZ x, z y = 0 → μ y = ν y) : song d μ x = song d ν x :=
  let ⟨_, j, _⟩ := Silk.Ward.stress h.framed
  j.congr (Silk.around_of_wall hz) v w (by rw [hz]; exact e) _

theorem Sheet.song_shift (h : Sheet d) (hz : z x = 0) {a : K} (ha : Slides d.booth.period a)
    (v : HolAt μ x) (w : HolAt ν (shiftT a x))
    (e : ∀ᶠ y in nhdsZ x, z y = 0 → μ y = ν (shiftT a y)) :
    song d μ x = song d ν (shiftT a x) := by
  obtain ⟨_, j, _⟩ := Silk.Ward.stress h.framed
  refine (h.song_eq hz v (ν := ν ∘ shiftT a) ?_ e).trans
    (j.shift (Silk.around_of_wall hz) _ (h.beat ha) w).symm
  have hol : HolAt (shiftT a) x := by
    rw [funext (shift_eq a)]
    exact .add .id (.const _)
  exact w.comp hol

theorem Bay.sail_song (h : Bay d l s ℓ)
    (v : Fringe (l.pad s) p μ) :
    ∃ f, Sails d l s (p-4*l.c) f ∧ Trace s 0 f (song d μ) := by
  have sub : s ⊆ Around := fun _ hx => (h.priceZ hx).high h.thick
  have i := (h.fr_song sub v).comp (h.map_set h.zero)
  obtain ⟨f, hf, tr⟩ := h.sail h.zero i fun x hx =>
    (h.inward_set hx h.zero) ▸
      h.flat_song (h.z_set hx h.zero) (v.holAt h.cozy (h.zero.set hx))
  exact ⟨f, hf, fun x hx hz =>
    (tr x hx hz).trans (congrArg _ (show setZ 0 x = x by rw [← hz, setZ_self]))⟩

theorem Weather.perform (w : Weather d e r) (width : Width ℓ) (lt : r < ℓ)
    (pot : Fringe ((wall r).pad (d.booth.Ice e)) p μ)
    (soft : ∀ x ∈ d.booth.Ice e, (μ x).2 = 0)
    (loop : Loops d (d.booth.Ice e) μ) :
    ∃ (ν : Pot) (f : Field4),
      Stored p r d.booth.trueSpace ν ∧ (∀ x, (ν x).2 = 0) ∧
      Sails d (wall r) (d.booth.Ice e ∩ pocket ℓ) (p-1) f ∧
      (∀ x, z x = 0 → f x = song d μ x) ∧
      Loops d (d.booth.Ice e ∩ pocket ℓ) f ∧
      Prints d ν (coat 3 f) := by
  obtain ⟨ν, hν, sν, eν⟩ := record (by rlinear (expand := [Width]) [w.width]) pot soft loop
  have b := w.bay width lt
  obtain ⟨f, hf, tr⟩ := b.sail_song (pot.restrict (Lace.pad_set inter_subset_left))
  have mem (x) (hz : z x = 0) : x ∈ d.booth.Ice e ∩ pocket ℓ :=
    ⟨ice_wall hz, slot_pocket (wall_slot ℓ hz)⟩
  have v {x} (hz : z x = 0) := pot.holAt w.zone.cozy (ice_wall hz)
  have eq (x) (hz : z x = 0) := tr x (mem x hz) hz
  refine ⟨ν, f, hν, sν, hf.mono (by rw [wall_c]; rlinear (expand := [wallFee])), eq, ?_, ?_⟩
  · refine b.loops_sail (fun _ _ _ hx => hx) hf fun a ha x _ hz => ?_
    have z' : z (shiftT a x) = 0 := hz
    rw [Function.comp_apply, eq _ z', eq _ hz]
    exact (w.song_shift hz ha (v hz) (v z')
      (.of_forall fun _ z'' => (loop ha (ice_wall z'')).symm)).symm
  · exact b.prints mem hf.fr (fun _ _ => rfl)
      fun _ _ hz => (eq _ hz).trans (w.song_eq hz (v hz) ⟨_, hν.hol _⟩
        (.of_forall fun _ z' => (eν _ z').symm))

end

/-!
# Joining the unfolded slabs

In the interior we isolated slabs for a weak metric solve and
regularized on each slab, with wall potential. Here we join
periodically across seams in `q`. We do not require equivariance
of the unfolded solution: we repeat a representative slab.

Off seams the local solution has not been disturbed. At seams,
we have a residual, and matching the wall there requires
the conditional agreement of the joined potential with its
extension. We use this to make a target residuum supported near
the seams, off the wall.
-/

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

/-! ## Returning an index to the first period -/

variable {d : Day} {p q r ℓ : ℝ} {e i j n m : K} {x y : KV 4}

def phase (d : Day) (i : K) := (i - (d.booth.beats-1)/2) / d.booth.beats

def restore (d : Day) (i : K) :=
  i - (exists_nearest (phase d i)).choose * d.booth.beats

variable [Bell.WindowTheory]

namespace Sheet

variable (h : Sheet d)
include h

theorem bell : d.booth.Windows := Bell.WindowTheory.rules h.good.ticks

omit [Bell.WindowTheory] in
theorem beats_pos : 0 < d.booth.beats := by karith [h.good.ticks.beats_ge]

theorem phase_near (hm : Nearest (phase d i) m)
    (hj : j ∈ d.booth.ringZ) (hn : IntK n) (e : i = j + n*d.booth.beats) :
    i-m*d.booth.beats = j := by
  have k := (h.bell.ring.mp hj).2
  have u : m = n := hm.eq hn (by
    rw [phase, e, div_sub' h.beats_pos.ne', abs_div, abs_of_pos h.beats_pos]
    exact (div_lt_iff₀ h.beats_pos).mpr (abs_lt.mpr ⟨by karith [k.1], by karith [k.2]⟩))
  rw [u, e, add_sub_cancel_right]

theorem restore_eq (hj : j ∈ d.booth.ringZ) (hn : IntK n) (e : i = j + n*d.booth.beats) :
    restore d i = j :=
  h.phase_near (exists_nearest _).choose_spec hj hn e

theorem restore_period (hi : IntK i) (hm : IntK m) :
    restore d (i+m*d.booth.beats) = restore d i := by
  obtain ⟨j, hj, n, hn, e⟩ := h.bell.wrap hi
  rw [h.restore_eq hj hn e]
  exact h.restore_eq hj (hn.add hm) (by rw [e]; karith)

theorem restore_int (hi : IntK i) : IntK (restore d i) :=
  hi.sub ((exists_nearest _).choose_spec.int.mul h.bell.beats_int)

theorem lift_restore : LiftsOn (restore d) {i | IntK i} := by
  have l : LiftsOn (phase d) {i | IntK i} :=
    .div (.sub .id (.const _)) (.const _) (fun _ _ => h.beats_pos.ne')
  refine liftsOn_of_nearest l
    ((LiftsOn.id.fst.sub (LiftsOn.id.snd.mul (.const d.booth.beats))).congr fun x hx => ?_)
  obtain ⟨j, hj, n, hn, e⟩ := h.bell.wrap hx.1
  exact (h.phase_near hx.2 hj hn e).trans (h.restore_eq hj hn e).symm

end Sheet

/-! ## Between consecutive even chords -/

def edge (d : Day) (i : K) := d.booth.center (2*i)
def label (d : Day) := d.pencil.q true
def jump (d : Day) (i : K) := stamp d (restore d (2*i)) - edge d i
def loopIndex (d : Day) (i m : K) := i + m*(d.booth.beats/2)

omit [Bell.WindowTheory] in
theorem twice (hi : IntK i) : IntK (2*i) :=
  IntK.mul (by simpa using IntK.natCast 2) hi

omit [Bell.WindowTheory] in
theorem loop_eq (d : Day) (i m : K) :
    2*loopIndex d i m = 2*i + m*d.booth.beats := by
  unfold loopIndex; karith

namespace Sheet

variable (h : Sheet d)
include h

omit [Bell.WindowTheory] in
theorem loop_int (hi : IntK i) (hm : IntK m) : IntK (loopIndex d i m) :=
  hi.add (hm.mul h.good.ticks.beats_int)

theorem edge_loop (i m : K) :
    edge d (loopIndex d i m) = edge d i + m*d.booth.period := by
  rw [edge, loop_eq, h.bell.center_period]; rfl

theorem edge_loop_next (i m : K) :
    edge d (loopIndex d i m+1) = edge d (i+1) + m*d.booth.period := by
  rw [← h.edge_loop, loopIndex, loopIndex, add_right_comm]

theorem jump_slide (hi : IntK i) : Slides d.booth.period (jump d i) := by
  obtain ⟨j, hj, n, hn, e⟩ := h.bell.wrap (twice hi)
  rw [jump, h.restore_eq hj hn e, edge, e, h.bell.center_period, stamp]
  have c : IntK (100:K) := by simpa using IntK.natCast 100
  exact ⟨_, ((h.bell.ring.mp hj).1.mul c).sub hn, by karith⟩

theorem jump_loop (hi : IntK i) (hm : IntK m) :
    jump d (loopIndex d i m) = jump d i - m*d.booth.period := by
  rw [jump, jump, loop_eq, h.restore_period (twice hi) hm, h.edge_loop]
  karith

omit [Bell.WindowTheory] h in
theorem lift_edge (d : Day) : Lifts (edge d) :=
  .add (.const _) (.mul (.mul (.const _) .id) (.const _))

theorem lift_jump : LiftsOn (jump d) {i | IntK i} :=
  .sub ((lifts_stamp d).comp
    (h.lift_restore.comp (.mul (.const 2) .id) (fun _ => twice))
    (fun _ _ => trivial)) ((lift_edge d).mono (subset_univ _))

end Sheet

section
omit [Bell.WindowTheory]
namespace Sheet

variable (h : Sheet d)
include h

theorem Q_shift {a : K} (ha : Slides d.booth.period a) (t : Tilt) (i : Bool) (x : KV 4) :
    (d.fleet.pen t).Q i (shiftT a x) = shiftT a ((d.fleet.pen t).Q i x) := by
  rw [shift_eq, shift_eq]
  have u : Slides d.booth.spacePer (line a) := .vec4 ha .zero .zero .zero
  have e := congrFun ((h.fleet.recv t).tile u x) i
  exact (sub_left_inj).mp (e.trans (add_sub_add_right_eq_sub ..).symm)

theorem label_period (hm : IntK m) (x : KV 4) :
    label d (shiftT (m*d.booth.period) x) = label d x + m*d.booth.period :=
  congrFun (h.Q_shift ⟨m, hm, rfl⟩ .flat true x) 0

theorem pitch : ExactPrice 0 d.booth.pitch := by
  zprice [show Price 0 d.booth.pitch from h.good.frugal.data 7,
    h.good.frugal.pitch, h.good.ticks.pitch_pos.ne']

variable [Tools]

theorem label_diff (hx : x ∈ ceiling d) :
    label d x - x 0 ∈ Icc (-4) 4 := by
  have dom := h.dom hx
  have tick := h.good.ticks
  have s : d.booth.slack^6 ≤ 1 :=
    pow_le_one₀ tick.slack_pos.le (by karith [tick.slack_le])
  have u : |label d x - (x 0 - 1 * (srad x - K.pi / 2))| ≤ 1 :=
    ((h.fleet.fair .flat).q true _ dom).trans s
  have π : K.pi ≤ 4 := by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
  obtain ⟨u, v⟩ := abs_le.mp u
  exact ⟨by karith [u, dom.2, h.ground.mem.1 * tick.halo_pos, tick.halo_le],
    by karith [v, h.roof.pos hx, π]⟩

end Sheet

end

def hemWidth (d : Day) := d.booth.pitch/100

def row (d : Day) (x : KV 4) :=
  (label d x - d.booth.center 1) / (2*d.booth.step)

def SectionAt (d : Day) (i δ : K) (x : KV 4) : Prop :=
  label d x ∈ Icc (edge d i + δ) (edge d (i+1) - δ)

structure Cell (d : Day) (i : K) (x : KV 4) : Prop where
  int : IntK i
  around : SectionAt d i (-hemWidth d/2) x

omit [Bell.WindowTheory] in
theorem SectionAt.mono {δ δ' : K} (h : SectionAt d i δ x) (le : δ' ≤ δ) :
    SectionAt d i δ' x :=
  ⟨(add_le_add le_rfl le).trans h.1, h.2.trans (sub_le_sub le_rfl le)⟩

namespace Sheet

variable (h : Sheet d)
include h

omit [Bell.WindowTheory] in
theorem hem_pos : 0 < hemWidth d := by
  unfold hemWidth; karith [h.good.ticks.pitch_pos]

omit [Bell.WindowTheory] in
theorem hem_low : Low 0 (hemWidth d) := by
  unfold hemWidth; zprice [h.pitch]

theorem pace : 0 < 2*d.booth.step := by karith [h.bell.step_mem.1]

theorem edge_mono (le : i ≤ j) : edge d i ≤ edge d j := by
  unfold edge Ticks.center; karith [le * h.pace]

theorem edge_gap (i : K) : edge d (i+1) ≤ edge d i + 8 := by
  unfold edge Ticks.center; karith [h.bell.step_mem.2]

theorem section_nearest (hi : Nearest (row d x) i) : SectionAt d i 0 x := by
  have m := hi.abs
  rw [row, div_sub' h.pace.ne', abs_div, abs_of_pos h.pace, div_le_iff₀ h.pace] at m
  unfold SectionAt edge Ticks.center
  unfold Ticks.center at m
  exact ⟨by karith [(abs_le.mp m).1], by karith [(abs_le.mp m).2]⟩

theorem cell (hi : Nearest (row d x) i) : Cell d i x :=
  ⟨hi.int, (h.section_nearest hi).mono (by karith [h.hem_pos])⟩

theorem cell_loop (c : Cell d i x) (hm : IntK m) :
    Cell d (loopIndex d i m) (shiftT (m*d.booth.period) x) := by
  refine ⟨h.loop_int c.int hm, ?_⟩
  rw [SectionAt, h.label_period hm, h.edge_loop, h.edge_loop_next]
  exact ⟨by karith [c.around.1], by karith [c.around.2]⟩

theorem cell_eq (hi : IntK i) (m : SectionAt d i (hemWidth d) x) (c : Cell d j x) :
    i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · karith [c.around.1, m.2, h.edge_mono (hi.add_one_le c.int lt), h.hem_pos]
  · exact eq
  · karith [m.1, c.around.2, h.edge_mono (c.int.add_one_le hi lt), h.hem_pos]

theorem cell_loc (c : Cell d i x) :
    label d x - edge d i ∈ Icc (-10) 10 ∧
      edge d (i+1) - label d x ∈ Icc (-10) 10 := by
  have a : hemWidth d ≤ 1 := by unfold hemWidth; karith [h.good.ticks.pitch_le]
  exact ⟨⟨by karith [c.around.1, a], by karith [c.around.2, a, h.edge_gap i]⟩,
    ⟨by karith [c.around.2, a], by karith [c.around.1, a, h.edge_gap i]⟩⟩

end Sheet

section
variable [Tools]
namespace Weather

variable (w : Weather d e r)
include w

theorem move (c : Cell d i x) (hx : x ∈ d.booth.Ice e) :
    shiftT (jump d i) x ∈ path d e := by
  refine ⟨hx, _, w.restore_int (twice c.int), mem_window ?_⟩
  have a := w.label_diff (w.reach.sub hx)
  have b := (w.cell_loc c).1
  change x 0 + (stamp d _ - edge d i) - _ ∈ _
  exact ⟨by karith [a.2, b.1], by karith [a.1, b.2]⟩

section
omit [Bell.WindowTheory]

omit [Tools] in
theorem rate : σG/2 ≤ r :=
  le_trans (by rlinear) w.width.1

theorem texture (t : Tilt) (j : Bool) :
    Porch.Texture d.g (d.fleet.pen t) j (wall r |>.mesh (d.booth.Ice e)) :=
  by rw [wall, Lace.mesh_cord]; exact (w.ground.report.ice w.rate w.ap).texture t j

theorem lift_label : LiftsOn (label d) (d.booth.Ice e) :=
  (w.texture .flat true).Q.lift.apply 0

theorem step {δ : K} (m : SectionAt d i δ x) (hy : y ∈ disc r x) :
    SectionAt d i (δ-hemWidth d/2) y := by
  have k : High r (label d y - label d x) :=
    High.apply ((w.ground.report.chart .flat true).discQ x w.rate hy) 0
  have u := (k.mono w.width.ok.1).abs_lt
    (show Low 0 (hemWidth d/2) by zprice [w.hem_low])
  rw [abs_of_pos (half_pos w.hem_pos)] at u
  exact ⟨by karith [(abs_lt.mp u).1, m.1], by karith [(abs_lt.mp u).2, m.2]⟩

end

theorem cell_disc (hi : Nearest (row d x) i) (hy : y ∈ disc r x) :
    Cell d i y :=
  ⟨hi.int, (w.step (w.section_nearest hi) hy).mono (by karith)⟩

theorem lift_row : LiftsOn (row d) (d.booth.Ice e) :=
  .div (w.lift_label.sub (.const _)) (.const _) (fun _ _ => w.pace.ne')

end Weather
end

/-! ## Tapering inside a cell -/

def tab (d : Day) (n i : K) (x : KV 4) :=
  K.smoothTransition ((label d x - edge d i) / hemWidth d - n) *
    K.smoothTransition ((edge d (i+1) - label d x) / hemWidth d - n)

namespace Sheet

variable (h : Sheet d)
include h

theorem tab_loop (hm : IntK m) (n i : K) (x : KV 4) :
    tab d n (loopIndex d i m) (shiftT (m*d.booth.period) x) = tab d n i x := by
  rw [tab, h.label_period hm, h.edge_loop, h.edge_loop_next, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]
  rfl

omit [Bell.WindowTheory]

theorem tab_loc (ne : tab d n i x ≠ 0) : SectionAt d i (n*hemWidth d) x := by
  obtain ⟨k, l⟩ := mul_ne_zero_iff.mp ne
  have step {a} (g : K.smoothTransition (a / hemWidth d - n) ≠ 0) :
      n * hemWidth d ≤ a := (le_div_iff₀ h.hem_pos).mp (le_of_not_gt fun lt =>
        g (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr lt.le)))
  exact ⟨by karith [step k], by karith [step l]⟩

theorem tab_one (s : SectionAt d i ((n+1)*hemWidth d) x) : tab d n i x = 1 := by
  have step {a} (g : (n+1)*hemWidth d ≤ a) : 1 ≤ a / hemWidth d - n := by
    karith [(le_div_iff₀ h.hem_pos).mpr g]
  rw [tab, K.smoothTransition.one_of_one_le (step (by karith [s.1])),
    K.smoothTransition.one_of_one_le (step (by karith [s.2])), mul_one]

theorem lift_tab {A R : Type} [Reps A R] {s : Set A} {f : A → K} {g : A → KV 4}
    (n : K) (i : LiftsOn f s) (x : LiftsOn (label d ∘ g) s) :
    LiftsOn (fun a => tab d n (f a) (g a)) s := by
  have a := (lift_edge d).comp i (fun _ _ => trivial)
  have b := (lift_edge d).comp (i.add (.const 1)) (fun _ _ => trivial)
  have c {u} (k : LiftsOn u s) := ((k.div (.const _) (fun _ _ => h.hem_pos.ne')).sub
    (.const n)).smoothTransition
  exact (c (x.sub a)).mul (c (b.sub x))

end Sheet

theorem Weather.fr_tab [Tools] (w : Weather d e r) (pn : Price 0 n) {s : Set (KV 4)}
    (sub : s ⊆ d.booth.Ice e) (cell : ∀ x ∈ s, Cell d i x) :
    Fringe ((wall r).pad s) 0 (tab d n i) := by
  let P := (wall r).pad s
  have ar {g} (m : P.Path g) : Arc (label d ∘ g) :=
    ((w.texture .flat true).Q.path (m.mono (Lace.pad_set sub))).plot.1.apply 0
  have pr {a : K} (h : a ∈ Icc (-10) 10) : Price 0 a :=
    (Price.ofNat 10).of_abs_le ((abs_le.mpr h).trans (le_abs_self _))
  have a : Fringe P 0 (fun x => label d x - edge d i) :=
    ⟨(w.lift_label.mono sub).sub (.const _), fun h => pr (w.cell_loc (cell _ h)).1,
      fun m => (ar m).sub (.const _)⟩
  have b : Fringe P 0 (fun x => edge d (i+1) - label d x) :=
    ⟨.sub (.const _) (w.lift_label.mono sub), fun h => pr (w.cell_loc (cell _ h)).2,
      fun m => Arc.sub (.const _) (ar m)⟩
  have p : Price 0 (hemWidth d) := by unfold hemWidth; zprice [w.pitch]
  have u {f : Dye} (k : Fringe P 0 f) :=
    (((k.div (.const p) (fun _ _ => w.hem_low)).mono (show 0 ≤ _ by rw [sub_self])).sub
      (.const pn)).smoothTransition
  exact ((u a).mul (u b)).zleft

/-! ## Joining arbitrary fields -/

def ticket (d : Day) (x : KV 4) := (exists_nearest (row d x)).choose

section

variable {B : Type} [AddCommGroup B] [Module K B]

def join (d : Day) (n : K) (f : KV 4 → B) (x : KV 4) :=
  tab d n (ticket d x) x • f (shiftT (jump d (ticket d x)) x)

namespace Sheet

variable (h : Sheet d)
include h

theorem ticket_cell (x : KV 4) : Cell d (ticket d x) x :=
  h.cell (exists_nearest _).choose_spec

theorem tab_zero (hn : 1 ≤ n) (hi : IntK i) (c : Cell d j x) (ne : i ≠ j) :
    tab d n i x = 0 := by
  by_contra nz
  exact ne (h.cell_eq hi ((h.tab_loc nz).mono (by karith [hn * h.hem_pos])) c)

theorem joined (hn : 1 ≤ n) (f : KV 4 → B) (c : Cell d i x) :
    join d n f x = tab d n i x • f (shiftT (jump d i) x) := by
  rw [join]
  by_cases eq : ticket d x = i
  · rw [eq]
  have k := h.ticket_cell x
  rw [h.tab_zero hn k.int c eq, h.tab_zero hn c.int k (Ne.symm eq), zero_smul, zero_smul]

omit h [Bell.WindowTheory] in
theorem shift_cancel (a b : K) (x : KV 4) : shiftT (a-b) (shiftT b x) = shiftT a x := by
  funext i; fin_cases i
  · change x 0 + b + (a-b) = x 0+a; karith
  all_goals rfl

theorem join_loop {s} (hn : 1 ≤ n) (f : KV 4 → B) : Loops d s (join d n f) := by
  rintro a ⟨m, hm, rfl⟩ x _
  have c := h.ticket_cell x
  rw [Function.comp_apply, h.joined hn f (h.cell_loop c hm), h.tab_loop hm,
    h.jump_loop c.int hm, shift_cancel]
  rfl

end Sheet

omit [Bell.WindowTheory] in
theorem lift_shift {A R : Type} [Reps A R] {s : Set A} {a : A → K} {x : A → KV 4}
    (h : LiftsOn a s) (g : LiftsOn x s) : LiftsOn (fun y => shiftT (a y) (x y)) s := by
  refine .pi fun i => ?_
  fin_cases i
  · exact (g.apply 0).add h
  · exact g.apply 1
  · exact g.apply 2
  · exact g.apply 3

omit [Bell.WindowTheory] in
theorem local_fr {A R : Type} [Reps A R] [Prices A] [Arcs A] {f : KV 4 → A} {l : Lace} {s}
    (h : LiftsOn f s) (g : ∀ x ∈ s, Fringe (l.pad (s ∩ disc l.r x)) p f) :
    Fringe (l.pad s) p f :=
  ⟨h, fun hx => (g _ hx).price ⟨hx, mem_disc_self⟩,
    fun m => (g _ (m.maps zero_mem_delta)).arc
      ⟨m.plot, fun _ ht => ⟨m.maps ht, (m.plot.2 ht).high⟩⟩⟩

variable [Tools] [Prices B] [Arcs B] [Cart B]
  {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem Weather.fr_join {f : KV 4 → B}
    (w : Weather d e r) (hn : 1 ≤ n) (pn : Price 0 n)
    (hf : Fringe ((wall r).pad (path d e)) p f) :
    Fringe ((wall r).pad (d.booth.Ice e)) p (join d n f) := by
  refine local_fr (liftsOn_of_nearest w.lift_row ?_) ?_
  · refine ((w.lift_tab n LiftsOn.id.snd (g := Prod.fst) (w.lift_label.comp LiftsOn.id.fst
      (fun _ hx => hx.1))).smul
      (hf.lift.comp (lift_shift (w.lift_jump.comp LiftsOn.id.snd
        (fun _ hx => hx.2.int)) LiftsOn.id.fst)
        (fun _ hx => w.move (w.cell hx.2) hx.1))).congr ?_
    exact fun _ hx => (w.joined hn f (w.cell hx.2)).symm
  · intro x hx
    obtain ⟨i, hi⟩ := exists_nearest (row d x)
    have c : ∀ y ∈ d.booth.Ice e ∩ disc r x, Cell d i y :=
      fun _ hy => w.cell_disc hi hy.2
    exact ((w.fr_tab pn inter_subset_left c).smul (hf.comp
      (map_shift (fun _ hy => w.move (c _ hy) hy.1)))).zleft.congr
      (fun _ hy => (w.joined hn f (c _ hy)).symm)

end

/-! ## Seam support -/

def Seam (d : Day) (q : K) : Prop :=
  ∃ j ∈ d.booth.ringZ, IntK (j/2) ∧ d.booth.Opal j 0.05 q

def hook (d : Day) : Dye := fun x => 1 - join d 3 (fun _ => (1:K)) x

theorem Sheet.hook_loop (h : Sheet d) {s} : Loops d s (hook d) :=
  Loops.sub (u := fun _ => (1:K)) (fun _ _ _ _ => rfl)
    (h.join_loop (show (1:K) ≤ 3 by karith) _)

theorem Sheet.seam (h : Sheet d) (hi : IntK i)
    (loc : |label d x - edge d i| ≤ 0.05*d.booth.pitch) : Seam d (label d x) := by
  obtain ⟨j, hj, n, hn, e⟩ := h.bell.wrap (twice hi)
  have u : j/2 = i-n*(d.booth.beats/2) := by karith [e]
  refine ⟨_, hj, u.symm ▸ hi.sub (hn.mul h.good.ticks.beats_int),
    h.bell.opal ⟨n, hn, ?_⟩⟩
  rwa [sub_sub, ← h.bell.center_period, ← e]

theorem Sheet.hook_cell (h : Sheet d) (c : Cell d i x) :
    hook d x = 1 - tab d 3 i x := by
  rw [hook, h.joined (show (1:K) ≤ 3 by karith) _ c, smul_eq_mul, mul_one]

theorem Sheet.hook_support (h : Sheet d) (ne : hook d x ≠ 0) :
    Seam d (label d x) := by
  obtain ⟨i, hi⟩ := exists_nearest (row d x)
  have k := h.section_nearest hi
  have a : (3+1)*hemWidth d ≤ 0.05*d.booth.pitch := by
    unfold hemWidth; karith [h.good.ticks.pitch_pos]
  have b : 0 ≤ (3+1)*hemWidth d := by karith [h.hem_pos]
  by_cases lo : edge d i + ((3+1)*hemWidth d) ≤ label d x
  · by_cases up : label d x ≤ edge d (i+1) - ((3+1)*hemWidth d)
    · rw [h.hook_cell (h.cell hi), h.tab_one ⟨lo, up⟩, sub_self] at ne
      exact absurd rfl ne
    · exact h.seam (hi.int.add .one) (le_trans (abs_le.mpr
        ⟨by karith [up], by karith [k.2, b]⟩) a)
  · exact h.seam hi.int (le_trans (abs_le.mpr
      ⟨by karith [k.1, b], by karith [lo]⟩) a)

variable [Tools]

namespace Weather

variable (w : Weather d e r)
include w

theorem fr_hook : Fringe ((wall r).pad (d.booth.Ice e)) 0 (hook d) :=
  (Fringe.const .one).sub (w.fr_join (by karith) (Price.ofNat 3) (Fringe.const .one))

theorem hook_single (ne : hook d x ≠ 1) :
    ∃ i, ∀ y ∈ disc r x, Cell d i y ∧ tab d 1 i y = 1 := by
  obtain ⟨i, hi⟩ := exists_nearest (row d x)
  rw [w.hook_cell (w.cell hi)] at ne
  have nz : tab d 3 i x ≠ 0 := fun g => ne (by rw [g, sub_zero])
  exact ⟨i, fun _ hy => ⟨w.cell_disc hi hy, w.tab_one
    ((w.step (w.tab_loc nz) hy).mono (by karith [w.hem_pos]))⟩⟩

end Weather

variable {f k v : Field4} {μ : Pot}

theorem Weather.single (w : Weather d e r) (ne : hook d x ≠ 1)
    (k : Field4) (μ : Pot) :
    ∃ a, Slides d.booth.period a ∧
      MapsTo (shiftT a) (d.booth.Ice e ∩ disc r x) (path d e) ∧
      EqOn (join d 1 k) (k ∘ shiftT a) (disc r x) ∧
      EqOn (join d 1 μ) (μ ∘ shiftT a) (disc r x) := by
  obtain ⟨i, h⟩ := w.hook_single ne
  refine ⟨_, w.jump_slide (h x mem_disc_self).1.int,
    fun _ hy => w.move (h _ hy.2).1 hy.1, ?_, ?_⟩
  all_goals
    intro y hy
    rw [w.joined le_rfl _ (h y hy).1, (h y hy).2, one_smul]
    rfl

namespace Trek

variable (t : Trek d e r p q f k v μ) (w : Weather d e r)
include t w

theorem suit : Suits d e r p (join d 1 k) :=
  Roll.suits ⟨w.fr_join le_rfl .one t.roll.fr,
    fun _ hx => (t.roll.sym (w.move (w.ticket_cell _) hx)).smul _⟩ (w.join_loop le_rfl _)

theorem pot_join : Fringe ((wall r).pad (d.booth.Ice e)) p (join d 1 μ) :=
  w.fr_join le_rfl .one t.pot

theorem soft_join (x : KV 4) (hx : x ∈ d.booth.Ice e) : (join d 1 μ x).2 = 0 := by
  rw [join, Prod.smul_snd, t.soft _ (w.move (w.ticket_cell _) hx), smul_zero]

end Trek

/-! ## Repairing over the seams on a collar -/

variable {l : Lace} {s : Set (KV 4)}

omit [Bell.WindowTheory] [Tools] in
theorem Brim.clip (h : Brim l s) (x : KV 4) : Brim l (s ∩ disc l.r x) where
  fit := h.fit
  exact _ hy := h.exact hy.1
  cl _ _ hy n := ⟨h.cl hy.1 n, n.high.sub_trans hy.2⟩

omit [Bell.WindowTheory] in
theorem Bay.cut_disc (h : Bay d l s ℓ) (x : KV 4) :
    Bay d l (s ∩ disc l.r x) ℓ := by
  refine h.crop ⟨h.clip x, ?_⟩ inter_subset_left
  intro y b hy hb
  have m := h.contract hy.1 hb
  refine ⟨m, High.sub_trans ?_ hy.2⟩
  have k := (h.priceZ hy.1).high h.gap
  have v := high_setZ (y := y) h.fit.r0 (h.exact hy.1) mem_disc_self
    (k.price.mono h.fit.r0) (((h.priceZ m).high h.gap).sub k)
  rwa [h.z_contract hy.1 hb, setZ_self] at v

omit [Bell.WindowTheory] in
theorem Weather.path_brim (w : Weather d e r) : Brim (wall r) (path d e) :=
  w.zone.toBrim.time (plate_mosaic ..)

def splice (d : Day) (ℓ : ℝ) (k u : Field4) : Field4 :=
  join d 1 k + mask (dusk ℓ) (coat 3 u - join d 1 k)

structure Splice (d : Day) (e : K) (r ℓ p : ℝ) (μ ν : Pot) (u : Field4) : Prop where
  width : Width ℓ
  gap : r < ℓ
  sails : Sails d (wall r) (d.booth.Ice e ∩ pocket ℓ) (p-1) u
  trace : ∀ x, z x = 0 → u x = song d (join d 1 μ) x
  loops : Loops d (d.booth.Ice e ∩ pocket ℓ) u
  prints : Prints d ν (coat 3 u)

theorem Trek.splice_ready [Silk.Ward]
    (t : Trek d e r p q f k v μ) (w : Weather d e r)
    (width : Width ℓ) (lt : r < ℓ) :
    ∃ ν u, Stored p r d.booth.trueSpace ν ∧ (∀ x, (ν x).2 = 0) ∧
      Splice d e r ℓ p μ ν u := by
  obtain ⟨ν, u, h, j, a, b, c, g⟩ := w.perform width lt (t.pot_join w) (t.soft_join w)
    (w.join_loop le_rfl _)
  exact ⟨_, _, h, j, width, lt, a, b, c, g⟩

variable {ν : Pot} {u : Field4}

omit [Tools] [Bell.WindowTheory] in
theorem splice_inner (d : Day) (k u : Field4) (hx : x ∈ slot ℓ) :
    splice d ℓ k u x = coat 3 u x := by
  rw [splice, Pi.add_apply, mask, dusk_one hx, one_smul, Pi.sub_apply, add_sub_cancel]

namespace Splice

variable (g : Splice d e r ℓ p μ ν u) (w : Weather d e r)
include g w

omit [Bell.WindowTheory] in
theorem prints_splice (k : Field4) : Prints d ν (splice d ℓ k u) :=
  g.prints.congr (w.flap g.width).inner (fun _ hz => ⟨ice_wall hz, wall_slot ℓ hz⟩)
    (fun _ hx => (splice_inner d k u hx.2).symm)

variable (t : Trek d e r p q f k v μ)
include t

theorem suit : Suits d e r (p-1) (splice d ℓ k u) := by
  have wan := (t.suit w).mono (show p-1 ≤ p by rlinear)
  have f := w.flap g.width
  exact wan.add ((f.roll ((g.sails.roll f.outer).sub
    (wan.roll.crop inter_subset_left))).suits
      (f.loops loops_dusk ((g.loops.coated _).sub (wan.loops.crop inter_subset_left))))

theorem inside (mk : Markable d ν q) (le : q ≤ p+d.k-2)
    (quiet : Hush (d.booth.Ice e) r f) (hx : x ∈ d.booth.Ice e) (h : x ∈ slot ℓ) :
    Price (q-1) (f x + vary d (splice d ℓ k u) x) := by
  rw [quiet ⟨hx, pocket_slot g.gap (slot_pocket h)⟩, Pi.zero_apply, zero_add]
  have a := w.reach.crop (w.flap g.width).inner inter_subset_left
  rw [a.vary_eq ((g.suit w t).roll.crop inter_subset_left)
    (fun _ hy => splice_inner d k u hy.2) ⟨hx, h⟩]
  exact (w.from_markable g.width g.gap g.sails g.prints mk
    (by rlinear [le])).price ⟨hx, slot_pocket h⟩

/-- Off the seams the spliced field still solves by local comparison,
including where its wall splice is transitioning. -/
theorem apart [Silk.Ward] (lf : Loops d (d.booth.Ice e) f)
    (hx : x ∈ d.booth.Ice e) (ne : hook d x ≠ 1) :
    Price (q-1) (f x + vary d (splice d ℓ k u) x) := by
  obtain ⟨a, ha, M, ek, em⟩ := w.single ne k μ
  have flap := w.flap g.width
  have sub := w.reach.crop (w.zone.clip x) inter_subset_left
  have cut := flap.cut (flap.inner.clip x) (flap.outer.clip x)
  let U := (d.booth.Ice e ∩ pocket ℓ) ∩ disc r x
  have b : Bay d (wall r) U ℓ := (w.bay g.width g.gap).cut_disc x
  have maps : MapsTo (shiftT a) U (path d e ∩ slot r) :=
    fun _ hy => ⟨M ⟨hy.1.1, hy.2⟩, pocket_slot g.gap hy.1.2⟩
  have sail := (g.sails.restrict (Lace.pad_set inter_subset_left)).sub
    (t.sails.shift w.toSheet ha maps) b.toBrim
  have seed : ∀ y ∈ U, z y = 0 → Price q ((u - v ∘ shiftT a) y) := by
    intro y hy hz
    rw [Pi.sub_apply, g.trace y hz, w.song_shift hz ha
      ((t.pot_join w).holAt w.zone.cozy hy.1.1)
      (t.pot.holAt w.path_brim.cozy (maps hy).1)
      ((b.evs hy).mono fun _ h _ => em h.2)]
    exact t.song _ (maps hy).1 hz
  have r₁ := (sail.lev.roll (sail.mark b b.zero seed)).coated b.toBrim 3
  have patch : Roll (wall r) U q (coat 3 u - join d 1 k) :=
    r₁.congr fun _ hy => by
      rw [coat, Pi.sub_apply, smul_sub, Pi.sub_apply, ek hy.2, Function.comp_apply,
        Function.comp_apply, t.inner (maps hy)]
      rfl
  have patch' := cut.roll patch
  have jn : Roll (wall r) (d.booth.Ice e ∩ disc r x) p (join d 1 k) :=
    (t.suit w).roll.crop inter_subset_left
  have i : x ∈ d.booth.Ice e ∩ disc r x := ⟨hx, mem_disc_self⟩
  rw [splice, sub.vary_add jn patch' i, Pi.add_apply, ← add_assoc,
    sub.vary_eq jn (ek.mono inter_subset_right) i, w.vary_shift ha,
    ← lf ha hx]
  exact ((t.ok.price (M i)).mono (by rlinear)).add
    (((patch'.vary sub).price i).mono (by rw [w.fee]; rlinear (expand := [Width]) [w.width]))

end Splice

/-! ## Remainder supported on seams only -/

structure Parcel (d : Day) (e : K) (r p q : ℝ) (f : Field4) : Prop
    extends Freight d e r p q f where
  support : ∀ x ∈ d.booth.Ice e, f x ≠ 0 → Seam d (label d x)

omit [Bell.WindowTheory] [Tools] in
theorem Suits.mask {a : Dye}
    (hf : Suits d e r p f) (ha : Fringe ((wall r).pad (d.booth.Ice e)) 0 a)
    (la : Loops d (d.booth.Ice e) a) :
    Suits d e r p (mask a f) :=
  Roll.suits ⟨(ha.smul hf.roll.fr).zleft, fun _ hx => (hf.roll.sym hx).smul _⟩
    (hf.loops.mask la)

theorem Weather.skim {r' : ℝ} {h : Field4}
    (w : Weather d e r) (width : Width r') (lt : r < r')
    (hf : Freight d e r p q f)
    (le : q ≤ p+d.k-2)
    (hh : Suits d e r (p-1) h)
    (small : ∀ x ∈ d.booth.Ice e, x ∈ pocket r' ∨ hook d x ≠ 1 →
      Price (q-1) (f x + vary d h x)) :
    ∃ k, Parcel d e r' (p-2) (q-2) k ∧ Accounts d (d.booth.Ice e) (q-2) f k h := by
  let a : Dye := fun x => (1 - dusk r' x) * hook d x
  let k := mask a (f + vary d h)
  have fa : Fringe ((wall r).pad (d.booth.Ice e)) 0 a :=
    (((Fringe.const .one).sub (w.zone.fr_dusk width.lt.le)).mul w.fr_hook).zleft
  have sk : Suits d e r (p-2) k :=
    ((hf.toSuits.mono (by rlinear)).add ((w.vary_suits hh).mono (by rlinear))).mask fa
      (fun _ ha _ hx => congrArg _ (w.hook_loop ha hx))
  have acc : Accounts d (d.booth.Ice e) (q-1) f k h := by
    constructor
    intro x hx
    change Price _ (_ - a x • (f x + vary d h x))
    by_cases c : x ∈ pocket r' ∨ hook d x ≠ 1
    · exact (small _ hx c).sub (((fa.price hx).smul (small _ hx c)).mono (by rlinear))
    · push Not at c
      have ax : a x = 1 := by
        simp [a, dusk_zero (w.pos width hx) c.1, c.2]
      rw [ax, one_smul, sub_self]
      exact .zero
  refine ⟨k, ⟨⟨sk.restrict Subset.rfl lt.le, ?_, ?_⟩, ?_⟩, acc.mono (by rlinear)⟩
  · intro x hx
    simp [k, mask, a, dusk_one hx.2]
  · refine (acc.paid w.reach hf.roll sk.roll hh.roll (hf.paid.mono ?_) ?_).mono ?_
    all_goals rw [w.fee]; rlinear (expand := [Width]) [le, w.width]
  · intro x hx ne
    exact w.hook_support (fun hz => ne (by simp [k, mask, a, hz]))

theorem Weather.stitch [Silk.Ward] {r' : ℝ}
    (w : Weather d e r) (width : Width r') (lt : r < r')
    (t : Trek d e r p q f k v μ)
    (hf : Freight d e r p q f) (le : q ≤ p+d.k-2) :
    ∃ (ν : Pot) (h : Field4),
      Stored p r d.booth.trueSpace ν ∧ (∀ x, (ν x).2 = 0) ∧
      Suits d e r' (p-1) h ∧ Prints d ν h ∧
      (Markable d ν q →
        ∃ g, Parcel d e r' (p-2) (q-2) g ∧ Accounts d (d.booth.Ice e) (q-2) f g h) := by
  obtain ⟨z, a, b⟩ := exists_between lt
  obtain ⟨ν, u, S, H, g⟩ := t.splice_ready w
    ⟨w.width.1.trans a.le, b.le.trans width.2⟩ a
  have su := g.suit w t
  refine ⟨_, _, S, H, su.restrict Subset.rfl lt.le, g.prints_splice w k, fun mk =>
    w.skim width lt hf le su ?_⟩
  rintro x hx (p | off)
  · exact g.inside w t mk le hf.hush hx (pocket_slot b p)
  · exact g.apart w t hf.loops hx off

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG
