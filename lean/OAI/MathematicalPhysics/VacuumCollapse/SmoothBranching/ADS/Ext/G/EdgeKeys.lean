module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.EdgeSunrise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Opal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
Next in ignition (ADS gcompiler): phases, clipping the incoming
waves, and collecting all our keys.

# Comparing incoming and current phases

To compare individual waves in the compiler startup, we will
use the same oscillation (on the same leg). Thus we absorb the
incoming phase discrepancy into the amplitudes.

We prove this discrepancy has price at least zero. Use the two
eikonal tests and bootstrap along rays, starting with a coarse
price. On each improvement the radial integral recovers the
price from the wall value and the eikonal defects, up to a term
using the preceding estimate paid for by a small factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section
namespace Ignite
open scoped KArith

open ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd Matrix

variable [Zoom]

/-- Label set for today. -/
abbrev list (d : Day) := (notes d.toStage d.now).set

/-- Working cover for one leg of a current note. -/
def glint (d : Day) (l : Label K) (i : Bool) (x : KV 4) : Prop :=
  d.booth.Opal l.slot.chord 0.79 (d.pencil.q i x)

/-- Incoming phase minus canonical phase. -/
def mist (d : Day) (w : Cache K KC) (l : Label K) (i : Bool) (x : KV 4) : K :=
  w.phase l x i - d.currentPhase l i x

variable {d : Day} {w : Cache K KC} {l : Label K} {i : Bool} {x : KV 4}

namespace Draft
variable (h : Draft d w)
include h

theorem ret_mem : d.ret ∈ Icc (-1) 1 :=
  ⟨(neg_nonpos.mpr zero_le_one).trans h.ground.mem.1, h.ground.mem.2⟩

theorem iceBelt [SpoolTheory] : Belt σG wallFee (d.booth.Ice d.ret) :=
  belt_ice h.good.ticks h.good.frugal ⟨by rarith, by unfold wallFee; rarith⟩ h.ret_mem

theorem seaBelt [SpoolTheory] : Belt σG wallFee (d.booth.Sea d.ret) :=
  belt_sea h.good.ticks h.good.frugal ⟨by rarith, by unfold wallFee; rarith⟩ h.ret_mem

theorem dom [SpoolTheory] (hx : x ∈ d.booth.Ice d.ret) : x ∈ d.booth.Dom d.ret :=
  ice_disc_dom h.good.ticks h.good.frugal h.ret_mem hx h.ret_mem.2 mem_disc_self

theorem q_near (i x) : Price 100 (d.pencil.q i x - d.seed.pen.q i x) :=
  (h.pen_near.Q i x 0).mono (by rw [show (0.27 : ℝ) = 27/100 by norm_num]; rarith [h.big])

theorem q_hol (i x) : Hol (d.pencil.q i) (disc σG x) := by
  refine (((((h.ground.fleet.recv .flat).hol x).mono
    (disc_anti (show σG/2 ≤ σG by rarith))).apply i).add Hol.id).congr ?_ |>.apply 0
  intro y _
  exact sub_add_cancel ..

omit h in
private theorem row_price [ArcTheory] {p r : ℝ} {f : KV 4 → K} (hf : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) : Price (p-r) (Bell.row f x) := by
  intro i
  have v : Price 0 (Pi.single i 1 : KV 4) := by
    intro j
    rw [Pi.single_apply]
    split
    exact .one
    exact .zero
  exact (hf.price_difZ_disc hp mem_disc_self v).mono (by rarith)

omit h in
private theorem row_sub [ArcTheory] {f g : KV 4 → K} (hf : HolAt f x) (hg : HolAt g x) :
    Bell.row f x - Bell.row g x = Bell.row (fun y => f y - g y) x :=
  funext fun _ => (hf.difZ_sub hg _).symm

theorem dq_near [ArcTheory] (i x) : Price 99 (d.pencil.dq i x - d.seed.pen.dq i x) := by
  have a := h.q_hol i x
  have b : Hol (d.seed.pen.q i) (disc σG x) :=
    (Hol.id.add (((h.good.ready.recv.hol x).mono (disc_anti (by rarith))).apply i)).apply 0
  rw [show d.pencil.dq i x - d.seed.pen.dq i x =
    Bell.row (fun y => d.pencil.q i y - d.seed.pen.q i y) x from row_sub ⟨_, a⟩ ⟨_, b⟩]
  exact (row_price (a.sub b) (fun _ _ => h.q_near ..)).mono (by rarith)

variable [Bell.WindowTheory]

theorem listen (a : glint d l i x) : d.listening i l.slot.chord x :=
  h.ground.windows.opal_mono (by norm_num) a

theorem opal_here (l : Label K) (i x c) : d.booth.Opal l.slot.chord c (d.pencil.q i x) ↔
    d.booth.Opal l.slot.chord c (d.seed.pen.q i x) :=
  h.ground.opal_stable _ _ ((h.q_near ..).high (by rarith))

theorem glint_wide (a : glint d l i x) : d.seed.Here l i (Check.wide false) x :=
  h.ground.windows.opal_near (by norm_num [Check.wide]) ((h.opal_here l i x 0.79).mp a)

theorem chord_int [Catalyst.Theory] (hl : l ∈ list d) : IntK l.slot.chord :=
  (h.ground.windows.ring.mp (h.kit.label hl).slotFacts.chord).1

end Draft

/-- Polarization for the phase bootstrap. -/
private theorem polar {G : Sq 4 K} (h : G.IsSymm) (k k' v : KV 4) (j : K) :
    j * (2 * ((k-k') ⬝ᵥ (G *ᵥ v))) =
      k ⬝ᵥ (G *ᵥ k) - k' ⬝ᵥ (G *ᵥ k') -
        (k-k') ⬝ᵥ (G *ᵥ ((k - j • v) + (k' - j • v))) := by
  have e : k' ⬝ᵥ (G *ᵥ k) = k ⬝ᵥ (G *ᵥ k') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, e]
  ring

private theorem dot {a b : KV 4} {p q : ℝ} (ha : Price p a) (hb : Price q b) :
    Price (p+q) (a ⬝ᵥ b) :=
  Price.sum (fun i _ => (ha i).mul (hb i))

private theorem improve {G : Sq 4 K} {j : K} {v k k' : KV 4} {p : ℝ}
    (h : G.IsSymm) (hp : Price 0 G) (hj : Low (-1) j)
    (a : Price (-9/10) (k - j • v, k ⬝ᵥ (G *ᵥ k)))
    (b : Price (-9/10) (k' - j • v, k' ⬝ᵥ (G *ᵥ k')))
    (c : Price (p - wallFee) (k-k')) (s : p ≤ 0) :
    Price (p + 1/20) ((k-k') ⬝ᵥ (G *ᵥ v)) := by
  have r : Price (p+1/20-1) (j * (2 * ((k-k') ⬝ᵥ (G *ᵥ v)))) := by
    rw [polar h]
    exact ((a.snd.sub b.snd).mono (by rarith [s])).sub
      ((dot c (hp.mulVec (a.fst.add b.fst))).mono (by unfold wallFee; rarith))
  have e := half.mul (hj.inv.mul r)
  rw [inv_mul_cancel_left₀ hj.ne_zero, inv_mul_cancel_left₀ (by norm_num)] at e
  exact e.mono (by rarith)

theorem inv_shift [ArcTheory] {m n : Sq 4 K} (hm : Price 0 m) (hd : ExactPrice 0 m.det)
    {p : ℝ} (hp : 0 < p) (h : Price p (m-n)) :
    Price p (m⁻¹ - n⁻¹) := by
  have f : Fringe (Pad.whole (disc 0 m)) 0 (fun u => u) :=
    .whole .id (fun u hu => by simpa using hm.add (mem_disc.mp hu).price) .id
  have d := f.det
  rw [mul_zero] at d
  have dt : Hol Matrix.det (disc 0 m) := fun _ a b => d.arc ⟨a, b⟩
  have dd : ∀ u ∈ disc 0 m, ExactPrice 0 u.det := by
    intro u hu
    have k := dt.high_sub_disc (fun _ => d.price) hu mem_disc_self (mem_disc.mp hu)
    rw [sub_zero, add_zero] at k
    simpa using hd.add k
  have b := f.invMatrix (fun u hu => (dd u hu).low)
  have t : Hol Inv.inv (disc 0 m) := fun _ x y => b.arc ⟨x, y⟩
  exact (t.price_sub_disc (fun _ => b.price) mem_disc_self (h.sub_symm.high hp) h).mono (by rarith)

theorem dif_row [ArcTheory] {f : KV 4 → K} (h : HolAt f x) (v : KV 4) :
    difZ f x v = Bell.row f x ⬝ᵥ v := by
  have e : ∑ i, v i • Pi.single i 1 = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← e, h.difZ_dir_sum]
  exact Finset.sum_congr rfl fun i _ => (h.difZ_dir_smul ..).trans (mul_comm ..)

namespace Draft

variable [ArcTheory] [SpoolTheory] [Catalyst.Theory] [PorchTheory] [Bell.WindowTheory]
    (h : Draft d w)

include h

private theorem incoming (hl : l ∈ list d) (hx : x ∈ d.booth.Ice d.ret) (a : glint d l i x) :
    let k := w.dphase l i x
    Price (-9/10) (k - d.now.labelHz 1 l • d.pencil.dq i x,
      k ⬝ᵥ ((d.g x)⁻¹ *ᵥ k)) := by
  intro k
  have t : x ∈ d.seed.Lane d.e ∪ Check.Collar false 1 := by
    rw [ice_eq_union] at hx
    rcases hx with u|u
    exact .inr (yard_collar u)
    exact .inl (h.sea_lane u)
  have b := ((h.tests.waves l hl).leg i).phase x t (h.glint_wide a)
  unfold Cache.phaseError at b
  rw [show Check.phaseGain false 1 - 1 = -9/10 by norm_num [Check.phaseGain]] at b
  constructor
  · have L : Price (-2) (d.now.labelHz 1 l) :=
      ((Price.mon (-1)).mul ((h.kit.label hl).slotFacts.tone l.leaf)).mono (by rarith)
    refine b.fst.sub_trans ?_
    rw [← smul_sub]
    exact (L.smul (h.dq_near i x).sub_symm).mono (by rarith)
  · have kid : Price (-3) k :=
      let f := (h.phase i).fixLeft hl
      (row_price (f.hol_disc Mesh.cozy_disc_univ (mem_univ x)) (fun _ _ => f.price trivial)).mono
        (by change _ ≤ -2 - σG; rarith)
    have firm := h.ground.report.metric (h.dom hx)
    have g := inv_shift firm.price firm.det (by rarith [h.big]) (h.g_near x)
    have j := dot kid (g.mulVec kid)
    rw [Matrix.sub_mulVec, dotProduct_sub] at j
    simpa only [show w.dphase l i x = k from rfl, add_sub_cancel] using
      b.snd.add (j.mono (by rarith [h.big]))

end Draft

abbrev page (d : Day) := Pad.loose (list d)
abbrev rink (d : Day) := Mesh.wall σG (d.booth.Ice d.ret)
abbrev wavePad (d : Day) := (page d).prod (rink d).pad

theorem current_phase (B : d.Singles) (i) :
    Fringe (wavePad d) (-2) (fun t => d.currentPhase t.1 i t.2) :=
  ((B.current.fringe .id (mapsTo_id (list d)) i).mono (by norm_num)).restrict
    (Pad.prod_mono le_rfl (Mesh.pad_mono ⟨Subset.rfl, fun _ _ _ e => e.1⟩))

namespace Draft

variable (h : Draft d w) (B : d.Singles)
include h

theorem phase_in (i) :
    Fringe (wavePad d) (-2) (fun t => w.phase t.1 t.2 i) :=
  (h.phase i).restrict (Pad.prod_mono le_rfl (Mesh.pad_mono
    ⟨subset_univ _, fun _ _ _ e => e.1⟩))

include B

theorem mist_fringe (i) :
    Fringe (wavePad d) (-2) (fun t => mist d w t.1 i t.2) :=
  (h.phase_in i).sub (current_phase B i)

variable [ArcTheory] [SpoolTheory] [Catalyst.Theory] [PorchTheory] [Bell.WindowTheory]
    (hl : l ∈ list d)

include hl

private theorem ray {p : ℝ} (hp : p ≤ 0)
    (prev : ∀ y ∈ d.booth.Ice d.ret, glint d l i y → Price p (mist d w l i y))
    (hx : x ∈ d.booth.Ice d.ret) (a : glint d l i x) :
    Price (p + 1/20) (difZ (mist d w l i) x (d.pencil.ray d.g i x)) := by
  have c := h.iceBelt.cozy
  have f := ((h.mist_fringe B i).fixLeft hl).hol_disc c hx
  have eq : w.dphase l i x - Bell.row (d.currentPhase l i) x = Bell.row (mist d w l i) x :=
    row_sub (((h.phase_in i).fixLeft hl).holAt c hx)
      (((current_phase B i).fixLeft hl).holAt c hx)
  rw [dif_row ⟨_, f⟩, ← eq]
  have g := h.ground.report.metric (h.dom hx)
  refine improve g.symm.inv g.inv ((h.kit.label hl).slotFacts.hz_low l.leaf)
    (h.incoming hl hx a)
    ((B.current.phase i hl x hx (h.listen a)).mono (by norm_num)) ?_ hp
  rw [eq]
  exact row_price f fun y hy => prev y (c.sub hx (c.disc hx hy))
    ((h.ground.opal_disc _ _ .flat i (r := wallFee) (by unfold wallFee; rarith) hy).mpr a)

end Draft

section
variable [ArcTheory] [SpoolTheory] [IntegrationTheory] [GenericTheory]

/-- Recover price from radial derivative and value at wall
(only keeping chart-time fixed throughout). -/
private theorem along {p r s q : ℝ} {S : Set (KV 4)} (b : Belt r s S)
    (z₀ : 0 ∈ z '' S) {f : KV 4 → K} (h : Fringe (Mesh.cord r s S).pad q f)
    (hx : x ∈ S)
    (wall : ∀ y ∈ S, y 0 = x 0 → z y = 0 → Price p (f y))
    (flow : ∀ y ∈ S, y 0 = x 0 → Price p (difZ f y (-AxK.dr y))) :
    Price p (f x) := by
  have e t : setZ t x 0 = x 0 := by
    change x 0 + (_ : K) • (0 : K) = _
    rw [smul_zero, add_zero]
  rw [← sub_add_cancel (f x) (f (setZ 0 x)), ← h.draw_difZ b z₀ hx]
  refine Price.add ?_ (wall _ (b.setZ_mem hx z₀) (e _) (b.z_set hx z₀))
  have s : (boxZ 0 (z x)).set ⊆ z '' S := by
    rw [boxZ_set_k]
    exact b.seg z₀ (mem_image_of_mem _ hx)
  rw [← zero_add p, draw]
  refine price_integralZ_finite ?_
    ((b.lift_set hx (h.diff_var b.cozy b.fringe_dr.neg).lift).mono s)
    (fun _ ht => flow _ (b.setZ_mem hx (s ht)) (e _))
  rw [boxZ_mass_k, sub_zero]
  exact b.fringe_z.price hx

namespace Draft

variable [Catalyst.Theory] [PorchTheory] [Bell.WindowTheory]
    (h : Draft d w) (B : d.Singles) (hl : l ∈ list d)

include h B hl

private def Claim (d : Day) (w : Cache K KC) (l : Label K) (i : Bool) (p : ℝ) : Prop :=
  ∀ x ∈ d.booth.Ice d.ret, glint d l i x → Price p (mist d w l i x)

private theorem step {p : ℝ} (hp : p ≤ 0)
    (prev : Claim d w l i p) : Claim d w l i (p + 1/20) := by
  intro x hx a
  have r := h.ground.report
  have t := (r.ice (r := σG) (by rarith) ⟨le_rfl, h.ret_mem.2⟩).texture .flat i
  have c := r.chart .flat i
  have f := (h.mist_fringe B i).fixLeft hl
  let P := d.pencil.P i
  have eq (y) (hy : y ∈ d.booth.Ice d.ret) (e : y 0 = d.pencil.q i x) :
      d.pencil.q i (P y) = d.pencil.q i x :=
    (congrFun (c.QP y (h.dom hy)) 0).trans e
  have cover y (hy : y ∈ d.booth.Ice d.ret) (e : y 0 = d.pencil.q i x) : glint d l i (P y) := by
    rw [glint, eq y hy e]; exact a
  rw [← c.PQ x (h.dom hx)]
  refine along h.iceBelt (image_mono yard_subset_ice (anchor_zero wallFee_pos))
    (x := d.pencil.Q i x) (f := fun y => mist d w l i (P y))
    (f.comp t.P) (t.Q.maps hx) ?_ ?_
  · intro y hy e hz
    have j : z (P y) = 0 := (congrArg (_ - ·) (c.P_rad y (h.dom hy))).trans hz
    change Price _ (mist d w l i (P y))
    rw [mist, B.current.wall l i j]
    exact (((h.tests.waves _ hl).leg i).wall _ j (h.glint_wide (cover y hy e))).mono
      (by simp only [Check.phaseGain, Bool.cond_false]; rarith [hp])
  · intro y hy e
    have close : d.booth.Close d.ret (d.pencil.q i x) :=
      h.ground.windows.close (h.chord_int hl)
        (h.ground.windows.opal_near (d' := 1) (by norm_num) a)
        (by linarith only [h.ret_mem.2])
    have u : HolAt P y := by
      have s := ((h.ground.fleet.send .flat).hol y).apply i
      exact ⟨_, (s.add Hol.id).congr fun _ _ => sub_add_cancel ..⟩
    have v := f.holAt h.iceBelt.cozy (t.P.maps hy)
    have flow := (r.jacobi .flat i (h.dom hy) (e.symm ▸ close)).flow
    have atP := r.ray (t := .flat) (i := i) (h.dom (t.P.maps hy))
      ((eq y hy e).symm ▸ close)
    erw [v.difZ_comp u, u.difZ_dir_neg, v.difZ_dir_neg, flow, v.difZ_dir_smul]
    exact ((atP.speed.low.inv.smul (h.ray B hl hp prev (t.P.maps hy) (cover y hy e))).mono
      (by rarith)).neg

/-- On the working window we can absorb the discrepancy into amplitudes. -/
theorem mist_price (hx : x ∈ d.booth.Ice d.ret) (a : glint d l i x) :
    Price 0 (mist d w l i x) := by
  have j (n : ℕ) (hn : (n:ℝ) ≤ 40) : Claim d w l i (-2 + n/20) := by
    induction n with
    | zero =>
      push_cast
      rw [zero_div, add_zero]
      exact fun _ hy _ => ((h.mist_fringe B i).fixLeft hl).price hy
    | succ n ih =>
      rw [Nat.cast_succ] at hn ⊢
      rw [add_div, ← add_assoc]
      exact h.step B hl (by rarith [hn]) (ih (by rarith [hn]))
  exact (j 40 (by norm_num) x hx a).mono (by norm_num)

end Draft

end

/-! ## A smooth clip for one leg

The cache is allowed support errors; the stability argument for
the waves uses fields strictly supported on working windows.
Here we make a smooth clip. Together with the phase discrepancy
result this allows for a direct comparison with canonical
responses; we have slow amplitudes after demodulating, with
harmless errors at the required precision.
-/

/-- Union of three clips. -/
def visor (b : Ticks K) (j q : K) : K :=
  let w c := 1 - b.window j (q + c)
  let t := (3/8)*b.pitch
  1 - w 0 * (w t * w (-t))

private theorem visor_one {b : Ticks K} (w : b.Windows)
    {j q} (a : b.Near j (5/8) q) : visor b j q = 1 := by
  obtain ⟨n, hn, k⟩ := a
  rw [abs_le] at k
  unfold visor
  dsimp only
  rw [sub_eq_self, mul_eq_zero, mul_eq_zero, add_zero]
  by_cases e : q - b.center j - n*b.period < -(1/4)*b.pitch
  · right; left
    exact sub_eq_zero.mpr (w.window_in ⟨n, hn, abs_le.mpr (by
      constructor <;> karith [k.1, e])⟩).symm
  by_cases f : (1/4)*b.pitch < q - b.center j - n*b.period
  · right; right
    exact sub_eq_zero.mpr (w.window_in ⟨n, hn, abs_le.mpr (by
      constructor <;> karith [k.2, f])⟩).symm
  left
  rw [not_lt] at e f
  exact sub_eq_zero.mpr (w.window_in ⟨n, hn, abs_le.mpr (by
    constructor <;> karith [e, f])⟩).symm

private theorem visor_zero {b : Ticks K} (w : b.Windows) (hp : 0 < b.pitch)
    {j q} (a : ¬ b.Opal j 0.79 q) : visor b j q = 0 := by
  have k (c : K) (l : -(3/8*b.pitch) ≤ c) (r : c ≤ 3/8*b.pitch) :
      b.window j (q + c) = 0 := by
    by_contra ne
    obtain ⟨n, hn, e⟩ := w.window_out ne
    rw [abs_le] at e
    exact a (w.opal ⟨n, hn, abs_le.mpr (by
      rw [show (0.79 : K) = 79/100 by norm_num]
      constructor <;> karith [l, r, e.1, e.2, hp])⟩)
  have h : 0 ≤ 3/8*b.pitch := mul_nonneg (by norm_num) hp.le
  have g := neg_le_self h
  unfold visor
  dsimp only
  rw [k 0 (neg_nonpos.mpr h) h, k _ g le_rfl, k _ le_rfl g]
  norm_num

/-- Clip itself. -/
def clip (d : Day) (l : Label K) (i : Bool) (x : KV 4) : K :=
  visor d.booth.toTicks l.slot.chord (d.pencil.q i x)

/-- Label-event window. -/
def pane (d : Day) (i : Bool) : Set (Label K × KV 4) :=
  {t | glint d t.1 i t.2}

namespace Draft

variable [Bell.WindowTheory]
    (h : Draft d w)

include h

theorem clip_one (a : d.seed.Here l i (Check.thin false) x) :
    clip d l i x = 1 :=
  visor_one h.ground.windows
    (h.ground.windows.opal_near (by norm_num [Check.thin])
      ((h.opal_here l i x _).mpr (h.ground.windows.opal a)))

theorem clip_zero (a : ¬ glint d l i x) :
    clip d l i x = 0 :=
  visor_zero h.ground.windows h.ground.ticks.pitch_pos a

omit [Bell.WindowTheory] in
theorem q_tile {t} (s : Deck.Slides d.booth.trueSpace t) (i x) :
    d.pencil.q i (x+t) = d.pencil.q i x + t 0 := by
  have a := ((h.ground.fleet.recv .flat).tile.weaken d.booth.space_true)
  have e := congrFun (congrFun (a s x) i) 0
  change d.pencil.q i (x+t) - (x 0 + t 0) = d.pencil.q i x - x 0 at e
  linear_combination e

theorem clip_tile (l i) : Tiles d.booth.trueSpace (clip d l i) := by
  intro t s x
  obtain ⟨j, hj, rfl⟩ := d.booth.slides_trueSpace.mp s
  unfold clip
  rw [h.q_tile s]
  have k (c : K) :
      d.booth.window l.slot.chord (d.pencil.q i x + j*d.booth.period + c) =
      d.booth.window l.slot.chord (d.pencil.q i x + c) := by
    rw [add_right_comm, h.ground.windows.window_period _ _ hj]
  unfold visor
  dsimp only
  rw [show vec4 (j*d.booth.period) 0 0 0 0 = j*d.booth.period from rfl]
  rw [k, k, k]

omit h [Bell.WindowTheory] in
private theorem compWin {A A₀ : Type} [Reps A A₀] {S : Set A} {f : K → K → K} {a b : A → K}
    (l : Lifts (Function.uncurry f)) (p : LiftsOn a S) (q : LiftsOn b S) :
    LiftsOn (fun t => f (a t) (b t)) S :=
  l.comp (p.pair q) (mapsTo_univ ..)

variable [PorchTheory]

private theorem window (i : Bool) (c : K) :
    Fringe (wavePad d) 0
      (fun t => d.booth.window t.1.slot.chord (d.pencil.q i t.2 + c)) := by
  have v := h.ground.windows
  have Q : (wavePad d).Map (rink d).pad (fun t => d.pencil.Q i t.2) :=
    ((h.ground.report.ice (by rarith) ⟨le_rfl, h.ret_mem.2⟩).texture .flat i).Q.comp .right
  have lp : Low 0 d.booth.pitch := by
    simpa using h.ground.frugal.pitch.inv (inv_ne_zero h.ground.ticks.pitch_pos.ne')
  refine ⟨compWin v.window_lifts LiftsOn.id.fst.fst.fst.snd.fst
    ((Q.lift.apply 0).add (.const _)),
    fun _ => Price.one.of_le (v.window_mem ..).1 (v.window_mem ..).2, ?_⟩
  intro g hg
  have a := (Q.path hg).plot
  have k : Arc (fun t => d.booth.window (g 0).1.slot.chord (d.pencil.q i (g t).2 + c)) := by
    refine v.window_hol _ (d.pencil.q i (g 0).2 + c) lp ((a.1.apply 0).add (.const _))
      (fun t ht => ?_)
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact ((high_pi_iff.mp (a.2 ht).1) 0).mono (by rarith)
  exact k.congr fun t ht => by rw [show (g t).1 = (g 0).1 from hg.fst.plot t ht]

theorem clip_hem (i : Bool) : Hem (wavePad d) (pane d i) 0 (fun t => clip d t.1 i t.2) := by
  have o : Fringe (wavePad d) 0 (fun _ => (1 : K)) := .const .one
  refine ⟨o.sub (((o.sub (h.window i _)).mul
    ((o.sub (h.window i _)).mul (o.sub (h.window i _)))).mono (by rarith)), ?_⟩
  exact fun _ => h.clip_zero

theorem still (i : Bool) : (wavePad d).Still (pane d i) := by
  intro g hg t ht
  change glint d (g t).1 i (g t).2 ↔ _
  rw [show (g t).1 = (g 0).1 from hg.fst.plot t ht]
  exact h.ground.opal_disc _ _ .flat i (by rarith) (hg.snd.plot.2 ht).1

end Draft

section

variable {A A₀ Y Y₀ : Type} [Reps A A₀] [Reps Y Y₀]
    [Prices Y] [Arcs Y]

/-- Slow after demodulation, supported. -/
def Charged [Zero Y] [SMul KC Y] (P : Pad A) (W : Set A) (φ : A → K) (p : ℝ) (f : A → Y) : Prop :=
  Hem P W p (fun a => KC.wave (-φ a) • f a)

private theorem charge_clip [AddCommGroup Y] [Module K Y] [Module KC Y] [Cart Y]
    [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
    [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀] [ArcTheory] [ElemTheory]
    {P : Pad A} {W : Set A} {φ ψ c : A → K} {f : A → Y} {p : ℝ}
    (s : P.Still W)
    (h : Hem P W 0 c) (d : Fringe (P.cut W) 0 (fun a => ψ a - φ a))
    (u : Fringe P p f) :
    Charged P W φ p (fun a => c a • KC.wave (ψ a) • f a) := by
  have v := (h.smul_cut d.wave s).smul u
  rw [add_zero, zero_add] at v
  refine v.congr (fun a _ => ?_)
  dsimp only
  rw [smul_comm (KC.wave _) (c _), smul_assoc, smul_smul, ← KC.wave_add, neg_add_eq_sub]
end

section
variable (d : Day)

abbrev tone (i : Bool) (t : Label K × KV 4) := d.currentPhase t.1 i t.2
abbrev chord (t : Label K × KV 4) := tone d true t + -tone d false t
abbrev seatPair (t : Label K × TS K) := (t.1, d.booth.seat t.2)
abbrev peep (i : Bool) := seatPair d ⁻¹' pane d i
abbrev beep (i : Bool) := tone d i ∘ seatPair d

abbrev mat := (page d).prod (Mesh.wall σG Yard).pad
abbrev reed := (page d).prod d.soloReel.pad

variable (w : Cache K KC)

def vy (l : Label K) (i : Bool) (x : KV 4) : Paint KC :=
  clip d l i x • w.leg l i x
def vm (l : Label K) (x : KV 4) : Paint KC :=
  clip d l true x • w.mixed l x
def vg (l : Label K) (i : Bool) (x : KV 4) : Sq 4 KC :=
  clip d l i x • w.dg l i x
def va (l : Label K) (i : Bool) (x : TS K) : KC :=
  clip d l i (d.booth.seat x) • w.da d.booth.toTicks l i x

theorem wavePad_disc :
    wavePad d ≤ (page d).prod (Mesh.disc σG univ).pad :=
  Pad.prod_mono le_rfl (Mesh.pad_mono ⟨subset_univ _, fun _ _ _ e => e.1⟩)

theorem mat_le : mat d ≤ wavePad d :=
  Pad.prod_mono le_rfl (Mesh.pad_mono ⟨yard_subset_ice, fun _ _ => Subset.rfl⟩)
end

namespace Draft

variable [PorchTheory]
    (h : Draft d w)
include h

theorem seat_pair [ArcTheory] [ElemTheory] :
    (reed d).Map (wavePad d) (seatPair d) :=
  .pair .left ((h.optics.plain.seat_map_ice h.optics.abs_le (by rarith)).comp .right)

variable [SpoolTheory] [Bell.WindowTheory]

theorem glint_yard (i j) (hx : x ∈ Yard) :
    glint d l i x ↔ glint d l j x :=
  h.ground.opal_wall _ _ .flat i j hx

variable [ArcTheory] [Catalyst.Theory] [IntegrationTheory] [GenericTheory]
    (B : d.Singles)

include B

private theorem mist_cut (i) :
    Fringe ((wavePad d).cut (pane d i)) 0
      (fun t => w.phase t.1 t.2 i - tone d i t) :=
  (h.mist_fringe B i).cut.reprice
    (fun _ a => h.mist_price B a.1.1 a.1.2 a.2)

variable [ElemTheory]

theorem vy_slow (i) :
    Charged (wavePad d) (pane d i) (tone d i) (94/100*d.k)
      (fun t => vy d w t.1 i t.2) :=
  charge_clip (h.still i) (h.clip_hem i) (h.mist_cut B i)
    ((h.coat le_rfl i).restrict (wavePad_disc _))

theorem vg_slow (i) :
    Charged (wavePad d) (pane d i) (tone d i) (94/100*d.k)
      (fun t => vg d w t.1 i t.2) :=
  charge_clip (h.still i) (h.clip_hem i) (h.mist_cut B i)
    ((h.geom le_rfl i).restrict (wavePad_disc _))

theorem va_slow (i) :
    Charged (reed d) (peep d i) (beep d i) (94/100*d.k)
      (fun t => va d w t.1 i t.2) :=
  charge_clip ((h.still i).preimage h.seat_pair) ((h.clip_hem i).comp h.seat_pair)
    ((h.mist_cut B i).comp ((h.seat_pair.mono_left Pad.cut_le).cut (fun _ a => a.2)))
    ((h.light le_rfl i).restrict (Pad.prod_mono le_rfl
      (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))))

theorem vm_slow :
    Charged (mat d) (pane d true) (chord d) (188/100*d.k)
      (fun t => vm d w t.1 t.2) := by
  refine charge_clip ((h.still true).mono (mat_le _))
    ((h.clip_hem true).restrict (mat_le _)) ?_
    ((h.cross le_rfl).restrict ((mat_le d).trans (wavePad_disc _)))
  have k i := (((h.mist_fringe B i).restrict (mat_le d)).cut (T := pane d true)).reprice
    (fun _ a => h.mist_price B a.1.1 (yard_subset_ice a.1.2)
      ((h.glint_yard true i a.1.2).mp a.2))
  exact ((k true).sub (k false)).congr fun _ _ =>
    (sub_sub_sub_comm ..).trans (by rw [sub_eq_add_neg _ (d.currentPhase _ false _)])

end Draft

private theorem trim {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [PriceGroup Y]
    [PriceSMul K Y] {y : Y} {c : K} {p : ℝ} {R : Prop}
    (hc : Price 0 c) (in_clip : R → c = 1) (outside : ¬R → Price p y) :
    Price p (c • y - y) := by
  by_cases h : R
  · rw [in_clip h, one_smul, sub_self]
    exact .zero
  exact ((hc.smul (outside h)).mono (by rarith)).sub (outside h)

namespace Draft
variable (h : Draft d w)
include h

omit h in
private theorem single : 26/10*d.k ≤ Check.single false 1 d.k := by
  simp only [Check.single, Bool.cond_false]; rarith

variable [Bell.WindowTheory] [PorchTheory] (hl : l ∈ list d)
include hl

omit [PorchTheory] in
theorem vg_tile (i) : Tiles d.booth.trueSpace (vg d w l i) := by
  intro t s y
  rw [vg, vg, Cache.dg, Cache.dg, h.clip_tile _ _ s,
    (h.tests.bounds.phase.tile _ hl).weaken d.booth.space_true s,
    (h.tests.bounds.geom.tile _ hl).weaken d.booth.space_true s]

theorem clip_price (i) (hx : x ∈ d.booth.Ice d.ret) :
    Price 0 (clip d l i x) :=
  (h.clip_hem i).price (x := (l, x)) ⟨hl, hx⟩

theorem vg_err (i) (hx : x ∈ d.booth.Sea d.ret) :
    Price (26/10*d.k) (vg d w l i x - w.dg l i x) :=
  trim (h.clip_price hl i hx.1) h.clip_one
    (fun a => (((h.tests.waves l hl).leg i).g_off _ (h.sea_lane hx) a).mono single)

theorem va_err (i) {x} (hx : x ∈ d.booth.Reel d.ret) :
    Price (26/10*d.k) (va d w l i x - w.da d.booth.toTicks l i x) :=
  trim (h.clip_price hl i (Booth.reel_ice hx)) h.clip_one
    (fun a => (((h.tests.waves l hl).leg i).a_off _ (h.reel_rink hx) a).mono single)

theorem vy_err (i) (hx : x ∈ Yard) :
    Price (26/10*d.k) (vy d w l i x - w.leg l i x) :=
  trim (h.clip_price hl i (yard_subset_ice hx)) h.clip_one
    (fun a => (((h.tests.waves l hl).leg i).leg_off _ (yard_collar hx) a).mono single)

theorem vm_err (hx : x ∈ Yard) :
    Price (304/100*d.k) (vm d w l x - w.mixed l x) :=
  trim (h.clip_price hl true (yard_subset_ice hx)) h.clip_one
    (fun a => (((h.tests.waves l hl).leg true).mixed_off _ (yard_collar hx) a).mono
      (by simp only [Check.mean, Bool.cond_false]; rarith))

end Draft

end Ignite
end

/-!
# Keys for ignition

Here we draw on the single-mode solver (`Mono`) for the estimates
for ignition. We always test with phases for the current catalyst.
The operator hypotheses (such as symbol tests) will be satisfied
when restricting support, using canonical windows (`pane`, etc.).

Regularity widths used:

* σ: incoming amplitudes and a gauge solve; the output soft shift.
* 3σ: amplitudes, soft corrections from current solves;
  comparisons by key estimates use at least this width.
* finer (1000): simple price calculations, without removing phases.

The first two use wall geometry where applicable.
-/

section
namespace Ignite

open ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

/-- Bundle of results we call upon throughout ignition. -/
class Engine where
  arc : ArcTheory
  elem : ElemTheory
  generic : GenericTheory
  integration : IntegrationTheory
  letter : Letter.Theory
  catalyst : Catalyst.Theory
  bell : Bell.Theory
  window : Bell.WindowTheory
  spool : SpoolTheory
  porch : PorchTheory
  mono : Mono.Theory
  pool : Respond.SurfPool

attribute [instance_reducible] Engine.porch
attribute [scoped instance] Engine.arc Engine.elem Engine.generic Engine.integration
  Engine.letter Engine.catalyst Engine.bell Engine.window Engine.spool Engine.porch
  Engine.mono Engine.pool

variable [Zoom]

/-! ## On removing phases -/

theorem restore {Y : Type} [MulAction KC Y] (a : K) (y : Y) :
    KC.wave a • KC.wave (-a) • y = y := by
  rw [← mul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]

theorem pay_wave {Y : Type} [Prices Y] [SMul KC Y] [PriceSMul KC Y]
    {y : Y} {p : ℝ} (a : K) (h : Price p y) : Price p (KC.wave a • y) :=
  ((Price.wave _).smul h).mono (by rarith)

namespace Charged
variable {A A₀ Y Y₀ : Type} [Reps A A₀] [Reps Y Y₀] [Prices Y] [Arcs Y]
    {P : Pad A} {W W' : Set A} {φ : A → K} {p : ℝ} {f g : A → Y}

section
variable [Zero Y] [SMul KC Y] (h : Charged P W φ p f)
include h

theorem hem : Hem P W p (fun a => KC.wave (-φ a) • f a) := h

theorem mono {q} (k : q ≤ p) : Charged P W φ q f :=
  h.hem.mono k

theorem congr (e : EqOn f g P.s) : Charged P W φ p g :=
  h.hem.congr fun _ hx => congrArg _ (e hx)

theorem widen (s : P.s ∩ W ⊆ W') : Charged P W' φ p f :=
  ⟨h.hem.toFringe, fun a b => h.hem.vanish a (fun c => b (s ⟨a, c⟩))⟩

theorem restrict {Q} (s : Q ≤ P) : Charged Q W φ p f :=
  h.hem.restrict s
end

variable [AddCommGroup Y] [Module KC Y] (h : Charged P W φ p f)
include h

theorem vanish {a} (ha : a ∈ P.s) (b : a ∉ W) : f a = 0 := by
  rw [← restore (φ a) (f a), h.hem.vanish ha b, smul_zero]

theorem narrow (s : ∀ a ∈ P.s, a ∉ W' → f a = 0) : Charged P W' φ p f :=
  ⟨h.hem.toFringe, fun a b => by rw [s _ a b, smul_zero]⟩

theorem price [PriceSMul KC Y] {a} (ha : a ∈ P.s) : Price p (f a) :=
  restore (φ a) (f a) ▸ pay_wave _ (h.hem.price ha)

variable [Module K Y] [Cart Y] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

theorem add (k : Charged P W φ p g) :
    Charged P W φ p (fun a => f a + g a) :=
  (h.hem.add k.hem).congr fun _ _ => (smul_add ..).symm

theorem sub (k : Charged P W φ p g) :
    Charged P W φ p (fun a => f a - g a) :=
  (h.hem.sub k.hem).congr fun _ _ => (smul_sub ..).symm

theorem scale [SMulCommClass KC K Y] {q} {b} (u : Fringe P q (b : A → K)) :
    Charged P W φ (q+p) (fun a => b a • f a) :=
  (u.smul_hem h.hem).congr fun _ _ => (smul_comm ..).symm

end Charged

open Mono

abbrev span (d : Day) {X : Type} [Arcs X] (M : Mesh X) :=
  (page d).prod M.pad

abbrev thin {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] (S : Set X) := Mesh.disc 1000 S

abbrev desk (d : Day) {X : Type} (M : Mesh X) (W : Set (Label K × X)) :
    Desk (Label K) X :=
  { P := page d, M := M, W := W }

variable {d : Day} {l : Label K}

section

variable {X X₀ : Type} [Reps X X₀] [Sub X] [Prices X] [Arcs X]

structure Space (M : Mesh X) : Prop where
  cozy : M.Cozy
  low : M.cost ≤ 1

/-- A phase on a working space. -/
structure Dial (d : Day) (M : Mesh X) (φ : Label K × X → K) : Prop
    extends Space M where
  ready : Fringe (span d M) (-2) φ

end

variable {X X₀ Y Y₀ : Type}

section Space
variable [AddCommGroup X] [Prices X] [PriceGroup X] {M : Mesh X}

omit [Zoom] [PriceGroup X] in
theorem Space.hood (h : Space M) {x} (hx : x ∈ M.s) : disc 1000 x ⊆ M.hood x :=
  (disc_anti (by rarith [h.low])).trans (h.cozy.disc hx)

omit [Zoom] in
theorem Space.smaller (h : Space M) : thin M.s ≤ M :=
  ⟨Subset.rfl, fun _ => h.hood⟩

omit [Zoom] [PriceGroup X] in
theorem Space.disc (h : Space M) {x} (hx : x ∈ M.s) : disc 1000 x ⊆ M.s :=
  (h.hood hx).trans (h.cozy.sub hx)

omit [Zoom] in
theorem Space.fine (h : Space M) : (thin M.s).Cozy :=
  Mesh.cozy_disc fun _ => h.disc

theorem Space.refine [Arcs X] (h : Space M) :
    span d (thin M.s) ≤ span d M :=
  Pad.prod_mono le_rfl (Mesh.pad_mono h.smaller)

end Space

section
variable [Engine] [Reps X X₀] [Reps Y Y₀] [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {M : Mesh X} {φ : Label K × X → K}

theorem Dial.remod (k : Dial d M φ) :
    Fringe (span d (thin M.s)) 0 (fun a => KC.wave (φ a)) :=
  .of_loose k.ready.lift.wave fun _ hl =>
    refine_wave k.cozy k.toSpace.smaller (Mesh.disc_mono (by rarith [k.low]) (subset_univ _))
      (by rarith) (k.ready.fixLeft hl)

variable [AddCommGroup Y] [Module K Y] [Module KC Y] [Prices Y] [Arcs Y] [Cart Y]
    [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
    [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

theorem Charged.raw {W p} {f : Label K × X → Y}
    (h : Charged (span d M) W φ p f) (k : Dial d M φ) :
    Fringe (span d (thin M.s)) p f := by
  have g := k.remod.smul (h.hem.toFringe.restrict k.toSpace.refine)
  rw [zero_add] at g
  exact g.congr fun _ _ => restore ..

end

/-! ## Operator estimates -/
section

variable [Reps X X₀] [Arcs X] {Z Z₀ : Type}
    [Reps Y Y₀] [Prices Y] [Arcs Y] [Zero Y] [MulAction KC Y]
    [Reps Z Z₀] [Prices Z] [Arcs Z] [Zero Z] [MulAction KC Z]

def Opens (d : Day) (M : Mesh X) (W : Set (Label K × X)) (φ : Label K × X → K)
    (L : (X → Z) → X → Y) : Prop :=
  Key (desk d M W) (fun l => Phased M.s (fun x => φ (l, x)) L)

variable {M : Mesh X} {W : Set (Label K × X)} {φ : Label K × X → K}
    {L : (X → Z) → X → Y}

omit [Reps X X₀] [Arcs X] [Reps Y Y₀] [Prices Y] [Arcs Y] [Zero Y]
    [Reps Z Z₀] [Prices Z] [Arcs Z] [Zero Z] in
private theorem testPhased {S : Set X} {ψ : X → K} {f : X → Y} {g : X → Z}
    (eq : EqOn (L g) f S) :
    Phased S ψ L (fun x => KC.wave (-ψ x) • f x) (fun x => KC.wave (-ψ x) • g x) := by
  intro x hx
  simp only [restore]
  exact eq hx

theorem Opens.price [PriceSMul KC Y] [PriceSMul KC Z]
    (k : Opens d M W φ L) (hl : l ∈ list d)
    {g : Label K × X → Z} {p q}
    (h : Charged (span d M) W φ q g)
    (eq : ∀ x ∈ M.s, Price p (L (fun y => g (l, y)) x)) :
    ∀ x ∈ M.s, Price (p - 10) (g (l, x)) := by
  have t := Key.price k (i := l) ⟨hl, trivial⟩
    (fun x hx => pay_wave (-φ (l, x)) (eq x hx)) (h.hem.fixLeft hl) (testPhased (fun _ _ => rfl))
  intro x hx
  rw [← restore (φ (l, x)) (g (l, x))]
  exact pay_wave _ (t x hx)

theorem Opens.unique
    (k : Opens d M W φ L) (hl : l ∈ list d)
    {f g : Label K × X → Z} {p q}
    (h : Charged (span d M) W φ p f) (h' : Charged (span d M) W φ q g)
    (eq : EqOn (L (fun y => f (l, y))) (L (fun y => g (l, y))) M.s) :
    ∀ x ∈ M.s, f (l, x) = g (l, x) := by
  have t := Key.unique k (i := l) ⟨hl, trivial⟩
    (h.hem.fixLeft hl) (h'.hem.fixLeft hl) (testPhased eq) (testPhased (fun _ _ => rfl))
  intro x hx
  simpa only [restore] using congrArg (KC.wave (φ (l, x)) • ·) (t hx)

theorem Opens.solve (k : Opens d M W φ L)
    {f : Label K × X → Y} {p}
    (h : Charged (span d M) W φ p f) :
    ∃ g, Charged (span d M) W φ (p-10) g ∧
      ∀ l ∈ list d, ∀ x ∈ M.s, L (fun y => g (l, y)) x = f (l, x) := by
  obtain ⟨u, hu, e⟩ := Key.solve k (f := fun l x => KC.wave (-φ (l, x)) • f (l, x)) h.hem
  refine ⟨fun t => KC.wave (φ t) • u t.1 t.2, hu.congr ?_, ?_⟩
  · exact fun t _ => by simpa [Function.uncurry] using (restore (-φ t) (u t.1 t.2)).symm
  · exact fun l hl x hx => (e l ⟨hl, trivial⟩ x hx).trans (restore ..)

end

/-! ## Spaces for comparison -/

section

variable (d : Day)

-- Narrow working width 3σ.

abbrev shore := Mesh.wall (3*σG) Yard
abbrev field := Mesh.wall (3*σG) (d.booth.Ice d.ret)
abbrev ocean := Mesh.wall (3*σG) (d.booth.Sea d.ret)
abbrev lens := Mesh.disc (3*σG) (d.booth.Reel d.ret)

-- Wide, also the output material width for ignition.

abbrev gulf := Mesh.wall σG (d.booth.Sea d.ret)

abbrev fee := (94/100:ℝ)*d.k

end

theorem shore_field : shore ≤ field d :=
  Mesh.cord_mono le_rfl le_rfl yard_subset_ice

theorem field_rink : field d ≤ rink d :=
  Mesh.cord_mono (by rarith) le_rfl .rfl

theorem ocean_field : ocean d ≤ field d :=
  Mesh.cord_mono le_rfl le_rfl sea_subset_ice

theorem ocean_gulf : ocean d ≤ gulf d :=
  Mesh.cord_mono (by rarith) le_rfl .rfl

theorem gulf_rink : gulf d ≤ rink d :=
  Mesh.cord_mono le_rfl le_rfl sea_subset_ice

theorem lens_small : lens d ≤ d.soloReel :=
  Mesh.disc_mono (by rarith) .rfl

theorem span_mono [Arcs X] {M N : Mesh X} (a : M ≤ N) : span d M ≤ span d N :=
  Pad.prod_mono le_rfl (Mesh.pad_mono a)

variable [Engine] {w : Cache K KC}

theorem shoreBelt : Belt (3*σG) wallFee Yard :=
  belt_yard wallFee_pos ⟨by rarith, by unfold wallFee; rarith⟩

theorem shore_space : Space shore :=
  ⟨shoreBelt.cozy, by change wallFee ≤ _; unfold wallFee; rarith⟩

namespace Draft
variable (h : Draft d w)
include h

theorem oceanBelt : Belt (3*σG) wallFee (d.booth.Sea d.ret) :=
  belt_sea h.good.ticks h.good.frugal ⟨by rarith, by unfold wallFee; rarith⟩ h.ret_mem

theorem fieldBelt : Belt (3*σG) wallFee (d.booth.Ice d.ret) :=
  belt_ice h.good.ticks h.good.frugal ⟨by rarith, by unfold wallFee; rarith⟩ h.ret_mem

theorem singles : d.Singles := Bell.Theory.singles h.sound

theorem seat_map : (lens d).pad.Map (ocean d).pad d.booth.seat :=
  h.optics.plain.seat_map_sea h.optics.abs_le (by rarith)

theorem seat_far {x} (hx : x ∈ d.booth.Reel d.ret) : 1 < z (d.booth.seat x) :=
  h.optics.plain.seat_z h.optics.abs_le hx

theorem field_dial (i) : Dial d (field d) (tone d i) :=
  ⟨⟨h.fieldBelt.cozy, shore_space.low⟩,
    (current_phase h.singles i).restrict (span_mono field_rink)⟩

theorem shore_dial (i) : Dial d shore (tone d i) :=
  ⟨shore_space, (h.field_dial i).ready.restrict (span_mono shore_field)⟩

theorem chord_dial : Dial d shore (chord d) :=
  ⟨shore_space, (h.shore_dial true).ready.add (h.shore_dial false).ready.neg⟩

theorem gulf_dial (i) : Dial d (gulf d) (tone d i) :=
  ⟨⟨h.seaBelt.cozy, shore_space.low⟩,
    (current_phase h.singles i).restrict (span_mono gulf_rink)⟩

theorem ocean_dial (i) : Dial d (ocean d) (tone d i) :=
  ⟨⟨h.oceanBelt.cozy, shore_space.low⟩, (h.gulf_dial i).ready.restrict (span_mono ocean_gulf)⟩

theorem lens_dial (i) : Dial d (lens d) (beep d i) :=
  ⟨⟨h.reelCozy (by rarith), by change 3 * σG ≤ _; rarith⟩,
    (h.ocean_dial i).ready.comp (.pair .left (h.seat_map.comp .right))⟩

theorem vy_ready (i) :
    Charged (span d shore) (pane d true) (tone d i) (fee d) (fun t => vy d w t.1 i t.2) :=
  ((h.vy_slow h.singles i).restrict (span_mono (shore_field.trans field_rink))).widen
    (fun _ a => (h.glint_yard _ _ a.1.2).mp a.2)

theorem vm_ready :
    Charged (span d shore) (pane d true) (chord d) (2*fee d) (fun t => vm d w t.1 t.2) :=
  ((h.vm_slow h.singles).mono (by unfold fee; rarith)).restrict
    (span_mono (Mesh.cord_mono (by rarith) le_rfl .rfl))

theorem vg_ready (i) :
    Charged (span d (gulf d)) (pane d i) (tone d i) (fee d) (fun t => vg d w t.1 i t.2) :=
  (h.vg_slow h.singles i).restrict (span_mono gulf_rink)

theorem va_ready (i) :
    Charged (span d (lens d)) (peep d i) (beep d i) (fee d) (fun t => va d w t.1 i t.2) :=
  (h.va_slow h.singles i).restrict (span_mono lens_small)

private theorem carol :
    d.Carol (page d) univ (fun l => l.slot.chord) .flat
      (fun i l => d.currentPhase l i) d.currentμ :=
  h.singles.carol .id (mapsTo_id _) true

theorem pane_lined {M} (a : M ≤ rink d) (i) : M.Lined (page d) (pane d i) :=
  ⟨(h.still i).mono (span_mono a), fun _ hx hy =>
    h.ground.opal_disc _ _ .flat i (by rarith) (a.2 hx hy).1⟩

private theorem peep_lined (i) : (lens d).Lined (page d) (peep d i) := by
  have s := (h.still i).preimage h.seat_pair
  refine ⟨s.mono (span_mono lens_small), ?_⟩
  intro l x y hl hx e
  have m : mon σG ∈ delta := (Price.mon σG).high (by rarith)
  let v := mon (-σG) • (y - x)
  have c : d.soloReel.Cozy := h.reelCozy (by rarith)
  have k (t) (a : t ∈ delta) : x + t • v ∈ disc σG x := by
    rw [mem_disc, add_sub_cancel_left]
    exact (High.smul_price (show High 0 t from a)
      ((Price.mon (-σG)).smul (show Price (3*σG) (y-x) from (mem_disc.mp e).price))).mono
      (by rarith)
  have p : d.soloReel.pad.Path (fun t => x + t • v) :=
    ⟨⟨(Arc.const _).add (.smul .id (.const _)),
       fun t ht => by dsimp only; rw [zero_smul, add_zero]; exact k t ht⟩,
      fun t ht => c.sub hx (k t ht)⟩
  have l' : (page d).Path (fun _ => l) := ⟨fun _ _ => rfl, fun _ _ => hl⟩
  simpa [v, smul_smul, ← mon_add] using s (l'.pair p) m

theorem opt_key (i) :
    Opens d (lens d) (peep d i) (beep d i) (Opt d.soloV) := by
  obtain ⟨a, test⟩ := h.carol.optical (D := desk d _ (peep d i)) i le_rfl
    (subset_univ _) lens_small (fun _ _ _ _ => h.listen)
  exact Theory.optical (h.peep_lined i) (h.lens_dial i).cozy
    (by change 3*σG ≤ _; unfold wallFee; rarith) test

end Draft

/-! ## Exterior, with window -/

abbrev surface (d : Day) (r : ℝ) : Exterior :=
  ⟨d.booth, d.g, d.fleet, d.ret, d.ret, r⟩

abbrev phys (d : Day) := (surface d σG).physical
abbrev slice (d : Day) := colorV d.booth.T

/-- Support for augmented wave propagation, leaving out a little
at the wall. -/
abbrev coast (d : Day) (i : Bool) :=
  pane d i ∩ Prod.snd ⁻¹' (Foam (1/5))ᶜ

namespace Draft

variable (h : Draft d w)
include h

omit [Engine] in
theorem ready_surface {r} (hr : r ∈ Icc σG (3*σG)) : (surface d r).Ready :=
  ⟨h.ground, ⟨le_rfl, h.ret_mem.2⟩, hr⟩

theorem axle_key (i) {W} (a : W ⊆ pane d i) (b : (gulf d).Lined (page d) W) :
    Opens d (gulf d) W (tone d i) (Waves.Axle (phys d) (slice d)) := by
  have k := Theory.exterior (D := desk d _ W)
    (h.ready_surface (r := σG) ⟨le_rfl, by rarith⟩) b
  obtain ⟨_, _, pure, str, _⟩ :=
    h.carol.solo (D := desk d (gulf d) W) i le_rfl (subset_univ _)
      (gulf_rink.trans ⟨Subset.rfl, fun _ _ _ t => t.1⟩)
      (fun _ _ _ _ x => h.listen (a x))
  exact k.axle (k.full rfl) pure.toMode str

theorem aug_key (i) :
    Opens d (ocean d) (coast d i) (tone d i) (Waves.Aug (phys d) (slice d)) := by
  let D := desk d (ocean d) (coast d i)
  have e : ocean d ≤ rink d := ocean_gulf.trans gulf_rink
  have b : D.Lined := (h.pane_lined e i).inter
    (.compl (.snd (sat_foam (by simpa only [map_div₀, map_one, map_ofNat] using Price.real (1/5)))))
  have k := Theory.exterior (h.ready_surface ⟨by rarith, le_rfl⟩) b
  obtain ⟨_, _, pure, str, lead⟩ :=
    h.carol.solo (D := D) i le_rfl (subset_univ _)
      (e.trans ⟨Subset.rfl, fun _ _ _ t => t.1⟩)
      (fun _ _ _ _ x => h.listen x.1)
  refine k.pure (t := .flat) (s := i) rfl pure str ?_ lead
  refine ⟨1/5, ⟨by norm_num, by norm_num⟩, fun l hl =>
    ⟨{q | d.booth.Opal l.slot.chord 0.79 q}, ?_, fun _ _ => Iff.rfl⟩⟩
  intro q hq
  have w := h.ground.windows
  obtain ⟨k, hk, hq⟩ := w.opal_near (d := 0.79) (d' := 0.9) (by norm_num) hq
  change ∃ j, IntK j ∧ |q - d.booth.center j| ≤ _
  refine ⟨_ + k*d.booth.beats, (h.chord_int hl).add (hk.mul w.beats_int), ?_⟩
  rw [w.center_period, ← sub_sub]
  exact hq

end Draft

/-! ## Keys for the Yang-Mills wave -/

abbrev conduit (d : Day) := desk d shore (pane d true)

namespace Draft
open Respond
variable (h : Draft d w)
include h

private theorem collar : Collar (conduit d) (3*σG) wallFee :=
  ⟨rfl, h.pane_lined (shore_field.trans field_rink) _, ⟨by rarith, by unfold wallFee; rarith⟩,
    le_rfl⟩

private theorem wick : Wick (conduit d) wallFee :=
  fun _ _ _ _ hx hy => h.ground.opal_setZ _ _ .flat true hx (price_z_yard hy)

private theorem conduitListen (i) :
    (conduit d).On (fun l => d.listening i l.slot.chord) :=
  fun _ _ _ hx a => h.listen ((h.glint_yard true i hx).mp a)

variable {c : Coeff (Paint KC)} (r : Toll d c)
include r

theorem chord_key :
    Opens d shore (pane d true) (chord d) c.yy := by
  obtain ⟨_, _, k, _⟩ :=
    h.singles.duet .id (mapsTo_id (list d)) true false (D := conduit d)
      le_rfl (subset_univ _)
      ((shore_field.trans field_rink).trans ⟨Subset.rfl, fun _ _ _ t => t.1⟩)
      h.conduitListen
  have e : (fun _ : Label K => d.soloG) = fun _ => c.g := by rw [r.g]
  rw [e] at k
  exact (Theory.collar (conduit d) (fun _ => c)).mixed h.collar
    (r.bounds _ ⟨by rarith, le_rfl⟩ rfl).1 k

private theorem bounce_key :
    Key (conduit d) (fun l => PureWall Yard c (d.currentPhase l)) := by
  obtain ⟨_, _, k⟩ :=
    h.carol.bounce (D := conduit d) le_rfl (subset_univ _)
      ((shore_field.trans field_rink).trans ⟨Subset.rfl, fun _ _ _ t => t.1⟩)
      h.conduitListen
  have e : (fun _ : Label K => d.soloG) = fun _ => c.g := by rw [r.g]
  rw [e] at k
  exact (Theory.collar (conduit d) (fun _ => c)).pure h.collar h.wick
    (r.bounds _ ⟨by rarith, le_rfl⟩ rfl).1 k

theorem bounce_price (hl : l ∈ list d)
    {p q : ℝ} {u : Bool → Label K → KV 4 → Paint KC}
    (a : ∀ i, Charged (span d shore) (pane d true) (tone d i) q
      (fun t => u i t.1 t.2))
    (eq : ∀ i, ∀ x ∈ Yard, Price p (c.yy (u i l) x))
    (wall : ∀ x, z x = 0 →
      Price p (Cache.traceZ (u true l) x + Cache.traceZ (u false l) x)) :
    ∀ i, ∀ x ∈ Yard, Price (p - 10) (u i l x) := by
  let φ := d.currentPhase l
  let w x i := KC.wave (-φ i x) • u i l x
  have run : (conduit d).Run l q w :=
    Hem.pi (fun i => (a i).hem.fixLeft hl)
  let f x := (fun i => KC.wave (-φ i x) • c.yy (u i l) x,
    KC.wave (-φ true x) • if z x = 0 then
      Cache.traceZ (u true l) x + Cache.traceZ (u false l) x else 0)
  have t : PureWall Yard c φ f w := by
    constructor
    · exact fun _ => testPhased (fun _ _ => rfl)
    · intro x hx hz
      simp only [w, restore, f, hz, ↓reduceIte]
  have pp : ∀ x ∈ Yard, Price p (f x) := by
    intro x hx
    refine ⟨(fun i => pay_wave _ (eq _ x hx)), pay_wave _ ?_⟩
    split_ifs with hz
    · exact wall x hz
    exact .zero
  intro i x hx
  rw [← restore (φ i x) (u i l x)]
  exact pay_wave _ ((h.bounce_key r).price ⟨hl, trivial⟩ pp run t x hx i)

omit h in
theorem soft_price {p q} {u : KV 4 → Paint KC}
    (a : Fringe shore.pad q u)
    (eq : ∀ x ∈ Yard, Price p (c.yy u x))
    (wall : ∀ x, z x = 0 → Price p (Cache.traceZ u x)) :
    ∀ x ∈ Yard, Price (p - 10) (u x) := by
  let D : Desk K (KV 4) := { P := .loose univ, M := shore, W := univ }
  have rate : 3*σG ∈ Ioo 0 wallFee := ⟨by rarith, by unfold wallFee; rarith⟩
  have b := r.bounds D ⟨by rarith, le_rfl⟩ rfl
  have k := (Theory.collar D (fun _ => c)).soft ⟨rfl, Mesh.Lined.univ, rate, le_rfl⟩
    (fun _ _ _ _ _ _ => Iff.rfl) rate b.1 b.2
  let f x := (c.yy u x, if z x = 0 then Cache.traceZ u x else 0)
  have run : D.Run 0 q u := ⟨a, fun _ j => (j trivial).elim⟩
  refine k.price ⟨trivial, trivial⟩ (f := f) ?_ run
    ⟨fun _ _ => rfl, fun x _ hz => (ite_eq_left hz).symm⟩
  intro x hx
  refine ⟨eq _ hx, ?_⟩
  simp only [f]
  split_ifs with hz
  · exact wall x hz
  exact .zero

end Draft

end Ignite
end

section
namespace Ignite

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

/-! ## Price calculations on a domain

When working locally with the actual waves (phases included),
we tend to use just holomorphy at fine width, and prices. We collect
some helpers for this here.
-/

variable [Zoom]

section
variable {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]

/-- Fine stability. -/
def Firm (S : Set X) := (thin S).Cozy

omit [Zoom] in
theorem Firm.disc {S : Set X} (h : Firm S) {x} (hx : x ∈ S) : disc 1000 x ⊆ S :=
  h.sub hx
end

section
variable {X X₀ Y Y₀ : Type} [AddCommGroup X] [Prices X] [Arcs X] [Prices Y] [Arcs Y]

/-- Price with fine holomorphy. -/
structure Lots (S : Set X) (p : ℝ) (f : X → Y) : Prop where
  hol {x} : x ∈ S → Hol f (disc 1000 x)
  price {x} : x ∈ S → Price p (f x)

variable {S : Set X} {f g : X → Y} {p q : ℝ} {x : X}

namespace Lots

theorem atX (h : Lots S p f) (hx : x ∈ S) : HolAt f x :=
  ⟨_, h.hol hx⟩

theorem restrict (h : Lots S p f) {T} (s : T ⊆ S) : Lots T p f :=
  ⟨fun a => h.hol (s a), fun a => h.price (s a)⟩

theorem reprice (h : Lots S p f) (a : ∀ x ∈ S, Price q (f x)) : Lots S q f :=
  ⟨h.hol, fun e => a _ e⟩

theorem mono (h : Lots S p f) (e : q ≤ p) : Lots S q f :=
  h.reprice fun _ hx => (h.price hx).mono e

theorem mk_diff [AddCommGroup Y] [Module K Y] [Cart Y]
    (hf : Lots S p f) (hg : Lots S q g) {r}
    (a : ∀ x ∈ S, Price r (f x - g x)) : Lots S r (f - g) :=
  ⟨fun hx => (hf.hol hx).sub (hg.hol hx), fun hx => a _ hx⟩

variable [AddCommGroup Y] [Module K Y] [Cart Y]

theorem add (h : Lots S p f) (k : Lots S p g) : Lots S p (f + g) :=
  ⟨fun a => (h.hol a).add (k.hol a), fun a => (h.price a).add (k.price a)⟩

theorem sub (h : Lots S p f) (k : Lots S p g) : Lots S p (f - g) :=
  h.mk_diff k fun _ a => (h.price a).sub (k.price a)

variable [Module K X] [Cart X] [ArcTheory]

theorem dif (h : Lots S p f) (k : Firm S) (hx : x ∈ S) {v} (hv : Price q v) :
    Price (p+q-1000) (difZ f x v) :=
  (h.hol hx).price_difZ_disc (fun _ hy => h.price (k.disc hx hy)) mem_disc_self hv

end Lots

variable [Reps X X₀] [Reps Y Y₀] [PriceGroup X]

theorem lots (k : Firm S) (h : Fringe (thin S).pad p f) : Lots S p f :=
  ⟨fun a => h.hol_disc k a, fun a => h.price a⟩

end

namespace Lots
variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [ArcTheory] {p : ℝ}

section
variable {S : Set (KV 4)} {x : KV 4} {f g : KV 4 → Y}

theorem jet (h : Lots S p f) (k : Firm S) (hx : x ∈ S) :
    Price (p-2000) (bundle x f) :=
  (bundle_price (by rarith) (h.hol hx) (fun _ hy => h.price (k.disc hx hy))).mono (by rarith)

theorem jet_sub (h : Lots S p (f - g)) (k : Firm S) (hx : x ∈ S) (hg : HolAt g x) :
    Price (p-2000) (bundle x f - bundle x g) := by
  rw [← sub_add_cancel f g, bundle_add (h.atX hx) hg, add_sub_cancel_right]
  exact h.jet k hx

omit [ArcTheory] in
theorem trace [Engine] (h : Lots Yard p f) (wall : z x = 0) :
    Price (p-1000) (Cache.traceZ f x) :=
  ⟨(h.price (yard_wall wall)).mono (by rarith),
    (h.dif shore_space.fine (yard_wall wall) (dr_wall wall).neg).mono (by rarith)⟩

end

variable (s : Stage) {S : Set (TS K)} {x : TS K} {f g : OptFields Y}

theorem jetOpt (h : Lots S p f.2) (k : Firm S) (hx : x ∈ S)
    (a : Price p (f.1 (s.booth.seat x))) :
    Price (p-1000) (bundleOpt s x f) :=
  bundleOpt_price s (a.mono (by rarith)) (h.hol hx) (fun _ hy => h.price (k.disc hx hy))

theorem jetOpt_sub (h : Lots S p (f.2 - g.2)) (k : Firm S) (hx : x ∈ S) (hg : HolAt g.2 x)
    (a : Price p (f.1 (s.booth.seat x) - g.1 (s.booth.seat x))) :
    Price (p-1000) (bundleOpt s x f - bundleOpt s x g) := by
  rw [← sub_add_cancel f g, bundleOpt_add s (h.atX hx) hg, add_sub_cancel_right]
  exact jetOpt s h k hx a

end Lots

variable [Engine] {d : Day} {w : Cache K KC}

theorem Charged.lots {X X₀ Y Y₀ : Type} [Reps X X₀] [Reps Y Y₀]
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup Y] [Module K Y] [Module KC Y] [Prices Y] [Arcs Y] [Cart Y]
    [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
    [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {M : Mesh X} {φ : Label K × X → K} {W p} {f : Label K × X → Y}
    (h : Charged (span d M) W φ p f) (k : Dial d M φ) {l} (hl : l ∈ list d) :
    Lots M.s p (fun x => f (l, x)) :=
  Ignite.lots k.toSpace.fine ((h.raw k).fixLeft hl)

theorem yardFirm : Firm Yard := shore_space.fine

namespace Draft
variable (h : Draft d w)
include h

theorem iceFirm : Firm (d.booth.Ice d.ret) := (h.field_dial true).toSpace.fine

theorem seaFirm : Firm (d.booth.Sea d.ret) := (h.gulf_dial true).toSpace.fine

theorem reelFirm : Firm (d.booth.Reel d.ret) := (h.lens_dial true).toSpace.fine

variable {l} (hl : l ∈ list d)
include hl

theorem legLots (i) : Lots Yard (fee d) (w.leg l i) :=
  (lots Mesh.cozy_disc_univ ((h.leg i).fixLeft hl)).restrict
    (subset_univ _)

theorem vyLots (i) : Lots Yard (fee d) (vy d w l i) :=
  (h.vy_ready i).lots (h.shore_dial i) hl

theorem vyDiff (i) :
    Lots Yard (26/10*d.k)
      (vy d w l i - w.leg l i) :=
  (h.vyLots hl i).mk_diff (h.legLots hl i) (fun _ => h.vy_err hl i)

theorem mixedLots : Lots Yard (2*fee d) (w.mixed l) :=
  (lots Mesh.cozy_disc_univ ((h.mixed.mono (by unfold fee; rarith)).fixLeft hl)).restrict
    (subset_univ _)

theorem vmLots : Lots Yard (2*fee d) (vm d w l) :=
  (h.vm_ready).lots (h.chord_dial) hl

theorem vmDiff :
    Lots Yard (304/100*d.k)
      (vm d w l - w.mixed l) :=
  (h.vmLots hl).mk_diff (h.mixedLots hl) (fun _ => h.vm_err hl)

theorem dgLots (i) : Lots (d.booth.Sea d.ret) (fee d) (w.dg l i) :=
  (lots Mesh.cozy_disc_univ ((h.dg i).fixLeft hl)).restrict
    (subset_univ _)

theorem vgLots (i) : Lots (d.booth.Sea d.ret) (fee d) (vg d w l i) :=
  (h.vg_ready i).lots (h.gulf_dial i) hl

theorem vgDiff (i) :
    Lots (d.booth.Sea d.ret) (26/10*d.k)
      (vg d w l i - w.dg l i) :=
  (h.vgLots hl i).mk_diff (h.dgLots hl i) (fun _ => h.vg_err hl i)

theorem daLots (i) : Lots (d.booth.Reel d.ret) (fee d) (w.da d.booth.toTicks l i) :=
  lots h.reelFirm ((h.da h.seat i).fixLeft hl)

theorem vaLots (i) : Lots (d.booth.Reel d.ret) (fee d) (va d w l i) :=
  (h.va_ready i).lots (h.lens_dial i) hl

theorem vaDiff (i) :
    Lots (d.booth.Reel d.ret) (26/10*d.k)
      (va d w l i - w.da d.booth.toTicks l i) :=
  (h.vaLots hl i).mk_diff (h.daLots hl i) (fun _ => h.va_err hl i)

end Draft

end Ignite
end

namespace Letter.Sleeve

open ZoomCalc

variable [Zoom] [ArcTheory] {A B Z W : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Tint Z A] [Hue A Z] [Tint W B] [Hue B W]
    {f : A → B} {x : A} (h : Sleeve x f)

include h

theorem var1_bar (y : Z) :
    var1 f x (Tint.bar y) = Tint.bar (var1 f x y) := by
  apply Tint.ext
  · simp only [var1, tint, Tint.re_pack, Tint.re_bar]
  · simp only [var1, tint, Tint.im_pack, Tint.im_bar, h.holAt.difZ_dir_neg]

variable [AddCommGroup Z] [Tint.Plus Z A] [AddCommGroup W] [Tint.Plus W B]

theorem var1_add (y z : Z) :
    var1 f x (y + z) = var1 f x y + var1 f x z := by
  apply Tint.ext
  · simp only [var1, tint, Tint.re_pack, Tint.re_add, h.holAt.difZ_dir_add]
  · simp only [var1, tint, Tint.im_pack, Tint.im_add, h.holAt.difZ_dir_add]

theorem var1_sub (y z : Z) :
    var1 f x (y - z) = var1 f x y - var1 f x z := by
  rw [eq_sub_iff_add_eq, ← h.var1_add, sub_add_cancel]

end Letter.Sleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
