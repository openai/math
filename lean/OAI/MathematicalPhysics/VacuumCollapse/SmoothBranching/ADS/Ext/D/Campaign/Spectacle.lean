module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Console
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Economy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineSideways
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Pose checks, angular slits and end taper in earlier runs

* Earlier probe families
* Earlier angular guard
* End taper for the middle load
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped XPay

/-!
## Earlier probe families

ADS dann, motion through earlier poses.

The chamber tests include probes of analytic pocket motion at adapted widths.
In Cartesian coordinates we want derivative-closure of the resulting
basis, including when activating extra widths.

* Small isotropic Cartesian translations are affordable **along** such
  motion with a small pocket width loss.
* Arbitrary changes in the sky component of probes are helpful: we get
  exact sky-independence for observables in this chamber.

-/

section

open ZoomCalc Silo.Tabs Geo G G.Wx

variable [Zoom]

/-- If an output is analytic even when an extra parameter varies
arbitrarily, that parameter is silent. -/
theorem silent [ArcTheory] {B A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] (f : K → B → A)
    (h : ∀ a : K → B, Arc (fun t => f t (a t))) {t} (ht : t ∈ delta) (i j) :
    f t i = f t j := by
  classical
  by_contra hij
  let a := fun s => if s = t then i else j
  obtain ⟨p, hp⟩ := exists_exact (sub_ne_zero.mpr hij)
  let g := fun s => f s (a s) - f s j
  have hg : Arc g := (h a).sub (h _)
  have e : g t = f t i - f t j := by simp [g, a]
  have z s (hs : s ≠ t) : g s = 0 := by simp [g, a, hs]
  have m s (_ : s ∈ delta) : Price p (g s) := by
    by_cases hs : s = t
    · rw [hs, e]; exact hp.price
    · rw [z s hs]; exact Price.zero
  let s := t + mon 1
  have hs : s ∈ delta := mem_delta.mpr <|
    (mem_delta.mp ht).add ((ExactPrice.mon 1).price.high zero_lt_one)
  have vs : s ≠ t := (lt_add_of_pos_right _ (mon_pos _)).ne'
  have hp' := hg.high_sub m ht hs
  rw [e, z s vs, sub_zero] at hp'
  exact hp.2 hp'

namespace SkyTest

/-! Families with arbitrary sky history. -/

variable {ι : Type}

/-- Positions tested: `p i` for `s i`. -/
def climate (p : ι → K → K4) (s : ι → Prop) (w : ℝ) : Weather (Fin 3) :=
  iso w ∪ {q | ∃ (i : ι) (a : K → Sky), s i ∧ q = ray (fun t => (a t, p i t))}

variable {p : ι → K → K4} {s : ι → Prop} {w : ℝ}
  {f : State (Fin 3) → KC}

theorem valid : Weather.Valid (climate p s w) := by
  rintro _ (h | ⟨i, a, _, rfl⟩)
  · exact iso_valid w _ h
  · exact arc_legal

theorem wide (h : Cue (climate p s w) f) : UniformZ w f :=
  h.uniform Set.subset_union_left

theorem heard (h : Cue (climate p s w) f) {i} (hi : s i) (a : K → Sky) :
    Arc (fun t => f (a t, p i t)) :=
  h.ray (Or.inr ⟨i, a, hi, rfl⟩)

theorem still [ArcTheory] (h : Cue (climate p s w) f)
    {i} (hi : s i) {t} (ht : t ∈ delta) (a b : Sky) :
    f (a, p i t) = f (b, p i t) :=
  silent (fun t a => f (a, p i t)) (heard h hi) ht a b

theorem mk (h : UniformZ w f)
    (test : ∀ i, s i → ∀ a : K → Sky, Arc (fun t => f (a t, p i t))) :
    Cue (climate p s w) f := by
  refine cue_union.mpr ⟨cue_iso.mpr h, h.lifts, ?_⟩
  rintro _ ⟨i, a, hi, rfl⟩
  exact test i hi a

theorem stable [ArcTheory] [HullTheory] (hp : ∀ i, s i → Arc (p i)) :
    Hull.Stable (Air (climate p s w)) := by
  suffices e : Air (climate p s w) = Hull (Air (climate p s w)) by rw [e]; exact Hull.stable
  ext f
  constructor
  · intro hf; exact Hull.mem hf (fun _ => hf.lifts)
  · intro hf
    refine mk ((hf.elim (Hull.stable_uniform w) fun g hg _ _ => wide hg) ()) ?_
    intro i hi a
    have h := hf.elim (Hull.stable_arc () ((Arc.const (0 : Sky)).pair (hp i hi))) fun _ hg g =>
      ⟨g, heard hg hi _⟩
    refine h.2.congr fun t ht => ?_
    exact (hf.elim (Hull.stable_eqAt () _ () _) fun _ hg g => ⟨g, still hg hi ht _ _⟩).2

theorem translate (h : Cue (climate p s w) f) (d : State (Fin 3))
    (move : ∀ i, s i → ∃ j, s j ∧ Set.EqOn (p j) (fun t => p i t + d.2) delta) :
    Cue (climate p s w) (fun z => f (z + d)) := by
  refine mk ⟨h.lifts.comp (LiftsOn.id.add (.const _)) (fun _ _ => trivial), fun x =>
    ((wide h).hol (x + d)).comp (Hol.id.add (.const d)) ?_⟩ ?_
  · intro y hy
    simpa [disc] using hy
  · intro i hi a
    obtain ⟨j, hj, e⟩ := move i hi
    exact (heard h hj (fun t => a t + d.1)).congr fun t ht => by dsimp only; rw [e ht]; rfl

theorem basis [ArcTheory] [HullTheory] (hp : ∀ i, s i → Arc (p i)) (e : ℝ)
    (move : ∀ d, High e d → ∀ i, s i → ∃ j, s j ∧ Set.EqOn (p j) (fun t => p i t + d) delta) :
    DSL.BasisSet (Air (climate p s w)) where
  toStable := stable hp
  one := valid.const 1
  mul := valid.mul
  hol hf _ x := ⟨_, (wide hf).hol x⟩
  dx {f} h j := by
    let v : State (Fin 3) := (0, Pi.single j 1)
    obtain ⟨r, hr⟩ := exists_price v.2
    convert (stable hp).difZ_of_translations h (fun _ => wide h) v (e+1-r)
      (fun t ht => translate h _ (move _ ((ht.smul hr).high (by linarith)))) using 1
    funext b z
    exact difZ_congr_line (Filter.Eventually.of_forall fun t => by cases z; simp [v])

end SkyTest

variable [Request] [Design] [Forecast]

namespace PoseLegit

variable {y : Slip} {u : K → K4}

theorem bounds (h : PoseLegit y u) :
    y.nextDialPrices.W ≤ kappa y (u 0 2) ∧
      kappa y (u 0 2) ≤ 2 * y.nextDialPrices.δ :=
  ⟨(le_kappa y).mpr ⟨by linarith only [y.nextLadder.W_pos, y.nextLadder.W_δ], h.depth⟩,
    ((le_kappa y).mp le_rfl).1⟩

theorem over_bill (y : Slip) :
    0 < over y ∧ 1000000 * over y ≤ y.nextDialPrices.W := by
  simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
  xpay y.pos []

theorem cost_bill (i : Issue) : 0 ≤ i.cost ∧ 1000000 * i.cost ≤ over i.y := by
  xpay i.y.pos []

theorem width (h : PoseLegit y u) (j : Fin 4) :
    over y ≤ poseWidths y (u 0 2) j ∧
    poseWidths y (u 0 2) j ≤ 2.001 * y.nextDialPrices.δ := by
  fin_cases j <;>
    dsimp [poseWidths] <;> constructor <;>
    linarith only [over_bill y, y.nextLadder.W_δ, h.bounds]

theorem high (h : PoseLegit y u) {t} (ht : t ∈ delta) :
    High (over y) (u t - u 0) :=
  high_pi_iff.mpr fun j => (h.move ht j).mono (h.width j).1

theorem depth_high (h : PoseLegit y u) {t} (ht : t ∈ delta) :
    High y.nextDialPrices.W (u t 2 - u 0 2) := by
  apply (h.move ht 2).mono
  exact h.bounds.1.trans (le_add_of_nonneg_right (over_bill y).1.le)

variable {i : G.Issue}

theorem budget (i : Issue) :
    i.cost < i.y.nextDialPrices.W ∧
    6 * i.cost ≤ over i.y ∧
    i.y.nextDialPrices.W ≤ i.y.nextDialPrices.δ ∧
    2.001 * i.y.nextDialPrices.δ + 3 * i.cost ≤ 2.01 * i.y.nextDialPrices.δ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [cost_bill i, over_bill i.y, i.y.nextLadder.W_δ]

-- Use PoseLegit with year specified by i.

theorem high_level {t} (h : PoseLegit i.y u) (ht : t ∈ delta) :
    High i.cost (u t 2) := by
  simpa only [sub_add_cancel] using
    ((h.depth_high ht).mono (budget i).1.le).add (h.depth.high (budget i).1)

theorem band (h : PoseLegit i.y u) (ci : i.Credible) {t} (ht : t ∈ delta) :
    u t ∈ i.ann.pocketBand :=
  Cove.band ci.regular (h.high_level ht)

theorem cart [ArcTheory] (h : PoseLegit i.y u) (ci : i.Credible) :
    Arc (i.ann.pocketChart ∘ u) :=
  ((Spring.chart ci.regular).hol _ (h.band ci zero_mem_delta)).arc h.arc fun _ ht =>
    (h.high ht).mono (by linarith only [cost_bill i])

end PoseLegit

open PoseLegit
namespace PoseSafe

variable {u v : K → K4} {y : Slip}

private theorem cap (y : Slip) :
    ExactPrice y.nextDialPrices.W (10 * y.nextDial.Hdiam) := by
  have hp : ExactPrice 0 (10 : K) :=
    ⟨Price.ofNat _, fun h => by have := h.abs_lt_mon; norm_num at this⟩
  simpa only [zero_add] using hp.mul y.nextScale.Hdiam

theorem perturb_pose (h : PoseSafe y u) (a : Arc v)
    (hv : ∀ s ∈ delta, High (2.001 * y.nextDialPrices.δ) (v s - u s)) :
    PoseSafe y v := by
  have v0 := hv 0 zero_mem_delta
  have d := (v0.apply 2).mono (show y.nextDialPrices.W ≤ _ by
    linarith only [y.nextLadder.W_pos, y.nextLadder.W_δ])

  have ek := kappa_congr y ((v0.apply 2).mono
    (le_trans (kappa_le _ _) (by linarith only [y.nextLadder.δ_pos])))
  refine ⟨⟨?_, a, fun t ht j => ?_⟩, h.2.perturb (cap y).2 (d.of_abs_le (abs_abs_sub_abs_le_abs_sub ..))⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using d.price.add h.1.depth
  · rw [show poseWidths y (v 0 2) = poseWidths y (u 0 2) by simp only [poseWidths, ek]]
    exact (((hv t ht).apply j).mono (h.1.width j).2).sub_trans <|
      (h.1.move ht j).sub_trans <| ((v0.apply j).mono (h.1.width j).2).sub_symm

theorem level (h : PoseSafe y u) {t} (ht : t ∈ delta) :
    Fuzzy |u t 2| (10 * y.nextDial.Hdiam) :=
  h.2.perturb (cap y).2 ((h.1.depth_high ht).of_abs_le (abs_abs_sub_abs_le_abs_sub ..))

variable {i : G.Issue}

theorem in_halo (h : PoseSafe i.y u) (ci : i.Credible) {t} (ht : t ∈ delta) :
    halo i (i.ann.pocketChart (u t)) := by
  change Fuzzy |i.ann.level _| _
  rw [Cove.level ci.regular (h.1.band ci ht)]
  exact h.level ht

theorem const {u : K4} (h : Fuzzy |u 2| (10 * y.nextDial.Hdiam)) :
    PoseSafe y (fun _ => u) := by
  refine ⟨⟨?_, Arc.const _, fun _ _ j => ?_⟩, h⟩
  · exact (h.price (abs_nonneg _) (cap y).1).of_abs_le (by simp)
  · exact mem_disc_self

theorem halo_pocket (ci : i.Credible) {x} (hx : halo i x) :
    ∃ u, PoseSafe i.y (fun _ => u) ∧ i.ann.pocketChart u = x := by
  change Fuzzy |i.ann.level x| _ at hx
  have p : Price i.y.nextDialPrices.W (i.ann.level x) :=
    (hx.price (abs_nonneg _) (cap _).1).of_abs_le (by simp)
  obtain ⟨u, hu, rfl⟩ := Door.exists_pocket ci.regular
    (Cove.tube ci.regular (p.high (budget i).1))
  rw [Cove.level ci.regular hu] at hx
  exact ⟨u, const hx, rfl⟩

theorem perturb [ArcTheory] (h : PoseSafe i.y u) (ci : i.Credible)
    {r : ℝ} (hr : 2.01 * i.y.nextDialPrices.δ ≤ r)
    {x : K → K4} (hx : Arc x)
    (hnear : ∀ s ∈ delta, High r (x s - i.ann.pocketChart (u s))) :
    ∃ v, PoseSafe i.y v ∧ Set.EqOn (i.ann.pocketChart ∘ v) x delta ∧
      ∀ s ∈ delta, High (r - 3 * i.cost) (v s - u s) := by
  have r₁ : 3 * i.cost ≤ r := by linarith only [hr, budget i, cost_bill i]
  have r₂ : 6 * i.cost ≤ r := by linarith only [hr, budget i, cost_bill i, over_bill i.y]
  let d := fun s => x s - i.ann.pocketChart (u s)
  let v := fun s => Spring.patch i.ann (u s, d s)
  have a : Arc v :=
    ((Spring.patch_rate ci.regular).hol (u 0, 0) ⟨h.1.band ci zero_mem_delta, rfl⟩).arc
      (h.1.arc.pair (hx.sub (h.1.cart ci))) fun s hs =>
        ((h.1.high hs).mono (budget i).2.1).pair
          (show High _ (d s - 0) by rw [sub_zero]; exact (hnear s hs).mono r₂)
  have e s hs := Spring.patch_lifts ci.regular (h.1.high_level hs) (hnear s hs) r₁
  refine ⟨v, h.perturb_pose a (fun s hs => (e s hs).2.2.mono ?_),
    fun s hs => (e s hs).2.1.trans (add_sub_cancel ..), fun s hs => (e s hs).2.2⟩
  linarith only [hr, budget i]

end PoseSafe

theorem weather_eq (i : G.Issue) :
    weather i = SkyTest.climate (fun u => i.ann.pocketChart ∘ u)
      (PoseSafe i.y) (1000 * charge i.y) :=
  rfl

theorem weather_valid (i : G.Issue) : Weather.Valid (weather i) :=
  SkyTest.valid

theorem basis [ArcTheory] [HullTheory] {i : G.Issue} (ci : i.Credible) :
    DSL.BasisSet (Silo.Tabs.Air (weather i)) := by
  rw [weather_eq]
  refine SkyTest.basis (fun u h => h.1.cart ci) (2.01 * i.y.nextDialPrices.δ)
    (fun d hd u h => ?_)
  obtain ⟨v, hv, e, _⟩ := h.perturb ci le_rfl ((h.1.cart ci).add (.const d)) (by simp [hd])
  exact ⟨v, hv, e⟩

end

/-!
## Earlier angular guard

ADS dann; a chamber for earlier isotropic aperture and slit coverage.
On adapted momentum probes, in the pose regime. The guard of an earlier
wing is analytic, and doesn't hear the sky here.
We also close a pool of such seeds for angular factors.

* First get stability of pose and momentum slit through small
  isotropic translations in Cartesian position and momentum
  (`Day`). Thus one gets the derivative closure for angular factors
  of the pool.
* For the actual angular guard (`Short`):
  + The share of a gate already sees special geometry if it
    ever colors the analytic test; it then moves analytically and
    the sensed speed too (`observe`). Here, the tests allow
    **arbitrary** motion in the sky parameters. This implies
    sky-independence for the guard.
  + At a contributing gate, along the momentum slit, show speed
    has exact price near b by the pitch measurement.
    Thus speed squared dominates the threshold (the momentum losses
    are only two pitches). Gate tap and reciprocal tap are analytic.
    Importantly we need not probe the saturation function
    analytically or maintain **exact** momentum price.

-/

section
namespace Era

open ZoomCalc T.Glide Geo DSL Pen.Glass
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Room for this aperture. -/
structure Day (i : G.Issue) : Prop extends i.Credible where
  tame (x) : halo i x → Price 0 (i.ann.gCart x)

variable {i : G.Issue}
local notation "π" => i.y.nextDialPrices.pi

structure Short (i : G.Issue) (s : Sky → Stave K) : Prop where
  empty (a) : (s a).sail.flag = 0
  legal (a j) : ((s a).wing j).chart.Legal
  visible (j) : ∃ c : Skein, Earlier i.ann i.y c ∧
    (∀ a, c.Holds ((s a).wing j)) ∧
    (∀ {u}, PoseSafe i.y u → ∀ a : K → Sky, (∃ t ∈ delta, Stave.Bright
      (((s (a t)).wing j).chart.pad (i.ann.pocketChart (u t)))) →
        c.Sees 0 (i.ann.pocketChart ∘ u))

structure Spectacle (i : G.Issue) (f : Sky → K4 × K4 → KC) : Prop where
  still (x p) : halo i x → ∀ a b, f a (x, p) = f b (x, p)
  pose {u} : PoseSafe i.y u → ∀ {p}, Arc p →
    ∀ {b}, b ≤ width i.y → (∀ t ∈ delta, Slit i b (u t) (p t)) →
    ∀ a : K → Sky, Arc (fun t => f (a t) (i.ann.pocketChart (u t), p t))

private theorem pitch (i : G.Issue) :
    2 * i.cost < i.y.nextDialPrices.pi := by
  simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
  xpay i.y.pos []

namespace Day

section
variable [StaffTheory] (h : Day i) {b : ℝ} {u : K → K4} (safe : PoseSafe i.y u)
  {t : K} (ht : t ∈ delta) {p : K4} (s : Slit i b (u t) p)
include h safe ht s

private theorem momentum : Price (b - 2 * π) p := by
  let M := mer i.ann (u t) false
  let q := Mᵀ *ᵥ p
  have pos : 0 < π := by linarith only [pitch i, PoseLegit.cost_bill i]
  have hq : Price (b - 2 * π) q := by
    intro j
    fin_cases j
    · exact s.1.price.mono (by linarith)
    · exact s.2.1.price
    · exact s.2.2.1.price.mono (by linarith)
    · exact s.2.2.2.price.mono (by linarith)
  have st := (StaffTheory.line h.regular).staff (safe.1.band h.toCredible ht) false
  have hi := st.price_inv (h.tame _ (safe.in_halo h.toCredible ht))
  have hi' : Price 0 Mᵀ⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv]
    exact fun j k => hi.entry k j
  have un : IsUnit (Mᵀ.det) := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr st.det
  simpa only [q, zero_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ un, Matrix.one_mulVec]
    using hi'.mulVec hq

private theorem perturb [ArcTheory] {v d : K4}
    (hv : High (1000 * i.cost + 3 * π) (v - u t))
    (hd : High (b+1) d) : Slit i b v (p + d) := by
  let M w := mer i.ann w false
  let D := disc (1000 * i.cost) (u t)
  have pos : 0 < π := by linarith only [pitch i, PoseLegit.cost_bill i]
  have vin : v ∈ D := hv.mono (by linarith only [pos])
  have band : D ⊆ i.ann.pocketBand := by
    intro w hw
    apply Cove.band h.regular
    have hw' : High i.cost (w 2 - u t 2) :=
      (High.apply hw 2).mono (by linarith only [PoseLegit.cost_bill i])
    simpa only [sub_add_cancel] using hw'.add (safe.1.high_level ht)
  have hl := StaffTheory.line h.regular
  have prices w (hw : w ∈ D) := (hl.staff (band hw) false).price
  have hol : Hol M D :=
    (hl.hol (band mem_disc_self) false).mono fun _ hw => ⟨hw, band hw⟩
  have df : Price (3 * π) (M v - M (u t)) :=
    (hol.high_sub_disc prices vin mem_disc_self hv).price.mono (by linarith)

  have dq : High b ((M v)ᵀ *ᵥ (p+d) - (M (u t))ᵀ *ᵥ p) := by
    rw [Matrix.mulVec_add, add_comm, add_sub_assoc,
      ← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    apply High.add
    · have tr : Price 0 (M v)ᵀ := fun j k => (prices v vin).entry k j
      exact (tr.mulVec hd.price).high (by linarith)
    · have tr : Price (3 * π) (M v - M (u t))ᵀ := fun j k => df.entry k j
      exact (tr.mulVec (h.momentum safe ht s)).high (by linarith)
  have hi {j : Fin 4} {r} (hy : High r (((M (u t))ᵀ *ᵥ p) j)) (hr : r ≤ b) :
      High r (((M v)ᵀ *ᵥ (p + d)) j) := by
    simpa only [Pi.sub_apply, sub_add_cancel] using ((dq.apply j).mono hr).add hy
  refine ⟨?_, hi s.2.1 (by linarith), hi s.2.2.1 (by linarith), hi s.2.2.2 (by linarith)⟩
  simpa only [M, Pi.sub_apply, add_sub_cancel] using s.1.add (dq.apply 0)

end

variable [ArcTheory]

theorem halo_disc (ci : i.Credible) {x y} (hx : halo i x)
    (hy : High (2.01 * i.y.nextDialPrices.δ) (y - x)) : halo i y := by
  obtain ⟨u, hu, rfl⟩ := PoseSafe.halo_pocket ci hx
  obtain ⟨v, hv, e, _⟩ := hu.perturb ci le_rfl (.const y) fun _ _ => hy
  exact (show i.ann.pocketChart (v 0) = y from e zero_mem_delta) ▸ hv.in_halo ci zero_mem_delta

theorem pool [StaffTheory] (h : Day i)
    {β : Type} {j : Sky → β} {S : Set (β → K4 × K4 → KC)} {f}
    (hf : Counter.Pool S f)
    (hol : ∀ s ∈ S, ∀ k z, HolAt (s k) z)
    (see : ∀ s ∈ S, Spectacle i (s ∘ j)) :
    Spectacle i (f ∘ j) where
  still x p hx a b := of_eventually_nhdsZ (x := (x, p))
    (P := fun z => f (j a) z = f (j b) z) (hf.agree fun s hs => by
    filter_upwards [disc_mem_nhdsZ (2.01 * i.y.nextDialPrices.δ)] with z hz
    exact (see s hs).still _ _ (halo_disc h.toCredible hx (High.fst hz)) a b)
  pose {u} safe {p} arc {b} hb slit a := by
    refine hf.arc (z := fun t => (i.ann.pocketChart (u t), p t)) arc hol fun s hs => ?_
    let r := max (2.01 * i.y.nextDialPrices.δ) (1003 * i.cost + 3 * π)
    filter_upwards [disc_mem_nhdsZ (max r (b+1))] with d hd
    have hd : High (max r (b+1)) d := by simpa [disc] using hd
    have d₂ : High (b+1) d.2 := hd.snd.mono (le_max_right ..)
    obtain ⟨v, hv, e, near⟩ := safe.perturb h.toCredible (r := r) (le_max_left ..)
      ((safe.1.cart h.toCredible).add (.const d.1)) (fun _ _ => by
        simpa using hd.fst.mono (le_max_left ..))
    have hr : 1003 * i.cost + 3 * π ≤ r := le_max_right ..
    refine ((see s hs).pose hv (arc.add (.const d.2)) hb
      (fun t ht => h.perturb safe ht (slit t ht) ((near t ht).mono (by linarith)) d₂) a).congr ?_
    intro t ht
    have e := e ht
    dsimp only [Function.comp] at *
    rw [e]
    rfl

end Day

namespace Short
local notation "S" => K.smoothTransition
local notation "M" => Recipe.mask S
variable {s : Sky → Stave K} (h : Short i s)

section
variable [ElemTheory] [Geo.Pair]
include h

private theorem observe {u} (safe : PoseSafe i.y u)
    (τ : K) (g : Sky → K4 → KMat 4 4)
    (a : K → Sky) {p} (hp : Arc p) (j : Ix) :
    let x := i.ann.pocketChart ∘ u
    let gate t := Gate (s (a t)) j (x t)
    (∀ t ∈ delta, M (gate t) = 0) ∨
      ((∀ t ∈ delta, 0 < gate t) ∧ Arc (fun t => M (gate t)) ∧
        Arc (fun t => speed τ (g (a t)) (s (a t)) j (x t) (p t))) := by
  intro x gate
  by_cases low : ∀ t ∈ delta, gate t ≤ 1/8
  · exact Or.inl fun t ht =>
      K.smoothTransition.zero_of_nonpos (by linarith only [low t ht] : 8 * gate t - 1 ≤ 0)
  right
  push Not at low
  obtain ⟨t, ht, high⟩ := low
  cases j with
  | none =>
    change 1/8 < (s (a t)).sail.flag _ at high
    rw [h.empty, Pi.zero_apply] at high
    norm_num at high
  | some e =>
    obtain ⟨c, hc, holds, see⟩ := h.visible e
    have bright : Stave.Bright (gate t) :=
      ⟨1/8, by norm_num, le_trans (by rw [map_div₀, map_one, map_ofNat]) high.le⟩
    obtain ⟨quiet, vel⟩ := Pair.glass_arc (s := s ∘ a) (e := e) hc.spun
      (fun t => holds _) (fun t => h.legal _ e)
      (see safe a ⟨t, ht, bright⟩) ⟨t, ht, bright⟩
    have ar : Arc gate := quiet.1
    have mv {r} (hr : r ∈ delta) : High 0 (8 * (gate r - gate 0)) := by
      exact (zero_add (0:ℝ)) ▸ ((Price.ofNat _).mul_high (quiet.2.1 r hr) :
        High (0+0) (8 * (gate r - gate 0)))
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have d := abs_lt.mp ((mv ht).sub (mv hr)).abs_lt_mon
      rw [mon_zero] at d
      linarith only [d, high]
    · apply (hol_smoothTransition (8 * gate 0 - 1)).arc (((Arc.const 8).mul ar).sub (.const 1))
      intro r hr
      change High 0 (8 * gate r - 1 - (8 * gate 0 - 1))
      rw [sub_sub_sub_cancel_right, ← mul_sub]
      exact mv hr
    · unfold speed dotProduct
      apply Arc.sum
      intro k _
      exact (hp.apply k).mul ((vel τ (g ∘ a)).apply k)

end

private abbrev qval (τ band : K) (p : K4) :=
  band^2 * Recipe.sat S τ (p ⬝ᵥ p)

private abbrev cut (s : Sky → Stave K) (τ band : K)
    (g : Sky → K4 → KMat 4 4) (a : Sky) (j : Ix) (x p : K4) : K × K :=
  let l := Gate (s a) j x
  let v := speed τ (g a) (s a) j x p
  let q := qval τ band p
  (Recipe.tap S l v q, Recipe.invTap S l v q)

section
variable [ArcTheory] [ElemTheory] [Geo.Pair]
include h

private theorem still_cut (ci : i.Credible)
    (τ band : K) (g : Sky → K4 → KMat 4 4)
    {x} (hx : halo i x) (p) (j) (a b : Sky) :
    cut s τ band g a j x p = cut s τ band g b j x p := by
  obtain ⟨u, safe, e⟩ := PoseSafe.halo_pocket ci hx
  let f d := M (Gate (s d) j x)
  let v d := speed τ (g d) (s d) j x p
  have hear (d : K → Sky) : Arc (fun t => (f (d t), f (d t) * v (d t))) := by
    unfold f v
    rw [← e]
    rcases h.observe safe τ g d (Arc.const p) j with dark | ⟨_, mask, speed⟩
    · exact (Arc.const (0, 0)).congr fun t ht => by
        have m := dark t ht
        dsimp only [Function.comp] at *
        rw [m, zero_mul]
    · exact mask.pair (mask.mul speed)
  have eq := silent (fun _ d => (f d, f d * v d)) hear zero_mem_delta a b
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  dsimp only [cut, Recipe.tap, Recipe.invTap]
  unfold f at h₁
  rw [h₁]
  by_cases dark : f b = 0
  · unfold f at dark
    simp [dark]
  · have ev : v a = v b := mul_left_cancel₀ dark (by unfold f at *; rwa [h₁] at h₂)
    unfold v at ev
    rw [ev]
end

private theorem unit_price (ci : i.Credible) :
    ∃ r, r < π ∧ ExactPrice r i.ann.pocketUnit := by
  have hl := ci.regular.len
  have ha := ci.regular.a
  obtain ⟨r, hr⟩ := exists_exact (div_pos hl.pos ha.pos).ne'
  have h := hl.inv.mul ha.val
  have hinv : Price (-i.cost + -i.cost) i.ann.pocketUnit⁻¹ := by
    rw [Spine.pocketUnit, inv_div, div_eq_mul_inv, mul_comm]
    exact h
  have := hr.inv.price_iff.mp hinv
  exact ⟨r, by linarith only [this, pitch i], hr⟩

omit [Request] [Design] [Forecast] in
private theorem lift {c : Chart K} (leg : c.Legal) {x} (pos : 0 < c.pad x) :
    ∃ z, 0 < c.light z ∧ c.pos z = x := by
  obtain ⟨m, hm⟩ : ∃ m, 0 < c.share m x := by
    by_contra! hn
    have h : ∑ m, c.share m x ≤ 0 := Finset.sum_nonpos fun m _ => hn m
    rw [leg.sum_share pos] at h
    norm_num at h
  exact ⟨_, by rw [leg.light_back pos hm]; exact pos, leg.pos_back pos hm⟩

include h in
private theorem speed_price [Geo.Wind]
    (τ : K) (g : K4 → KMat 4 4) (a : Sky) (j : Ix)
    {u} (band : u ∈ i.ann.pocketBand) (pos : 0 < Gate (s a) j (i.ann.pocketChart u))
    {b p} (slit : Slit i b u p) {r} (hr : ExactPrice r i.ann.pocketUnit) :
    ExactPrice (r + b) (speed τ g (s a) j (i.ann.pocketChart u) p) := by
  cases j with
  | none => simp [Gate, h.empty] at pos
  | some j =>
    obtain ⟨c, hc, hold, _⟩ := h.visible j
    have wind : Weathercock c.toCoil ((s a).wing j) := by
      obtain ⟨_, _, e⟩ := hold a
      rw [e]
      exact Wind.breeze hc.spun.toTuned _ _
    obtain ⟨z, hz, ez⟩ := lift (h.legal a j) pos
    have pass := wind.windage (u := u) hz (hc.ann.symm ▸ band) (hc.ann.symm ▸ ez.symm)
    have w := pass.speed (w := b) p
    dsimp only at w
    rw [hc.ann, hc.pitch] at w
    have v := w slit.1 slit.2.1 slit.2.2.1 slit.2.2.2
    rw [dotProduct_smul, smul_eq_mul] at v
    have pay := hr.mul v
    rw [mul_inv_cancel_left₀ hr.ne_zero] at pay
    rw [← ez, speed, V_pos (h.legal a j) hz, dotProduct_neg]
    exact pay.neg

private theorem q_price {b} (hb : b ≤ width i.y)
    {τ band : K} (ht : Price (width i.y) τ) (tn : τ ≠ 0) (band_px : ExactPrice (3 * π) band)
    {p : K4} (hp : Price (b - 2 * π) p) :
    0 < qval τ band p ∧ Price (2 * (b + π)) (qval τ band p) := by
  have pp : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have sat : 0 < Recipe.sat S τ (p ⬝ᵥ p) := by
    unfold Recipe.sat
    rcases pp.eq_or_lt with e | e
    · rw [← e, mul_zero, zero_div,
        K.smoothTransition.zero_of_nonpos (by norm_num), sub_zero, zero_add, mul_one]
      exact sq_pos_of_ne_zero tn
    · exact add_pos_of_pos_of_nonneg e (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        (K.smoothTransition.le_one _)))
  refine ⟨mul_pos (sq_pos_of_ne_zero band_px.ne_zero) sat, ?_⟩
  have dp : Price ((b - 2 * π) + (b - 2 * π)) (p ⬝ᵥ p) :=
    Price.sum fun j _ => (hp.apply j).mul (hp.apply j)
  have sp : Price ((b - 2 * π) + (b - 2 * π)) (Recipe.sat S τ (p ⬝ᵥ p)) := by
    refine dp.add (((ht.pow 2).mul (Price.one.sub (Price.smoothTransition _))).mono ?_)
    push_cast
    linarith only [pitch i, PoseLegit.cost_bill i, hb]
  exact ((band_px.price.pow 2).mul sp).mono (by push_cast; linarith)

private theorem clear {b r} (hr : r < π)
    {v q : K} (hv : ExactPrice (r + b) v) (qp : 0 < q) (hq : Price (2 * (b + π)) q)
    (l : K) :
    (Recipe.tap S l v q, Recipe.invTap S l v q) = (1, M l * v⁻¹) := by
  have sq : ExactPrice (2 * (r + b)) (v^2) := by simpa using hv.pow 2
  have e : High (2 * (r + b)) (2 * q) := ((Price.ofNat _).mul hq).high (by linarith)
  have d := (abs_lt.mp (e.div sq.low).abs_lt_mon).2
  rw [sub_self, mon_zero, div_lt_iff₀ (sq_pos_of_ne_zero hv.ne_zero)] at d
  have d₁ : 1 ≤ v^2/q-1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ qp]
    linarith
  have d₂ : 1 ≤ 16*v^2/q-1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ qp]
    linarith
  rw [Recipe.tap, Recipe.invTap, K.smoothTransition.one_of_one_le d₁,
    K.smoothTransition.one_of_one_le d₂, mul_one, sub_self, mul_zero, sub_zero,
    div_eq_mul_inv]

variable [ArcTheory] [ElemTheory] [Geo.Pair] [Geo.Wind] [StaffTheory]
  (day : Day i) {τ band : K}
  (thin : Price (width i.y) τ) (tn : τ ≠ 0) (band_px : ExactPrice (3 * i.y.nextDialPrices.pi) band)
  (g : Sky → K4 → KMat 4 4)

include h day thin tn band_px

private theorem pose_cut (j) {u} (safe : PoseSafe i.y u) {p} (arc : Arc p)
    {b} (hb : b ≤ width i.y) (slit : ∀ t ∈ delta, Slit i b (u t) (p t))
    (a : K → Sky) :
    Arc (fun t => cut s τ band g (a t) j (i.ann.pocketChart (u t)) (p t)) := by
  rcases h.observe safe τ g a arc j with dark | ⟨pos, mask, sp⟩
  · exact (Arc.const (1, 0)).congr fun t ht => by
      have d := dark t ht
      dsimp only [Function.comp] at d
      simp [cut, Recipe.tap, Recipe.invTap, d]
  obtain ⟨r, hr, pay⟩ := unit_price day.toCredible
  have v t ht := h.speed_price τ (g (a t)) (a t) j
    (safe.1.band day.toCredible ht) (pos t ht) (slit t ht) pay
  have inv := sp.inv (fun t ht => (v t ht).price) (v 0 zero_mem_delta).low
  refine ((Arc.const 1).pair (mask.mul inv)).congr fun t ht => ?_
  obtain ⟨qp, hq⟩ := q_price hb thin tn band_px (day.momentum safe ht (slit t ht))
  exact (clear hr (v t ht) qp hq _).symm

theorem tap (j : Ix) :
    Spectacle i (fun a z => (make τ (g a) (s a) (fun _ => band)).χ j z) where
  still x p hx a b := by
    apply congrArg
    have e k := congrArg Prod.fst (h.still_cut day.toCredible τ band g hx p k a b)
    cases j with
    | none => exact e none
    | some _ => exact congrArg₂ (· * ·) (e (some false)) (e (some true))
  pose safe _ arc _ hb slit a := by
    have c k := (h.pose_cut day thin tn band_px g k safe arc hb slit a).fst
    cases j with
    | none => exact (c none).ofK
    | some _ => exact ((c (some false)).mul (c (some true))).ofK

theorem inv (j : Ix) :
    Spectacle i (fun a z => (make τ (g a) (s a) (fun _ => band)).I j z) where
  still x p hx a b := by
    apply congrArg
    have e := congrArg (fun z => factor τ j * z.2)
      (h.still_cut day.toCredible τ band g hx p j a b)
    cases j <;> exact e
  pose safe _ arc _ hb slit a := by
    have c := ((Arc.const (factor τ j)).mul
      (h.pose_cut day thin tn band_px g j safe arc hb slit a).snd).ofK
    cases j <;> exact c

end Short
end Era
end

/-!
## End taper for the middle load

In the earlier chamber we use a taper to make the second load
exactly bare beyond a depth of three O diameters.
Here we show:
* the taper is a cue and respects exact symmetry, and we may
  blend observations in a common tower of generators;
* this change is cheap to world threshold. Namely, all cells
  at second load are locally skippable in the taper region: at depth
  at least two O diameters we are away from all light. We use
  a double smooth cutoff for simple region stability.

-/

namespace Era

open ZoomCalc T.Glide Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Run toward bare. -/
def dial (i : G.Issue) (x : K4) : K :=
  K.smoothTransition ((i.ann.level x - 2 * i.y.nextDial.Odiam) / i.y.nextDial.Odiam)

def fade (i : G.Issue) (x : K4) : K :=
  K.smoothTransition (2 * dial i x - 1)

def draw (i : G.Issue) (first bare : MF × OH) : MF × OH :=
  (fun x => (1 - fade i x) • first.1 x + fade i x • bare.1 x,
   fun z => (1 - fade i z.1) • first.2 z + fade i z.1 • bare.2 z)

variable {i : G.Issue}

namespace Curtain
local notation "D₀" => i.y.nextDial.Odiam
local notation "δ" => i.y.nextDialPrices.δ

private theorem paid (i : G.Issue) :
    4 * i.y.nextDialPrices.δ ≤ charge i.y := by
  simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
  xpay i.y.pos []

private theorem dial_width [Silo.Warden.RepairTheory] [RawTheory]
    (ci : i.Credible) : UniformZ (1000 * charge i.y) (dial i) := by
  have low {a} {r} (h : Pos r a) : Low r a := by
    simpa using h.inv.inv (inv_ne_zero h.pos.ne')
  have lo : Low i.cost (i.ann.a * i.ann.wide) := by
    simpa using (low ci.regular.a).mul (low ci.regular.wide)
  have dp := i.y.nextScale.Odiam_pos
  have gate := i.y.nextScale.Odiam
  have lt : 6 * D₀ < i.ann.a * i.ann.wide := by
    have hi : High i.cost (6 * D₀) :=
      ((Price.ofNat _).mul gate.price).high
        (by linarith only [PoseLegit.budget i, i.y.nextLadder.δ_pos])
    simpa only [abs_of_pos (mul_pos ci.regular.a.pos ci.regular.wide.pos),
      abs_of_pos (mul_pos (by norm_num : (0 : K) < 6) dp)] using hi.abs_lt lo
  refine (Silo.Warden.RepairTheory.ramp ci.regular (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
    (by linarith only [i.y.nextLadder.δ_pos]) gate.low.inv).mono ?_
  linarith only [paid i, PoseLegit.budget i, i.y.nextLadder.δ_pos]

private theorem dial_zero {x} (h : i.ann.level x ≤ 2 * D₀) : dial i x = 0 :=
  K.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) i.y.nextScale.Odiam_pos.le

private theorem dial_one {x} (h : 3 * D₀ ≤ i.ann.level x) : dial i x = 1 :=
  K.smoothTransition.one_of_one_le <| (le_div_iff₀ i.y.nextScale.Odiam_pos).mpr
    (by linarith only [h])

theorem tail {x} (h : 3 * D₀ ≤ i.ann.level x) : fade i x = 1 := by
  unfold fade
  rw [dial_one h, K.smoothTransition.one_of_one_le (by norm_num)]

open G.Wx in
private theorem dial_pose [ElemTheory] (ci : i.Credible) {u} (s : PoseSafe i.y u) :
    Arc (fun t => dial i (i.ann.pocketChart (u t))) := by
  let κ := kappa i.y (u 0 2)
  have mv {t} (ht : t ∈ delta) : High κ (u t 2 - u 0 2) :=
    (s.1.move ht 2).mono (le_add_of_nonneg_right (PoseLegit.over_bill i.y).1.le)
  have lvl t ht := Cove.level ci.regular (s.1.band ci (t := t) ht)
  have gate := i.y.nextScale.Odiam
  rcases (kappa_le i.y (u 0 2)).eq_or_lt with e | l
  · let f := fun t => (u t 2 - 2 * D₀) / D₀
    have a : Arc f := by
      simp only [f, div_eq_mul_inv]
      exact ((s.1.arc.apply 2).sub (.const _)).mul (.const _)
    have ft t (ht : t ∈ delta) : High 0 (f t - f 0) := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right]
      exact ((mv ht).div gate.low).mono (by unfold κ; linarith only [e])
    refine ((hol_smoothTransition (f 0)).arc a (fun t ht => ft t ht)).congr fun t ht => ?_
    simp only [dial, lvl t ht]
    rfl
  · have big := low_kappa i.y l
    rcases le_total (u 0 2) 0 with neg | pos
    · refine (Arc.const 0).congr fun t ht => (dial_zero ?_).symm
      rw [lvl t ht]
      have k := (mv ht).abs_lt big
      rw [abs_lt, abs_of_nonpos neg] at k
      linarith only [k, i.y.nextScale.Odiam_pos]
    · refine (Arc.const 1).congr fun t ht => (dial_one ?_).symm
      rw [lvl t ht]
      have d : High κ (3 * D₀) := ((Price.ofNat _).mul gate.price).high (by simpa using l)
      have k := ((mv ht).sub d).abs_lt big
      rw [abs_lt, abs_of_nonneg pos] at k
      linarith only [k]

private theorem doubled [ElemTheory] [ArcTheory] {x : K → K4}
    (h : Arc (dial i ∘ x)) : Arc (fade i ∘ x) := by
  let f := fun t => 2 * dial i (x t) - 1
  have a : Arc f := ((Arc.const 2).mul h).sub (.const _)
  have p t (_ : t ∈ delta) : Price 0 (f t) := by
    refine Price.sub ?_ .one
    rw [← zero_add (0:ℝ)]
    exact (Price.ofNat _).mul (Price.smoothTransition _)
  exact (hol_smoothTransition (f 0)).arc a (fun _ ht => a.high_sub p ht zero_mem_delta)

private theorem fade_width [RawTheory] [Silo.Warden.RepairTheory] [ArcTheory] [ElemTheory]
    (ci : i.Credible) : UniformZ (1000 * charge i.y) (fade i) := by
  have w := dial_width ci
  exact ⟨(((LiftsOn.const _).mul w.lifts).sub (.const _)).smoothTransition,
    fun x _ a m => doubled ((w.hol x).arc a m)⟩

theorem cue [RawTheory] [Silo.Warden.RepairTheory] [ArcTheory] [ElemTheory]
    (ci : i.Credible) :
    Silo.Tabs.Cue (weather i) (fun z => fade i z.2) := by
  have v := fade_width ci
  rw [weather_eq]
  exact SkyTest.mk v.ofK.pre_snd fun _ s _ => (doubled (dial_pose ci s)).ofK

private def outer (i : G.Issue) : Set K4 := {x | Low 0 (dial i x)}

private theorem region {x} (h : fade i x ≠ 0) : x ∈ outer i := by
  intro d
  have hi : High 0 (2 * dial i x) := ((Price.ofNat _).mul_high d).mono (by simp)
  have := hi.abs_lt_mon
  rw [abs_lt, mon_zero] at this
  exact h (K.smoothTransition.zero_of_nonpos (by linarith))

private theorem wide [RawTheory] [Silo.Warden.RepairTheory] [ArcTheory]
    (ci : i.Credible) :
    Avg.Wide (1000 * charge i.y) (outer i) := by
  intro x hx y hy
  have hi := ((dial_width ci).hol x).high_sub_disc
    (fun _ _ => Price.smoothTransition _) hy mem_disc_self hy
  rw [zero_add, sub_self] at hi
  change Low 0 (dial i y)
  simpa using (show Low 0 (dial i x) from hx).add hi

def Local (i : G.Issue) (w : Wing K) : Prop :=
  ∃ c : Skein, Earlier i.ann i.y c ∧ c.Holds w ∧ c.diam ≤ i.y.nextDial.Odiam

private theorem Local.dark [Geo.Wind] {w} (h : Local i w) :
    Scope.Dark w (outer i) := by
  obtain ⟨c, hc, ⟨t, z, rfl⟩, le⟩ := h
  rintro x hx ⟨a, ha, rfl⟩
  have up := ((Wind.breeze hc.spun.toTuned t z).gust ha).upper
  rw [hc.ann, hc.roof] at up
  change _ ≤ (1 + 0.01) * c.diam at up
  exact Low.ne_zero hx (dial_zero (by linarith only [up, le, i.y.nextScale.Odiam_pos]))

/-! ### Erasure ticket -/

open Invoice Silo E.Engine
variable [Block] [Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]

abbrev Close (Ω : Avg.Port) (q : ℝ) (f g : MF × OH) :=
  Price q (f.1 - g.1) ∧ Raw.PriceOn Ω q (f.2 - g.2)

theorem cheap [RawTheory] [RawTune] [Silo.Warden.RepairTheory] [ArcTheory]
    [Geo.Wind] [Stave.Theory] [Guarantee] (ci : i.Credible)
    {n : Brochure} (s : Scales i.y n.slip) {a g F H}
    (ans : (Look.main .second).Answer i.y n a g F H)
    (earn : ∀ b ∈ (Look.main .second).cells n.hall.lane, ∀ j,
      Local i (((stageISO n a).lobby.stave b).wing j)) :
    Close (Campaign.aperture i.y) n.slip.year.cap
      (draw i (F, H) (Raw.E n.hall.lam g, Score.Q g)) (F, H) := by
  let W := market n.hall.lam n.slip.year (Campaign.aperture i.y)
  let k := Look.main .second
  have hu : W.Wide (outer i) := Scope.Room.mono (wide ci)
    ((k.entry_charge _).trans (s.entry_world k))
  have receipt := ans.loc hu le_rfl
  have bill := receipt.absolute hu (W.loc_views ..) (by
    intro e he
    have valid := receipt.valid e he
    obtain ⟨b, hb, rfl⟩ := (Invoice.Ledger.mem_year ..).mp he
    let p : Panel := ⟨n.slip.year, b, stageISO n a, 0⟩
    have good : p.Good := Panel.Valid.toGood valid
    have hw : Scope.Room (p.w 0) (outer i) :=
      Scope.Room.mono (wide ci) (((k.entry_charge _).trans (s.budget k).fits).trans <|
        (s.budget k).porch.trans (n.slip.year.width_bounds _ _).1)
    have dark j := (earn b hb j).dark
    have gate : p.Gated (outer i) :=
      ⟨hw, good.ready.stable_of_fenced hw (fun j => (dark j).fenced)⟩
    refine .gated gate (Panel.Hushed.expensiveOn ?_ good)
    intro j _ _ hx face
    exact (good.ready.not_face_of_dark hw (dark j) hx face).elim)
  have mix {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A] [PriceSMul K A]
      (x) (f b : A) (h : x ∈ outer i → Price W.e (f - b)) :
      Price W.e ((1 - fade i x) • f + fade i x • b - f) := by
    rw [sub_smul, one_smul, add_comm, ← add_sub_assoc,
      sub_right_comm, add_sub_cancel_right, ← smul_sub]
    by_cases hx : fade i x = 0
    · rw [hx, zero_smul]; exact .zero
    · have p : Price 0 (fade i x) := Price.smoothTransition _
      simpa only [zero_add] using p.smul (h (region hx)).sub_symm
  exact ⟨fun x => mix x _ _ (bill.1 x),
    fun z hz => mix z.1 _ _ (fun hx => bill.2 z ⟨hz, hx⟩)⟩

end Curtain

/-! ### Blending observations -/

open Score Crown DSL Lucid

variable {p : Plan} {σ β ρ : Type} [Finite ρ]
variable [HullTheory] {P : Ground β ρ → Prop}

omit [Request] [Design] [Forecast] in
private theorem Wash.scale {Ω A f} (h : Wash Ω A P f) (g : Ground β ρ)
    (mul : ∀ l, P l → P (g * l))
    (lifts : Hull.Good g) (fee : ∀ b x, Price 0 (g b x)) :
    Wash Ω A P (fun b z => g b (z.1, z.2.1) * f b z) where
  bound := h.bound.imp fun p hp b z hz => by
    simpa only [zero_add] using (fee b (z.1, z.2.1)).mul (hp b z hz)
  approx q := by
    let v : Backdrop β ρ := fun b z => g b (z.1, z.2.1)
    have n := Hull.normal_mul (g := v)
      (fun b => (lifts b).comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ _ => trivial))
    obtain ⟨u, hu, he⟩ := h.approx q
    refine ⟨v*u, hu.map n ?_, ?_⟩
    · rintro _ ⟨c, l, hc, hl, rfl⟩ good
      exact Hull.mem ⟨c, _, hc, mul l hl, funext fun b => funext fun z => mul_left_comm ..⟩ (n.good good)
    · intro b z hz
      change Price q (v b z * f b z - v b z * u b z)
      rw [← mul_sub]
      simpa only [v, Pi.sub_apply, zero_add] using (fee b (z.1, z.2.1)).mul (he b z hz)

private theorem Reads.fade_blend [RawTheory] {a : Agency p σ β ρ} {w f g}
    (c : Console a w P)
    (r : Reads a w P f) (s : Reads a w P g)
    (hf : LitField w P (fun _ z => fade i z.2)) :
    Reads a w P (fun b => draw i (f b) (g b)) := by
  let v : Ground β ρ := fun _ z => fade i z.2
  have st : Hull.Stable (LitField w P) :=
    c.stable (Hull.stable_uniform w) (fun _ h => h)
  have hb : LitField w P (1-v) := st.sub ⟨fun _ => .const 1, c.one⟩ hf
  have mul {n l} (h : LitField w P n) (k : LitField w P l) : LitField w P (n*l) :=
    ⟨fun b => (h.1 b).mul (k.1 b), c.mul h.2 k.2⟩
  have px b z : Price 0 (v b z) := (Price.smoothTransition _).ofK
  constructor
  · intro j k
    convert st.add (mul hb (r.e j k)) (mul hf (s.e j k)) using 1
    funext b z
    simp [draw, setField, v, KC.smul_def]
  · convert Shade.add
      (r.ham.scale (1-v) (fun _ => mul hb) (fun b => (hb.1 b).lifts)
        (fun b z => Price.one.sub (px b z)))
      (s.ham.scale v (fun _ => mul hf) (fun b => (hf.1 b).lifts) px)
      (fun _ _ => Hull.stable.add) using 1
    funext b z
    simp [v, draw, KC.smul_def]

omit [HullTheory] in
/-- Transfer grammar across programs. -/
theorem Scans.pass {t : Tower p σ} {F R} {r w}
    (h : Scans t F R r w)
    {p' σ'} {t' : Tower p' σ'} {R'}
    (air : t.air = t'.air) (ether : t.ether = t'.ether) (port : t.Ω = t'.Ω)
    (palette : ∀ j, ∃ k, t.palette j = t'.palette k)
    (reg : ∀ a g, R' a g → R a g) :
    Scans t' F R' r w := by
  intro β ρ _ v mild P c g hg hw hr
  have c₂ : Console (v.watch t) w P := {
    stable := c.stable
    one := c.one
    mul := c.mul
    dx := c.dx
    air := by
      intro f hf
      change v.image t.air f at hf
      rw [air] at hf
      exact c.air hf
    edge := by
      intro m f j
      obtain ⟨k, hk⟩ := palette j
      rw [v.palette, hk, ← v.palette]
      exact c.edge k
  }
  have out := h v mild c₂ g (fun b => reg _ _ (hg b)) hw hr
  refine ⟨out.e, ?_⟩
  have e : (v.watch t').Ω = (v.watch t).Ω := by simp [Camera.watch, port]
  have d : (v.watch t').ether = (v.watch t).ether := by simp [Camera.watch, ether]
  rw [e, d]
  exact out.ham

theorem Scans.fade_blend [RawTheory] [Silo.Warden.RepairTheory] [ArcTheory] [ElemTheory]
    (ci : i.Credible) {t : Tower p σ} {f b R} {r w}
    (h : Scans t f R r w) (k : Scans t b R r w)
    (hw : 1000 * charge i.y ≤ w)
    (pass : ∀ φ, Silo.Tabs.Cue (weather i) φ → t.air (fun _ => φ)) :
    Scans t (fun a g => draw i (f a g) (b a g)) R r w := by
  intro β ρ _ v mild P c g hg width hr
  refine Reads.fade_blend c (h v mild c g hg width hr) (k v mild c g hg width hr) ?_
  have sig := Curtain.cue ci
  refine ⟨fun _ => ?_, c.air ⟨_, pass _ sig, rfl⟩⟩
  exact (Curtain.fade_width ci).ofK.pre_snd.mono hw

/-! ### Symmetry -/
open Rotate
omit [HullTheory]

abbrev Paired (φ : Rotate.Map) (Ω : Avg.Port) (b b' : MF × OH) : Prop :=
  FieldMatch φ Set.univ b.1 b'.1 ∧
    ∀ c Y, 0 < c → PhaseDomain φ Y c Ω Ω → PhaseMatch φ Y c 2 b.2 b'.2

theorem Paired.fade_blend (ci : i.Credible) {a a'} {φ : Rotate.Map} (d : Dance i a a' φ.iso)
    {Ω f f' b b'} (h : Paired φ Ω f f') (k : Paired φ Ω b b') :
    Paired φ Ω (draw i f b) (draw i f' b') := by
  have e (x) : fade i (φ.iso.pos x) = fade i x := by
    rcases d with ⟨_, _, ⟨_, e⟩ | ⟨_, e⟩⟩
    · rw [e, Iso.pos_ident]
    · unfold fade dial
      rw [e, Sky.turn, Iso.pos_az_eq, Ann.level, ci.regular.pitch_time, ci.regular.pitch_rot]
      rfl
  constructor
  · intro x hx
    dsimp only [draw]
    rw [e, h.1 hx, k.1 hx, map_add, map_smul, map_smul]
  · intro c Y pos dom z hz
    dsimp only [draw]
    have pos₁ : (φ.lift c z).1 = φ.iso.pos z.1 := rfl
    rw [pos₁, e, h.2 c Y pos dom hz, k.2 c Y pos dom hz, map_add,
      φ.scalar_smul, φ.scalar_smul, smul_add]
    rw [smul_comm _ (c^2), smul_comm _ (c^2)]

end Era

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
