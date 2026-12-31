module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver.FillVintagePewter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Air
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Splicing sharp and axial weather

Part of the multi-stage calibration in ADS `tprivate`.
Tools for closing calibration probes through the vintage crossover.
On top of the sharp gallery of probes (into the middle of a private disk)
we require axial probes on a range of bands near its edge.
The new probes have to propagate through renewal moves on the *old*
pencils as well as the new ones. For old moves we split test inputs into a
piece reaching deep that can use the old propagation, and a piece vanishing
deep that allows for entirely local propagation.

There is a subtlety with closed linear hulls (`Hull`):
* On cylinders, arbitrary spectator probes need to be recast as point
  equality tests plus true arc probes.
* On the sharp side, we have to *localize* to the deep region, but the
  closed hull operations need not look local. We argue instead that
  passing the localized probes is equivalent (for lifting fields) to
  passing the full probes after multiplication by suitable scalars;
  this gives stability `Steep.stable_plumb`. Similarly we can use
  cutoffs before small translations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith
open Silo.Tabs ZoomCalc
variable [Request] [Design] [Forecast] [Block] [Zoom]

local notation "S" => State (Fin 3)

/-- Reusable probe family. The stability here has a spectator built into
the space variable, as needed for deck soundness. -/
structure Potent (P : Weather (Fin 3)) : Prop where
  valid : Weather.Valid P
  stable : Hull.Stable (fun f : Unit → S → KC => Cue P (f ()))
  translate : ∃ r : ℝ, ∀ ⦃f⦄, Cue P f → ∀ h : KV 4, Price r h →
    Cue P (fun s => f (s.1, s.2 + h))

variable {P : Weather (Fin 3)} {b : Silver} {f : S → KC}

section PAx
omit [Block]

/-- The first weather to be used after the sharp gallery. The third
spectator keeps the taper setting. -/
def Tied (b : Silver) (f : S → KC) : Prop :=
  ∀ X, b.tieZone X → ∀ φ ψ z w : K,
    f (![φ, ψ, z], X) = f (![φ, ψ, w], X)

lemma cue_PAx_iff [ArcTheory] : Cue b.PAx f ↔ UniformZ b.width f ∧ b.Tied f := by
  rw [cue_PAx]
  apply and_congr_right
  intro _
  constructor
  · intro h X hx φ ψ
    exact D.Clip.still_of_arc _ (h X hx φ ψ)
  · intro h X hx φ ψ ζ
    apply (Arc.const (f (![φ, ψ, 0], X))).congr
    intro t _
    exact h X hx φ ψ _ _

lemma stable_tied [HullTheory] (b : Silver) :
    Hull.Stable (fun f : Unit → S → KC => Hull.Good f ∧ b.Tied (f ())) := by
  unfold Tied
  apply Hull.stable_good.forall_of_and
  intro X
  apply Hull.stable_good.forall_of_and
  intro _
  apply Hull.stable_good.forall_of_and
  intro φ
  apply Hull.stable_good.forall_of_and
  intro ψ
  apply Hull.stable_good.forall_of_and
  intro z
  apply Hull.stable_good.forall_of_and
  intro w
  exact Hull.stable_eqAt ..

end PAx

lemma Weight.potent_PAx [HullTheory] [ArcTheory] (H : Weight b) : Potent b.PAx where
  valid := valid_PAx _
  stable := ((Hull.stable_uniform b.width).and (stable_tied b)).congr (by
    intro f
    rw [cue_PAx_iff]
    exact ⟨fun ⟨u, _, t⟩ => ⟨u (), t⟩,
      fun ⟨u, t⟩ => ⟨fun _ => u, fun _ => u.1, t⟩⟩)
  translate := ⟨b.width + 1, fun _ hf _ hh =>
    H.translate_PAx hf (hh.high (lt_add_one _))⟩

/-! ## Through the cylinder probes -/

/-- Returning from a pocket probe; also, the possibility of moving
a probe by a small arc in spacetime and still satisfying the conditions.
-/
structure Fluid (b : Silver) : Prop where
  arc ⦃u⦄ : b.Shape u → Arc (fun t => b.ann.pocketChart (u t))
  adjust ⦃u⦄ : b.Shape u → ∀ ⦃g : K → KV 4⦄, Arc g →
    (∀ t ∈ delta, High b.width (g t)) →
    ∃ v, b.Shape v ∧ ∀ t ∈ delta,
      b.ann.pocketChart (v t) = b.ann.pocketChart (u t) + g t

lemma Shape.const {x : KV 4} (hx : b.shore (x 2)) : b.Shape (fun _ => x) :=
  ⟨.const _, hx, fun _ => by rw [sub_self]; exact .zero,
    fun _ => by rw [sub_self]; exact .zero,
    fun _ => by rw [sub_self, mul_zero]; exact .zero⟩

lemma Hear.translate (hf : b.Hear f) (B : Fluid b)
    {h : KV 4} (hh : High b.width h) : b.Hear (fun s => f (s.1, s.2 + h)) := by
  intro u hu a
  obtain ⟨v, hv, e⟩ := B.adjust hu (.const h) (fun _ _ => hh)
  exact (hf hv a).congr (fun t ht => congrArg (fun x => f (a t, x)) (e _ ht))

lemma Hear.hol (hf : b.Hear f) (H : Weight b) (B : Fluid b)
    {X : KV 4} (hx : b.shore (b.ann.level X)) (a : KV 3) :
    Hol (fun Y => f (a, Y)) (disc b.width X) := by
  intro g hg m
  obtain ⟨x, xx, rfl⟩ := H.onto hx
  obtain ⟨v, hv, e⟩ := B.adjust (Shape.const xx) (hg.sub (.const (b.ann.pocketChart x))) m
  exact (hf hv (fun _ => a)).congr (fun t ht =>
    congrArg (fun y => f (a, y)) ((e _ ht).trans (add_sub_cancel ..)))

lemma Hear.still [ArcTheory] (hf : b.Hear f) (H : Weight b)
    {X : KV 4} (hx : b.shore (b.ann.level X)) (a c : KV 3) :
    f (a, X) = f (c, X) := by
  obtain ⟨x, xx, rfl⟩ := H.onto hx
  exact D.Clip.still_of_arc (fun a => f (a, b.ann.pocketChart x)) (hf (Shape.const (x := x) xx)) a c

lemma Hear.mk (H : Weight b)
    (still : ∀ X, b.shore (b.ann.level X) → ∀ a, f (0, X) = f (a, X))
    (hears : ∀ u, b.Shape u → Arc (fun t => f (0, b.ann.pocketChart (u t)))) :
    b.Hear f := by
  intro u hu a
  refine (hears _ hu).congr (fun t ht => still _ ?_ _)
  rw [H.level_at hu ht]
  exact H.shore_at hu ht

lemma Weight.stable_hear [ArcTheory] [HullTheory] (H : Weight b) (B : Fluid b) :
    Hull.Stable (fun f : Unit → S → KC => Hull.Good f ∧ b.Hear (f ())) := by
  have hs : Hull.Stable (fun f : Unit → S → KC => Hull.Good f ∧
      ∀ X, b.shore (b.ann.level X) → ∀ a, f () (0, X) = f () (a, X)) := by
    apply Hull.stable_good.forall_of_and
    intro X
    apply Hull.stable_good.forall_of_and
    intro _
    apply Hull.stable_good.forall_of_and
    intro a
    exact Hull.stable_eqAt ..
  have hc : Hull.Stable (fun f : Unit → S → KC => Hull.Good f ∧
      ∀ u, b.Shape u → Arc (fun t => f () (0, b.ann.pocketChart (u t)))) := by
    apply Hull.stable_good.forall_of_and
    intro u
    apply Hull.stable_good.forall_of_and
    intro hu
    apply Hull.stable_arc
    exact ⟨.const _, B.arc hu⟩
  refine (hs.and hc).congr (fun _ => ?_)
  exact ⟨fun ⟨⟨g, s⟩, _, c⟩ => ⟨g, .mk H s c⟩,
    fun ⟨g, h⟩ => ⟨⟨g, fun _ hx => h.still H hx 0⟩, g, fun _ hu => h hu _⟩⟩

/-! ## Sharp probes restricted to deep places -/

/-- Sharp probes have the following features:
they can't cross any buffer refining the transition into the
interior, and the coefficients include cutoffs down to this scale. -/
structure Steep (b : Silver) (P : Weather (Fin 3)) : Prop extends
    Potent P, Weight b where
  bank (p) : p ∈ P → ∀ i ∈ p.scale.dom, deep (b.ann.level (p.visit i).2) →
    ∃ a : ℝ, 0.3 < a ∧ a ≤ 2 ∧
      ∀ j ∈ p.scale.dom, K.real a * Z ≤ b.ann.level (p.visit j).2
  cut {a c : ℝ} : 0.3 < a → a < c → c ≤ 2 →
    ∃ χ : S → KC, Cue P χ ∧
      (∀ s, b.ann.level s.2 ≤ K.real a * Z → χ s = 0) ∧
      ∀ s, K.real c * Z ≤ b.ann.level s.2 → χ s = 1
  hear {f : S → KC} : Cue P f → b.Hear f

omit [Request] [Design] [Forecast] [Block] in
private lemma replace_blue {s : Scale} (h : s.Legal) {x y : s.I → KC}
    (hx : s.blue x) (e : ∀ i ∈ s.dom, x i = y i) : s.blue y :=
  ⟨h.congr hx.1 (fun i hi => congrArg _ (e i hi)),
   h.congr hx.2 (fun i hi => congrArg _ (e i hi))⟩

namespace Steep
variable (H : Steep b P)
include H

lemma buffered {p} (hp : p ∈ b.plumb P) :
    ∃ a : ℝ, 0.3 < a ∧ a ≤ 2 ∧
      ∀ j ∈ p.scale.dom, K.real a * Z ≤ b.ann.level (p.visit j).2 :=
  H.bank p hp.1 _ (H.valid p hp.1).root (hp.2 _ (H.valid p hp.1).root)

/-- Away from zero on a cutoff, plumb probes suffice. -/
lemma mul_cut {χ : S → KC} (hc : Cue P χ)
    (hw : ∀ s, χ s ≠ 0 → deep (b.ann.level s.2))
    (hf : Cue (b.plumb P) f) : Cue P (χ * f) := by
  have hv : Weather.Valid (b.plumb P) := H.valid.sub (Set.sep_subset _ _)
  have hp := hv.mul (hc.sub (Set.sep_subset _ _)) hf
  refine ⟨hp.lifts, fun p mp => ?_⟩
  by_cases wz : ∀ i ∈ p.scale.dom, χ (p.visit i) = 0
  · refine replace_blue (H.valid p mp) ((H.valid.const 0).passes _ mp) ?_
    intro i hi
    rw [Pi.mul_apply]
    rw [wz i hi, zero_mul]
  push Not at wz
  obtain ⟨i, hi, hwz⟩ := wz
  obtain ⟨a, ha, -, w⟩ := H.bank p mp _ hi (hw _ hwz)
  exact hp.passes p ⟨mp, fun j hj => ⟨a, ha, w j hj⟩⟩

lemma extend {a c : ℝ} (ha : 0.3 < a) (hac : a < c) (hc : c ≤ 2)
    (hf : Cue (b.plumb P) f) :
    ∃ g, Cue P g ∧
      (∀ s, b.ann.level s.2 ≤ K.real a * Z → g s = 0) ∧
      ∀ s, K.real c * Z ≤ b.ann.level s.2 → g s = f s := by
  obtain ⟨χ, t, z, w⟩ := H.cut ha hac hc
  refine ⟨χ * f, H.mul_cut t (fun s e => ⟨a, ha, le_of_not_gt (fun l => e (z s l.le))⟩) hf,
    fun s l => ?_, fun s l => ?_⟩
  · rw [Pi.mul_apply, z s l, zero_mul]
  · rw [Pi.mul_apply, w s l, one_mul]

lemma plumb_mk (lf : Lifts f)
    (h : ∀ a : ℝ, 0.3 < a → a ≤ 2 → ∃ g,
      Cue P g ∧ ∀ s, K.real a * Z ≤ b.ann.level s.2 → g s = f s) :
    Cue (b.plumb P) f := by
  refine ⟨lf, fun p hp => ?_⟩
  obtain ⟨a, ha, hb, deeper⟩ := H.buffered hp
  obtain ⟨g, hg, e⟩ := h a ha hb
  exact replace_blue (H.valid p hp.1) (hg.passes p hp.1)
    (fun j hj => e _ (deeper j hj))

lemma stable_plumb [HullTheory] :
    Hull.Stable (fun f : Unit → S → KC => Cue (b.plumb P) (f ())) := by
  have k : Hull.Stable (fun f : Unit → S → KC => Hull.Good f ∧
      ∀ χ, Cue P χ → (∀ s, χ s ≠ 0 → deep (b.ann.level s.2)) → Cue P (χ * f ())) := by
    apply Hull.stable_good.forall_of_and
    intro χ
    apply Hull.stable_good.forall_of_and
    intro hc
    apply Hull.stable_good.forall_of_and
    intro _
    exact Hull.stable_good.comap H.stable (Hull.normal_mul
      (show Hull.Good (fun _ : Unit => χ) from fun _ => hc.lifts))
  refine k.congr (fun f => ⟨?_, fun h => ⟨fun _ => h.lifts, fun _ t w => H.mul_cut t w h⟩⟩)
  rintro ⟨lf, hf⟩
  refine H.plumb_mk (lf ()) (fun a ha hb => ?_)
  obtain ⟨c, hc, hca⟩ := exists_between ha
  obtain ⟨χ, t, z, w⟩ := H.cut hc hca hb
  refine ⟨χ * f (), hf χ t (fun s e => ⟨c, hc, le_of_not_gt (fun l => e (z s l.le))⟩),
    fun s l => ?_⟩
  rw [Pi.mul_apply, w s l, one_mul]

lemma shift_plumb (hf : Cue (b.plumb P) f) {h : KV 4} (hh : High b.width h)
    (ht : ∀ g, Cue P g → Cue P (fun s => g (s.1, s.2 + h))) :
    Cue (b.plumb P) (fun s => f (s.1, s.2 + h)) := by
  refine H.plumb_mk ((LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const h))).post hf.lifts)
    (fun a ha hb => ?_)
  obtain ⟨c, hc, hca⟩ := exists_between ha
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  obtain ⟨g, hg, -, w⟩ := H.extend hd hdc (hca.le.trans hb) hf
  refine ⟨_, ht g hg, fun s l => w _ (realMul_lt hca Z_pos Z_exact.low l ?_).le⟩
  apply H.level_brass
  change High brass (s.2 + h - s.2)
  rw [add_sub_cancel_left]
  exact hh.mono H.brass_width

lemma potent [HullTheory] [ArcTheory] (B : Fluid b) : Potent (b.PShore P) where
  valid := valid_PShore b H.valid
  stable := (H.stable_plumb.and (H.stable_hear B)).congr (by
    intro _
    rw [cue_PShore]
    exact ⟨fun ⟨x, _, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨x, fun _ => x.lifts, y⟩⟩)
  translate := by
    obtain ⟨r, hr⟩ := H.translate
    refine ⟨max r (b.width + 1), fun f hf h hh => cue_PShore.mpr ?_⟩
    obtain ⟨p, t⟩ := cue_PShore.mp hf
    have high := (hh.mono (le_max_right ..)).high (lt_add_one _)
    exact ⟨H.shift_plumb p high (fun _ hg => hr hg h (hh.mono (le_max_left ..))),
      t.translate B high⟩

lemma toPShore (hf : Cue P f) : Cue (b.PShore P) f :=
  cue_PShore.mpr ⟨hf.sub (Set.sep_subset ..), H.hear hf⟩

lemma toPF (hf : Cue P f) (u : UniformZ b.width f) : Cue (b.PF P) f :=
  cue_PF.mpr ⟨u.mono' (by karith [b.width_pos]), H.toPShore hf⟩

end Steep

/-! ## Crossing with the existing moves -/

/-- Conditions on a renewal move. Deep down its effect is as in
a sharp calibration, and the effect on inputs supported deep is
too, up to a root mask with known axial regularity. For inputs
vanishing deep we require axial propagation directly. -/
structure Splice (b : Silver) (P : Weather (Fin 3))
    (E : (S → KC) → S → KC) : Prop where
  deep {a : ℝ} : 0.3 < a → a ≤ 2 → ∀ ⦃f g⦄,
    Lifts f → Cue P g → (∀ s, K.real a * Z ≤ b.ann.level s.2 → f s = g s) →
    ∃ q, Cue P q ∧ ∀ s, K.real a * Z ≤ b.ann.level s.2 → E f s = q s
  high {g} : Cue P g → (∀ s, b.ann.level s.2 ≤ Z → g s = 0) →
    ∃ q d, Cue P q ∧ b.Hear d ∧ E g = q * d
  short {f : S → KC} : Lifts f → b.Hear f → (∀ s, 2 * Z ≤ b.ann.level s.2 → f s = 0) →
    b.Hear (E f)

namespace Splice
variable {E : (S → KC) → S → KC}
variable (k : Splice b P E) (H : Steep b P)
include k H

lemma plumb (hf : Cue (b.plumb P) f) (l : Lifts (E f)) :
    Cue (b.plumb P) (E f) := by
  refine H.plumb_mk l (fun a ha hb => ?_)
  obtain ⟨c, hc, hca⟩ := exists_between ha
  obtain ⟨g, hg, -, w⟩ := H.extend hc hca hb hf
  obtain ⟨q, hq, e⟩ := k.deep ha hb hf.lifts hg (fun s l => (w s l).symm)
  exact ⟨q, hq, fun s l => (e s l).symm⟩

lemma hear (hf : Cue (b.PShore P) f)
    (add : ∀ p q, Lifts p → Lifts q → Lifts (p + q) → E (p + q) = E p + E q) :
    b.Hear (E f) := by
  obtain ⟨h, v⟩ := cue_PShore.mp hf
  obtain ⟨g, hg, z, w⟩ := H.extend (a := 1) (by karith) (by karith) le_rfl h
  obtain ⟨q, d, hq, hd, e⟩ := k.high hg (by simpa only [map_one, one_mul] using z)
  have ls : Lifts (f - g) := hf.lifts.sub hg.lifts
  have m : b.Hear (E (f - g)) := k.short ls
    (fun _ hu a => (v hu a).sub (H.hear hg hu a)) (by
      intro s t
      exact sub_eq_zero.mpr (w s (by rwa [map_ofNat])).symm)
  have p := add (f - g) g ls hg.lifts (by rw [sub_add_cancel]; exact hf.lifts)
  rw [sub_add_cancel, e] at p
  rw [p]
  exact fun _ hu a => (m hu a).add ((H.hear hq hu a).mul (hd hu a))

lemma move (hf : Cue (b.PShore P) f)
    (n : Hull.IsNormal (fun g : Unit → S → KC => fun i => E (g i))) :
    Cue (b.PShore P) (E f) := by
  refine cue_PShore.mpr ⟨k.plumb H (cue_PShore.mp hf).1 ?_,
    k.hear H hf (fun p q a b c => ?_)⟩
  · exact n.good (f := fun _ => f) (fun _ => hf.lifts) ()
  · exact congrFun (n.map_add (f := fun _ => p) (g := fun _ => q)
      (fun _ => a) (fun _ => b) (fun _ => c)) ()

end Splice

/-! ## Establishing sharp weather

We give tools for the cut, and for hearing on cylinder probes (a
separate analyticity argument). We will specialize them later to
the sharp probes measuring profile regularity on the private disk.
-/

open Glide

/-- Depth cutoff for deep probes. -/
def brim (a c : ℝ) (x : K) : K :=
  K.smoothTransition ((x - K.real a * Z) * (K.real (c - a) * Z)⁻¹)

section
omit [Forecast]
variable {a c : ℝ} {x : K}

private lemma brim_pos (h : a < c) : 0 < K.real (c - a) * Z :=
  mul_pos (by rw [map_sub]; exact sub_pos.mpr (realLT h)) Z_pos

lemma brim_zero (h : a < c) (hx : x ≤ K.real a * Z) : brim a c x = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (inv_nonneg.mpr (brim_pos h).le))

lemma brim_one (h : a < c) (hx : K.real c * Z ≤ x) : brim a c x = 1 :=
  K.smoothTransition.one_of_one_le (by
    rw [← div_eq_mul_inv, le_div_iff₀ (brim_pos h), one_mul, map_sub, sub_mul]
    exact sub_le_sub hx le_rfl)

/-- If the middle is touched, it suffices to be an arc there. -/
lemma brim_arc [ElemTheory] {u : K → K} (h : a < c)
    (d : ∀ t ∈ delta, High zVal (u t - u 0))
    (middle : Price zVal (u 0) → Arc u) :
    Arc (fun t => brim a c (u t)) := by
  by_cases g : Price zVal (u 0)
  · unfold brim
    apply (((middle g).sub (.const _)).mul (.const _)).smoothTransition
    intro t ht
    rw [← sub_mul, sub_sub_sub_cancel_right]
    zprice [d t ht, sub_pos.mpr h]
  · rcases le_total (u 0) 0 with hn | hp
    · refine (Arc.const 0).congr (fun t ht => (brim_zero h ?_).symm)
      by_contra! l
      have w : Price zVal (u t - u 0 - K.real a * Z) := by zprice [d t ht]
      have p : -u 0 ≤ u t - u 0 - K.real a * Z := by karith [l]
      exact g (w.of_abs_le (by rw [abs_of_nonpos hn]; exact p.trans (le_abs_self _)))
    · refine (Arc.const 1).congr (fun t ht => (brim_one h ?_).symm)
      by_contra! l
      have w : Price zVal (K.real c * Z - (u t - u 0)) := by zprice [d t ht]
      exact g (w.of_le hp (by karith [l]))

end

namespace Weight
variable (H : Weight b)
include H

lemma brim_uniform [ElemTheory] {a c : ℝ} (h : a < c) :
    UniformZ brass (fun s : S => (brim a c (b.ann.level s.2) : KC)) where
  lifts := by
    have l : Lifts (fun s : S => b.ann.level s.2) :=
      (LiftsOn.const _).mul ((LiftsOn.id.snd.post H.regular.pitch_lifts).sub (.const _))
    exact ((l.sub (.const _)).mul (.const _)).smoothTransition.ofK
  hol x _ hu m := by
    rename_i u
    have d (t) (ht : t ∈ delta) : High brass ((u t).2 - (u 0).2) :=
      ((mem_disc.mp (m ht)).sub_trans (mem_disc.mp (m zero_mem_delta)).sub_symm).snd
    refine (brim_arc h (fun t ht => H.level_brass (d t ht)) ?_).ofK
    intro g
    have z := H.regular.pitch_reg.hol _ (H.tube g) hu.snd
      (fun t ht => mem_disc.mpr ((d t ht).mono (by price [])))
    exact (Arc.const _).mul (z.sub (.const _))

lemma chart_high {q r : KV 4} {p : ℝ} (hq : q ∈ b.ann.band) (hr : r ∈ b.ann.band)
    (h : High p (q - r)) : High p (b.ann.chart q - b.ann.chart r) := by
  obtain ⟨s, hs, g⟩ := h
  obtain ⟨e, he, hes⟩ := exists_between hs
  have m := H.regular.chart_lip (mon e) hq hr
    (fun i => ((g.high hes).apply i).abs_lt_mon.le)
  have w : High p (100 * mon e) := by zprice [he]
  exact high_pi_iff.mpr fun i => w.of_abs_le ((m i).trans (le_abs_self _))

private lemma hear_parallel (hf : UniformZ brass f)
    {q : K → KV 4} (hq : Arc q) (m : ∀ t ∈ delta, q t ∈ b.ann.band)
    (d : ∀ t ∈ delta, High brass (q t - q 0)) (a : KV 3) :
    Arc (fun t => f (a, b.ann.chart (q t))) := by
  have m₀ := m _ zero_mem_delta
  have c := H.regular.chart_reg.hol _ m₀ hq
    (fun t ht => mem_disc.mpr ((d _ ht).mono (by price [])))
  exact hf.hol (a, b.ann.chart (q 0)) (show Arc (fun t => (a, b.ann.chart (q t))) from
      ⟨.const a, c⟩) (fun t ht => mem_disc.mpr (show High brass ((a - a), _) from
        High.pair (by rw [sub_self]; exact .zero) (H.chart_high (m _ ht) m₀ (d _ ht))))

/-- To hear on every shape, broad regularity plus exact rotation
probes suffices. The spectator can switch arbitrarily along such
a probe. -/
lemma hear [ArcTheory] (hf : UniformZ brass f)
    (rotate : ∀ X, b.shore (b.ann.level X) → ∀ (t z : K → K), Arc z →
      (∀ s ∈ delta, High 0 (z s - z 0)) → ∀ a : K → KV 3,
      Arc (fun s => f (a s, AxK.shiftT (t s) (AxK.rot (z s) X)))) :
    b.Hear f := by
  intro u hu a
  let v (s t : K) : KV 4 := ![u s 0, u s 1, u t 2, u t 3]
  have e : ∀ t, u t = v t t := by
    intro t
    funext i
    fin_cases i <;> rfl
  let q (s t) := b.ann.pocket (v s t)
  have live (s t) (ht : t ∈ delta) : b.shore (v s t 2) := H.shore_at hu ht
  simp only [show ∀ t, b.ann.pocketChart (u t) = b.ann.chart (q t t) from
    fun t => congrArg b.ann.pocketChart (e t)]
  apply arc_diag (fun s t => f (a s, b.ann.chart (q s t)))
  · intro s _
    refine H.hear_parallel hf ?_ (fun t ht => H.pocket_band (live _ t ht)) ?_ (a s)
    · intro i
      fin_cases i
      · exact Arc.const (u s 0 * b.ann.pocketUnit * b.ann.red)
      · exact Arc.const (u s 1 * b.ann.pocketUnit / 3)
      · change Arc (fun t => b.ann.pdag + u t 2 / b.ann.a)
        simp only [H.ann_a, div_one]
        exact (Arc.const _).add (hu.arc 2)
      · change Arc (fun t => u t 3 / b.ann.a)
        simpa only [H.ann_a, div_one] using hu.arc 3
    · intro t ht
      apply high_pi_iff.mpr
      intro i
      fin_cases i
      · let p := u s 0 * b.ann.pocketUnit * b.ann.red
        change High brass (p - p)
        rw [sub_self]; exact .zero
      · let p := u s 1 * b.ann.pocketUnit / 3
        change High brass (p - p)
        rw [sub_self]; exact .zero
      · change High brass (b.ann.pdag + u t 2 / b.ann.a - (b.ann.pdag + u 0 2 / b.ann.a))
        rw [H.ann_a, div_one, div_one, add_sub_add_left_eq_sub]
        exact (hu.rx ht).mono ((H.brass_le _).trans (H.yWidth_le hu.shore))
      · change High brass (u t 3 / b.ann.a - u 0 3 / b.ann.a)
        rw [H.ann_a, div_one, div_one]
        exact (hu.ry ht).mono (H.brass_le _)
  · intro t ht
    have w := live 0 t ht
    have wx : b.shore (b.ann.level (b.ann.chart (q 0 t))) := by
      change b.shore (b.ann.level (b.ann.pocketChart (v 0 t)))
      rwa [H.pocket_level w]
    let z (s) := q s t 1 - q 0 t 1
    have az : Arc z := by
      change Arc (fun s => u s 1 * b.ann.pocketUnit / 3 - q 0 t 1)
      simp only [div_eq_mul_inv]
      exact (((hu.arc 1).mul (.const _)).mul (.const _)).sub (.const _)
    have dz (s) (hs : s ∈ delta) : High 0 (z s - z 0) := by
      rw [show z 0 = 0 from sub_self _, sub_zero]
      change High 0 (u s 1 * b.ann.pocketUnit / 3 - u 0 1 * b.ann.pocketUnit / 3)
      rw [← sub_div, ← sub_mul, mul_comm]
      zprice [hu.z hs]
    refine (rotate _ wx (fun s => q s t 0 - q 0 t 0) z az dz a).congr ?_
    intro s _
    have d : slide (q s t 0 - q 0 t 0) (z s) (q 0 t) = q s t := by
      funext i
      fin_cases i
      · exact add_sub_cancel _ _
      · exact add_sub_cancel _ _
      · exact add_zero _
      · exact add_zero _
    beta_reduce
    rw [← H.regular.chart_slide (q := q 0 t) (H.pocket_band w), d]

end Weight

end

/-!
## Angular weather

For angular coefficients we initially impose the same sharp weather at
each fixed unit momentum, plus analyticity when the momentum is allowed
a wide disc. This propagates to the whole pool: differentiation works
thanks to translation stability and sampling into a closed linear hull.
After adjoining narrow angular masks we instead use axial orbit probes.
-/

open ZoomCalc Filter

open Counter Silo.Tabs Lucid
open OpticK (Phase)

variable [Zoom]

/-- Phase space coefficients depending on the setting. -/
abbrev Mask := KV 3 → OH

/-- Test at a fixed momentum. -/
def swatch (f : Mask) (p : KV 4) (s : State (Fin 3)) :=
  f s.1 (s.2, p)

/-- Cue membership together with arbitrary momentum probes
in the disc. -/
structure Hue (P : Weather (Fin 3)) (e : ℝ) (f : Mask) : Prop where
  cue {p} : ExactPrice e p → Cue P (swatch f p)
  hol {p} : ExactPrice e p → ∀ s, Hol (fun q => swatch f q s) (disc e p)

variable {P : Weather (Fin 3)} {e : ℝ} {f : Mask}

namespace Hue

lemma one (h : Weather.Valid P) : Hue P e 1 where
  cue _ := h.const _
  hol _ _ := .const _

lemma momentum (h : Weather.Valid P) (i : Fin 4) :
    Hue P e (fun _ z => (z.2 i : KC)) where
  cue {p} _ := h.const (p i)
  hol _ _ _ ha _ := (ha.apply i).ofK

lemma mul (h : Weather.Valid P) {g} (hf : Hue P e f) (hg : Hue P e g) :
    Hue P e (f * g) where
  cue hp := h.mul (hf.cue hp) (hg.cue hp)
  hol hp s := (hf.hol hp s).mul (hg.hol hp s)

private lemma tiny (x : KV 4) (r : ℝ) :
    ∀ᶠ t in nhdsZ (0 : K), High r (t • x) := by
  have h := limZ_line 0 x
  obtain ⟨s, hs⟩ := exists_gt r
  exact (h s).mono (fun t ht => by simpa only [sub_zero, zero_add] using ht.high hs)

lemma dif [ArcTheory] [HullTheory]
    (hf : Hue P e f) (H : Potent P) {w}
    (u : ∀ a x, Hol (f a) (disc w x)) (v : Phase 4) :
    Hue P e (fun a z => difZ (f a) z v) where
  cue {p} hp := by
    have g : swatch (fun a z => difZ (f a) z v) p =
        fun s => difZ (fun t => f s.1 ((s.2, p) + t)) 0 v := by
      funext s
      unfold swatch
      exact difZ_congr_line (Eventually.of_forall (fun t => by rw [zero_add]))
    rw [g]
    obtain ⟨r, hr⟩ := H.translate
    refine H.stable.hol_difZ
      (F := fun t _ (s : State (Fin 3)) => f s.1 ((s.2, p) + t)) (r := max w (max r e))
      (a := 0) ?_ ?_ v
    · intro t ht
      rw [mem_disc, sub_zero] at ht
      have q := ht.mono (le_max_right ..)
      exact hr (hf.cue (hp.add (q.snd.mono (le_max_right ..)))) _
        (q.fst.mono (le_max_left ..)).price
    · intro _ s t ht m
      refine u s.1 (s.2, p) ((Arc.const _).add ht) (fun i hi => ?_)
      have p := m hi
      rw [mem_disc, sub_zero] at p
      rw [mem_disc, add_sub_cancel_left]
      exact p.mono (le_max_left ..)
  hol {p} hp s q hq m := by
    have a (x) : HolAt (f s.1) x := ⟨_, u s.1 x⟩
    refine arc_of_hasDifZ (fun i _ => (a (s.2, q i)).hasDifZ v) ?_
    refine (tiny v.2 e).mono (fun t ht => ?_)
    refine hf.hol hp (s.1, s.2 + t • v.1) (hq.add (.const _)) ?_
    intro r hr
    rw [mem_disc, add_sub_right_comm]
    exact (mem_disc.mp (m hr)).add ht

lemma pool [ArcTheory] [HullTheory]
    (H : Potent P) {seed : Set Mask} {w}
    (u : ∀ g ∈ seed, ∀ z, Hol (Function.uncurry g) (disc w z))
    (h : ∀ g ∈ seed, Hue P e g) (hf : Pool seed f) : Hue P e f := by
  induction hf with
  | seed hg => exact h _ hg
  | one => exact one H.valid
  | momentum i => exact momentum H.valid i
  | mul _ _ a b => exact mul H.valid a b
  | deriv hg d ih =>
    refine ih.dif H (w := w) ?_ (Pool.dir d)
    intro a x t ht m
    exact hg.broad (i := id) (fun g h => u g h (a, x))
      (show Arc (fun i => (a, t i)) from ⟨.const _, ht⟩)
      (fun _ hi => High.pair (by rw [sub_self]; exact .zero) (mem_disc.mp (m hi)))

end Hue

/-- Probe criterion for angular masks. It suffices for the seed itself:
propagation will only have to track two kinds of probes separately. -/
def Dyed (P : Weather (Fin 3)) (e : ℝ) (f : Mask) : Prop :=
  ∀ c ∈ P, ∀ p : c.scale.I → KV 4, (∀ i, c.scale.ok (fun j => p j i)) →
    ExactPrice e (p c.scale.o) → c.scale.Little e p →
    c.scale.blue (fun j => swatch f (p j) (c.visit j))

lemma Dyed.hue (hf : Dyed P e f) (u : Lifts (Function.uncurry f)) (hv : Weather.Valid P)
    {r} (hi : iso r ⊆ P) : Hue P e f where
  cue {p} hp := by
    refine ⟨(LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const p))).post u,
      fun c hc => hf c hc (fun _ => p) (fun _ => (hv _ hc).const _) hp ?_⟩
    exact ⟨fun _ _ => by rw [sub_self]; exact .zero,
      fun _ _ => ⟨e + 1, lt_add_one _, fun _ _ => by rw [sub_self]; exact .zero⟩⟩
  hol {p} hp s q hq m := by
    have ray_mem : ray (fun _ => s) ∈ P :=
      hi ⟨_, ⟨.const _, fun _ _ => mem_disc_self⟩, rfl⟩
    have g := mem_disc.mp (m zero_mem_delta)
    have x := hp.add g
    rw [add_sub_cancel] at x
    refine hf _ ray_mem q (fun i => hq.apply i) x ?_
    exact ⟨fun _ ht => (mem_disc.mp (m ht)).sub_trans g.sub_symm, fun _ h => h.elim⟩

lemma Hue.sub (hf : Hue P e f) {Q} (hq : Q ⊆ P) : Hue Q e f where
  cue hp := (hf.cue hp).sub hq
  hol hp := hf.hol hp

/-- Put the two kinds of analytic probes together. -/
lemma Hue.arc [ArcTheory] (hf : Hue P e f) {a} (ha : ray a ∈ P)
    {p : K → KV 4} (hp : Arc p) (he : ExactPrice e (p 0))
    (hd : ∀ t ∈ delta, High e (p t - p 0)) :
    Arc (fun t => swatch f (p t) (a t)) := by
  refine arc_diag (fun t s => swatch f (p s) (a t))
    (fun t _ => hf.hol he _ hp (fun _ ht => mem_disc.mpr (hd _ ht))) ?_
  intro s hs
  have x := he.add (hd s hs)
  rw [add_sub_cancel] at x
  exact (hf.cue x).ray ha

/-! ## Orbit analyticity after adjoining shallow masks

At this stage we use just the axial orbit probes; in particular the
direction co-rotates. This workaround lets us adjoin masks too thin
to satisfy the hue condition.
-/

open Rotate Rotate.Iso
open scoped Matrix

private lemma azL (z : K) (p : KV 4) : (az 0 z).pos p = azMat z *ᵥ p := by
  rw [azMat_mulVec_eq_rot, pos_az_rot]

private lemma az_high (z : K) {p : KV 4} (h : High e p) : High e (azMat z *ᵥ p) := by
  have s (x : K) : High e (x - x) := by rw [sub_self]; exact .zero
  have t := pos_high_sub (s 0) (s z) (x := p) (y := 0) (by rwa [sub_zero]) .zero .zero
  rwa [azL, azL, Matrix.mulVec_zero, sub_zero] at t

lemma az_exact (z : K) {p : KV 4} (h : ExactPrice e p) : ExactPrice e (azMat z *ᵥ p) := by
  constructor
  · by_contra g
    obtain ⟨w, hw, q⟩ := not_price_iff.mp g
    exact q (az_high z (h.price.high hw))
  · intro g
    have d := az_high (-z) g
    rw [Matrix.mulVec_mulVec, ← azMat_add, neg_add_cancel, azMat_zero, Matrix.one_mulVec] at d
    exact h.low d

lemma az_arc [ElemTheory] {z : K → K} (h : Arc z)
    (d : ∀ t ∈ delta, High 0 (z t - z 0)) (p : KV 4) :
    Arc (fun t => azMat (z t) *ᵥ p) := by
  simp only [← azL]
  exact pos_arc (.const _) h (.const _) (fun _ ht => mem_disc.mpr (d _ ht))

/-- Invariance under axial isometries. -/
def Loyal (f : Mask) : Prop :=
  ∀ (a : KV 3) (t z : K) (x p : KV 4),
    f a ((az t z).pos x, azMat z *ᵥ p) = f a (x, p)

private lemma Loyal.twist (hf : Loyal f) (a : KV 3) (t z : K) (x p : KV 4) (h : Phase 4) :
    f a (x + azMat (-z) *ᵥ h.1, p + azMat (-z) *ᵥ h.2)
      = f a (((az t z).pos x, azMat z *ᵥ p) + h) := by
  rw [← hf a t z, pos_add, m_az, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← azMat_add, add_neg_cancel, azMat_zero, Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

private lemma Loyal.twist_arc [ElemTheory] (hf : Loyal f)
    (a : KV 3) (x p : KV 4) (u : HolAt (f a) (x, p))
    {z : K → K} (hz : Arc z) (d : ∀ i ∈ delta, High 0 (z i - z 0)) (t : K → K) :
    ∀ᶠ h in nhdsZ (0 : Phase 4), Arc (fun i => f a (((az (t i) (z i)).pos x, azMat (z i) *ᵥ p) + h)) := by
  obtain ⟨w, wu⟩ := u
  refine eventually_nhdsZ_iff.mpr ⟨w + 1, fun h gh => ?_⟩
  rw [sub_zero] at gh
  have hh := gh.high (lt_add_one _)
  have r := az_arc hz.neg (fun i hi => by rw [← neg_sub']; exact (d i hi).neg)
  simp only [← hf.twist]
  refine wu ⟨(Arc.const _).add (r h.1), (Arc.const _).add (r h.2)⟩ ?_
  intro i _
  apply mem_disc.mpr
  rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
  exact (az_high _ hh.fst).pair (az_high _ hh.snd)

variable [Request] [Design] [Forecast] [Block] {b : Silver}

/-- Analyticity on axial orbit probes, at exact-unit momenta. -/
def Ribbon (b : Silver) (f : Mask) : Prop :=
  ∀ a, ∀ ⦃X p⦄, b.shore (b.ann.level X) → ExactPrice 0 p →
    ∀ ⦃t z : K → K⦄, Arc t → Arc z → (∀ i ∈ delta, High 0 (z i - z 0)) →
    Arc (fun i => f a ((az (t i) (z i)).pos X, azMat (z i) *ᵥ p))

/-- Sharp or exactly equivariant masks, jointly. -/
lemma Weight.ribbon_pool [ElemTheory] [ArcTheory]
    (H : Weight b) (B : Fluid b) {seed : Set Mask}
    (hol : ∀ g ∈ seed, ∀ a x, HolAt (g a) x)
    (s : ∀ g ∈ seed, Hue (b.PShore P) 0 g ∨ Loyal g)
    (hf : Pool seed f) : b.Ribbon f := by
  intro a X p hx hp t z ht hz d
  have azp := az_arc hz d p
  refine hf.arc (z := fun i => ((az (t i) (z i)).pos X, azMat (z i) *ᵥ p)) (b := fun _ => a)
    azp hol (fun g hg => ?_)
  rcases s g hg with h | h
  · refine eventually_nhdsZ_iff.mpr ⟨b.width + 1, fun k gk => ?_⟩
    rw [sub_zero] at gk
    have w := gk.high (lt_add_one _)
    obtain ⟨u, hu, eu⟩ := H.shape_rotate hx ht hz d
    obtain ⟨v, hv, ev⟩ := B.adjust hu (.const k.1) (fun _ _ => w.fst)
    have hm : b.cyl v (fun _ => a) ∈ b.PShore P := Or.inr ⟨_, _, hv, rfl⟩
    have pp := azp.add (.const k.2)
    have pe := (az_exact (z 0) hp).add (w.snd.mono b.width_pos.le)
    have pd (i) (hi : i ∈ delta) :
        High 0 (azMat (z i) *ᵥ p + k.2 - (azMat (z 0) *ᵥ p + k.2)) := by
      rw [add_sub_add_right_eq_sub, ← azL, ← azL]
      exact pos_high_sub (by rw [sub_self]; exact .zero) (d i hi)
        (by rw [sub_self]; exact .zero) (hp.price.apply _) (hp.price.apply _)
    refine (h.arc hm pp pe pd).congr (fun i hi => ?_)
    change g a (b.ann.pocketChart (v i), _) = g a ((az (t i) (z i)).pos X + k.1, _)
    rw [ev i hi, eu i, pos_az_eq]
  · exact h.twist_arc a X p (hol g hg a (X, p)) hz d t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver
