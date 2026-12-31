module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcElementaryODE -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot.CanonLimit

-- internal

/-!
# Canonical periodic slots and first variations

These statements use a **fixed** period; no estimates involving the
period are required. We fix four pins at time zero.

Construction of periodic frames `canonical_iff`: see `FrameHigh` for
the high coefficients extension, `FrameMark` for low coefficients
and both directions of the local mark geometry.

For first variations and continuity we use shooting with aim consisting of pins and seam,
from rate and initial slots; in particular:

* `CanonVoice`: canonical full solution, triviality of pinned kernel
* `CanonShot`: shooting map; solution of pinned linearization via its
  derivative
* `CanonLimit`: continuity and rate response via frame → mark and
  mark secants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO

open Cyl ER

variable {c : Config} {L : ℝ} {m : Mark} {f : Frozen} {g : TenF}

/-- Over a marked ray there is a unique normalized periodic extension to full frame. -/
theorem canonical_iff {G : GField}
    (hL : 0 < L) (hm : IsMark G L m) (hv : Good c m.v)
    (hg : ∀ x ∈ tube 0.35, TemporalAt ((c.N : ℕ∞)+2) G x) (hp : Periodic G L)
    (z : ℝ → Frame c) :
    Normal G L m z ↔ z = canonical c G L m := /-impl-/
  FrameHigh.normal ⟨hL, hp, (fun x hx => hg x (smaller hx)), hv.one⟩ hm hv z

theorem Normal.frameOrbit {z : ℝ → Frame c} (hz : Normal (tensor g) L m z) :
    FrameOrbit g m.v L z := /-impl-/
  ⟨hz.periodic, hz.valid, hz.deriv⟩

theorem Medium.of_le {k j : ℕ∞} (h : Medium k f g L) (hj : j ≤ k) :
    Medium j f g L := /-impl-/
  h.lower hj

theorem Medium.usable {k : ℕ∞} (h : Medium k f g L) {v : Rates} (hv : Good c v)
    (t : ℝ) {s : Slots c} (hs : s.Valid) : Usable k f g v t s := /-impl-/
  h.use hv t hs

theorem Medium.canonical_frame (h : Medium (c.arity+3) f g L)
    (hm : IsMark (tensor g) L m) (hv : Good c m.v) :
    Normal (tensor g) L m (canonical c (tensor g) L m) := /-impl-/
  (h.normal le_rfl hm hv _).mpr rfl

namespace CanonBase
variable (h : CanonBase c f g L m) {k : ℕ}
include h

theorem slots : NormalSlots f g L m (canonicalSlots c f g L m) := /-impl-/
  h.full

theorem unique {s : ℝ → Slots c} (hs : NormalSlots f g L m s) :
    s = canonicalSlots c f g L m := /-impl-/
  h.eq_full hs

theorem slots_frame :
    (fun t => (canonicalSlots c f g L m t).1) = canonical c (tensor g) L m := /-impl-/
  h.frame_eq h.full

theorem slots_reg (hreg : Medium (c.arity+k) f g L) (t : ℝ) :
    CAt (k+1) (canonicalSlots c f g L m) t := /-impl-/ by
  refine ode_cAt (b := velocity f g m.v) ?_
    (Filter.Eventually.of_forall h.slots.deriv)
  exact (velocity_reg (k := k)
    ((hreg.lower (by enat_omega)).use h.good t (h.valid t))).right

/-- Pinned linearization is uniquely solvable when allowing four rate inputs;
these inputs are exactly determined by the low-dimensional marked ray
geometry. -/
theorem response {dg : TenF} (hd : COn (c.arity+3) dg (tube 0.35)) (hp : Periodic dg L)
    (dv : Rates) (ds : ℝ → Slots c) :
    SlotResponse f g m.v L (canonicalSlots c f g L m) dg dv ds ↔
      dv = linRates (tensor g) L m (tensor dg) ∧ ds = dSlots c f g L m dg := /-impl-/ by
  have s : Shot.SetUp c ⟨f, g, dg⟩ L m := ⟨h, hd, hp⟩
  have w := s.response_spec
  rw [s.rate, ← s.d_slots] at w
  exact ⟨fun r => h.equal hd r w, fun e => by rw [e.1, e.2]; exact w⟩

theorem dSlots_add {dg dh : TenF}
    (hd : COn (c.arity+3) dg (tube 0.35)) (hp : Periodic dg L)
    (he : COn (c.arity+3) dh (tube 0.35)) (hq : Periodic dh L) :
    dSlots c f g L m (dg + dh) = dSlots c f g L m dg + dSlots c f g L m dh := /-impl-/ by
  have hh : COn (c.arity+3) (dg + dh) (tube 0.35) := fun _ hx => (hd _ hx).add (he _ hx)
  have r := h.response_sub hh he ((h.response hh (hp.add hq) _ _).mpr ⟨rfl, rfl⟩)
    ((h.response he hq _ _).mpr ⟨rfl, rfl⟩)
  rw [add_sub_cancel_right] at r
  exact sub_eq_iff_eq_add.mp ((h.response hd hp _ _).mp r).2

theorem response_reg {dg : TenF} (hr : Medium (c.arity+3+k) f g L)
    (hd : COn (c.arity+3+k) dg (tube 0.35)) (hp : Periodic dg L) (t : ℝ) :
    CAt k (dSlots c f g L m dg) t := /-impl-/ by
  have s : Shot.SetUp c ⟨f, g, dg⟩ L m :=
    ⟨h, (fun _ hx => (hd _ hx).lower (by enat_omega)), hp⟩
  exact ((s.stationary hr hd).dslots cv_const (a := t) cv_const).reg

end CanonBase

section

variable {k : ℕ} {F : ℋ Frozen} {G : ℋ TenF} {M : ℋ Mark}

/-- Continuity hypotheses at order k. No control of data outside the tube. -/
structure CanonCv (c : Config) (k : ℕ)
    (F : ℋ Frozen) (G : ℋ TenF) (L : ℝ) (M : ℋ Mark)
    (f : Frozen) (g : TenF) (m : Mark) : Prop where
  ev : Ev (CanonBase c F G L M)
  base : CanonBase c f g L m
  rates : Cv M.v m.v
  initial : Cv (M.a 0) (m.a 0)
  metric : ∀ y ∈ tube 0.35, ∀ x : ℋ (X 4), Ev (x ∈ tube 0.35) →
    Cv x y → CvJet (c.arity+3+k) G x g y
  data : ∀ y ∈ tube 0.35, ∀ x : ℋ (X 4), Ev (x ∈ tube 0.35) →
    Cv x y → CvJet (c.arity+3+k) F.data x f.data y

variable {t : ℋ ℝ} {a : ℝ}

/-- Continuity of the pinned slots, as jets on compact sets of times. -/
theorem CanonCv.slots (h : CanonCv c k F G L M f g m) (ht : Cv t a) :
    CvJet k (canonicalSlots c F G L M) t (canonicalSlots c f g L m) a := /-impl-/ by
  have b : Shot.Family c k ⟨F, G, 0⟩ L M ⟨f, g, 0⟩ m :=
    ⟨h.ev.mono (fun r => ⟨r, (fun _ _ => contDiffAt_const), fun _ => rfl⟩),
      ⟨h.base, (fun _ _ => contDiffAt_const), fun _ => rfl⟩, h.metric,
      Shot.tube_cv (fun _ _ => contDiffAt_const), h.data⟩
  exact b.slots (h.rates.prodMk_nhds h.initial) ht

/-- Continuity of the pinned response, as jets on compact sets of times. -/
theorem CanonCv.d_slots (h : CanonCv c k F G L M f g m) (ht : Cv t a)
    {dG : ℋ TenF} {dg : TenF}
    (hc : Ev (COn (c.arity+3) dG (tube 0.35)))
    (hper : Ev (Periodic dG L)) (hp : Periodic dg L)
    (hd : ∀ y ∈ tube 0.35, ∀ x : ℋ (X 4), Ev (x ∈ tube 0.35) →
      Cv x y → CvJet (c.arity+3+k) dG x dg y) :
    CvJet k (dSlots c F G L M dG) t (dSlots c f g L m dg) a := /-impl-/ by
  have b : Shot.Family c k ⟨F, G, dG⟩ L M ⟨f, g, dg⟩ m := by
    refine ⟨?_, ⟨h.base, ?_, hp⟩, h.metric, hd, h.data⟩
    · evt [h.ev, hc, hper] with v r p
      exact ⟨v, r, p⟩
    · intro y hy
      exact (hd y hy y (Ev.all hy) cv_const).reg.lower (by enat_omega)
  exact b.dslots (h.rates.prodMk_nhds h.initial) ht

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
