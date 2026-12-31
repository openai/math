module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillInstallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTiming
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Safety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.ChannelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstalledGeometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI

-- internal

/-!
# Tape-free macro locations

At points with safety margin in any of the three regions: a tape here
must be at warm time and near the corresponding ruling. Thus away from
all rulings (at `shutter ^ 0.8` scale), there's no tape even with
negligible perturbations; so the installed field is just the host.

We use `TapeAt` (supporting tape address with good properties, available
here by `installed` and `realForce`). In the interior region, safety keeps
us out of the deep zone associated with frost times; in the X regions
we use the `Sweep` lemmas in the channel API. The rest is
calibration and the triangle inequality.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

open Fourth Filter Topology

/-- No tape seen, even at negligible displacements; the actual field
agrees with the host in a neighborhood. -/
public structure ClearSky [Epoch] (R : Region) (x : ℋ (X 4)) : Prop where
  unseen (z : ℋ (X 4)) : K.Negl (z - x) → Ev (z ∉ R.seen)
  germ : Ev (R.actual =ᶠ[𝓝 x] R.host)

-- begin internal

namespace Footwork
open scoped Epoch VDom

open Cyl Kit Ribbon Set Dressing
open scoped Accelerate

epoch_bundle Sky where
  tides := tide
  climate' := climate
  install := installed
  safety := safe_macro
  tape := realForce

attribute [local instance] Sky.tides

variable [Epoch]
variable {R : Region} {x : ℋ (X 4)} {l : ℋ Lens} {y : ℋ (X 4)}

lemma time (h : TapeAt R x l y) :
    Ev (y 3 ∈ Icc (R.path l).c.s.lo (R.path l).c.hi) :=
  h.on.mono fun h => h.2

/-- Calibration can be used at this tape stamp. -/
def Warm (R : Region) (l : ℋ Lens) (t : ℋ ℝ) : Prop :=
  (¬ Frost (R.path l) t) ∧
    Ev (∃ u ∈ l.lineTimes R.rulingSide, stamp l R.rulingSide u = t)

variable [Sky]

lemma warm_i (h : TapeAt .interior x l y) (hx : EuMacro tuned x) :
    Warm .interior l (y 3) := by
  constructor
  · intro frost
    have prod := Tide.shop.inner h.ok (h.tape.inner rfl) h.tape.loaded
    have ice := (prod.placed h.on).2.2.1 frost
    apply ice.deep
    have lo : K.Lo 0 ((drum 95).rel (chartInv x)) := by
      intro c hc
      simpa using hx.2 c hc
    exact lo.congr (h.place.mono fun eq => congrArg (fun z => (drum 95).rel (chartInv z)) eq.symm)
  · obtain ⟨_, _, sch⟩ := Tide.calibration.schedule
    evt [sch, h.ok, time h] with sch ok time
    obtain ⟨hu, eq⟩ := (sch l ok).early (y 3 + l.t) (add_le_add_left time.2 _)
    exact ⟨_, hu, eq.trans (add_sub_cancel_right _ _)⟩

lemma warm_x {s : Side} (h : TapeAt s.region x l y)
    (hx : Ev (x ∈ zoneX s 0.8 macroX)) : Warm s.region l (y 3) := by
  have hs : Sweep s l (y 3) x := by
    have quay := hx.mono (fun hx => zone_quay s (by norm_num) _ hx)
    have t := time h
    cases s <;> exact ⟨quay, h.projects, ⟨⟨h.ok, t⟩, h.near⟩⟩
  have hr : Ev (rad x ≤ 0.9999) := by
    have size := zone_short s (show (0.15 : ℝ) ≤ 0.8 by norm_num) Sky.climate'.aperture.1
    evt [size, hx] with h hx
    exact h x hx
  cases s <;> exact ⟨hs.halo.toTick.warm hs.positive.le, hs.trace hr⟩

variable {δ : ℋ ℝ}

lemma at_safe (hd : Margin δ) (hx : Ev (R.safeAt δ x)) :
    Ev (x ∈ R.visible) ∧ ∀ {l y}, TapeAt R x l y → Warm R l (y 3) := by
  have here : Ev (x ∈ R.safe) := by
    evt [hx, hd.pos] with hx hp
    exact hx.mem hp.le
  cases R
  · obtain ⟨macroPt, vis⟩ := Sky.safety δ hd x hx
    exact ⟨vis, fun h => warm_i h macroPt⟩
  · exact ⟨here.mono (fun h => ⟨h.1, le_trans (by norm_num) h.2.1⟩),
      fun h => warm_x (s := .inner) h here⟩
  · exact ⟨here.mono (fun h => h.1), fun h => warm_x (s := .outer) h here⟩

/-- Warm, scheduled stamp: hence the sharp reading rule puts us
within (essentially) shutter distance. -/
lemma track (h : TapeAt R x l y)
    (hd : Margin δ) (hx : Ev (R.safeAt δ x)) :
    ∃ t : ℋ ℝ, Ev (t ∈ l.lineTimes R.rulingSide ∧ stamp l R.rulingSide t = y 3) ∧
      K.g.Dom (x - (l.ruling R).pt t) shutter := by
  obtain ⟨hw, stamp⟩ := (at_safe hd hx).2 h
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp stamp
  have trace := h.tape.calibration.trace h.on hw R.rulingSide t ht
  refine ⟨t, ht, (trace.track h.tape.sharp).1.congr ?_⟩
  exact h.trace.mono fun eq => congrArg₂ (· - ·) eq rfl

lemma clear (hd : Margin δ) (hx : Ev (R.safeAt δ x))
    (ha : Ev (Away R.rulings (shutter ^ (0.8 : ℝ)) x)) :
    ClearSky R x := by
  have half : Margin (0.5 * δ) := hd.mul (by norm_num) (by norm_num)
  have safe {z : ℋ (X 4)} (e : K.Negl (z - x)) : Ev (R.safeAt (0.5 * δ) z) := by
    have tiny : Ev (dist z x ≤ 0.5 * δ) := by vdom [e, hd.pos, hd.mag]
    evt [hx, tiny] with hx tiny
    exact hx.shift (by linarith only [tiny])
  have unseen (z : ℋ (X 4)) (e : K.Negl (z - x)) : Ev (z ∉ R.seen) := by
    refine Ev.not_iff.mpr fun seen => ?_
    obtain ⟨l, _, h⟩ := TapeAt.get seen (Sky.install R) Sky.tape
    obtain ⟨t, ht, near⟩ := track h half (safe e)
    have far : Ev (shutter ^ (0.8 : ℝ) ≤ dist x ((l.ruling R).pt t)) := by
      evt [ha, h.ok, ht] with a ok ht
      exact a _ (Region.mem_rulings.mpr ⟨l, ok, rfl⟩) t ht.1
    vdom [near, far, e, shutter_mag, Ev.all shutter_pos, toll_pos]
  refine ⟨unseen, Scale.monad_nhds (K := K) (p := fun y => R.actual y = R.host y) fun y e => ?_⟩
  have free : Ev (∀ z : X 4, dist z y ≤ glossRad → z ∉ R.seen) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => unseen z (by vdom [hz, glossRad_negl, e])
  evt [(Sky.install R).off, (at_safe half (safe e)).1, free] with off vis free
  exact off y vis (disjoint_left.mpr fun _ hz => free _ hz)

end Footwork

-- end internal

/-- Track an installed tape point against the corresponding ruling. -/
public theorem deck_track : Usually (
    ∀ (R : Region) (δ : ℋ ℝ), Margin δ →
    ∀ x : ℋ (X 4), Ev (R.safeAt δ x) → Ev (R.projects x) →
    ∀ (l : ℋ Kit.Lens) (y : ℋ (X 4)), Ev l.Ok → Ev (y ∈ (R.roster l).box) →
    Ev (R.roster.place R.tapes l y = R.master x) →
    ∃ t : ℋ ℝ, Ev (t ∈ l.lineTimes R.rulingSide ∧ stamp l R.rulingSide t = y 3) ∧
      K.g.Dom (x - (l.ruling R).pt t) shutter) := /-impl-/
  Usually.mono Footwork.Sky.usually fun _ R _ hd _ hx projects l _ ok mem place => by
    refine Footwork.track ⟨?_, Footwork.Sky.tape R l ok⟩ hd hx
    evt [projects, ok, place, mem, (Footwork.Sky.install R).sound] with p o pl m s
    exact ⟨p, o, pl, m, s⟩

/-- Away from rulings, no tape and actual field equals host. -/
public theorem clearSky : Usually (
    ∀ (R : Region) (δ : ℋ ℝ), Margin δ →
      ∀ x : ℋ (X 4), Ev (R.safeAt δ x) →
        Ev (Away R.rulings (shutter ^ (0.8 : ℝ)) x) → ClearSky R x) := /-impl-/
  Usually.mono Footwork.Sky.usually fun _ _ _ hd _ => Footwork.clear hd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
