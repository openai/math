module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.StripBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# First light and statistics via the chamber kit

`Kit.arrival`: The geometric and emission hypotheses of the flight lemma
and the observable calibration give all arrival conclusions. Shared across
flat and reflecting examples. Here we mean those arrival conclusions before
any global homothety for reflection; see also the transfer in the reflecting
branch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

noncomputable section

section

open Filter Set
open scoped Topology

open sph in
lemma lip {n : ℕ} {f : sph n → sph n} (hf : Cd (sph n) (sph n) 1 f) :
    ∃ K, LipschitzWith K f := by
  have loc : LocallyLipschitzOn univ f := by
    intro x _
    have h' : CdAt (flat _) (flat _) 1 ((incl ∘ f) ∘ toSph) (incl x) :=
      (cdAt_iff_incl.mp hf.cdAt).comp _ (cdAt_toSph (incl_ne_zero x))
    obtain ⟨K, U, hx, hl⟩ := (cdAt_flat_iff.mp h').exists_lipschitzOnWith
    have he : incl ⁻¹' U ∈ 𝓝 x := isometry_incl.continuous.continuousAt.preimage_mem_nhds hx
    refine ⟨K, _, mem_nhdsWithin_of_mem_nhds he, fun {y} hy {z} hz => ?_⟩
    have H := hl (x := incl y) (y := incl z) hy hz
    simpa only [Function.comp_apply, toSph_incl, isometry_incl.edist_eq] using H
  obtain ⟨K, hK⟩ := loc.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, fun _ _ => hK trivial trivial⟩

public lemma GoodKey.of_cd {f g : sph 2 → sph 2}
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hc : Cd (sph 2) (sph 2) 1 f) (hd : Cd (sph 2) (sph 2) 1 g) : GoodKey f := by
  obtain ⟨K, hk⟩ := lip hc
  obtain ⟨L, hlip⟩ := lip hd
  let C := max (max K L) 1
  refine ⟨⟨hl.injective, hr.surjective⟩, C,
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (le_max_right ..)), fun x y => ⟨?_, ?_⟩⟩
  · exact (hk.weaken ((le_max_left K L).trans (le_max_left ..))).dist_le_mul x y
  · simpa only [hl _] using
      (hlip.weaken ((le_max_right K L).trans (le_max_left _ 1))).dist_le_mul (f x) (f y)

namespace Kit

open World
variable [Flight.API] [ArrivalAPI]
variable {w : Workspace} {p : Emitter.Profile} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
  {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
  {γ : Bool → ℝ → Tangent w.N} {key : sph 2 → sph 2} {sky : sph 2 → Listener w.N}
  {f : Firmware} {scr : Script} {d : Dials}
  (kit : Kit f scr d p.P p.x p.d gi ge G)
  (shape : w.ShapeA r gi ge rp G F s)
  (sw : ∀ x ∈ w.I ∩ w.E, w.ec ∘ w.ic.symm =ᶠ[𝓝 (w.ic x)] switch)
  (disk : p.D = World.disk)
  (chat : Chatter gi ge p.P p.x G.toRadGraph)
  (tr : TrackerPair w p (w.preA G s ∩ w.P) γ)
  (use : ∀ i, Flight.Use w G s key sky (γ i))
  (good : GoodKey key)

include kit shape sw disk chat tr use good

open EGain in
/-- First-light laws and angular statistics with profiles of actual gains. -/
public theorem arrival (red : IOrigin f scr p d.i gi w (γ false)) :
    let B := w.preA G s
    let M := B ∩ w.P
    ArrivalAt f scr d w.g M w.h B (w.cylinder G s) sky γ (fun i => w.emitTime (γ i)) := by
  intro B M
  obtain ⟨X, station⟩ := kit.cert
  obtain ⟨scar, hs⟩ := good.1.2 X.star
  let c := w.cylinder G s
  let τ := fun i => w.emitTime (γ i)
  let skyT := skyTrace w.h M B γ sky
  let watchT := observers w.g M w.h B c sky γ
  have endpoint (θ) : c.e (1, key θ) = (sky θ).pt (sky θ).stop := by
    rw [(use false).stop]
    exact w.cylinder_e_upper G s zero_le_one
  have at_star : c.star = key scar := hs.symm ▸ Subtype.ext
    ((w.cylinder_star G s shape.basic.rad_star).trans station.star.symm)

  have passage (a : Angle) (ha : a ≠ X.star) :
      let U := total ge G d.T a.val
      let W := total ge G d.T G.star
      Listening w.g M w.h B c sky γ ∧ ∀ u : UnitsChange,
      ArrivalLaw f scr d scar (u.clock τ) (u.sky skyT) (u.watchers watchT) ∧
      Readings.Passage f scr d scar (u.clock τ) (u.sky skyT) (u.watchers watchT)
        U W (X.depth ∘ Subtype.val ∘ key) := by
    intro U W
    obtain ⟨costs, gains⟩ := station.actual a ha
    have costs' : Costs ge G p.P U W X.depth := by rwa [← kit.stride]
    obtain ⟨listen, data⟩ :=
      Flight.API.fly shape sw disk red.engine chat tr.tracker use costs' kit.calm
    exact ⟨listen, fun u => ArrivalAPI.together kit.firmware kit.allows kit.valid gains
      (u.twin (kit.decay ▸ tr.twin)) (ArrivalAPI.relabel station.law good.1 good.2 hs)
      (u.flightData (kit.stride.symm ▸ data))⟩

  have roots : Roots f scr d w M B c sky γ τ scar watchT p gi ge rp G F s X key :=
    { completion := rfl
      physical := rfl
      cyl := rfl
      shape := ⟨_, shape⟩
      switch_eq := sw
      windows := kit.windows
      chatter := chat
      disk := disk
      stride := kit.stride
      decay := kit.decay
      clock := rfl
      pair := tr
      red := red
      station := station
      labels := good
      endpoint := endpoint
      scar_eq := hs
      passage := fun a ha u => ((passage a ha).2 u).2 }
  have other : ∃ a : Angle, a ≠ X.star := by
    refine ⟨⟨-X.star.val, rad_eq_one.mp ((rad_neg _).trans X.star.unit)⟩, fun e => ?_⟩
    have h : 0 < rad X.star.val := X.star.unit.symm ▸ zero_lt_one
    exact neg_ne_self.mpr (rad_pos_iff.mp h) (congrArg Subtype.val e)
  obtain ⟨a, ha⟩ := other
  obtain ⟨listen, law⟩ := passage a ha
  exact ⟨listen, scar, at_star.symm ▸ endpoint scar, (fun u => (law u).1), roots.provenance⟩

end Kit
end

/-! ## Asymptotically flat case -/

section
namespace Kit

open Filter World

variable {w : Workspace} {p : Emitter.Profile} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
  {data : Data} {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
  {f : Firmware} {scr : Script} {d : Dials}
  (kit : Kit f scr d p.P p.x p.d gi ge G)
  (win : w.WinsA r data gi ge rp G F s p)

include win

public lemma flat_key : GoodKey (fun θ => s.L (F.e (0, θ))) := by
  have h := win.sol
  have up : w.D \ w.P ⊆ w.Upper := by
    rintro x ⟨hx, hn⟩
    have hxW := h.DW hx
    refine ⟨hxW, ?_⟩
    have notpast : x ∉ w.Past := fun hp => hn (h.past_subset hp)
    by_contra! bad
    rcases le_total 0 (w.ring x) with hp | hp
    · rcases h.e_union.symm.subset (show _ from ⟨hxW, hp, bad.le⟩) with e | e
      · exact hn (h.e_phys ⟨e, hx⟩)
      · exact notpast e.1
    · have ha : 0 ≤ w.start x := le_of_not_gt fun g => notpast ⟨hxW, g.le⟩
      rcases h.i_union.symm.subset (show _ from ⟨hxW, ha, hp⟩) with e | e
      · exact hn (h.i_subset e)
      · exact notpast e.1
  exact ⟨h.strip.bijective h.sky.toFrame up (by rw [abs_zero]; exact h.strip.pos),
    h.strip.bilip_zero h.sky.toFrame up⟩

/-- In the flat A setting, sky arrival framework for these emitters. -/
public lemma flat_use [Flight.ExitAPI] {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
    (chip : ∀ i, w.Chip p (w.preA G s ∩ w.P) true i (a i) (γ i)) (i) :
    Flight.Use w G s (fun θ => s.L (F.e (0, θ))) (F.listen (w.preA G s)) (γ i) := by
  obtain ⟨_, facts, _⟩ := win.conclusion a γ chip
  exact Flight.ExitAPI.flat win.sol facts.sky.gh (facts.emitters i) (facts.signals i)
    (facts.arrivals i)

include kit

variable [FlatAJ] [Flight.ExitAPI] [Flight.API] [ArrivalAPI]
open scoped Topology

public theorem flat
    (disk : p.D = World.disk)
    (sw : ∀ x ∈ w.I ∩ w.E, w.ec ∘ w.ic.symm =ᶠ[𝓝 (w.ic x)] switch)
    (chat : Chatter gi ge p.P p.x G.toRadGraph) :
    let B := w.preA G s
    let M := B ∩ w.P
    ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      (∀ i, w.Chip p M true i (a i) (γ i)) ∧
      TrackerPair w p M γ ∧
      Conclusion f scr d w.g M w.h B (w.cylinder G s) (F.listen B) (a false) γ := by
  intro B M
  have hj : AJInputs f scr p d.i gi := by
    have h := kit.aj
    rwa [←disk] at h
  obtain ⟨a, γ, chip, jacobi, trackers, red⟩ :=
    hj w M win.sol.toFrame win.realizes.regular.isOpen Set.inter_subset_right
      (Set.subset_inter win.pre.i_subset win.sol.i_subset) win.sol.i_match
      (FlatAJ.exit win.sol.toGood win.pre win.sol.sky)
  have tr := trackers 1 zero_lt_one
  rw [pair_one] at tr
  exact ⟨a, γ, chip, tr, kit.valid, jacobi, _,
    kit.arrival win.sol.shape sw disk chat tr (flat_use win chip) (flat_key win) red⟩

end Kit
end

open Filter World

public theorem makeWins
    [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart]
    [EngineConfig] [Control]
    [WinA] [SwitchMap] [Closed.Chatters] [Kits]
    [FlatAJ] [Flight.ExitAPI] [Flight.API] [ArrivalAPI] : Wins where
  success := by
    filter_upwards [WinA.success, SwitchMap.ok, Closed.Chatters.chatter, Kits.have_kit]
      with _ win sw chat kit
    exact kit.flat win rfl sw chat

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Obs.makeWins

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
