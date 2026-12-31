module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Cross

/-!
# Event horizon generators in the pilot

As in §JG5 (here with the C workspace), a ray on the event horizon must end at
the auxiliary version of Scri. It cannot go to the tip: sufficiently deep points
are visible. The funnel lemma (a local no-corner argument) and the construction
of the paint rule out ending at the Cauchy horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

section
namespace Joint.Horizon
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor SmoothBranching.World

/-- Given an endless causal ray tending to an external endpoint, achronal from the
start, get an affine generator tending to that endpoint. -/
private lemma affine [PathTheory] [NormalAPI] [GeoAPI] {N : Mfd 4} {g : Lor N} {U : Set N}
    (rg : g.Regular 2 U) {q : ℝ → N}
    (hq : g.CausalOn q (Ici 0)) (hm : MapsTo q (Ici 0) U)
    (ach : ∀ t ∈ Ici 0, ¬ g.Chron U (q 0) (q t))
    {z : N} (hz : z ∉ U) (ht : Tendsto q atTop (𝓝 z)) :
    ∃ p, p.base = q 0 ∧ Cau.Plus.Light g p ∧
      MapsTo (g.pos U p) (g.life U p ∩ Ici 0) (q '' Ici 0) ∧
      Tendsto (g.pos U p) (upperEnd (g.life U p)) (𝓝 z) := by
  have ne : ∃ t ∈ Ici 0, q 0 ≠ q t := by
    obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and
      (ht.eventually (eventually_ne_nhds (show z ≠ q 0 from
        fun e => hz (e.symm ▸ hm self_mem_Ici))))).exists
    exact ⟨t, ht, Ne.symm h⟩
  obtain ⟨p, s, e, n, c, k, s0, cs, ms, pos⟩ :=
    rg.null_param ordConnected_Ici isLeast_Ici hq hm ach ne
  have hl : 0 ∈ g.life U p := s0 ▸ (pos 0 self_mem_Ici).1
  have eq : s '' Ici 0 = g.life U p ∩ Ici 0 := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun t h =>
        ⟨(pos t h).1, s0.symm.trans_le (ms self_mem_Ici h h)⟩
    rintro a ⟨ha, ha0⟩
    have u := (g.life_ordConnected U p).out hl ha
    have cp : IsCompact (g.pos U p '' Icc 0 a) :=
      isCompact_Icc.image_of_continuousOn ((rg.causalOn_pos c).continuousOn.mono u)
    have nz : z ∉ g.pos U p '' Icc 0 a := by
      rintro ⟨t, hr, rfl⟩
      exact hz (mapsTo_pos (u hr))
    obtain ⟨t, ht0, out⟩ := ((eventually_ge_atTop 0).and
      (ht.eventually (cp.isClosed.isOpen_compl.mem_nhds nz))).exists
    have st : a ≤ s t :=
      le_of_not_gt fun h => out ⟨s t, ⟨s0.symm.trans_le (ms self_mem_Ici ht0 ht0), h.le⟩,
        (pos t ht0).2⟩
    exact image_mono Icc_subset_Ici_self (intermediate_value_Icc ht0
      (cs.mono Icc_subset_Ici_self) ⟨s0.trans_le ha0, st⟩)
  refine ⟨p, e, ⟨c, k, n⟩, ?_, ?_⟩
  · rw [← eq]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, (pos t ht).2.symm⟩
  · rw [← upperEnd_inter_Ici hl, ← eq, upperEnd_image ms, upperEnd_Ici, tendsto_map'_iff]
    exact ht.congr' ((eventually_ge_atTop 0).mono fun t h => (pos t h).2.symm)

section

variable {w : Workspace} {d : Data} {gi ge : V 4 → Mat 4 4}
    {F : Sky w.N} {s : Emitter.Profile} (film : Film w d gi ge F s)

include film
local notation "B" => w.preC
local notation "M" => B ∩ w.P
local notation "face" => B \ (M)
local notation "seen" => w.h.past B (face)
local notation "R" => closure seen \ seen

variable [PathTheory]

private lemma lit_seen : w.lit ⊆ seen := by
  rintro _ ⟨-, y, hy, c⟩
  exact ⟨y, hy, c.causal (film.sky.frame.good.mono film.sky.sub)⟩

/-- At physical points, even *causal* access gives interior visibility. -/
private lemma inside [Cau.RoughAPI] {x} (hx : x ∈ M) (h : x ∈ seen) :
    x ∈ interior w.lit := by
  obtain ⟨y, ⟨hy, hm⟩, c⟩ := h
  obtain ⟨⟨u, θ⟩, hu, rfl⟩ :=
    film.sky.frame.image.symm ▸ show y ∈ w.D \ w.P from
      ⟨film.sky.sub hy, fun a => hm ⟨hy, a⟩⟩
  obtain ⟨v, huv, hvc⟩ := exists_between ((film.sky.face u hu θ).mp hy)
  have hv := hvc.trans (film.sky.cut_lt θ)
  have yb := (film.sky.face v hv θ).mpr hvc
  have yd := film.sky.frame.e_mem (p := (v, θ)) hv
  have cv := Cau.RoughAPI.corner film.paint.ok (film.paint.reg.of_le (by decide))
    huv hv hx.2 (c.mono film.sky.sub)
  have ev := eventually_nhdsWithin_iff.mp (Cau.RoughAPI.open_chron film.paint.ok cv)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [film.complete.mg.isOpen.mem_nhds hx,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ev] with x hx h
  exact ⟨hx, _, ⟨yb, fun a => yd.2 a.2⟩, film.paint.past.chron film.sky.frame.good
    (h ⟨film.sky.sub hx.1, yd.1⟩) yb⟩

/-- Event horizon in terms of the causal past of the closed face. -/
private lemma eh_eq [Cau.RoughAPI] : w.eh = R ∩ B := by
  ext x
  constructor
  · rintro ⟨⟨hc, hi⟩, hx⟩
    exact ⟨⟨closure_mono (lit_seen film) hc, fun h => hi (inside film hx h)⟩, hx.1⟩
  · rintro ⟨⟨hc, hi⟩, hb⟩
    have hx : x ∈ M := by_contra fun hn => hi ⟨_, ⟨hb, hn⟩, .refl hb⟩
    refine ⟨⟨mem_closure_iff_frequently.mpr ?_,
      fun h => hi (lit_seen film (interior_subset h))⟩, hx⟩
    exact ((mem_closure_iff_frequently.mp hc).and_eventually
      (film.complete.mg.isOpen.mem_nhds hx)).mono fun _ h =>
        interior_subset (inside film h.2 h.1)

variable [LimitAPI] [GeoAPI] [NormalAPI]

private lemma external {q : ℝ → w.N} (hq : w.h.Ray B q) (hm : MapsTo q (Ici 0) R)
    {z} (ht : Tendsto q atTop (𝓝 z)) : z ∉ w.P := by
  have good := film.complete.ready.toGood
  have sub : B ⊆ w.W := sdiff_subset
  have all : w.g.PastSet w.W B := good.same.pastSet.symm ▸ film.complete.pre.pastSet
  have past : w.g.PastSet w.W seen := by
    rw [good.same.pastSet]
    rintro a b c ⟨y, hy, d⟩
    exact ⟨y, hy, (film.complete.pre.pastSet.causal c d.left_mem).trans d⟩
  have escape : ∀ x ∈ seen, ∃ y ∈ seen \ w.P, w.g.Causal w.W x y := by
    rintro x ⟨y, ⟨hy, hn⟩, c⟩
    rw [good.same.causal_rel]
    exact ⟨y, ⟨⟨y, ⟨hy, hn⟩, .refl hy⟩, fun h => hn ⟨hy, h⟩⟩, c.mono sub⟩

  intro hz
  have hc : z ∈ closure seen :=
    isClosed_closure.mem_of_tendsto ht ((eventually_ge_atTop 0).mono fun _ h => (hm h).1)
  have paint : z ∈ w.paint :=
    by_contra fun h => hq.future z ⟨good.DW (good.PD hz), h⟩ ht
  obtain ⟨t, ht₀, htc, ht'⟩ :
      ∃ t, t < 0 ∧ t < w.clockC z ∧ t < w.t z :=
    (exists_lt (min 0 (min (w.clockC z) (w.t z)))).imp fun _ h => by simpa using h
  obtain ⟨x, -, tx, hx, c⟩ := good.paint_prefix paint ht₀ htc.le
  have ne : z ≠ x := by rintro rfl; exact ht'.ne tx.symm

  -- This predecessor of z is painted. The funnel would force every
  -- predecessor (different from z) back into the pre region.
  obtain ⟨_, -, sub', f⟩ := Physical.EH.funnel good.regular (good.PD.trans good.DW)
    all past past_subset escape (good.same.causalOn.symm ▸ hq.causalOn)
    (fun _ h => ⟨hq.mapsTo h, (hm h).2⟩)
    hz hc ht (compl_singleton_mem_nhds ne)
  obtain ⟨_, hy, d⟩ := f x (fun h => h rfl) (good.same.causal_rel.symm ▸ c)
  exact (all d (sub' hy)).2 hx

private lemma generators [Cau.RoughAPI] [Cau.EdgeGeoAPI] {T : ℝ}
    (late : ∀ x ∈ w.I, T ≤ w.τ x → x ∈ w.lit) :
    Generators w.g (M) w.eh := by
  have good := film.complete.ready.toGood
  have pre := film.complete.pre
  have rg : w.g.Regular 2 (M) := film.complete.mg.toRegular.of_le (by decide)
  have loc : IsLocallyClosed B := by
    refine ⟨interior {x | x ∈ w.W → x ∈ B}, _, isOpen_interior, good.closed_W, ?_⟩
    exact Subset.antisymm
      (fun _ h => ⟨mem_interior_iff_mem_nhds.mpr
        (eventually_nhdsWithin_iff.mp (pre.nhds_W h)), h.1⟩)
      (fun _ h => interior_subset h.1 h.2)
  have cl : closure (face) ∩ B ⊆ (face) := fun _ h =>
    ⟨h.2, closure_minimal (sdiff_subset_compl ..) rg.isOpen.isClosed_compl h.1⟩
  intro x hx
  obtain ⟨hxr, hxb⟩ := eh_eq film ▸ hx
  obtain ⟨q, hq, rfl, hm⟩ := Physical.EH.ray
    (good.good.mono (subset_univ _)) loc cl rfl hxb hxr
  have eh (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : q t ∈ w.eh := by
    rw [eh_eq film]; exact ⟨hm ht, hq.mapsTo ht⟩
  have e := pre.exit good ordConnected_Ici nonempty_Ici hq.causalOn hq.mapsTo
  rw [upperEnd_Ici] at e
  obtain ⟨z, zd, ht⟩ := e.resolve_right fun tip => by
    obtain ⟨t, h, hi, hl⟩ := ((eventually_ge_atTop 0).and
      (tip.1.and (tip.2.eventually (eventually_ge_atTop T)))).exists
    exact (hm h).2 (lit_seen film (late _ hi hl))
  have zp := external film hq hm ht
  have ach : ∀ t ∈ Ici (0 : ℝ), ¬ w.g.Chron (M) (q 0) (q t) := by
    intro t h c
    obtain ⟨y, ⟨z', hz', d⟩, c'⟩ := ((mem_closure_iff_frequently.mp (hm h).1).and_eventually
      (c.eventually_right rg.toGoodOn rg.isOpen)).exists
    exact hxr.2 ⟨z', hz', ((good.same.causal_rel ▸ c'.causal rg.toGoodOn).mono
      inter_subset_left).trans d⟩

  obtain ⟨p, b, light, m, tend⟩ := affine rg (good.same.causalOn.symm ▸ hq.causalOn)
    (fun t h => (eh t h).2) ach (fun h => zp h.2) ht
  obtain ⟨edge, src, eq, fit⟩ := film.paint.ok.edge z ⟨zd, zp⟩
  have matches' : edge.Matches w.g (M) := fun y h hy => fit.«matches» y h hy.2
  have life := (Cau.EdgeGeoAPI.exclusion rg good.same matches' src eq
    (b.symm ▸ hx.2) light.1 tend).1
  refine ⟨p, b, light, life, fun _ h => ?_⟩
  obtain ⟨t, ht, e⟩ := m ⟨life h, h⟩
  exact e ▸ eh t ht

end

public theorem provider [Run] [Chambers] [Worlds] [Skies] [EmitterStart]
    [PathTheory] [LimitAPI] [GeoAPI] [NormalAPI] [Cau.RoughAPI] [Cau.EdgeGeoAPI]
    [Sky.API] [World.Signal.FlashAPI] [Network] [PrincipalRun] :
    WinEH where
  ok := by
    filter_upwards [PrincipalRun.film, Crease.History.local_flash, Network.moves]
      with n film flash move
    refine generators film (T := Chambers.period + 1) ?_
    have ready := film.complete.ready
    obtain ⟨y, hy, hc, hn⟩ := film.paint.exists_last
    intro x hx late
    refine ⟨film.complete.pre.i_M ready.toGood hx, film.paint.visible_of_chron hy hc ?_⟩
    exact Crease.History.send_deep film.wall ready.toGood film.paint.push Chambers.period_pos
      ready.i_match.boxMatch film.box move.1 flash hx late hy
      (by_contra fun h => hn ⟨ready.DW hy.1, h⟩)

end Joint.Horizon
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Horizon.provider
end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
