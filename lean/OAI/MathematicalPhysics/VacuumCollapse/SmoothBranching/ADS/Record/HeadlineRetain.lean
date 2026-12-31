module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallRecordFamily
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Retaining the horizon

For clarity in ADa2 ("retain only a late portion"), we get even a
Cauchy horizon identification in every recording extension, namely
whatever part of H is kept there. See ADn4.

`ADS.Record.Extension.horizon_eq`. The argument parallels
`Inner.End.Horizon` (calculation in the initial models of passage) but
now also comparing dependence domains, allowing different metrics
in the post side and only partial generator retention.

* At any boundary point of pre, one can go off into the past
  without entering pre (`endless` for the full model D). In the
  recording extension, still use this path as long as it's in
  the extension; causality is maintained by metric continuity.
* Thus past path tests for future dependence exclude all non-pre
  points (`no_exit`). At pre points, both dependence and its
  chronological past are detectable just within pre; so one can
  intersect the region with a fixed set to get the horizon (`compare`).
* Hence the identification from D applies also in the recording
  extension: just intersect with its domain.

All consistently including wall throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

open Lor Set Filter Topology
open scoped ContDiff

/-! ## Insensitivity to post

A simple comparison for **any** region with generator escapes. -/

section
variable {N : Mfd 4} {g h : Lor N} {U V A : Set N}

private theorem past_ray {p : ℝ → N} (hp : g.reverse.Ray U p)
    (eqn : ∀ t ≥ (0 : ℝ), g.cone (p t) = h.cone (p t)) : h.reverse.Ray U p :=
  ⟨hp.causalOn.change (by
    intro t ht v
    change (g.cone (p t)).reverse.causal v → (h.cone (p t)).reverse.causal v
    rw [eqn t ht]; exact id), hp.mapsTo, hp.future⟩

/-- If the boundary of pre always has a past escape outside pre, future
dependence on A inside pre has no extra points in V. -/
private theorem no_exit [PathTheory] [LimitAPI]
    (past : g.PastSet V U) (ho : RelOpen U V)
    (start : ∀ x ∈ V, ∃ p, g.reverse.Ray V p ∧ p 0 = x)
    (escape : ∀ x ∈ ((V ∩ closure U) \ U), ∃ p,
      g.reverse.Ray V p ∧ p 0 = x ∧ MapsTo p (Ici 0) Uᶜ)
    (a : A ⊆ U) : g.futureDepend V A ⊆ U := by
  rintro x ⟨hx, meet⟩
  obtain ⟨p, hp, rfl⟩ := start x hx
  -- This past ray cannot pass through a pre boundary point in V;
  -- otherwise we could branch off to miss A.
  have miss {t} (ht : 0 ≤ t) (hc : p t ∈ closure U) : p t ∈ U := by
    by_contra hn
    obtain ⟨q, hq, h0, hm⟩ := escape _ ⟨⟨hp.mapsTo ht, hc⟩, hn⟩
    obtain ⟨r, hr, pre, post⟩ := hq.prepend ht (hp.causalOn.mono Icc_subset_Ici_self)
      (hp.mapsTo.mono_left Icc_subset_Ici_self) h0.symm
    obtain ⟨s, hs, h⟩ := meet _ hr (pre ⟨le_rfl, ht⟩)
    rcases le_total s t with hst | hts
    · rw [pre ⟨hs, hst⟩] at h
      exact hn (past (hp.causal hs hst).of_reverse (a h))
    · rw [post hts] at h
      exact hm (sub_nonneg.mpr hts) (a h)
  -- Thus the ray lies entirely in pre.
  obtain ⟨s, hs, hs'⟩ := meet _ hp rfl
  obtain ⟨O, op, e⟩ := ho.exists_open
  by_contra hn
  have both := isPreconnected_Ici.image _ hp.causalOn.continuousOn
  obtain ⟨_, ⟨t, ht, rfl⟩, hO, hc⟩ := both O (closure U)ᶜ op isClosed_closure.isOpen_compl (by
    rintro _ ⟨t, ht, rfl⟩
    exact or_iff_not_imp_left.mpr fun h hc => h (e.subset (miss ht hc)).2)
    ⟨_, ⟨s, hs, rfl⟩, (e.subset (a hs')).2⟩
    ⟨_, ⟨_, self_mem_Ici, rfl⟩, fun h => hn (miss le_rfl h)⟩
  exact hc (subset_closure (e.symm.subset ⟨hp.mapsTo ht, hO⟩))

/-- So future dependence can be computed entirely in pre, with
fixed reference metric h; and so can its chronological past.
The only dependence of the horizon on V is via intersection. -/
private theorem compare [PathTheory] [LimitAPI]
    (in_pre : g.futureDepend V A ⊆ U)
    (good : g.GoodOn V) (past : g.PastSet V U)
    (sub : U ⊆ V) (eqn : EqOn g.cone h.cone U) :
    g.horizon V A = V ∩ (closure (h.futureDepend U A) \ h.chronPast U (h.futureDepend U A)) := by
  have dep : g.futureDepend V A = h.futureDepend U A := by
    ext x
    constructor
    · intro hx
      refine ⟨in_pre hx, ?_⟩
      rintro p hp rfl
      have hp := past_ray hp (fun _ ht => (eqn (hp.mapsTo ht)).symm)
      refine hx.2 _ ⟨hp.causalOn, hp.mapsTo.mono_right sub, fun y hy lim => hp.future y ?_ lim⟩ rfl
      exact past (hp.causalOn.causal_upper ordConnected_Ici (hp.mapsTo.mono_right sub)
        self_mem_Ici (by rwa [upperEnd_Ici]) hy).of_reverse hp.zero_mem
    · intro hx
      refine ⟨sub hx.1, ?_⟩
      rintro p hp rfl
      have hp := hp.mono sub (fun _ ht => past (hp.causal le_rfl ht).of_reverse hx.1)
      exact hx.2 _ (past_ray hp (fun _ ht => eqn (hp.mapsTo ht))) rfl
  have cp : g.chronPast V (h.futureDepend U A) = h.chronPast U (h.futureDepend U A) := by
    ext x
    constructor
    · rintro ⟨y, hy, ch⟩
      refine ⟨y, hy, (past.chron good ch hy.1).change ?_⟩
      intro x hx v
      rw [time, time, eqn hx]; exact id
    · rintro ⟨y, hy, ch⟩
      refine ⟨y, hy, Chron.mono (ch.change ?_) sub⟩
      intro x hx v
      rw [time, time, eqn hx]; exact id
  rw [horizon, dep, cp, inter_sdiff_assoc]

end

/-! ## Escape on H -/

variable {X : Universe} {r : Runaway X} {k : ℕ}

/-- Each generator is past endless in D. -/
private theorem endless [PathTheory] (f : r.Features k)
    {x : X.M} (hx : x ∈ r.H.complete) :
    ∃ p, X.h.reverse.Ray r.D p ∧ p 0 = x ∧ MapsTo p (Ici 0) r.H.complete := by
  obtain ⟨⟨t, θ⟩, ht, rfl⟩ := hx
  let p := fun s : ℝ => r.H.e (-(s - t), θ)
  have ca : X.h.CausalOn (fun t => r.H.e (t, θ)) (Iic 1) :=
    CausalOn.of_vel
      (fun s hs => CdAt.comp (f := fun s => (s, θ)) s (f.cylinder.cd _ hs)
        (reg_line.id.cdAt.prodMk cdAt_const))
      (fun s hs => f.cylinder.causal (s, θ) hs)
  have le (s) (hs : 0 ≤ s) : -(s - t) ≤ 1 := by linarith [show t ≤ 1 from ht]
  have mem : MapsTo p (Ici 0) r.H.complete := fun s hs => ⟨_, le s hs, rfl⟩
  have within := f.cylinder_end.closure_eq.symm.subset
  refine ⟨p, ⟨ca.reverse.reparam (φ := (· - t)) (fun s hs => le s hs)
      (continuousOn_id.sub continuousOn_const) (fun _ _ _ _ h => by simpa),
    fun s hs => (within (mem hs)).1, ?_⟩, by simp [p], mem⟩
  intro y hy lim
  have c := isClosed_closure.mem_of_tendsto lim ((eventually_ge_atTop 0).mono fun _ hs =>
    (within (mem hs)).2)
  obtain ⟨z, hz, rfl⟩ := f.cylinder_end.closure_eq.subset ⟨hy, c⟩
  -- Escape by inverse continuity.
  let pos : ℝ → Cylinder.domain :=
    fun s => ⟨(-(max s 0 - t), θ), le _ (le_max_right ..)⟩
  have h : Tendsto pos atTop (𝓝 ⟨z, hz⟩) := f.cylinder.embedding.tendsto_nhds_iff.mpr
    (lim.congr' ((eventually_ge_atTop 0).mono fun s hs => by
      change _ = r.H.e (-(max s 0 - t), θ)
      rw [max_eq_left hs]))
  obtain ⟨s, lo, hi⟩ :=
    (((continuous_fst.tendsto z).comp (tendsto_subtype_rng.mp h)).eventually
      (lt_mem_nhds (sub_lt_self z.1 zero_lt_one)) |>.and (eventually_ge_atTop (t - z.1 + 1))).exists
  linarith [show z.1 - 1 < -(max s 0 - t) from lo, le_max_left s 0]

variable [PathTheory] [LimitAPI] [Wall.CausalAPI]

/-- Compute in any extension on a relatively open subregion of D. -/
private theorem compute (dev : X.Dev) (f : r.Features k) (high : 30 ≤ k)
    {V : Set X.M} {W : Wall X.M} {n : ℕ∞ω}
    (sub : X.U ⊆ V) (rel : RelOpen V r.D)
    (good : W.Good n V) (kn : 30 ≤ n)
    (eqn : EqOn W.h.cone X.h.cone X.U)
    (past : W.h.PastSet V X.U) :
    let d := X.h.futureDepend X.U X.initial
    W.h.horizon V X.initial = V ∩ (closure d \ X.h.chronPast X.U d) := by
  have full := f.full.wall
  have op : RelOpen X.U V := dev.isOpen.mono sub (rel.subset.trans full.isOpen.subset)
  refine compare ?_ good.goodOn past sub eqn
  refine no_exit past op ?_ ?_ dev.cauchy.subset
  · intro x hx
    obtain ⟨p, hp, rfl, -⟩ := Wall.CausalAPI.exists_line good.toLocal kn hx
    exact ⟨_, (LimitAPI.reverse_line hp).ray, by simp⟩
  -- Escape along generator; restrict to V.
  rintro x ⟨⟨hx, cl⟩, hn⟩
  obtain ⟨p, hp, rfl, hh⟩ :=
    endless f (f.full.frontier_eq.subset ⟨⟨rel.subset hx, cl⟩, hn⟩)
  obtain ⟨q, hq, h0, -⟩ :=
    Wall.CausalAPI.exists_line full.toLocal (by exact_mod_cast high) (rel.subset hx)
  obtain ⟨l, hl, -, lh⟩ := hq.ray.glue hp h0
  obtain ⟨s, hs, s0, -, mono⟩ :=
    hl.restrict_line (a := 0) rel.subset rel.mem (by simpa [lh self_mem_Iic] using hx)
  have ray := (LimitAPI.reverse_line hs).ray
  have bd (t) (ht : 0 ≤ t) : l (s (-t)) ∈ (r.D ∩ closure X.U) \ X.U := by
    have he : s (-t) ≤ 0 := (mono.monotone (neg_nonpos.mpr ht)).trans_eq s0
    rw [lh he]
    exact f.full.frontier_eq.symm.subset (hh (neg_nonneg.mpr he))
  refine ⟨_, past_ray ray ?_, by simpa [s0] using lh self_mem_Iic, fun t ht => (bd t ht).2⟩
  -- Transfer by continuity from pre.
  intro t ht
  symm
  by_contra hne
  have ev := good.goodOn.eventually_ne (full.goodOn.mono rel.subset) (ray.mapsTo ht) hne
  obtain ⟨y, hy, ne⟩ := ((mem_closure_iff_frequently.mp (bd t ht).1.2).and_eventually
    (eventually_nhdsWithin_iff.mp ev)).exists
  exact ne (sub hy) (eqn hy)

/-- The retained part of H is itself the Cauchy horizon (with wall). -/
public theorem Extension.horizon_eq {b Y} {M}
    (e : Extension M r b Y) (hd : X.Dev) (hc : r.IsCollapse 30) :
    Y.w.h.horizon Y.V X.initial = Y.V ∩ r.H.complete := by
  obtain ⟨k, hi, f⟩ := hc
  have rel := e.rel_open.trans (show RelOpen (world M r) r.D by
    unfold world; split
    · exact f.smaller.wall.isOpen.mono f.subset f.full.wall.isOpen.subset
    · exact RelOpen.refl _)
  have high : 30 ≤ M.wall := by
    unfold Mode.wall Mode.level; split
    · decide
    · exact_mod_cast show 30 ≤ M.w from by unfold Mode.w; omega
  rw [compute hd f hi e.subset rel e.good high e.eq_cone e.past, ← f.full.horizon_eq,
    compute hd f hi f.full.subset (RelOpen.refl _) f.full.wall (by exact_mod_cast hi)
      (fun _ _ => rfl) f.full.past, ← inter_assoc, inter_eq_self_of_subset_left rel.subset]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
