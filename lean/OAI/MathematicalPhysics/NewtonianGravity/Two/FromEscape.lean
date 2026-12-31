module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.TerminalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates

/-!
# Moving to an apocenter cut on an escaping end
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Geographic Final Filter
open scoped FastNormed ContDiff RealInnerProductSpace Topology

variable {d : ℕ}

lemma Harbor.area_pos {H : Harbor} {m h j} {z : Port d}
    (hs : H.safe d m h (j, z)) (hj : 0 < j) :
    |Center.area d z.1| < j := by
  rcases (H.slice hs .future).hd with rfl | rfl
  · change |z.1.1 * 0 - 0 * z.1.2| < j
    rwa [mul_zero, zero_mul, sub_zero, abs_zero]
  · exact (abs_of_pos hj) ▸ (H.safe_area hs :)

namespace EpochCut

private lemma inner_unitDir_pos {u v : V d} :
    0 < ⟪u, unitDir v⟫ ↔ 0 < ⟪u, v⟫ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [unitDir_zero]
  · rw [unitDir, real_inner_smul_right,
      mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hv))]

private lemma readable_iff (x : Pt d) :
    Readable 0 x ↔
      0 < ⟪axis d 0, (rays x).1.1⟫ ∧
      (rays x).2.1 ≠ 0 ∧
      -1 < ⟪(rays x).1.1, (rays x).2.1⟫ := by
  have h₁ : 0 < ⟪axis d 0, (rays x).1.1⟫ ↔
      0 < ⟪axis d 0, azimuth d (-0) x.1.1⟫ := by
    rw [neg_zero, azimuth_zero]
    exact inner_unitDir_pos
  have h₂ : (rays x).2.1 ≠ 0 ↔ x.1.2 ≠ 0 :=
    ⟨fun h e => h ((congrArg unitDir e).trans unitDir_zero),
      fun h => norm_ne_zero_iff.mp ((norm_unitDir h).symm ▸ one_ne_zero)⟩
  rw [h₁, h₂]
  exact ⟨fun h => ⟨h.outer, h.inner, h.stereo⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Readability at distant apocenters follows just from the limiting rays.
The limiting configuration itself is readable, by using it at unit radii
as a trial point. -/
lemma API.eventually_readable (api : API d) {s m h} {x : RPt d} {j dir w} {a : Center d}
    (esc : Escape s m h x dir w (reduced 0 j a)) (ha : |Center.area d a| < j) :
    ∀ᶠ y in apoFilter s m h x dir, Readable 0 y := by
  have ht := api.trial (z := (a, 1, 0)) ⟨one_pos, ha⟩ one_pos
  have hlim := (readable_iff _).mp ht.readable
  have hr : rays (EpochCut.trial j (a, 1, 0) 1) = reduced 0 j a := ht.rays
  rw [hr] at hlim
  have e := esc.apo_rays.fst_nhds.fst_nhds
  have f := esc.apo_rays.snd_nhds.fst_nhds
  have hi := (tendsto_const_nhds (x := axis d 0)).inner (𝕜 := ℝ) e
  filter_upwards [hi.eventually (lt_mem_nhds hlim.1), f.eventually_ne hlim.2.1,
    (e.inner f).eventually (lt_mem_nhds hlim.2.2)]
    with y h1 h2 h3 using (readable_iff y).mpr ⟨h1, h2, h3⟩

variable {c : EpochCut} {s : Split} {p : Param} {y : Pt d} {x : RPt d} {t : ℝ}

def coord (y : Pt d) := pcWrite d (read 0 y)

/-- A cut covers a given point at the coordinates we'd read there. -/
structure Covers (c : EpochCut) (p : Param) (y : Pt d) : Prop where
  valid : c.At (p, coord y)
  bracket : ‖y.1.2‖ ∈ Set.Ioo c.lo c.hi

lemma vars_coord (hd : d = 2 ∨ d = 3) (h : ℝ) (p : Param) (y : Pt d) :
    vars (h, p, coord y) = (p.mass, h, p.1, read 0 y) := by
  unfold vars coord
  rw [pcRead_write hd]

namespace ReadFacts

variable (hr : ReadFacts s p.mass (-1 / 2) p.1 0 y)
include hr

lemma exists_covers (hd : d = 2 ∨ d = 3) : ∃ c : EpochCut, c.split = s ∧ c.Covers p y := by
  obtain ⟨c, hs, hg, hb⟩ := hr.exists_cut
  refine ⟨c, hs, ?_, hb⟩
  rwa [At, Valid, vars_coord hd]

lemma pt (hd : d = 2 ∨ d = 3) (hs : c.split = s) (hc : c.Covers p y) :
    c.pt (-1 / 2, p, coord y) = mapPt (azimuth d (-readLon 0 y)) y := by
  have hg := hc.valid
  rw [At, Valid, vars_coord hd] at hg
  rw [EpochCut.pt, vars_coord hd]
  exact hr.matches_cut c hs hg hc.bracket

lemma hop (hd : d = 2 ∨ d = 3) (hs : c.split = s) (hc : c.Covers p y)
    (hp : Pass p.mass (-1 / 2) x (s.ord p.mass y) t) :
    Hop p.mass (-1 / 2) x (c.station (p, coord y)) (t, readLon 0 y) := by
  have h := hp.hop.rotate_right hd (-readLon 0 y)
  rw [zero_sub, neg_neg, s.mapR_ord hc.valid.param.2 (isRot_azimuth hd _).norm_map,
    ← hr.pt hd hs hc, ← hs] at h
  exact h

end ReadFacts

lemma API.read_facts_pass (api : API d) (hp : p.Valid) (hr : Readable 0 y)
    (ha : s.IsApo p.mass y)
    (he : Pass p.mass (-1 / 2) x (s.ord p.mass y) t)
    (hj : regJ x = p.1 • north d) :
    ReadFacts s p.mass (-1 / 2) p.1 0 y :=
  api.read_facts hr hp.2 hp.1 ha ((s.good_ord hp.2).mp he.good_right).2 (by
    rw [← s.regJ_ord hp.2 ha.dom, he.angular hp.2, hj])

/-- Thus we can hop to an apocenter cut. -/
lemma API.outlet (api : API d) (hd : d = 2 ∨ d = 3) (hp : p.Valid) {w} {a : Center d}
    (esc : Escape s p.mass (-1 / 2) x .future w (reduced 0 p.1 a))
    (ha : |Center.area d a| < p.1) (hj : regJ x = p.1 • north d) :
    ∃ (c : EpochCut) (z : PC d) (δ : Pair), c.split = s ∧
      c.At (p, z) ∧ Hop p.mass (-1 / 2) x (c.station (p, z)) δ ∧ 0 < δ.1 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_apoFilter.mp (api.eventually_readable esc ha))
  obtain ⟨t, ht, y, hy, he⟩ := esc.exists_apo (max T 1)
  have hr := api.read_facts_pass hp (hT t ((le_max_left ..).trans ht) y hy he) hy he hj
  obtain ⟨c, hs, hc⟩ := hr.exists_covers hd
  exact ⟨c, _, _, hs, hc.valid, hr.hop hd hs hc he,
    one_pos.trans_le ((le_max_right ..).trans ht)⟩

end EpochCut

namespace EpochAPI

variable (api : EpochAPI) {c : EpochCut} {p : Param}

private lemma station_map {d'} {R : V d →L[ℝ] V d'} {z : PC d} {z' : PC d'}
    (hm : p.mass.Pos) (hR : ∀ x, ‖R x‖ = ‖x‖)
    (he : c.here (p, z') = mapPt R (c.here (p, z))) :
    c.station (p, z') = mapR R (c.station (p, z)) := by
  rw [EpochCut.station_ofOrd, EpochCut.station_ofOrd, he,
    ← Split.ord_A hm, ← Split.ord_A hm, Split.mapR_ord _ hm hR]

include api

lemma station_up {z : PC 2} (hz : c.At (p, z)) :
    c.station (p, pcUp z) = mapR planeIncl (c.station (p, z)) :=
  station_map hz.param.2 norm_planeIncl (api.state_up hz :)

lemma station_flip {z : PC 3} (hz : c.At (p, z)) :
    c.station (p, pcRefl z) = mapR (flipAxis 3 2) (c.station (p, z)) :=
  station_map hz.param.2 (isOrth_flipAxis 3 2).norm_map (api.state_flip hz :)

end EpochAPI

end OAI.MathematicalPhysics.NewtonianGravity.Two
