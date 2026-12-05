module

public import OAI.DifferentialTopology.Handles.InitialFamily

/-! Crossing charts for transverse intersections of attached disks. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace TowerFamily

variable {I : Type} {V : Set complexTwoSpace} {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}

abbrev Crossing (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap) := ↥(G.crossingLocus d)

def translateFirst (w : ℂ) : complexTwoSpace → complexTwoSpace := fun z => (w + z.1, z.2)
lemma chart_translation (w) (x) : LocalDiffeoAt (translateFirst w) x :=
  (show InverseGerms (translateFirst w) (translateFirst (-w)) x from by
    refine ⟨⟨?_,?_, Eventually.of_forall fun z =>?_⟩, Eventually.of_forall fun z =>?_⟩
    · unfold translateFirst; fun_prop
    · unfold translateFirst; fun_prop
    · simp [comp, translateFirst]
    simp [comp, translateFirst]).localDiffeoAt

structure CrossingChart (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap)
    (x : complexTwoSpace) where
 firstParam : G.Terminal× ℂ
 secondParam : G.Terminal× ℂ
 first_mem : firstParam ∈ diskParameters univ
 second_mem : secondParam ∈ diskParameters univ
 distinct : firstParam ≠ secondParam
 chart : ambientSelfMap
 firstAxis : ∀ z, chart (z, 0) = diskMap (d firstParam.1) (firstParam.2+z)
 secondAxis : ∀ z, chart (0, z) = diskMap (d secondParam.1) (secondParam.2+z)
 imageCenter : chart 0 = x
 domain : Set complexTwoSpace
 isOpen : IsOpen domain
 containsOrigin : (0 : complexTwoSpace) ∈ domain
 diffeoOn : DiffeoOn chart domain
 incidence :∀ z ∈ domain, chart z ∈ V\G.support ∧ (chart z ∈ G.cappedSupport d ↔ z.1 = 0 ∨ z.2 = 0) ∧
      ∀ r ∈ diskParameters univ, evaluateDiskFamily d r = chart z →
        ((z.2 = 0 ∧ r = (firstParam.1, firstParam.2+z.1)) ∨ (z.1 = 0 ∧ r = (secondParam.1, secondParam.2+z.2)))

def InFirstSheet (p j : G.Terminal× ℂ) (z : complexTwoSpace) : Prop :=
 z.2 = 0 ∧ j = (p.1, p.2+z.1)
def rev (z : complexTwoSpace) : complexTwoSpace := (z.2, z.1)

lemma transport_side {χ : ambientSelfMap}
   (a : LocalDiffeoAt χ 0)
   {p : G.Terminal× ℂ} {i : G.Terminal} {x : ℂ}
   (n : (i, x) = p)
   (k :∀ w, χ (w, 0) = diskMap (d p.1) (p.2+w)) :
   ∀ᶠzx in 𝓝 ((0:complexTwoSpace),x),
      diskMap (d i) zx.2 = χ zx.1 → InFirstSheet p (i, zx.2) zx.1 := by
 subst p
 obtain ⟨T, m, t⟩ := a.toImmersionAt.inj
 have g (w) : χ (w-x, 0) = diskMap (d i) w := by simpa using k (w-x)
 filter_upwards[continuousAt_fst.eventually m,
    (show Continuous (fun w : complexTwoSpace× ℂ => (w.2-x, (0 : ℂ))) from by fun_prop).continuousAt.eventually
      (show T ∈ 𝓝 (x-x, 0) from by rw[sub_self]; exact m)]
   with zx u v h
 have l : (zx.2-x, (0 : ℂ)) = zx.1 := t v u (Eq.trans (g _) h)
 exact ⟨l ▸ rfl, Prod.ext rfl (by rw[←l]; simp)⟩

lemma rev_localDiffeoAt (z) : LocalDiffeoAt rev z :=
   (show InverseGerms rev rev z from
    ⟨⟨by unfold rev; fun_prop, by unfold rev; fun_prop, Eventually.of_forall Prod.swap_swap⟩,
             Eventually.of_forall Prod.swap_swap⟩).localDiffeoAt

lemma TerminalDisks.exists_crossingChart [Finite I] (h : G.TerminalDisks d)
    (o : IsOpen V) (b : G.Crossing d) : Nonempty (CrossingChart G d b.val) := by
 obtain ⟨p, t, q, u, n, e, g⟩ := b.property.1
 have j : b.val ∈ V\G.support := b.property.2
 have l := h.genericDisks.doublePoints t u n (e ▸ j) (e.trans g.symm)
 obtain ⟨φ, k, r, s⟩ := l.1.exists_product_chart (by simp)
 let χ := φ ∘ translateFirst p.2 ∘ rev ∘ translateFirst q.2 ∘ rev
 have a : LocalDiffeoAt χ 0 := by
     exact ((((rev_localDiffeoAt _).join (chart_translation ..)).join (rev_localDiffeoAt _)).join (chart_translation ..)).join
       (show LocalDiffeoAt φ (p.2+0, q.2+0) from by simpa)
 have rp (z) : χ (z, 0) = diskMap (d p.1) (p.2+z) := by simp [χ, translateFirst, rev, r]
 have rq (z) : χ (0, z) = diskMap (d q.1) (q.2+z) := by simp [χ, translateFirst, rev, s]
 have E : χ 0 = b.val := by
   rw [←e]
   exact (rp 0).trans (by rw[add_zero]; rfl)

 have c:∀ᶠz in 𝓝 0,∀(i:G.Terminal)(x:ℂ),x∈ closedUnitDisk→
     diskMap (d i) x = χ z → InFirstSheet p (i, x) z ∨ InFirstSheet q (i, x) (rev z) := by
    refine eventually_all.mpr fun i => isCompact_closedUnitDisk.eventually_uniform_on_compact fun x hx =>?_
    by_cases w : diskMap (d i) x = χ 0
    · rcases l.2 (i, x) ⟨trivial, hx⟩ (w.trans (E.trans e.symm)) with d|d
      · exact (transport_side a d rp).mono fun _ b c => Or.inl (b c)
      have d1 := transport_side ((rev_localDiffeoAt _).join a) d (χ := χ ∘ rev) rq
      have d2 : ContinuousAt (fun z : complexTwoSpace× ℂ => (rev z.1, z.2)) (0, x) := by unfold rev; fun_prop
      exact (d2.eventually d1).mono fun _ b c => Or.inr (b c)
    filter_upwards[((h.genericDisks.immersionAt (mem_univ i) hx).smoothAt.continuousAt.comp (x := (0, x)) (f := Prod.snd) continuousAt_snd).ne_iff_eventually_ne
         (a.smoothAt.continuousAt.comp (x := (0, x)) (f := Prod.fst) continuousAt_fst) |>.mp w] using fun _ d x => (d x).elim
 obtain ⟨M, m, b1⟩ := a.toImmersionAt.inj
 obtain ⟨A, i, y, w⟩ := _root_.mem_nhds_iff.mp (inter_mem c (inter_mem m
     (inter_mem a.near
       (inter_mem (a.smoothAt.continuousAt.eventually ((G.proper o).eventually_mem (E.symm ▸ j)))
       (inter_mem
        ((continuous_const.add continuous_fst).tendsto (0 : complexTwoSpace)
            (show closedUnitDisk ∈ 𝓝 (p.2+0) from by rw[add_zero]; exact closedUnitDisk_nhds (h.edges _ t (e ▸ j))))
        ((continuous_const.add continuous_snd).tendsto (0 : complexTwoSpace)
            (show closedUnitDisk ∈ 𝓝 (q.2+0) from by rw[add_zero]; exact closedUnitDisk_nhds (h.edges _ u (g ▸ j)))))))))

 refine ⟨⟨p, q, t, u, n, χ, rp, rq, E, A, y, w, ⟨fun z j => (i j).2.2.1, b1.mono (fun _ j => (i j).2.1)⟩,?_⟩⟩
 rintro ⟨u, v⟩ iz
 obtain ⟨c, _, _, b, ep, eq⟩ := i iz
 refine ⟨b, ⟨?_,?_⟩, fun z m => c z.1 z.2 m.2⟩
 · rintro (h|⟨l, m, f⟩)
   · exact (b.2 h).elim
   exact ((c l.1 l.2 m.2 f).symm).imp And.left And.left
 · change u = 0 ∨ v = 0 → _
   intro z; apply Or.inr
   rcases z with t|t
   · subst u; exact ⟨(q.1, q.2+v), ⟨trivial, eq⟩, (rq v).symm⟩
   subst v; exact ⟨(p.1, p.2+u), ⟨trivial, ep⟩, (rp u).symm⟩

namespace CrossingChart
variable {x : complexTwoSpace} (c : G.CrossingChart d x)
lemma surjectiveDifferential : evaluateDiskFamily d c.firstParam = x := by
 refine Eq.trans ?_ c.imageCenter; change diskMap _ c.firstParam.2 = c.chart (0, 0); rw[c.firstAxis, add_zero]
lemma second_preimage : evaluateDiskFamily d c.secondParam = x := by
 refine Eq.trans ?_ c.imageCenter; change diskMap _ c.secondParam.2 = c.chart (0, 0); rw[c.secondAxis, add_zero]
include c
lemma mem_diskUnion : x ∈ G.cappedSupport d := Or.inr ⟨_, c.first_mem, c.surjectiveDifferential⟩
def firstDiskMap : ambientSelfMap := d c.firstParam.1 ∘ translateFirst c.firstParam.2
lemma thickening (h : G.TerminalDisks d) : ThickeningAt c.firstDiskMap (diskMap c.chart) 0 := by
 have u := h.genericDisks.localDiffeoAt _ c.first_mem
 refine ⟨(chart_translation ..).join ?_, Eventually.of_forall fun z => (c.firstAxis z).symm⟩
 simp [translateFirst, u]
lemma outside_diskUnion {z : complexTwoSpace} (w : z ∈ c.domain) (n : z.1 ≠ 0) (r : 0<z.2.re) :
 c.chart z ∉ G.cappedSupport d := mt (c.incidence _ w).2.1.mp
   (not_or.mpr ⟨n, fun h => by simp [h] at r⟩)

lemma transversePoint_mem {s : ℝ} (w : transversePoint s ∈ c.domain) : c.chart
    (transversePoint s) ∈ G.cappedSupport d :=
   (c.incidence _ w).2.1.mpr (Or.inl rfl)
lemma az_regularSheetPoint {s : ℝ} (w : transversePoint s ∈ c.domain) (h : s ≠ 0) :
   c.chart (transversePoint s) ∈ regularLocus (G.cappedSupport d) := by
 refine ⟨c.chart ∘ rev, (s, 0), rfl, (rev_localDiffeoAt _).join (c.diffeoOn.localDiffeoAt (transversePoint s) w), rfl,?_⟩
 filter_upwards[(rev_localDiffeoAt _).smoothAt.continuousAt.eventually (c.isOpen.eventually_mem w),
     continuousAt_fst.eventually (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr h))]
    with z u n
 exact (c.incidence _ u).2.1.trans (or_iff_left n)
lemma ne {s : ℝ} (w : transversePoint s ∈ c.domain) (h : s ≠ 0) : c.chart (transversePoint s) ≠ x := fun t =>
   Complex.ofReal_ne_zero.mpr h (congr_arg Prod.snd (c.diffeoOn.injOn w c.containsOrigin
      (t.trans c.imageCenter.symm)))

/-- Extension of the incident disk. -/
def segment (s : ℝ) : Set complexTwoSpace :=
    (fun z => c.chart (transversePoint (z*s))) '' timeInterval
omit c in
lemma continuous_transversePoint : Continuous transversePoint := by unfold transversePoint; fun_prop

structure AdmissibleShift (c : G.CrossingChart d x) (s : ℝ) : Prop where
 pos : 0<s
 staysIn :∀ z ∈ timeInterval, transversePoint (z*s) ∈ c.domain
 hasInessentialNeighborhood : HasInessentialNeighborhood V (c.segment s)

lemma exists_short_segment {N : Set complexTwoSpace} (n : N ∈ 𝓝 x) (v : V ∈ 𝓝 x) :
    ∃ s, c.AdmissibleShift s ∧ c.segment s ⊆ N := by
 obtain ⟨U, y, p⟩ := exists_inessential_neighborhood v
 have a:∀ᶠs in 𝓝 (0:ℝ),∀z∈timeInterval,
   transversePoint (z*s) ∈ c.domain ∧ c.chart (transversePoint (z*s)) ∈ N ∩ U := by
  refine isCompact_Icc.eventually_uniform_on_compact fun z _ =>?_
  have h:∀ᶠw in 𝓝 (0:complexTwoSpace), w∈c.domain∧ c.chart w∈N∩U:=inter_mem
    (c.isOpen.mem_nhds c.containsOrigin)
    ((c.diffeoOn.smoothAt _ c.containsOrigin).continuousAt <| by rw[c.imageCenter]; exact inter_mem n y)
  exact (show Continuous (fun u : ℝ×ℝ => transversePoint (u.2*u.1)) from continuous_transversePoint.comp
      (continuous_snd.mul continuous_fst)).tendsto (0, z) |>.eventually (by dsimp; rw[mul_zero, transversePoint_zero]; exact h)

 obtain ⟨s, f, g⟩ := ((a.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
 exact ⟨s, ⟨g, fun z h => (f z h).1, p.mono (image_subset_iff.mpr fun _ t => (f _ t).2.2)
   Subset.rfl⟩, image_subset_iff.mpr fun _ t => (f _ t).2.1⟩

variable {c} {s : ℝ} (q : (c : G.CrossingChart d x).AdmissibleShift s)
include q
lemma AdmissibleShift.compact_segment : IsCompact (c.segment s) := by
 have r : Continuous (fun z => transversePoint (z*s)) := by unfold transversePoint; fun_prop
 exact isCompact_Icc.image_of_continuousOn (c.diffeoOn.cont.comp r.continuousOn
   (show MapsTo _ timeInterval _ from fun _ i => q.staysIn _ i))
lemma AdmissibleShift.segment_subset : c.segment s ⊆ G.cappedSupport d :=
   image_subset_iff.mpr fun _ k => c.transversePoint_mem (q.staysIn _ k)
lemma AdmissibleShift.segment_disjoint : Disjoint (c.segment s) G.support :=
   disjoint_left.mpr (by rintro _ ⟨z, i, rfl⟩; exact (c.incidence _ (q.staysIn _ i)).1.2)
lemma AdmissibleShift.endpoint_mem_domain :
    transversePoint s ∈ c.domain := by simpa using q.staysIn 1 one_mem_timeInterval
lemma AdmissibleShift.regularLocus : c.chart (transversePoint s) ∈ regularLocus
    (G.cappedSupport d) := c.az_regularSheetPoint q.endpoint_mem_domain q.pos.ne'
lemma AdmissibleShift.ne : c.chart (transversePoint s) ≠ x := c.ne q.endpoint_mem_domain q.pos.ne'
omit q c
lemma endpoint_mem_segment (c : G.CrossingChart d x) (s) : c.chart
    (transversePoint s) ∈ c.segment s := ⟨1, one_mem_timeInterval, by simp⟩

end CrossingChart

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
