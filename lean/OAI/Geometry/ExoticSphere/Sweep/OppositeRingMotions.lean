import OAI.Geometry.ExoticSphere.Sweep.FramedRings
import OAI.Geometry.Skein.RegularLevels

/-!
Two rings start together and travel in opposite directions. Smooth the resulting periodic profile
while preserving the regular slices in the middle of the sweep.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

structure OppositeRingMotions where
  α : Bool → ℝ
  β : Bool → ℝ
  lo : ℝ
  hi : ℝ
  neg : β false < 0
  pos : 0 < β true
  early : lo < 0
  late : 1 < hi
  start_eq : α false + β false * lo = α true + β true * lo
  finish_diff_one : α false + β false * hi + 1 = α true + β true * hi

namespace OppositeRingMotions

variable (p : OppositeRingMotions) {u v : ℝ}

lemma nz (b) : p.β b ≠ 0 := by cases b; exact p.neg.ne; exact p.pos.ne'

def x (b : Bool) (u : ℝ) : ℝ := p.α b + p.β b * u

lemma meet : p.x false p.lo = p.x true p.lo := p.start_eq

lemma turn : p.x false p.hi + 1 = p.x true p.hi := p.finish_diff_one

lemma antitone : StrictAnti (p.x false) :=
  fun _ _ h => by unfold x; linarith [mul_lt_mul_of_neg_left h p.neg]

lemma monotone : StrictMono (p.x true) :=
  fun _ _ h => by unfold x; gcongr; exact p.pos

lemma continuous (b) : Continuous (p.x b) := by unfold x; fun_prop

lemma lt : p.lo < p.hi := p.early.trans (zero_lt_one.trans p.late)

lemma mid (h : u ∈ Icc 0 1) : u ∈ Ioo p.lo p.hi :=
  ⟨p.early.trans_le h.1, h.2.trans_lt p.late⟩

def ringPosition (b) (u) := spin (p.x b u)

lemma cont (b) : Continuous (p.ringPosition b) :=
  Manifold.PlanarIsotopy.spin_continuous.comp (p.continuous _)

lemma movingExterior (z) : ∃ u ∈ Icc p.lo p.hi, ∃ b, p.ringPosition b u = z := by
  obtain ⟨y, ⟨l, r⟩, rfl⟩ :=
    (Manifold.PlanarIsotopy.spin_bijIco (p.x false p.hi)).surjOn (mem_univ z)
  rw [p.turn] at r
  rcases le_total y (p.x false p.lo) with h|h
  · obtain ⟨u, m, rfl⟩ := intermediate_value_Icc' p.lt.le (p.continuous false).continuousOn ⟨l, h⟩
    exact ⟨u, m, false, rfl⟩
  rw [p.meet] at h
  obtain ⟨u, m, rfl⟩ := intermediate_value_Icc p.lt.le (p.continuous true).continuousOn ⟨h, r.le⟩
  exact ⟨u, m, true, rfl⟩

lemma arc (l : p.lo ≤ u) (b) :
    p.x false u ≤ p.x b u ∧ p.x b u ≤ p.x true u := by
  have h := (p.antitone.antitone l).trans (p.meet.le.trans (p.monotone.monotone l))
  cases b
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

lemma width (r : u ≤ p.hi) : p.x true u ≤ p.x false u + 1 :=
  (p.monotone.monotone r).trans (by rw [← p.turn]; linarith [p.antitone.antitone r])

lemma ahead (l : p.lo ≤ u) (h : u < v) (r : v ≤ p.hi) (b c) :
    p.ringPosition b u ≠ p.ringPosition c v := by
  have a := (p.antitone h).trans_le (p.arc l b).1
  have d := (p.arc l b).2.trans_lt (p.monotone h)
  have w := p.width r
  cases c
  · exact (Manifold.PlanarIsotopy.spin_ne a (d.trans_le w)).symm
  · exact Manifold.PlanarIsotopy.spin_ne d (by linarith)

lemma apart (h : u ∈ Ioo p.lo p.hi) : p.ringPosition false u ≠ p.ringPosition true u :=
  Manifold.PlanarIsotopy.spin_ne
    ((p.antitone h.1).trans (p.meet.trans_lt (p.monotone h.1)))
    (by linarith [p.antitone h.2, p.monotone h.2, p.turn])

def crossingTime (z) := (p.movingExterior z).choose

lemma crossingTime_ringPosition (h : u ∈ Icc p.lo p.hi) (b) : p.crossingTime (p.ringPosition b u) = u := by
  unfold crossingTime
  obtain ⟨⟨l, r⟩, c, e⟩ := (p.movingExterior (p.ringPosition b u)).choose_spec
  by_contra n
  rcases lt_or_gt_of_ne n with t|t
  · exact p.ahead l t h.2 c b e
  · exact p.ahead h.1 t r b c e.symm

lemma crossingTime_continuous : Continuous p.crossingTime := by
  rw [continuous_iff_isClosed]
  intro s hs
  have e : p.crossingTime ⁻¹' s = ⋃ b, p.ringPosition b '' (Icc p.lo p.hi ∩ s) := by
    ext z
    rw [mem_preimage, mem_iUnion]
    constructor
    · obtain ⟨u, m, b, rfl⟩ := p.movingExterior z
      rw [p.crossingTime_ringPosition m]
      exact fun h => ⟨b, u, ⟨m, h⟩, rfl⟩
    · rintro ⟨b, u, ⟨m, h⟩, rfl⟩
      rwa [p.crossingTime_ringPosition m]
  rw [e]
  exact isClosed_iUnion_of_finite fun b =>
    ((isCompact_Icc.inter_right hs).image (p.cont b)).isClosed

lemma vel {u} (hu : u ∈ Ioo p.lo p.hi) (b) (v) :
    TangentMap smoothCircle R p.crossingTime (p.ringPosition b u) v ((p.β b)⁻¹ *
        angularCoord (p.ringPosition b u) v) := by
  have j : LocalDiffeoAt R smoothCircle spin (p.x b u) := Skein.FramedCurve.spin_here _
  have l : TangentMap smoothCircle R j.inv (p.ringPosition b u) v (angularCoord (p.ringPosition b u) v) := by
    change TangentMap smoothCircle R j.inv (spin (p.x b u)) v _
    refine ⟨j.localDiffeoAt_inv.smoothAt, ?_⟩
    rw [← j.localDiffeoAt_inv.smoothAt.dθ_wrap, dθ_congr j.right]
    exact congrArg (angularCoord _) (TangentMap.self (A := smoothCircle) _ v).speed
  let i : Circle → ℝ := j.inv
  let f (z) : ℝ := (p.β b)⁻¹ * (i z - p.α b)
  have k :
      TangentMap smoothCircle R f (p.ringPosition b u) v ((p.β b)⁻¹ * angularCoord (p.ringPosition b u) v) := by
    simpa using (l.sub (TangentMap.const (p.α b))).scale (p.β b)⁻¹
  have e : f (p.ringPosition b u) = u := by
    have E : i (p.ringPosition b u) = p.x b u := j.left.eq_of_nhds
    unfold f
    rw [E, x]
    field_simp [p.nz b]
    ring
  have r : spin ∘ i =ᶠ[𝓝 (p.ringPosition b u)] id := j.right
  have m : f (p.ringPosition b u) ∈ Ioo p.lo p.hi := by rwa [e]
  have agree : f =ᶠ[𝓝 (p.ringPosition b u)] p.crossingTime := by
    have c : ContinuousAt f (p.ringPosition b u) := k.smooth.continuous
    filter_upwards [c (isOpen_Ioo.mem_nhds m), r] with z mz ez
    have a : p.x b (f z) = i z := by
      unfold x f
      field_simp [p.nz b]
      ring
    have s := p.crossingTime_ringPosition (Ioo_subset_Icc_self mz) b
    change spin (i z) = z at ez
    change p.crossingTime (spin (p.x b (f z))) = _ at s
    rwa [a, ez, eq_comm] at s
  exact ⟨k.smooth.congr agree, by erw [← d_congr (A := smoothCircle) (B := R) agree]; exact k.speed⟩

lemma smoothAt {z} (h : p.crossingTime z ∈ Ioo p.lo p.hi) :
    SmoothAt smoothCircle R p.crossingTime z := by
  obtain ⟨u, m, b, rfl⟩ := p.movingExterior z
  rw [p.crossingTime_ringPosition m] at h
  exact (p.vel h b 0).smooth

end OppositeRingMotions

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

namespace OppositeRingMotions
open Skein.FramedInsertion

/-- The middle interval in positive time points. -/
def middleTime (u : unitInterval) : OpenUnit :=
  ⟨(u.val + 1)/3, by obtain ⟨l, h⟩ := u.prop; constructor <;> linarith⟩

variable (p : OppositeRingMotions)

private def admissibleTimes (l h x : ℝ) : Set ℝ :=
  if x < l then Ioo (-1) l
  else if h < x then Ioo h 2
  else {x}

variable {l h y x : ℝ}

private lemma admissibleTimes_in (g : y ∈ admissibleTimes l h x) (a : -1 < l) (c : l < h)
    (d : h < 2) :
    y ∈ Ioo (-1 : ℝ) 2 := by
  unfold admissibleTimes at g
  split_ifs at g
  · exact ⟨g.1, g.2.trans (c.trans d)⟩
  · exact ⟨(a.trans c).trans g.1, g.2⟩
  · rw [mem_singleton_iff] at g
    constructor <;> linarith

private lemma admissibleTimes_eq (g : y ∈ admissibleTimes l h x) (m : x ∈ Ioo l h) : y = x := by
  simpa [admissibleTimes, not_lt.mpr m.1.le, not_lt.mpr m.2.le] using g

private lemma smooth (a : -1 < l) (c : l < h) (d : h < 2) (b : p.lo < l) (e : h < p.hi) :
    ∃ f : Circle → ℝ, (∀ z, SmoothAt smoothCircle R f z) ∧
      (∀ z, f z ∈ admissibleTimes l h (p.crossingTime z)) := by
  refine (convex_constraints smoothCircle (show Module.finrank ℝ ℝ = 1 by simp)
    isClosed_univ (fun z => admissibleTimes l h (p.crossingTime z)) ?_ ?_).imp (fun f ⟨s, m⟩ => ⟨s, fun z => m z trivial⟩)
  · intro z _
    unfold admissibleTimes
    split_ifs
    · exact convex_Ioo _ _
    · exact convex_Ioo _ _
    · exact convex_singleton _
  · intro z _
    rw [nhdsWithin_univ]
    have t : Tendsto p.crossingTime (𝓝 z) (𝓝 (p.crossingTime z)) :=
      p.crossingTime_continuous.continuousAt
    rcases lt_or_ge (p.crossingTime z) l with L|L
    · obtain ⟨s, u, v⟩ := exists_between a
      refine ⟨fun _ => s, ⟨_, smoothAt_const s, .rfl⟩, ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds L)] with y (m : p.crossingTime y < l)
      rw [admissibleTimes, ite_eq_left m]
      exact ⟨u, v⟩
    rcases lt_or_ge h (p.crossingTime z) with H|H
    · obtain ⟨s, u, v⟩ := exists_between d
      refine ⟨fun _ => s, ⟨_, smoothAt_const s, .rfl⟩, ?_⟩
      filter_upwards [t.eventually (lt_mem_nhds H)] with y (m : h < p.crossingTime y)
      rw [admissibleTimes, ite_eq_right (c.trans m).not_gt, ite_eq_left m]
      exact ⟨u, v⟩
    refine ⟨p.crossingTime, ⟨_, p.smoothAt ⟨b.trans_le L, H.trans_lt e⟩, .rfl⟩, ?_⟩
    filter_upwards [t (Ioo_mem_nhds (a.trans_le L) (H.trans_lt d))]
      with y (m : p.crossingTime y ∈ Ioo _ _)
    unfold admissibleTimes
    split_ifs with i j
    · exact ⟨m.1, i⟩
    · exact ⟨j, m.2⟩
    · rfl

abbrev Base := FramedRing.tor.toOpenManifold

structure Sync (g : FramedInsertion.Graph Base) (l h : ℝ) : Prop where
  safeL : p.lo < l
  safeH : h < p.hi
  neg : l < 0
  pos : 1 < h
  mid (z : Base.X) : p.crossingTime z.2 ∈ Ioo l h → (g.height z).val = (p.crossingTime z.2 + 1)/3
  low (z : Base.X) : p.crossingTime z.2 ≤ l → (g.height z).val < 1/3
  high (z : Base.X) : h ≤ p.crossingTime z.2 → 2/3 < (g.height z).val

variable {p} {g : FramedInsertion.Graph Base}

lemma Sync.slope (k : p.Sync g l h) {u} (hu : u ∈ Ioo l h) (b) (y : Circle) (v) :
    g.slope (y, p.ringPosition b u) v = (p.β b)⁻¹ * angularCoord (p.ringPosition b u) v.2 / 3 := by
  have m : u ∈ Ioo p.lo p.hi := ⟨k.safeL.trans hu.1, hu.2.trans k.safeH⟩
  have a := p.vel m b v.2
  have j : MapsTangent smoothCircle (p.ringPosition b u) v.2 R p.crossingTime _ := ⟨a.smooth, a.speed⟩
  have s := ((mapsTangent_id Base (y, p.ringPosition b u) v).snd.comp j).add (mapsTangent_const R (1 : ℝ))
  have s := s.scale (1/3)
  refine (mapsTangent_pos (f := g.height) ((s.congr ?_).revise ?_)).deriv_eq
  · have t : Tendsto (fun z : Base.X => p.crossingTime z.2) (𝓝 (y, p.ringPosition b u)) (𝓝 u) := by
      simpa only [comp_apply, p.crossingTime_ringPosition (Ioo_subset_Icc_self m)] using!
        (p.crossingTime_continuous.comp (continuous_snd (X := Circle))).continuousAt (x := (y, p.ringPosition b u)) |>.tendsto
    filter_upwards [t (isOpen_Ioo.mem_nhds hu)] with z hz
    change 1/3 * (p.crossingTime z.2 + 1) = (g.height z).val
    rw [k.mid z hz]
    ring
  · change (1 : ℝ)/3 * (_ + (0 : ℝ)) = _
    ring

lemma Sync.nz (k : p.Sync g l h) {z : Base.X} (m : p.crossingTime z.2 ∈ Ioo l h) :
    g.slope z ≠ 0 := by
  obtain ⟨y, z⟩ := z
  change p.crossingTime z ∈ _ at m
  obtain ⟨u, i, b, rfl⟩ := p.movingExterior z
  rw [p.crossingTime_ringPosition i] at m
  obtain ⟨v, e⟩ := (angularCoord (p.ringPosition b u)).surjective 1
  intro n
  have s := k.slope m b y (0, v)
  rw [n, e] at s
  simp at s
  exact div_ne_zero (inv_ne_zero (p.nz b)) (by norm_num) s.symm

lemma Sync.refresh (k : p.Sync g l h) :
    ∃ g' : FramedInsertion.Graph Base, g'.depth = g.depth ∧ g'.timeWeight = g.timeWeight ∧
      g'.depthWeight = g.depthWeight ∧
      g'.GenericCriticalPoints ∅ ∧ ∃ l' h', p.Sync g' l' h' := by
  obtain ⟨l', ll, ln⟩ := exists_between k.neg
  obtain ⟨h', hp, hh⟩ := exists_between k.pos
  have lh : l' < h' := ln.trans (zero_lt_one.trans hp)
  let f : Base.X → ℝ := fun z => p.crossingTime z.2
  have ct : Continuous f := p.crossingTime_continuous.comp continuous_snd
  let : T2Space Base.X := inferInstanceAs (T2Space (Circle × Circle))
  let : SecondCountableTopology Base.X :=
    inferInstanceAs (SecondCountableTopology (Circle × Circle))
  let : CompactSpace Base.X := inferInstanceAs (CompactSpace (Circle × Circle))
  obtain ⟨a, sa, -, ea, -⟩ :=
    exists_smooth_separator Base (isClosed_Icc.preimage ct (t := Icc l' h'))
    isClosed_empty (disjoint_empty _)
  have ea' (z) : f z ∈ Icc l' h' ↔ a z = 0 := ea z
  have reg (z) (e : a z = 0) : g.slope z ≠ 0 :=
    k.nz (Icc_subset_Ioo ll hh ((ea' z).mpr e))
  let U := {b : Base.X × ℝ | l' < f b.1 ∨ b.2 < 1/3} ∩ {b | f b.1 < h' ∨ 2/3 < b.2}
  have openU : IsOpen U := IsOpen.inter
    ((isOpen_lt continuous_const (ct.comp continuous_fst)).union
      (isOpen_lt continuous_snd continuous_const))
    ((isOpen_lt (ct.comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_const continuous_snd))
  have inU (z) : (z, (g.height z).val) ∈ U := by
    constructor
    · rcases lt_or_ge l' (p.crossingTime z.2) with t|t
      · exact Or.inl t
      refine Or.inr ?_
      rcases le_or_gt (p.crossingTime z.2) l with s|s
      · exact k.low z s
      change (g.height z).val < _
      rw [k.mid z ⟨s, t.trans_lt (lh.trans hh)⟩]
      linarith
    · rcases lt_or_ge (p.crossingTime z.2) h' with t|t
      · exact Or.inl t
      refine Or.inr ?_
      rcases le_or_gt h (p.crossingTime z.2) with s|s
      · exact k.high z s
      change _ < (g.height z).val
      rw [k.mid z ⟨(ll.trans lh).trans_le t, s⟩]
      linarith
  obtain ⟨g', fr, dp, tk, mk, fix, hit⟩ :=
    g.genericCriticalPoints_make countable_empty sa reg openU inU
  refine ⟨g', dp, tk, mk, fr, l', h', k.safeL.trans ll, hh.trans k.safeH, ln, hp, ?_,
    fun z m => (hit z).1.resolve_left m.not_gt, fun z m => (hit z).2.resolve_left m.not_gt⟩
  intro z m
  rw [(fix z ((ea' z).mp (Ioo_subset_Icc_self m))).1]
  exact k.mid z ⟨ll.trans m.1, m.2.trans hh⟩

lemma exists_synchronizedGraph (p : OppositeRingMotions) (s : Band) {t b : ℝ} (T : t ≠ 0) (B : b ≠ 0) :
    ∃ g : FramedInsertion.Graph Base, g.depth = s ∧ g.timeWeight = t ∧ g.depthWeight = b ∧
      g.GenericCriticalPoints ∅ ∧ ∃ l h, p.Sync g l h := by
  obtain ⟨l, ll, ll0⟩ := exists_between (max_lt (by norm_num : (-1 : ℝ) < 0) p.early)
  obtain ⟨h, hh1, hh⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 2) p.late)
  rw [max_lt_iff] at ll
  rw [lt_min_iff] at hh
  have lh : l < h := ll0.trans (zero_lt_one.trans hh1)
  obtain ⟨f, sm, good⟩ := p.smooth ll.1 lh hh.1 ll.2 hh.2
  let g : FramedInsertion.Graph Base :=
    { height z := ⟨(f z.2 + 1) * 3⁻¹, by
        obtain ⟨L, H⟩ := admissibleTimes_in (good z.2) ll.1 lh hh.1
        constructor <;> linarith⟩
      reg _ := smoothAt_pos.mpr ((((sm _).comp smoothAt_snd).add (smoothAt_const _)).mul (smoothAt_const _))
      depth := s
      timeWeight := t
      depthWeight := b
      timeWeight_ne_zero := T
      depthWeight_ne_zero := B }
  have gy (z) : (g.height z).val = (f z.2 + 1)/3 := (div_eq_mul_inv ..).symm
  suffices k : p.Sync g l h from k.refresh
  refine ⟨ll.2, hh.2, ll0, hh1, ?_, ?_, ?_⟩
  · intro z m
    rw [gy, admissibleTimes_eq (good z.2) m]
  · intro z m
    rw [gy]
    have q := good z.2
    rw [admissibleTimes, ite_eq_right (m.trans_lt lh).not_gt] at q
    split_ifs at q
    · linarith [q.2]
    · linarith [mem_singleton_iff.mp q]
  · intro z m
    rw [gy]
    have q := good z.2
    rw [admissibleTimes, ite_eq_right (lh.trans_le m).not_gt] at q
    split_ifs at q
    · linarith [q.1]
    · linarith [mem_singleton_iff.mp q]

end OppositeRingMotions

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

open Skein.FramedInsertion

def FramedRing.diagonalFrame (x s a b : ℝ) : FramedRing :=
  ⟨x, s, pair (a, 0), pair (0, b)⟩

lemma FramedRing.diagonalFrame_det (x s a b : ℝ) :
    (FramedRing.diagonalFrame x s a b).det = a*b := by
  change a*b - 0*0 = _
  ring

namespace OppositeRingMotions

def motion (p : OppositeRingMotions) (g : FramedInsertion.Graph Base) (u : unitInterval) (b : Bool) :=
  FramedRing.diagonalFrame (p.x b u) g.depth.val (-(g.timeWeight * (p.β b)⁻¹ / 3)) g.depthWeight

namespace Sync

variable {p : OppositeRingMotions} {g : FramedInsertion.Graph Base} {l h : ℝ} (k : p.Sync g l h)
include k

lemma compare (z : Base.X) (u : unitInterval) :
    ((g.height z).val ≤ (middleTime u).val ↔ p.crossingTime z.2 ≤ u.val) ∧
    ((middleTime u).val ≤ (g.height z).val ↔ u.val ≤ p.crossingTime z.2) := by
  dsimp only [middleTime]
  rcases le_or_gt (p.crossingTime z.2) l with a|a
  · have b : (g.height z).val < (u.val + 1)/3 := by linarith [k.low z a,u.prop.1]
    have c := a.trans_lt (k.neg.trans_le u.prop.1)
    exact ⟨iff_of_true b.le c.le, iff_of_false b.not_ge c.not_ge⟩
  rcases le_or_gt h (p.crossingTime z.2) with b|b
  · have d : (u.val + 1)/3 < (g.height z).val := by linarith [k.high z b,u.prop.2]
    have c := u.prop.2.trans_lt (k.pos.trans_le b)
    exact ⟨iff_of_false d.not_ge c.not_ge, iff_of_true d.le c.le⟩
  rw [k.mid z ⟨a, b⟩]
  constructor <;> constructor <;> intro <;> linarith

lemma eq (z) (u) : middleTime u = g.height z ↔ p.crossingTime z.2 = u.val := by
  rw [eq_comm, ← Subtype.val_inj, le_antisymm_iff, (k.compare z u).1, (k.compare z u).2,
      ← le_antisymm_iff]

lemma inside (u : unitInterval) : u.val ∈ Ioo l h :=
  ⟨k.neg.trans_le u.prop.1, u.prop.2.trans_lt k.pos⟩

lemma regularTime (u) :
    ¬ ({z | middleTime u = g.height z ∧ g.slope z = 0} : Set _).Nonempty := by
  rintro ⟨z, e, d⟩
  exact k.nz (by rw [(k.eq _ _).mp e]; exact k.inside u) d

lemma hit (u) (w : FramedRing.T.X) :
    g.Hit (w, middleTime u) ↔ ∃ b, (p.motion g u b).onTorus w := by
  change middleTime u = g.height w.1 ∧ w.2 = g.depth ↔
    ∃ b, w.1.2 = p.ringPosition b u ∧ w.2.val = g.depth.val
  simp only [Subtype.val_inj, k.eq]
  constructor
  · rintro ⟨e, d⟩
    obtain ⟨t, m, b, s⟩ := p.movingExterior w.1.2
    rw [← s, p.crossingTime_ringPosition m] at e
    exact ⟨b, by rwa [← e, eq_comm], d⟩
  · rintro ⟨b, e, d⟩
    rw [e]
    exact ⟨p.crossingTime_ringPosition (Ioo_subset_Icc_self (p.mid u.prop)) b, d⟩

lemma here (u) (b) {w : FramedRing.T.X} (j : (p.motion g u b).onTorus w) :
    g.slice (middleTime u) w = (p.motion g u b).torusFrame w := by
  obtain ⟨⟨y, z⟩, s⟩ := w
  have e : z = p.ringPosition b u := j.1
  subst z
  refine ContinuousLinearMap.ext fun v => ?_
  erw [g.slice_eval ((k.hit u _).mpr ⟨b, j⟩), FramedRing.evalT j]
  dsimp only [motion, FramedRing.diagonalFrame]
  rw [k.slope (k.inside u), ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp <;> ring

lemma slice (u) :
    g.slice (middleTime u) = (show Frame FramedRing.T from
      (p.motion g u false).torusFrame + (p.motion g u true).torusFrame) := by
  funext w
  change g.slice _ w = (p.motion g u false).torusFrame w + (p.motion g u true).torusFrame w
  have off (b) (n : ¬ (p.motion g u b).onTorus w) : (p.motion g u b).torusFrame w = 0 :=
    ite_eq_right n
  by_cases a : (p.motion g u false).onTorus w
  · rw [off true (fun b => p.apart (p.mid u.prop) (a.1.symm.trans b.1)), add_zero]
    exact k.here u false a
  rw [off false a, zero_add]
  by_cases b : (p.motion g u true).onTorus w
  · exact k.here u true b
  rw [off true b]
  by_contra m
  obtain ⟨c, d⟩ := (k.hit _ _).mp ((g.slice_supp _ _).mp m)
  cases c
  · exact a d
  · exact b d

end Sync
end OppositeRingMotions

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
