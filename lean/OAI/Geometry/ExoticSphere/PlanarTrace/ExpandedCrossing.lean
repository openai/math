import OAI.Geometry.ExoticSphere.PlanarTrace.CrossingRescaling

/-!
At small radius the two lanes of the expanded ribbon cross the other strand in the prescribed order,
giving the switching relation.
-/

/-!
## Expanded braid at a switch

For small radius, red lanes cross over/under the blue, in the order specified by
`crossingOrder false`.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.Projection.Braid

lemma stripe_strict : StrictMono strandY := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [strandY] at *

lemma radial_translateHeight (x t) :
    radial (translateHeight x t) = radial x + t • firstUnit := by
  rw [radial, radial, firstUnit, ← map_smul, ← map_add]
  simp [translateHeight]

namespace CrossingGraph
variable (g : CrossingGraph)

def shiftY (r : ℝ) (k : Fin 2) (t : ℝ) := g.y t + r*strandY k

lemma normalCoords_apply (t y z) :
    g.normalCoords (axisPoint t (y, z)) = standardNormal 1 (g.y t) (axisPoint t (y, z-g.z t)) := by
  rw [Graph.normalCoords, radial, radial, standardNormal_one, ← map_sub]
  simp [Graph.axis, axisPoint, Graph.center, axisCoord, sub_eq_add_neg, add_comm]

def offsetLanes (p) : ParallelLanes (some p) where
  normalCoords := g.normalCoords
  verticalFrame := fun _ => firstUnit
  laneCoords r k t := (g.shiftY r k t, g.z t)
  center := g.center
  level := by
    rintro t ⟨y, z⟩ _ _
    rw [normalCoords_apply, standardNormal_iff]
    simp [sub_eq_zero, shiftY]
  base k t := by simp [shiftY, Graph.center]
  limit k t i := by
    have a : ContinuousAt g.y t := (g.spur.smoothAt t).continuous
    have b : ContinuousAt g.z t := (g.smoothZ t i).continuous
    have c := continuousAt_snd (p := ((0 : ℝ), t))
    simpa only [Function.comp_apply, zero_mul, add_zero, shiftY, Graph.center] using
      (((a.tendsto.comp c).add
        (continuousAt_fst.tendsto.mul (tendsto_const_nhds (x := strandY k)))).prodMk_nhds
          (b.tendsto.comp c))
  translate_normalCoords x t := by
    have e : axisCoord (translateHeight x t) = axisCoord x := rfl
    rw [Graph.normalCoords, Graph.normalCoords, e, radial_translateHeight]
    abel
  narrow := g.narrow
  boundary_formula := by
    intro s
    filter_upwards [g.ends s] with t e
    obtain ⟨a, b⟩ := Prod.mk.inj e
    rintro ⟨y, z⟩
    rw [normalCoords_apply, a, b, sub_zero]
    cases s <;> rfl

variable {r : ℝ}

structure Meet (u t : ℝ) : Prop where
  in_span : t ∈ strandInterval
  hit : g.y t = u
  unique : ∀ x ∈ axialInterval, g.y x = u → x = t
  deriv_pos : 0 < deriv g.y t
  height_ne_zero : g.z t ≠ 0
  sign_eq : decide (g.z t < 0) = g.below

lemma exists_monotone_inverse :
    ∃ l : ℝ → ℝ, StrictMono l ∧ ∀ᶠ u in 𝓝 (0 : ℝ), g.Meet u (l u) := by
  obtain ⟨p, h⟩ := Manifold.Collars.IncreasingDiffeo.extend_germ (g.spur.smoothAt 0) g.spur.deriv
  have a : p 0 = 0 := h.eq_of_nhds.symm.trans ((g.spur.zero _).mpr rfl)
  have j : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ axialInterval, g.y x = u → g.y x = p x := by
    refine eventually_uniform_on isCompact_Icc fun x _ => ?_
    by_cases m : x = 0
    · subst x
      exact ((continuousAt_snd (p := ((0 : ℝ), (0 : ℝ)))).eventually h).mono fun _ k _ => k
    have b : ContinuousAt g.y x := (g.spur.smoothAt _).continuous
    have c : ContinuousAt (fun q : ℝ × ℝ => g.y q.2 - q.1) (0, x) :=
      (b.comp (continuousAt_snd (p := ((0 : ℝ), x)))).sub continuousAt_fst
    filter_upwards [c.eventually (eventually_ne_nhds
      (sub_ne_zero.mpr ((g.spur.zero x).not.mpr m)))] with _ n e
    exact (n (sub_eq_zero.mpr e)).elim
  have dB : ∀ᶠ t in 𝓝 (0 : ℝ), g.z t ≠ 0 ∧ decide (g.z t < 0) = g.below := by
    have z : ContinuousAt g.z 0 := (g.smoothZ _ zero_span).continuous
    rcases g.height_ne_zero.lt_or_gt with n | n
    · filter_upwards [z.eventually (eventually_lt_nhds n)] with _ k
      exact ⟨k.ne, by rw [g.low n]; exact decide_eq_true k⟩
    filter_upwards [z.eventually (eventually_gt_nhds n)] with _ k
    exact ⟨k.ne', by rw [g.high n]; exact decide_eq_false k.not_gt⟩
  have t : Tendsto p.symm (𝓝 0) (𝓝 0) := by
    have k := p.symm.continuous.continuousAt (x := p 0) |>.tendsto
    rw [p.left, a] at k
    exact k
  refine ⟨p.symm, p.symm.strict, ?_⟩
  filter_upwards [j, t.eventually h.eventually_nhds, t.eventually dB,
    t.eventually (isOpen_Ioo.eventually_mem (show 0 ∈ strandInterval by constructor <;> norm_num))]
    with u j (k : g.y =ᶠ[𝓝 _] _) dB t
  exact ⟨t, k.eq_of_nhds.trans (p.right _),
    fun x m e => p.inj ((j x m e).symm.trans (e.trans (p.right _).symm)),
    by rw [k.deriv_eq]; exact p.speed _,dB.1,dB.2⟩

def targetHeight (r : ℝ) (k) := -(r*strandY k)

lemma shifted (r k t) : g.shiftY r k t = 0 ↔ g.y t = targetHeight r k :=
  eq_neg_iff_add_eq_zero.symm

structure Pair (r : ℝ) (t : Fin 2 → ℝ) : Prop where
  pos : 0 < r
  meet (k) : g.Meet (targetHeight r k) (t k)
  order : t 1 < t 0

lemma pairs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ t, g.Pair r t := by
  obtain ⟨l, m, e⟩ := g.exists_monotone_inverse
  have k : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, g.Meet (targetHeight r k) (l (targetHeight r k)) := by
    refine eventually_all.mpr fun k => ?_
    have u := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_const_nhds (x := strandY k))).neg
    rw [zero_mul, neg_zero] at u
    exact u.eventually e
  filter_upwards [eventually_mem_nhdsWithin, k.filter_mono nhdsWithin_le_nhds]
    with r i h
  exact ⟨_, i, h, m (neg_lt_neg (mul_lt_mul_of_pos_left (stripe_strict (by decide)) i))⟩

def crossingList (r : ℝ) : Option (Fin 2) → ℝ → ℝ × ℝ
  | none,_ => (0,0)
  | some k,t => (g.shiftY r k t,g.z t)

lemma diff_crossingList (r i) {x} (m : x ∈ axialInterval) :
    DifferentiableAt ℝ (g.crossingList r i) x := by
  cases i with
  | none => exact differentiableAt_const _
  | some k =>
    have a : DifferentiableAt ℝ g.y x :=
      mdifferentiableAt_iff_differentiableAt.mp (g.smoothY x m).diff
    have b : DifferentiableAt ℝ g.z x :=
      mdifferentiableAt_iff_differentiableAt.mp (g.smoothZ x m).diff
    exact (a.add_const _).prodMk b

def crossing (t : Fin 2 → ℝ) (k : Fin 2) : Crossing :=
  ⟨t k, k, g.below⟩

namespace Pair
variable {g} {t} (h : g.Pair r t)
  {x : ℝ} {i j : Option (Fin 2)}
include h

lemma zero (m : x ∈ axialInterval) (k) : g.shiftY r k x = 0 ↔ x = t k :=
  (g.shifted ..).trans ⟨(h.meet k).unique x m, fun e => e.symm ▸ (h.meet k).hit⟩

lemma strict (x) : StrictMono (fun k => g.shiftY r k x) :=
  fun _ _ l => by
    simp only [shiftY, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (stripe_strict l) h.pos

lemma crossing_eq (m : x ∈ axialInterval) (a : Tie (g.crossingList r) x i j) :
    ∃ k, x = t k ∧ (i = some k ∧ j = none ∨ i = none ∧ j = some k) := by
  cases i <;> cases j
  · exact (a.ne rfl).elim
  · exact ⟨_, (h.zero m _).mp a.eq.symm, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨_, (h.zero m _).mp a.eq, .inl ⟨rfl, rfl⟩⟩
  exact (a.ne (congrArg some ((h.strict x).injective a.eq))).elim

lemma inj (m : x ∈ axialInterval) : Injective (strandAt (g.crossingList r) x) := by
  intro i j e
  by_contra n
  obtain ⟨k,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.crossing_eq m ⟨n,congrArg Prod.fst e⟩
  · exact (h.meet k).height_ne_zero (congrArg Prod.snd e)
  exact (h.meet k).height_ne_zero (congrArg Prod.snd e.symm)

lemma realizes_crossing (k) : IsCrossing (g.crossingList r) (g.crossing t k) (some k) none := by
  have m := Ioo_subset_Icc_self (h.meet k).in_span
  have z := (h.zero m k).mpr rfl
  refine ⟨⟨by simp, z⟩, ?_, ?_, ?_, (h.meet k).sign_eq⟩
  · intro a b u
    obtain ⟨l, e, v⟩ := h.crossing_eq m u
    rwa [show k = l from (h.strict _).injective
      (z.trans ((h.zero m l).mpr e).symm)]
  · change deriv (fun _ : ℝ => (0 : ℝ)) (t k) < deriv (fun u => g.y u + _) (t k)
    simpa using (h.meet k).deriv_pos
  · have a : {i | (g.crossingList r i (t k)).1 < g.shiftY r k (t k)}
        = if k = 0 then ∅ else {some 0} := by
      ext i; cases i with
      | none => simp [crossingList,z]
      | some l =>
        simp only [mem_ofPred_eq, crossingList, (h.strict _).lt_iff_lt]
        fin_cases k <;> fin_cases l <;> simp
    change {i | (g.crossingList r i (t k)).1 < g.shiftY r k (t k)}.ncard = k
    rw [a]; fin_cases k <;> simp

lemma realizes_word {p w} (s : FramedLanes (g.offsetLanes p) r w) :
    CrossingData w (crossingOrder false g.below) := by
  refine ⟨_, g.crossingList r, [g.crossing t 1, g.crossing t 0], ?_, rfl⟩
  exact {
    differentiable := fun i _ m => g.diff_crossingList r i (Ioo_subset_Icc_self m)
    injective := fun _ m => h.inj (Ioo_subset_Icc_self m)
    separate := fun _ m => h.inj m
    continuousOn := fun i _ m => (g.diff_crossingList r i m).continuousAt.continuousWithinAt
    track := fun _ m _ => (s.lanes _ m _).trans ⟨by
      rintro (⟨k,rfl⟩ | ⟨_,_,rfl⟩)
      · exact ⟨some k, rfl⟩
      exact ⟨none, rfl⟩, by
      rintro ⟨_ | k,rfl⟩
      · exact .inr ⟨p, rfl, rfl⟩
      exact .inl ⟨k, rfl⟩⟩
    sorted := by simp [precedes,CrossingGraph.crossing,h.order]
    crossings := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> exact ⟨(h.meet _).in_span,_,_,h.realizes_crossing _⟩
    complete := by
      intro x m i j a
      obtain ⟨k, rfl, _⟩ := h.crossing_eq (Ioo_subset_Icc_self m) a
      refine ⟨g.crossing t k, ?_, rfl⟩
      fin_cases k <;> simp
  }

lemma verticalFraming {p w} (s : FramedLanes (g.offsetLanes p) r w) : PositiveVertical w := by
  intro x i k
  rcases lane s i k with e|⟨_,_,e⟩
  · rw [e]
    change 0 < (r⁻¹ • firstUnit) 0
    simpa [firstUnit, zip2_fst] using h.pos
  rw [e]; simp [firstUnit, zip2_fst]

end Pair
end CrossingGraph

variable {M : OpenManifold 3} [T2Space M.X] {o : Orientation.Field M} {c : Chart o}
  {m n : ColoredLink M} {g f : CrossingGraph} {p : Bool} {q q' : M.X → Skein.Euclidean 2}
    {K L : Set M.X}

lemma FramedCrossing.localEvaluation (h : FramedCrossing c m g p q K)
    (a : IsConnected (TangleCategory.support m.red)) :
    LocalEvaluation (some p) 1 c m q K (markedMatching (.capCupThrough false true))
      (writheShift (-g.writheShift p)) := by
  have b : RedStrandChart (g.offsetLanes p) 1 c m q K := by
    refine ⟨h.toTubularNeighborhood, h.blue.spectate, a, ?_, one_pos, fun t i => ?_⟩
    · intro t i v
      exact ⟨fun k => (h.red.at_point k.1).mp k.2, fun e => e.symm ▸ h.red.mem i⟩
    simp only [one_smul]
    exact h.color _ i
  exact b.cross g.below (g.pairs.mono fun _ ⟨_, u⟩ _ s => ⟨u.realizes_word s, u.verticalFraming s⟩)

lemma crossing (h : LocalReplacement c m n q q' K L)
    (l : FramedCrossing c m g p q K) (r : FramedCrossing c n f p q' L)
    (a : IsConnected (TangleCategory.support m.red)) (b : IsConnected (TangleCategory.support n.red)) :
    RelatedWrithe o m n := by
  refine ⟨g.writheShift p - f.writheShift p, ?_, ?_⟩
  · rw [mul_sub]
    exact WritheRelation.replaceInChart c h.out l.evaluation_shift r.evaluation_shift
  have fee : writheShift (-(g.writheShift p - f.writheShift p)) =
      writheShift (-g.writheShift p) - writheShift (-f.writheShift p) := by
    ext <;> simp [writheShift]
    abel
  rw [fee]
  exact h.evaluation_difference one_pos (l.localEvaluation a) (r.localEvaluation b)

theorem switch (X : Manifold.Collars.OrientedManifold 3) (m n : ColoredLink X.toOpenManifold)
    (s : Switch X.orientation m n)
    (a : IsConnected (TangleCategory.support m.red)) (b : IsConnected (TangleCategory.support n.red))
    (_ : IsConnected (TangleCategory.support m.blue)) : EquivalentFrame X.orientation m n := by
  obtain ⟨_, _, _, h, k⟩ := oriented s
  obtain ⟨_, _, _, _, _, _, _, z, v, t, i, j, l, r⟩ := h.exists_localReplacement k
  exact .retouch h.blue_eq v t i j (.relatedWrithe (crossing z l r (i.supp ▸ a) (j.supp ▸ b)))

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
