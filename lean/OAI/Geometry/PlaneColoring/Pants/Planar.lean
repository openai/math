module

public import OAI.Geometry.PlaneColoring.Pants.Polar
import OAI.GeometricTopology.Continuum.Unicoherence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.TietzeExtension

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

open Bornology

/-! Planar enclosures in place of Jordan polygons.

An observer will be the frontier of a connected compact full (connected
complement) set in the plane. Its frontier is connected by unicoherence. We
also need that its half-angle cover about any interior point is connected;
pull back by the complex square and use unicoherence upstairs.
-/

variable {A K N : Set ℂ}

lemma hits_frontier (h : IsPreconnected A) (hi : (A ∩ K).Nonempty)
    (ho : (A ∩ Kᶜ).Nonempty) : (A ∩ frontier K).Nonempty := by
  rw [frontier_eq_closure_inter_closure]
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := ho
  exact isPreconnected_closed_iff.mp h _ _ isClosed_closure isClosed_closure
    (fun z _ => (em (z ∈ K)).imp (fun h => subset_closure h) (fun h => subset_closure h))
    ⟨x, hx, subset_closure hx'⟩ ⟨y, hy, subset_closure hy'⟩

private lemma preconnected_outside (p : ℂ) (r : ℝ) :
    IsPreconnected (closedBall p r)ᶜ := by
  let f := fun z : ℝ × UnitAddCircle => p + z.1 • unit z.2
  have e : (closedBall p r)ᶜ = f '' (Ioi r ×ˢ univ) := by
    ext x
    simp only [mem_compl_iff, mem_closedBall, not_le]
    constructor
    · intro hx
      exact ⟨(dist x p, polar p x), ⟨hx, trivial⟩, by simp only [f, unit_polar]; abel⟩
    · rintro ⟨⟨a,u⟩, ⟨ha,-⟩, rfl⟩
      subst f
      simpa [dist_eq_norm, norm_smul] using lt_of_lt_of_le ha (le_abs_self a)
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by unfold f; fun_prop)

private lemma avoid_of_avoid_frontier (h : IsPreconnected A) (hf : A ⊆ (frontier K)ᶜ)
    (hf' : (A ∩ Kᶜ).Nonempty) : A ⊆ Kᶜ := by
  intro x hx hx'
  obtain ⟨y,hy,hy'⟩ := hits_frontier h ⟨x,hx,hx'⟩ hf'
  exact hf hy hy'

lemma disk_of_frontier (hk : IsCompact K) {p : ℂ} {r : ℝ}
    (hf : frontier K ⊆ closedBall p r) : K ⊆ closedBall p r :=
  compl_subset_compl.mp (avoid_of_avoid_frontier (preconnected_outside p r)
    (compl_subset_compl.mpr hf) (by
      rw [← compl_union]
      exact nonempty_compl.mpr ((isCompact_closedBall ..).union hk).ne_univ))

structure Enclosure (K : Set ℂ) : Prop where
  compact : IsCompact K
  pre : IsPreconnected K
  full : IsPreconnected Kᶜ

namespace Enclosure

lemma compact_frontier (h : Enclosure K) : IsCompact (frontier K) :=
  h.compact.of_isClosed_subset isClosed_frontier h.compact.isClosed.frontier_subset

lemma connected_frontier (h : Enclosure K) (hne : K.Nonempty) :
    IsConnected (frontier K) :=
  ⟨nonempty_frontier_iff.mpr ⟨hne,h.compact.ne_univ⟩,
    full_boundary h.compact.isClosed h.pre h.full⟩

/-- An "outermost contour" construction: take the fill (complement of
the unbounded component of the exterior) and then the component of `p`. -/
lemma exists_outer (hn : IsCompact N) (p : ℂ) :
    ∃ K, Enclosure K ∧ frontier K ⊆ frontier N ∧
      ∀ A, IsCompact A → IsPreconnected A → p ∈ A → frontier A ⊆ interior N →
        A ⊆ interior K := by
  obtain ⟨r,hr⟩ := hn.isBounded.subset_closedBall 0
  obtain ⟨x,hx⟩ := nonempty_compl.mpr (isCompact_closedBall (0 : ℂ) r).ne_univ
  let U := connectedComponentIn Nᶜ x
  have hu : IsOpen U := hn.isClosed.isOpen_compl.connectedComponentIn
  have hp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hk : IsCompact Uᶜ := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
    hu.isClosed_compl (fun y hy => by
      by_contra hy'
      exact hy ((preconnected_outside _ _).subset_connectedComponentIn
        hx (compl_subset_compl.mpr hr) hy'))
  let K := connectedComponentIn Uᶜ p
  obtain ⟨hfull,hf,-⟩ := full_component hu hp p
  have hfu : frontier U ⊆ frontier N :=
    component_frontier.trans (frontier_compl _).subset
  refine ⟨K, ⟨component_compact hk, isPreconnected_connectedComponentIn, hfull⟩,
    hf.trans hfu, ?_⟩
  intro A ha hc hpa hfa
  -- the exterior (including its frontier) cannot hit A
  have haven : closure U ⊆ (interior N)ᶜ :=
    closure_minimal ((connectedComponentIn_subset ..).trans
      (compl_subset_compl.mpr interior_subset)) isOpen_interior.isClosed_compl
  have outside : closure U ⊆ Aᶜ := by
    refine avoid_of_avoid_frontier hp.closure (haven.trans (compl_subset_compl.mpr hfa)) ?_
    obtain ⟨y,hy⟩ := nonempty_compl.mpr (hk.union ha).ne_univ
    exact ⟨y, subset_closure (by_contra fun h => hy (.inl h)), fun h => hy (.inr h)⟩
  have hsub : A ⊆ K := hc.subset_connectedComponentIn hpa
    (fun _ ha hu => outside (subset_closure hu) ha)
  intro y hy
  by_contra h
  have hf' : y ∈ frontier K := ⟨subset_closure (hsub hy), h⟩
  exact outside (hf hf').1 hy

/-- Preimage connectedness if just one fiber can be joined upstairs. -/
private lemma open_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (ho : IsOpenMap q) (hc : IsClosedMap q)
    {S : Set Y} (hs : IsPreconnected S) {y} (hy : y ∈ S)
    {T : Set X} (ht : IsPreconnected T) (hf : q ⁻¹' {y} ⊆ T) (hts : T ⊆ q ⁻¹' S) :
    IsPreconnected (q ⁻¹' S) := by
  -- Under a disconnection, each of the two parts projects onto S.
  have hit (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
      (cov : q ⁻¹' S ⊆ U ∪ V) (sep : ¬ (q ⁻¹' S ∩ (U ∩ V)).Nonempty)
      (hne : (q ⁻¹' S ∩ U).Nonempty) : y ∈ q '' U := by
    have cov' : S ⊆ q '' U ∪ (q '' Vᶜ)ᶜ := by
      intro z hz
      by_cases h : z ∈ q '' Vᶜ
      · obtain ⟨x,hx,rfl⟩ := h
        exact .inl ⟨_, (cov hz).resolve_right hx, rfl⟩
      · exact .inr h
    obtain ⟨x,hx,hxu⟩ := hne
    by_contra hn
    obtain ⟨z,hz,⟨t,htu,rfl⟩,hne⟩ := hs _ _ (ho _ hu)
      (hc _ hv.isClosed_compl).isOpen_compl cov'
      ⟨_, hx, _, hxu, rfl⟩ ⟨_, hy, (cov' hy).resolve_left hn⟩
    exact hne ⟨_, fun htv => sep ⟨t,hz,htu,htv⟩, rfl⟩
  intro U V hu hv cov hsu hsv
  by_contra sep
  obtain ⟨x,hx,hxy⟩ := hit _ _ hu hv cov sep hsu
  rw [union_comm] at cov
  obtain ⟨z,hz,hzy⟩ := hit _ _ hv hu cov (by rwa [inter_comm V]) hsv
  rw [union_comm] at cov
  obtain ⟨w,hw,hwu,hwv⟩ := ht _ _ hu hv (hts.trans cov)
    ⟨x, hf hxy, hx⟩ ⟨z, hf hzy, hz⟩
  exact sep ⟨_, hts hw, hwu, hwv⟩

private def q (p z : ℂ) := p + z^2

variable {p : ℂ}

private lemma qcont : Continuous (q p) := by unfold q; fun_prop
private lemma qclosed : IsClosedMap (q p) :=
  (Homeomorph.addLeft p).isClosedMap.comp (isClosedMap_pow ℂ 2)

private lemma dq (p z) : dist (q p z) p = ‖z‖^2 := by
  simp [q, dist_eq_norm]

private lemma root {x : ℂ} {u : UnitAddCircle} (h : u+u = polar p x) :
    q p (Real.sqrt (dist x p) • unit u) = x := by
  rw [q, smul_pow, Real.sq_sqrt dist_nonneg, sq, ← unit_add, h, unit_polar]
  abel

private lemma qsurj : Function.Surjective (q p) := by
  intro x
  let a := (x-p).arg / (2 * Real.pi)
  exact ⟨_, root (u := (a / 2 : ℝ)) (by rw [← AddCircle.coe_add, add_halves]; rfl)⟩

private lemma qopen : IsOpenMap (q p) := by
  intro U hu
  have e : (q p) ⁻¹' (q p '' U) = U ∪ (fun z => -z) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,h⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel h) with rfl|rfl
      · exact .inl hw
      · exact .inr hw
    · rintro (h|h)
      · exact ⟨z, h, rfl⟩
      · exact ⟨-z, h, by simp [q]⟩
  rw [(qclosed.isQuotientMap qcont qsurj).isOpen_preimage.symm, e]
  exact hu.union (hu.preimage continuous_neg)

private lemma qfrontier (h : Enclosure K) (hp : p ∈ K) :
    IsConnected (q p ⁻¹' frontier K) := by
  refine ⟨(h.connected_frontier ⟨_,hp⟩).nonempty.preimage qsurj, ?_⟩
  rw [qopen.preimage_frontier_eq_frontier_preimage qcont]
  apply full_boundary (h.compact.isClosed.preimage qcont)
  · -- use the branch point
    apply open_closed qopen qclosed h.pre hp (T := {0}) isPreconnected_singleton
    · intro x hx
      simpa [q] using hx
    · rintro _ rfl
      simpa [q] using hp
  · -- use a fiber in the far exterior
    obtain ⟨r,hr⟩ := h.compact.isBounded.subset_closedBall p
    have hr' : 0 ≤ r := by simpa using hr hp
    obtain ⟨y,hy⟩ := nonempty_compl.mpr (isCompact_closedBall p r).ne_univ
    let T := (closedBall (0:ℂ) (Real.sqrt r))ᶜ
    have e : q p ⁻¹' (closedBall p r)ᶜ = T := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_closedBall, dq, T, dist_zero_right]
      rw [Real.le_sqrt (norm_nonneg _) hr']
    have hsub := compl_subset_compl.mpr hr
    rw [← preimage_compl]
    refine open_closed qopen qclosed h.full (hsub hy) (T := T)
      (preconnected_outside _ _) ?_ ?_
    · rw [← e]
      exact preimage_mono (singleton_subset_iff.mpr hy)
    · rw [← e]
      exact preimage_mono hsub

lemma half (h : Enclosure K) (hp : p ∈ interior K) :
    IsConnected (halfCover (polar p) (frontier K)) := by
  let S := q p ⁻¹' frontier K
  have hs : IsConnected S := h.qfrontier (interior_subset hp)
  have hn {x} (hx : x ∈ frontier K) : x ≠ p := by
    rintro rfl
    exact hx.2 hp
  have hn' {z} (hz : z ∈ S) : z ≠ 0 := by
    rintro rfl
    exact hn hz (by simp [q])
  let f z := (q p z, turn z)
  have hc : ContinuousOn f S := qcont.continuousOn.prodMk
    (fun _ hz => (continuousAt_turn (hn' hz)).continuousWithinAt)
  have e : halfCover (polar p) (frontier K) = f '' S := by
    apply Subset.antisymm
    · rintro ⟨x,u⟩ ⟨hx,hu⟩
      let z := Real.sqrt (dist x p) • unit u
      have he : q p z = x := root hu
      have hz : z ∈ S := show q p z ∈ _ by rwa [he]
      refine ⟨z, hz, Prod.ext he (turn_eq (hn' hz) ?_)⟩
      simp only [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        norm_unit, mul_one]
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨hz, (turn_eq (sub_ne_zero.mpr (hn hz)) ?_).symm⟩
      change ‖q p z - p‖ • unit (turn z + turn z) = _
      rw [← dist_eq_norm, dq, unit_add, ← sq, ← smul_pow, unit_turn, q]
      abel
  rw [e]
  exact hs.image f hc

end Enclosure

/-- A polar-angle lift extends to some open neighborhood of a closed set. -/
lemma RealLift.polar_nhds {p : ℂ} (h : RealLift (polar p) K) (hk : IsClosed K) (hp : p ∉ K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ RealLift (polar p) U := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, eb⟩ := ContinuousMap.exists_restrict_eq hk
    (⟨_, continuousOn_iff_continuous_domRestrict.mp ha⟩ : C(↥K, ℝ))
  let g x : UnitAddCircle := b x
  have hg : Continuous g := (AddCircle.continuous_mk' 1).comp b.continuous
  let S := ({p} : Set ℂ)ᶜ
  let f x := polar p x - g x
  let U := S ∩ (fun x => (unit (f x)).re) ⁻¹' Ioi 0
  have hf : ContinuousOn f S :=
    (continuousOn_polar (by simp [S])).sub hg.continuousOn
  have hopen : IsOpen U := (Complex.continuous_re.comp_continuousOn
    (continuous_unit.comp_continuousOn hf)).isOpen_inter_preimage
      isClosed_singleton.isOpen_compl isOpen_Ioi
  have lift : RealLift f U :=
    realLift_of_pos (hf.mono inter_subset_left) (fun _ hx => hx.2)
  refine ⟨U, hopen, ?_, lift.diff_iff.mp ⟨_, b.continuous.continuousOn, fun _ _ => rfl⟩⟩
  intro x hx
  have bx : b x = a x := congrArg (fun c : C(↥K, ℝ) => c ⟨x,hx⟩) eb
  have e : f x = 0 := by simp [f,g,bx,ea x hx]
  exact ⟨by rintro rfl; exact hp hx, show 0 < (unit (f x)).re by simp [e,unit_zero]⟩

lemma realLift_polar_disk {p x : ℂ} {r : ℝ} (h : r < dist x p) :
    RealLift (polar p) (closedBall x r) := by
  have hp : p ∉ closedBall x r := by rwa [mem_closedBall, not_le, dist_comm]
  have lift : RealLift (fun y => polar p y - polar p x) (closedBall x r) := by
    apply realLift_of_pos ((continuousOn_polar hp).sub continuousOn_const)
    intro y hy
    have hxy := (mem_closedBall.mp hy).trans_lt h
    have e := norm_sub_units (polar p y) (polar p x) (r := dist y p) (s := dist x p)
    rw [unit_polar, unit_polar, ← dist_eq_norm, dist_sub_right] at e
    change 0 < (unit (polar p y - polar p x)).re
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * dist y p * dist x p by positivity) hn,
      pow_lt_pow_left₀ hxy dist_nonneg (by decide : 2 ≠ (0:ℕ)),
      sq_nonneg (dist y p)]
  exact lift.diff_iff.mp (realLift_const _ _)

end OAI.Geometry.PlaneColoring.Pants
