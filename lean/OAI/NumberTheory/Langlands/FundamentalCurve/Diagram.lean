module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense

/-!
# The diagram of all small levels

Paper 2 `fc:lev:straight`, allowing sparse omissions. We index by the large
type of *all* such levels (small groups). Skew transitions, when they exist,
are unique and surjective. Directedness and the existence of a central time
section are treated separately.

`MotionCone` is an explicit criterion for a small group giving the inverse limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Function TimeGroup

variable {R : Arith}
local notation "Line" => Multiplicative ℝ

/-- A level with all typeclasses bundled. -/
structure LevelObject (P : PrimePlaces R) where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [lie : IsCompactLie G]
  m : PrimeMotion P G
  level : m.IsLevel

variable {P : PrimePlaces R}

namespace LevelObject

attribute [instance] group top meas borel lie

abbrev Z (i : LevelObject P) := TimeGroup i.G

/-- Regard a level as an object in the diagram. -/
@[instance_reducible] def of
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (m : PrimeMotion P G)
    (h : m.IsLevel) : LevelObject P where
  G := G
  m := m
  level := h

instance : Preorder (LevelObject P) where
  le i j := ∃ f, j.m.Transition i.m f
  le_refl i := ⟨_, .id _⟩
  le_trans := by rintro i j k ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.comp h'⟩

variable {i j k : LevelObject P}

theorem le_iff : i ≤ j ↔ ∃ f, j.m.Transition i.m f := Iff.rfl

/-- The unique skew transition. -/
def arrow (h : i ≤ j) : j.Z →ₜ* i.Z :=
  (le_iff.mp h).choose

theorem transition_arrow (h : i ≤ j) : j.m.Transition i.m (arrow h) :=
  (le_iff.mp h).choose_spec

theorem time_arrow (h : i ≤ j) : TimePreserving (arrow h) :=
  (transition_arrow h).toTimePreserving

theorem arrow_surjective (h : i ≤ j) : Surjective (arrow h) :=
  i.level.transition_surjective (transition_arrow h)

theorem arrow_eq (h : i ≤ j) {f} (hf : j.m.Transition i.m f) : arrow h = f :=
  j.level.transition_unique (transition_arrow h) hf

@[simp] theorem arrow_refl (h : i ≤ i) : arrow h = .id _ :=
  arrow_eq h (.id _)

theorem arrow_trans (h : i ≤ j) (h' : j ≤ k) :
    arrow (h.trans h') = (arrow h).comp (arrow h') :=
  arrow_eq _ ((transition_arrow h).comp (transition_arrow h'))

end LevelObject

open LevelObject

/-- A central time section. -/
structure CentralSection (P : PrimePlaces R) where
  app (i : LevelObject P) : Line →ₜ* i.Z
  time (i) (t) : (app i t).1 = t
  central (i) (t) (z) : Commute (app i t) z
  compat {i j} (h : i ≤ j) (t) : arrow h (app j t) = app i t

class CentralSectionAPI : Prop where
  exists_section {R : Arith} (P : PrimePlaces R)
      [IsDirectedOrder (LevelObject P)] [Nonempty (LevelObject P)] :
    Nonempty (CentralSection P)

/-- A separating cone of surjective projections. -/
structure MotionCone (P : PrimePlaces R) (K : Type*) [Group K] [TopologicalSpace K] where
  proj (i : LevelObject P) : TimeGroup K →ₜ* i.Z
  time (i) : TimePreserving (proj i)
  surjective (i) : Surjective (proj i)
  compat {i j} (h : i ≤ j) : (arrow h).comp (proj j) = proj i
  ext {x y} : (∀ i, proj i x = proj i y) → x = y

namespace MotionCone

variable {K : Type*} [Group K] [TopologicalSpace K] (C : MotionCone P K)
    {i j : LevelObject P}

theorem transition {f} (hf : j.m.Transition i.m f) : f.comp (C.proj j) = C.proj i := by
  have h : i ≤ j := ⟨_, hf⟩
  rw [← arrow_eq h hf, C.compat h]

variable [IsDirectedOrder (LevelObject P)]

theorem transition_iff {f : j.Z →ₜ* i.Z} :
    j.m.Transition i.m f ↔ f.comp (C.proj j) = C.proj i := by
  refine ⟨C.transition, fun hf => ?_⟩
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have e : f.comp (arrow hjk) = arrow hik := by
    apply DFunLike.ext
    intro z
    obtain ⟨z, rfl⟩ := C.surjective k z
    change f (((arrow hjk).comp (C.proj k)) z) = ((arrow hik).comp (C.proj k)) z
    rw [C.compat, C.compat]
    exact DFunLike.congr_fun hf z
  exact (transition_arrow hjk).cancel (arrow_surjective hjk) (e.symm ▸ transition_arrow hik)

variable [Nonempty (LevelObject P)] [CompactSpace K]
open Topology

omit [IsDirectedOrder (LevelObject P)] in
theorem embedding : IsClosedEmbedding (fun z i => C.proj i z) := by
  let f := fun z i => C.proj i z
  have hc : Continuous f := continuous_pi fun i => map_continuous (C.proj i)
  have hp : IsProperMap f := by
    let i : LevelObject P := Classical.ofNonempty
    exact isProperMap_of_comp_of_t2 hc (continuous_apply i) (C.time i).isProperMap
  have hi : Injective f := fun _ _ h => C.ext (congrFun h)
  exact .of_continuous_injective_isClosedMap hc hi hp.isClosedMap

/-- Every compatible family lifts uniquely. -/
theorem lift (x : ∀ i : LevelObject P, i.Z)
    (h : ∀ ⦃i j⦄ (h : i ≤ j), arrow h (x j) = x i) :
    ∃! z, ∀ i, C.proj i z = x i := by
  let S (i) := (C.proj i) ⁻¹' {x i}
  have hm : Antitone S := by
    intro i j hij z hz
    change C.proj i z = _
    rw [← C.compat hij]
    exact (congrArg _ (show C.proj j z = _ from hz)).trans (h hij)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hm.directed_ge (fun i => C.surjective i (x i))
    (fun i => (C.time i).isProperMap.isCompact_preimage isCompact_singleton)
    (fun i => isClosed_singleton.preimage (map_continuous _))
  have hz' (i) : C.proj i z = x i := Set.mem_iInter.mp hz i
  exact ⟨z, hz', fun w hw => C.ext fun i => (hw i).trans (hz' i).symm⟩

theorem small_kernel {U : Set (TimeGroup K)} (h : U ∈ 𝓝 1) :
    ∃ i, ((C.proj i).toMonoidHom.ker : Set _) ⊆ U := by
  obtain ⟨V, hVU, ho, h1⟩ := mem_nhds_iff.mp h
  let S i := ((C.proj i) ⁻¹' {1}) ∩ Vᶜ
  suffices ∃ i, ¬ (S i).Nonempty from by
    obtain ⟨i, hi⟩ := this
    refine ⟨i, fun z hz => hVU ?_⟩
    exact not_not.mp fun hn => hi ⟨z, hz, hn⟩
  by_contra! hn
  have hm : Antitone S := by
    intro i j hij z hz
    refine ⟨?_, hz.2⟩
    change C.proj i z = 1
    rw [← C.compat hij]
    exact (congrArg (arrow hij) (show C.proj j z = _ from hz.1)).trans (map_one _)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hm.directed_ge hn
    (fun i => ((C.time i).isProperMap.isCompact_preimage isCompact_singleton).inter_right
      ho.isClosed_compl)
    (fun i => (isClosed_singleton.preimage (map_continuous _)).inter ho.isClosed_compl)
  rw [Set.mem_iInter] at hz
  have e : z = 1 := C.ext fun i =>
    (show C.proj i z = 1 from (hz i).1).trans (map_one _).symm
  exact (hz Classical.ofNonempty).2 (e.symm ▸ h1)

/-- A proposed projection onto a Lie level group factors through a level.
(This is just the no-small-subgroups argument; realizing by a motion needs
the skew quotient theorem.) -/
theorem factor {G : Type*} [Group G] [TopologicalSpace G] [IsLie G]
    (f : TimeGroup K →ₜ* TimeGroup G) (hf : TimePreserving f) :
    ∃ i, ∃ g : (i : LevelObject P).Z →ₜ* TimeGroup G,
      TimePreserving g ∧ g.comp (C.proj i) = f := by
  obtain ⟨U, ho, h⟩ := IsLie.nss_zpow G
  obtain ⟨i, hi⟩ := C.small_kernel
    (show (fun z => (f z).2) ⁻¹' U ∈ 𝓝 1 from
      (map_continuous f).snd.continuousAt.preimage_mem_nhds (by simpa))
  refine ⟨i, ((C.time i).factor_iff (C.surjective i) hf).mpr ?_⟩
  intro k hk
  have hz := ((C.time i).apply_eq_one (1, k)).mpr ⟨rfl, hk⟩
  change (compactPart f) k = 1
  apply h
  intro n
  have hm : (f ((1, k) ^ n)).2 ∈ U :=
    hi (show C.proj i ((1, k) ^ n) = 1 by rw [map_zpow, hz, one_zpow])
  rwa [map_zpow, hf.compact] at hm

end MotionCone
end OAI.NumberTheory.Langlands.FundamentalCurve
