module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CountableSubgroups

/-!
# Subgroup leaves: the orbits partition the grove locally
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped RealApproximation Matrix.Norms.Operator

namespace PointedDomain

variable (m : PointedDomain) (S : m.P.QSub)

/-- Locus through S. -/
def grove := {x : m.dom | (m.h x).mumfordTate ≤ S}

/-- Component-moving subgroup in S. -/
abbrev breeze := warm (m.D.plus ⊓ S.inside)

lemma breeze_le : m.breeze S ≤ m.actionGroup := warm_mono inf_le_left

lemma breeze_moves : m.breeze S ≤ m.moves := (m.breeze_le S).trans m.warm_moves

/-- The orbit is of interest at points of the grove. -/
abbrev leaf := trail (m.breeze S)

lemma mem_grove (x : m.dom) : x ∈ m.grove S ↔ ∀ t, m.h x t ∈ S.inside :=
  (m.h x).pigment_le S

lemma closed_grove : IsClosed (m.grove S) := by
  have e : m.grove S =
      ⋂ t, (fun x : m.dom => (m.h x t).val) ⁻¹' (S.sub : Set (GL m.P.n ℂ)) :=
    ext fun x => by rw [mem_grove,mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter (fun t => S.closed.isClosed_euclidean.preimage
    (continuous_subtype_val.comp ((m.D.continuous_h t).comp continuous_subtype_val)))

lemma leaf_subset {x} (hx : x ∈ m.grove S) : m.leaf S x ⊆ m.grove S := by
  rintro y ⟨g,hg,rfl⟩
  rw [m.mem_grove] at hx ⊢
  intro t
  rw [h_act (m.breeze_moves S hg)]
  have h := (warm_le _ hg).2
  exact mul_mem (mul_mem h (hx t)) (inv_mem h)

lemma breeze_mono : Monotone m.breeze :=
  fun _ _ h => warm_mono (inf_le_inf le_rfl h)

lemma leaf_mono {S T : m.P.QSub} (h : S ≤ T) (x) :
    m.leaf S x ⊆ m.leaf T x := trail_mono (m.breeze_mono h) _

lemma leaf_eq {x y} (hy : y ∈ m.leaf S x) :
    m.leaf S y = m.leaf S x := trail_eq (m.breeze_moves S) hy

/-- Near x the real axis slice restricts to the grove. -/
lemma stride_leaf {x} (hx : x ∈ m.grove S) :
    ∀ᶠ y in 𝓝 x, y ∈ m.grove S → stride x y ∈ m.breeze S := by
  have w := m.D.steam.inf S.steam

  have k (y) (hy : y ∈ m.grove S) : m.h y score ∈ m.D.plus ⊓ S.inside :=
    ⟨m.D.score_mem _,(m.mem_grove S _).mp hy _⟩
  obtain ⟨a⟩ := (m.h x).axis_sew w (k x hx) (m.D.types _)
  have r := (m.D.armature x.val).restrict a ((m.h x).motion_mono inf_le_left)
    ((m.h x).calm_mono inf_le_left)
  have t := (((m.D.continuous_h score).comp continuous_subtype_val).tendsto x).mul
    (tendsto_const_nhds (x := (m.h x score)⁻¹))
  change Tendsto _ _ (𝓝 (m.h x score * _)) at t
  rw [mul_inv_cancel] at t
  filter_upwards [t.eventually r] with y e hy
  exact w.heated.ex (e (mul_mem (k y hy) (inv_mem (k x hx)))).1.1

lemma near_leaf {x} (hx : x ∈ m.grove S) :
    ∀ᶠ y in 𝓝 x, y ∈ m.grove S → y ∈ m.leaf S x := by
  filter_upwards [stride_act x,m.stride_leaf S hx] with y he hm hy
  exact ⟨_,hm hy,he⟩

lemma stride_leaf' (x) :
    ∀ᶠ y in 𝓝 x, y ∈ m.grove S → x ∈ m.grove S ∧ stride x y ∈ m.breeze S := by
  by_cases hx : x ∈ m.grove S
  · exact (m.stride_leaf S hx).mono fun _ e h => ⟨hx,e h⟩
  · filter_upwards [(m.closed_grove S).isOpen_compl.mem_nhds hx] with y hy h
    exact (hy h).elim

lemma countable_leaf : (⋃ S, m.leaf S '' m.grove S).Countable := by
  have := m.P.countable_sub
  have := m.second
  apply countable_iUnion
  intro T
  obtain ⟨U,b,d⟩ := TopologicalSpace.exists_countable_dense (m.grove T)
  refine (b.image (fun x : m.grove T => m.leaf T x)).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  have e := (continuous_subtype_val.tendsto (⟨x,hx⟩ : m.grove T)).eventually (m.near_leaf T hx)
  obtain ⟨y,hy,hU⟩ := mem_closure_iff_nhds.mp (d ⟨x,hx⟩) _ e
  exact ⟨y,hU,m.leaf_eq T (hy y.property)⟩
