module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.LAG.Char

/-! # Lie quotients and windows -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open LAG

lemma Window.isLie (w : Window ι) : IsLie w.Room := by
  have (i : w.I) : IsLie (Box (w.x i)) := by
    let b := Module.finBasis ℂ (w.x i).val
    let e := Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv
    refine IsLie.of_injective e.toMonoidHom (Regular.continuous (k := ℂ) ?_) e.injective
    exact (regular_units_hom_iff (k := ℂ) e.toMonoidHom).mpr
      ((regular_toMatrix b).comp regular_id.units_val)
  infer_instance

namespace Display
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
variable (D : Display ι G)

lemma packLie (w : Window ι) : IsCompactLie (D.pack w).range := by
  have := w.isLie
  have : CompactSpace (D.pack w).range :=
    isCompact_iff_compactSpace.mp (isCompact_range (D.pack w).continuous)
  exact IsLie.isCompactLie _


lemma kernel_small [GeoAPI] {U : Set G} (o : IsOpen U) (m : 1 ∈ U) :
    ∃ w : Window ι, w.Good ∧ ∀ g, D.pack w g = 1 → g ∈ U := by
  by_contra! h
  let I := {w : Window ι // w.Good}
  obtain ⟨v,hv⟩ := nonempty_good (ι := ι)
  have : Nonempty I := ⟨⟨v,hv⟩⟩
  let S (i : I) := {g | D.pack i.val g = 1} ∩ Uᶜ
  have c (i) : IsClosed (S i) :=
    (isClosed_eq (D.pack _).continuous continuous_const).inter o.isClosed_compl
  have dir : Directed (· ⊇ ·) S := fun i j =>
    ⟨⟨_,i.prop.left j.val⟩,
      fun _ m => ⟨funext fun t => congrFun m.1 (Sum.inl t),m.2⟩,
      fun _ m => ⟨funext fun t => congrFun m.1 (Sum.inr t),m.2⟩⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir (fun i => h _ i.prop) (fun i => (c i).isCompact) c
  rw [Set.mem_iInter] at hg
  have e := D.separates g fun s =>
    congrFun (hg ⟨_,hv.left (single s)⟩).1 (Sum.inr ())
  subst g
  exact (hg ⟨v,hv⟩).2 m

lemma factor [GeoAPI] {L : Type*} [Group L] [TopologicalSpace L] [IsLie L]
    (q : G →ₜ* L) :
    ∃ w : Window ι, w.Good ∧ ∃ f : (D.pack w).range →ₜ* L,
      ∀ g, f ⟨D.pack w g,g,rfl⟩ = q g := by
  obtain ⟨U,u,t⟩ := IsLie.nss_zpow L
  obtain ⟨_,v,o,m⟩ := mem_nhds_iff.mp u
  obtain ⟨w,hw,h⟩ := D.kernel_small (o.preimage (map_continuous q))
    (Set.mem_preimage.mpr (by rwa [map_one]))
  let a := (D.pack w).toMonoidHom.rangeRestrict
  have c : Continuous a := (D.pack w).continuous.subtype_mk _
  have s : Function.Surjective a := by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩
  obtain ⟨r,b⟩ := s.hasRightInverse
  have le : a.ker ≤ q.toMonoidHom.ker := by
    intro g hg
    apply t; intro n
    rw [← map_zpow]
    have e : D.pack w g = 1 := congrArg Subtype.val hg
    exact v (h (g^n) (by rw [map_zpow,e,one_zpow]))
  let f := a.liftOfRightInverse r b ⟨q.toMonoidHom,le⟩
  have eq : f.comp a = q.toMonoidHom := a.liftOfRightInverse_comp r b _
  have cf : Continuous f := by
    apply (c.isClosedMap.isQuotientMap c s).continuous_iff.mpr
    change Continuous (f.comp a)
    rw [eq]; exact q.continuous
  exact ⟨w,hw,⟨f,cf⟩,DFunLike.congr_fun eq⟩
