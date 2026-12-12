module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Graph subgroup open mapping -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open Filter _root_.Topology Set

variable {A D : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [CompactSpace A] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [SigmaCompactSpace D]

theorem graph_open (G : Subgroup (A × D)) (closed : IsClosed (G : Set (A × D)))
    (uniq : ∀ d, (1,d) ∈ G → d = 1)
    {I : Type*} [Countable I] (label : A → I)
    (lift : ∀ a b, label a = label b → ∃ d, (a⁻¹*b,d) ∈ G) :
    ∃ U : Subgroup A, IsOpen (U : Set A) ∧
      ∃ r : U →* D, Continuous r ∧ ∀ a d, (a,d) ∈ G → ∃ h : a ∈ U, r ⟨a,h⟩ = d := by
  let p := (MonoidHom.fst A D).comp G.subtype
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have : SigmaCompactSpace G := closed.sigmaCompactSpace
  choose f hf using fun i : range label => i.property
  let K (i : (range label) × ℕ) :=
    p '' compactCovering G i.2
  let S (i : (range label) × ℕ) := (fun b => (f i.1)⁻¹ * b) ⁻¹' (K i)
  have cs (i) : IsClosed (S i) :=
    ((isCompact_compactCovering G i.2).image cp).isClosed.preimage (by fun_prop)
  have cover : ⋃ i, S i = univ := by
    refine eq_univ_iff_forall.mpr fun b => ?_
    let j : range label := ⟨_, mem_range_self b⟩
    obtain ⟨d,hd⟩ := lift _ b (hf j)
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨_,hd⟩ : G)
    exact mem_iUnion.mpr ⟨(j,n),_,hn,rfl⟩
  obtain ⟨i,b,hb⟩ := nonempty_interior_of_iUnion_of_closed cs cover
  let U := p.range
  have mem {c} (hc : c ∈ S i) : (f i.1)⁻¹ * c ∈ U := by
    obtain ⟨x,-,hx⟩ := hc
    exact ⟨x,hx⟩
  have op : IsOpen (U : Set A) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    have : ∀ᶠ x in 𝓝 a, b * a⁻¹ * x ∈ S i :=
      (show Continuous (fun x => b * a⁻¹ * x) by fun_prop).continuousAt
        (x := a) (by simpa using mem_interior_iff_mem_nhds.mp hb)
    filter_upwards [this] with x hx
    have e := U.mul_mem ha
      (U.mul_mem (U.inv_mem (mem (interior_subset hb))) (mem hx))
    simpa [mul_assoc] using e
  have : BaireSpace p.range := op.baireSpace
  have inj : Function.Injective p.rangeRestrict := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a,d⟩,hg⟩ e
    obtain rfl : a = 1 := congrArg Subtype.val e
    obtain rfl := uniq d hg
    rfl
  have cr : Continuous p.rangeRestrict := cp.subtype_mk _
  have qp := (p.rangeRestrict.isOpenMap_of_sigmaCompact p.rangeRestrict_surjective cr)
    |>.isQuotientMap cr p.rangeRestrict_surjective
  let e := MulEquiv.ofBijective p.rangeRestrict ⟨inj,p.rangeRestrict_surjective⟩
  have ci : Continuous e.symm :=
    qp.continuous_iff.mpr <| continuous_id.congr fun g => (e.symm_apply_apply g).symm
  refine ⟨_,op,(MonoidHom.snd A D).comp (G.subtype.comp e.symm.toMonoidHom),
    continuous_snd.comp (continuous_subtype_val.comp ci), fun a d hg => ?_⟩
  exact ⟨⟨⟨_,hg⟩,rfl⟩, congrArg (fun g => g.val.2)
    (e.symm_apply_apply ⟨_,hg⟩)⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
