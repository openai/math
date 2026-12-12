module

import Mathlib.RingTheory.Algebraic.Cardinality
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZBasic
public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
public import OAI.AlgebraicGeometry.ZilberPink.AG.SchemeCountable
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Support on a model

`qsupp x` is the point of the qmodel underlying x.
Here we show the fibers are Galois orbits.

The proof of `exists_qconj` is modified from support_conjugate of
OAI.NumberTheory.Transcendence.IteratedPeriods.Logs.Generic;
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]

def qsupp (x : X) : (qmodel X).X := (qpoints X x).val.support

lemma qsupp_eq (x : X) : qsupp x = (qcart X).hom (supp x) := rfl

@[simp] lemma qsupp_qconj (σ : QGal) (x : X) : qsupp (qconj σ x) = qsupp x := by
  rw [qsupp, qpoints_qconj, Scheme.pt.support_map, qsupp]

lemma QMorph.qsupp {f : X → Y} (hf : QMorph f) (x : X) :
    qsupp (f x) = hf.arrow.hom (qsupp x) := by
  rw [AG.qsupp, ← hf.arrow_qpoints]
  rfl

lemma countable_qbar : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
  ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))

attribute [local instance] countable_qbar

open TopologicalSpace

instance : SecondCountableTopology (qmodel X).X := second_scheme (qmodel X).π

instance : Countable (qmodel X).X := countable_noetherian _

open Cardinal

private noncomputable def residue (a : X) (z : (qmodel X).X) (e : qsupp a = z) :
    letI := ((qmodel X).π.pt ((qmodel X).X.ptRes z)).toRingHom.toAlgebra
    (qmodel X).X.residueField z →ₐ[qbar] ℂ :=
  letI := ((qmodel X).π.pt ((qmodel X).X.ptRes z)).toRingHom.toAlgebra
  { (qpoints X a).val.evalRes' z e with
    commutes' := by
      subst z
      have h := Scheme.pt.evalRes_comp_pt_ptRes (qmodel X).π (qpoints X a).val
      rw [(qpoints X a).property, Sp.toRingHom_pt] at h
      exact RingHom.congr_fun h }

lemma exists_qconj {a b : X} (h : qsupp a = qsupp b) :
    ∃ σ, qconj σ a = b := by
  let z := qsupp b
  let := ((qmodel X).π.pt ((qmodel X).X.ptRes z)).toRingHom.toAlgebra
  have small : Algebra.trdeg qbar ((qmodel X).X.residueField z) < ℵ₀ := by
    have h' := (qmodel X).π.height_lt_top z
    rw [(qmodel X).π.height_eq_trdeg] at h'
    exact toENat_ne_top.mp h'.ne
  let f := residue a z h
  let g := residue b z rfl
  obtain ⟨σ, hs⟩ := Fields.exists_extend (g.comp f.equivFieldRange.symm.toAlgHom)
    (.inl (f.equivFieldRange.trdeg_eq.symm.trans_lt small))
  have e : σ.toAlgHom.toRingHom.comp f.toRingHom = g.toRingHom :=
    RingHom.ext fun w => (hs (f.equivFieldRange w)).trans
      (congrArg g (f.equivFieldRange.symm_apply_apply w))
  have ha : ((qmodel X).X.ptRes z).map f.toRingHom = (qpoints X a).val :=
    (qpoints X a).val.ptRes_map_evalRes' z h
  refine ⟨σ, (qpoints X).injective (Subtype.ext ?_)⟩
  rw [qpoints_qconj, ← ha, Scheme.pt.map_map, e]
  exact (qpoints X b).val.ptRes_map_evalRes

def qsch (s : Set X) : Set (qmodel X).X := qsupp '' s

lemma Defined.mem_qsch {s : Set X} (h : Defined s) {x : X} :
    qsupp x ∈ qsch s ↔ x ∈ s := by
  refine ⟨?_, fun hx => ⟨_,hx,rfl⟩⟩
  rintro ⟨y, hy, e⟩
  obtain ⟨σ,rfl⟩ := exists_qconj e
  exact h σ hy

lemma Defined.preimage_qsch {s : Set X} (h : Defined s) : qsupp ⁻¹' qsch s = s :=
  Set.ext (fun _ => h.mem_qsch)

lemma defined_preimage_qsupp (s : Set (qmodel X).X) : Defined (qsupp ⁻¹' s) :=
  fun σ x hx => by rwa [mem_preimage, qsupp_qconj]

lemma QPt.qsupp_eq {x : X} (hx : QPt x) {y : X} (h : qsupp x = qsupp y) : x = y := by
  obtain ⟨σ,rfl⟩ := exists_qconj h
  exact (hx σ).symm

lemma countable_qpt : {x : X | QPt x}.Countable :=
  Function.Injective.countable (f := fun x : {x : X | QPt x} => qsupp x.val)
    (fun x _ h => Subtype.ext (QPt.qsupp_eq x.property h))

attribute [local instance high] zar

lemma zcontinuous_qsupp : Continuous (qsupp (X := X)) :=
  (qcart X).hom.continuous.comp supp_isEmbedding.continuous

end OAI.AlgebraicGeometry.ZilberPink.AG
