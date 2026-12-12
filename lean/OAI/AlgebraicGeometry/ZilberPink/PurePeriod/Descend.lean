module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FormEmbedding
import OAI.AlgebraicGeometry.ZilberPink.AG.NormalizeDescend
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity

/-!
# Qbar descent of the variety
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}

private lemma dense_corr (B : HasHeckeForms V) : CorrDense (V.p '' s.cm) := by
  intro x U o n
  obtain ⟨d,rfl⟩ := V.surj x
  have orb : DenseRange (fun g : s.H => V.p (g.val • d)) :=
    V.surj.denseRange.comp (s.dense_orbit d) V.continuous
  obtain ⟨_,hy,g,rfl⟩ := orb.inter_open_nonempty U o.isOpen n
  obtain ⟨K⟩ := B.hecke g g.property
  let f z := (K.fst.map z,K.snd.map z)
  have eq y : f (K.U.p y) = (V.p y,V.p (g.val • y)) := by
    simp only [f,K.fst.eqn,K.snd.eqn,one_smul]
  have m : Morph f := K.fst.morph.prodMk K.snd.morph
  have p : IsProperMap f :=
    isProperMap_of_comp_of_t2 m.continuous continuous_snd K.snd.proper
  refine ⟨range f, ?_, ?_, _,hy,_,eq d⟩
  · exact isProperMap_of_comp_of_surj m.continuous.rangeFactorization
      (continuous_snd.comp continuous_subtype_val) K.snd.proper rangeFactorization_surjective
  · apply Subset.antisymm (zcl_minimal inter_subset_left (m.zk_range.zc p.isClosed_range))
    apply range_subset_iff.mpr
    intro x
    apply closure_minimal (s := K.U.p '' s.cm)
      _ (zc_zcl.isClosed.preimage m.continuous) (K.U.dense_cm x)
    rintro _ ⟨y,h,rfl⟩
    exact subset_zcl ⟨mem_range_self _,by
      rw [eq y]; exact ⟨⟨_,h,rfl⟩,⟨_,s.cm_stable _ g.property h,rfl⟩⟩⟩

def PeriodQuotient.CM (V : PeriodQuotient s) [QForm V.X] : Prop :=
  ∀ d ∈ s.cm, QPt (V.p d)

theorem FormEmbedding.descend (P : FormEmbedding V) :
    ∃ _ : QForm V.X, V.CM ∧ QMorph P.φ := by
  obtain ⟨_,m,k⟩ := P.morph.exists_qform_of_corrDense P.injective
    (zi_univ_of_smooth V.smooth) (normalVar_of_smooth V.smooth) (dense_corr P.bright)
    (eq_univ_of_forall fun x => closure_minimal subset_zcl zc_zcl.isClosed (V.dense_cm x))
    (by rintro _ ⟨d,hd,rfl⟩; exact P.cm hd)
  exact ⟨_,fun d hd => k _ ⟨_,hd,rfl⟩,m⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
