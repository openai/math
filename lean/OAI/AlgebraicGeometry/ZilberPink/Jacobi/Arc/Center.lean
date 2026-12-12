module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.BoundaryLimit
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen

/-!
# The center map to a variety
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D]

variable {u : D → X} {d : D} {Y : Type} [Var Y] [QForm Y]
variable {g : D × ℂ → Y} {z}

lemma Pool.center (p : Pool u d g z) (su : Function.Surjective u) :
    ∃ a : X → Y, QMorphAt a (u d) ∧ a (u d) = z ∧
      ∀ᶠ v in comap u (qnhds (u d)), Tendsto g (tip v) (𝓝 (a (u v))) := by
  obtain ⟨s,_,_,o,m,-,aff⟩ := exists_affine_open_q (show univ ∈ qnhds z from univ_mem)
  obtain ⟨ι,_,i,ci,qi⟩ := exists_closedImm_q (X:=↥s)

  have : Nonempty s := ⟨⟨z,m⟩⟩
  let r : Y → s := Function.invFun Subtype.val
  have e : Function.LeftInverse r Subtype.val :=
    Function.leftInverse_invFun Subtype.val_injective
  have qr : QMorphAt r z :=
    QMorphAt.mk o m (QMorph.id.congr fun y => (e y).symm)
  have q := (qi.qmorphAt _).comp qr
  choose b qb t using fun j => p.scalar (q.apply j)
  let a (x : X) := Function.invFun i (fun j => b j x)
  have h : ∀ᶠ v in comap u (qnhds (u d)), i (a (u v)) = (fun j => b j (u v)) ∧
      Tendsto g (tip v) (𝓝 (a (u v)).val) := by
    filter_upwards [eventually_all.mpr t, rim_iff.mp (p.settle o Fact.out m)] with v tv mv
    have l : Tendsto (i ∘ (r ∘ g)) (tip v) (𝓝 (fun j => b j (u v))) :=
      tendsto_pi_nhds.mpr tv
    have eq : i (a (u v)) = (fun j => b j (u v)) := Function.invFun_eq
      (ci.zc_range.isClosed.mem_of_tendsto l (.of_forall fun _ => ⟨_,rfl⟩))
    rw [← eq] at l
    refine ⟨eq,(tendsto_subtype_rng.mp
      (ci.imm.isEmbedding.isInducing.tendsto_nhds_iff.mpr l)).congr' ?_⟩
    exact mv.mono fun w m => congrArg Subtype.val (e ⟨_,m⟩)
  have qa : QMorphAt a (u d) := ci.imm.qmorphAt_of_comp qi
    ((QMorphAt.pi qb).congr ((eventually_comap.mp h).mono ?_))
  · obtain ⟨l,_,b,t⟩ := p.limit
    exact ⟨_,(qmorph_val.qmorphAt _).comp qa,
      tendsto_nhds_unique ((above h).2.mono_left b) t,h.mono fun _ => And.right⟩
  · intro x k
    obtain ⟨v,rfl⟩ := su x
    exact (k v rfl).1.symm

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
