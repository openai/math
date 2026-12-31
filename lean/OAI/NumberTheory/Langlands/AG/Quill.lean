module

public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-! # Strokes and stamps, and section division -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space Cup

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

def EStamp.stroke (s : EStamp G) : Stroke G where
  L := s.L.dual
  s := s.stamp.sec
  invariant := by
    intro A x y a h
    refine QC.happ_ext (E := s.L.bund.val) (N := QC.unit X) fun v => ?_
    obtain ⟨v,rfl⟩ := (s.L.sheaf.act_bij h).surjective v
    exact (EQC.happ_act s.L.bund (EQC.unit G) h _ v).trans (s.e.app_act h v).symm

namespace Cup.Stroke
variable (D : Stroke G)

def quill : EStamp G where
  L := D.L.dual
  e := {
    hom := {
      app := fun x f => QC.happ (E := D.L.bund.val) (N := QC.unit X) f (D.s.eval x)
      app_add := fun _ _ _ => rfl
      app_smul := fun _ _ _ => rfl
      naturality := by
        intro A B x y φ h f
        rw [← D.s.naturality φ h]
        exact QC.happ_map φ h _ _
    }
    app_act := by
      intro A x y a h f
      change QC.happ (E := D.L.bund.val) (N := QC.unit X) _ (D.s.eval y) = _
      rw [← D.invariant h]
      exact EQC.happ_act .. }

lemma quill_vec {A : CommAlgCat.{0} k} {x : X A} (b : D.L.val.Frame x) :
    D.quill.stamp.e.app x b.dual.vec = b.coeff (D.s.eval x) :=
  b.happ_vec_dual _

lemma good_quill : D.quill.stamp.ideal.good = D.zerosᶜ := by
  ext x
  induction x using Space.Pt.inductionField with
  | point _ x =>
    obtain ⟨b⟩ := QC.Line.Frame.nonempty D.L.val x
    rw [QIdeal.mem_good,D.quill.stamp.val_frame b.dual,
      Ideal.span_singleton_le_iff_mem,Set.mem_compl_iff,D.notMem_zeros,
      D.s.point_mem_nonvanishing_frame b]
    erw [D.quill_vec b]

open EQC
open scoped TensorProduct

variable {A : CommAlgCat.{0} k} (L : ELine G)
  (q : D.L.dual.sheaf ⟶ L.sheaf)

def shardHom : unit G ⟶ L.sheaf.tensor D.L.sheaf :=
  D.L.evalIso.inv ≫ tensorHom q (𝟙 _)

def shard : Stroke G where
  L := L.mul D.L
  s := QC.Sec.ofHom (D.shardHom L q).hom
  invariant := by intro _ _ _ _ h; exact ((D.shardHom L q).app_act h 1).symm

lemma shard_eval {x : X A} (b : D.L.val.Frame x) :
    (D.shard L q).s.eval x = q.hom.app x b.dual.vec ⊗ₜ b.vec := by
  have e : D.L.evalIso.inv.hom.app x 1 = (b.dual.mul b).vec := by
    rw [← show D.L.evalIso.hom.hom.app x (b.dual.mul b).vec = 1 from QC.Line.eval_vec b]
    exact congrArg (fun f => f.hom.app x (b.dual.mul b).vec) D.L.evalIso.hom_inv_id
  change (tensorHom q (𝟙 _)).hom.app x (D.L.evalIso.inv.hom.app x 1) = _
  rw [e]
  rfl



lemma shard_mul (s : EStamp G) (q : D.L.dual.sheaf ⟶ s.L.sheaf)
    (hq : q ≫ s.e = D.quill.e) :
    ((D.shard s.L q).mul s.stroke).Same D := by
  let i := tensorComm _ _ ≪≫ (tensorAssoc s.L.dual.sheaf _ D.L.sheaf).symm ≪≫
    tensorIso s.L.evalIso (.refl _) ≪≫ tensorLid _
  refine ⟨i,QC.Sec.ext fun A x => QC.eq_of_map_local _ _ fun B _ φ => ?_⟩
  rw [QC.Sec.naturality,QC.Sec.naturality]
  generalize X.map φ x = y
  obtain ⟨b⟩ := QC.Line.Frame.nonempty D.L.val y
  change i.hom.hom.app y ((D.shard s.L q).s.eval y ⊗ₜ _) = _
  rw [D.shard_eval s.L q b]
  change (s.e.hom.app y (q.hom.app y b.dual.vec) : B) • b.vec = _
  rw [show s.e.hom.app y (q.hom.app y b.dual.vec) = D.quill.stamp.e.app y b.dual.vec
    from congrArg (fun f => f.hom.app y b.dual.vec) hq, D.quill_vec, b.coeff_smul_vec]


lemma shard_vanish [IsLocalRing A] {x : X A} (h : (D.shard L q).s.eval x = 0) (v) :
    q.hom.app x v = 0 := by
  obtain ⟨b⟩ := QC.Line.Frame.nonempty D.L.val x
  obtain ⟨c⟩ := QC.Line.Frame.nonempty L.val x
  rw [shard_eval _ _ _ b] at h
  have e : q.hom.app x b.dual.vec = 0 := by
    apply c.coeff_injective
    rw [← mul_one (c.coeff (q.hom.app x b.dual.vec)), ← b.coeff_vec, ← c.coeff_mul b]
    erw [h,(c.mul b).coeff_zero,c.coeff_zero]
  rw [← b.dual.coeff_smul_vec v,q.hom.app_smul,e,smul_zero]

end Cup.Stroke
end OAI.NumberTheory.Langlands.AG
