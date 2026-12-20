module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BridgeExcision

/-!
# The compact bridge: final assembly
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel
namespace CompactBridge
open Coast Shore Cx

variable {k : Type} [Field k] {U V : Scheme.{0}} {C : Coast k U} {g : V ⟶ U}
variable {R S : Type} [AddCommGroup R] [AddCommGroup S]


private lemma square {L M N P : Bank}
    {a : L.Hom M} {b : L.Hom N} {c : M.Hom P} {d : N.Hom P}
    (e : c.comp a = d.comp b) (i : ℤ) (x : L.C.H i) :
    c.C.H i (a.C.H i x) = d.C.H i (b.C.H i x) := by
  have h := congrArg (fun f => f.C.H i) e
  simp only [Bank.Hom.comp_C, Hom.comp_H] at h
  exact DFunLike.congr_fun h x

variable [EtLocalBC.{0}] [EtLocalBC.{1}] [EtIntegralBC.{0}] [EtIntegralBC.{1}]

section
variable [IsAlgClosed k] [IsFinite g] (M : C.Model g)
variable {A B : AbSh.{1,0} (EtSite U)} (w : Witness g A R) (w' : Witness g B S)

private def iso (i : ℤ) : (C.pack A).C.H i ≃+ (M.bank R).C.H i :=
  ((left_qiso C w).equiv i).trans ((right_qiso R M).equiv i).symm

private lemma spec (i) (x : (C.pack A).C.H i) :
    (right M R).C.H i (iso M w i x) = (left C w).C.H i x :=
  ((right_qiso R M).equiv i).apply_symm_apply _

private lemma natural
    {a : (C.pack A).bank.Hom (C.pack B).bank}
    {b : (middle C g R).Hom (middle C g S)}
    {c : (M.bank R).Hom (M.bank S)}
    (l : (left C w').comp a = b.comp (left C w))
    (r : (right M S).comp c = b.comp (right M R))
    (i : ℤ) (x : (C.pack A).C.H i) :
    iso M w' i (a.C.H i x) = c.C.H i (iso M w i x) := by
  apply (right_qiso S M i).1
  rw [spec, square l, square r, spec]

end

private def data : Bridges where
  shapiro w := w.shapiroMap_qiso.equiv
  shapiro_naturality := fun w => fun w' a r ψ h i x => by
    have e := congrArg (fun f => f.H i) h.shapiroMap
    simp only [Hom.comp_H] at e
    exact DFunLike.congr_fun e x
  bridge := fun M => fun w => iso M w
  bridge_post := fun M => fun w => fun w' ψ a h i x =>
    natural M w w' (left_post a h) (right_post M ψ) i x
  bridge_sail := fun M => fun w => fun w' ψ => fun s a hl h i x =>
    natural M w w' (left_sailing s a hl h) (right_sailing s ψ) i x

instance : BridgeTheory where
  exists_data := ⟨data⟩

end CompactBridge
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
