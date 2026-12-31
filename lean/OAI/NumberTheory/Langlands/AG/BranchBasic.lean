module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Basic properties of branches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

lemma Branch.base {f : Z ⟶ X} (h : Branch f) {a : W ⟶ Z} {g : Y ⟶ X} {f' : W ⟶ Y}
    (sq : IsPullback a f' f g) : Branch f' :=
  ⟨h.finiteMap.base sq, Diag.base OpenImm h.diagonal sq⟩

lemma Branch.pb_snd {f : Z ⟶ X} (h : Branch f) (g : Y ⟶ X) : Branch (pb.snd f g) :=
  h.base (pb.isPullback ..)

lemma Branch.pb_fst {f : Z ⟶ X} (h : Branch f) (g : Y ⟶ X) : Branch (pb.fst g f) :=
  h.base (pb.isPullback ..).flip

lemma Branch.comp {f : Z ⟶ X} {g : X ⟶ Y} (hf : Branch f) (hg : Branch g) :
    Branch (f ≫ g) :=
  ⟨hf.finiteMap.comp hg.finiteMap, Diag.comp OpenImm hf.diagonal hg.diagonal⟩

lemma Branch.of_comp {f : Z ⟶ X} {g : X ⟶ Y} (h : Branch (f ≫ g)) (hg : Separated g) :
    Branch f :=
  ⟨h.finiteMap.of_comp hg, Diag.of_comp OpenImm h.diagonal⟩

lemma ClosedImm.branch {f : Z ⟶ X} (h : ClosedImm f) : Branch f :=
  letI := h.mono
  ⟨h.finiteMap, .of_isIso ..⟩

lemma Branch.of_isIso (f : Z ⟶ X) [IsIso f] : Branch f :=
  (ClosedImm.of_isIso f).branch

instance : CompStable (k := k) Branch where
  id _ := .of_isIso ..
  comp := Branch.comp

instance : BaseStable (k := k) Branch where
  base h sq := h.base sq

instance [FpqcLocal (k := k) FiniteMap] : FpqcLocal (k := k) Branch where
  mk_local hf h :=
    ⟨FpqcLocal.mk_local hf fun _ y => (h y).mono fun _ hi => hi.finiteMap,
     Diag.fpqc OpenImm hf fun _ y => (h y).mono fun _ hi => hi.diagonal⟩

instance [FpqcLocal (k := k) FiniteMap] : TargetLocal (k := k) Branch :=
  FpqcLocal.targetLocal Branch (fun _ _ _ h => h.finiteMap.affine.representable)

end OAI.NumberTheory.Langlands.AG
