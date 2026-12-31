module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Air.Linearize

/-! # Equivariant division -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X}

namespace EStamp

variable {s : EStamp G} (h : s.stamp.Air G) {M : EQC G}

private def actQC (M : EQC G) :
    (QC.pull G.src).obj M.val ⟶ (QC.pull G.tgt).obj M.val :=
  QC.Hom.mk' (fun a => M.act (a := a) ⟨rfl,rfl⟩)
    (fun φ e v => (M.map_act φ _ _ _ _ e v).symm)

variable [StampAPI]
include h

lemma equivariant (g : M.val ⟶ s.L.sheaf.val)
    (f : M ⟶ EQC.unit G) (he : g ≫ s.e.hom = f.hom)
    {A} {a : G.arr A} {x y} (i : G.Edge a x y) (v : M.val.obj x) :
    g.app y (M.act i v) = s.L.sheaf.act i (g.app x v) := by
  have t : actQC M ≫ (QC.pull G.tgt).map g =
      (QC.pull G.src).map g ≫ actQC s.L.sheaf := by
    apply h.regular_tgt.hom_ext
    apply QC.hom_ext
    intro B b w
    let j : G.Edge b _ _ := ⟨rfl,rfl⟩
    let k {p : X B} (z : M.val.obj p) : s.e.hom.app p (g.app p z) = f.hom.app p z :=
      congrArg (fun r => QC.Hom.app r p z) he
    exact ((k (M.act j w)).trans (f.app_act j w)).trans
      ((s.e.app_act j (g.app _ w)).trans (k w)).symm
  rcases i with ⟨rfl,rfl⟩
  exact congrArg (fun r => QC.Hom.app r a v) t

def div (f : M ⟶ EQC.unit G) (hf : QC.imageIdeal f.hom ≤ s.stamp.ideal) : M ⟶ s.L.sheaf :=
  ⟨h.regular.div f.hom hf, equivariant h _ f (h.regular.div_e _ hf)⟩

@[reassoc (attr := simp)]
lemma div_e (f : M ⟶ EQC.unit G) (hf) : div h f hf ≫ s.e = f :=
  EQC.hom_ext (h.regular.div_e f.hom hf)

def iso {t : EStamp G} (e : t.stamp.ideal = s.stamp.ideal) : t.L.sheaf ≅ s.L.sheaf :=
  EQC.mkIso (h.regular.iso e) (equivariant h _ t.e (h.regular.iso_hom e))

@[reassoc (attr := simp)]
lemma iso_hom {t : EStamp G} (e : t.stamp.ideal = s.stamp.ideal) :
    (iso h e).hom ≫ s.e = t.e :=
  EQC.hom_ext (h.regular.iso_hom e)

end EStamp
end OAI.NumberTheory.Langlands.AG
