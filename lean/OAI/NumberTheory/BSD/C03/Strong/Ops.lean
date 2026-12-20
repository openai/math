module

public import OAI.NumberTheory.BSD.C03.Strong.Pressure
public import OAI.NumberTheory.BSD.C03.Strong.Tens
public import OAI.NumberTheory.BSD.C03.Strong.Scalable

/-!
# API for strong extensions

Identity and composition; scalability; equality of laws.

Left identity `(id _).comp f` holds definitionally. NOT right identity,
nor associativity (the underlying pair of additive functors agrees definitionally,
but not the square or monoidal structure).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Map

variable {A B C D : AC}

theorem ext {F H : Map A B} (hg : F.G = H.G) (hc : F.C = H.C)
    (hs : HEq F.sq H.sq) : F = H := by
  cases F; cases H; cases hg; cases hc; cases hs; rfl

theorem id_comp (F : Map A B) : (id B).comp F = F := rfl

theorem comp_id (F : Map A B) : F.comp (id A) = F := by
  refine ext rfl rfl (heq_of_eq ?_)
  apply AddFun.Square.ext
  funext X
  apply Obj.Iso.ext_hom
  change F.G.map (A.η.obj X).id ∘ₒ (F.sq.app X).hom = (F.sq.app X).hom
  rw [F.G.map_id, Hom.id_comp]

theorem comp_assoc (H : Map C D) (F : Map B C) (E : Map A B) :
    (H.comp F).comp E = H.comp (F.comp E) := by
  refine ext rfl rfl (heq_of_eq ?_)
  apply AddFun.Square.ext
  funext X
  apply Obj.Iso.ext_hom
  let e := (E.sq.app X).hom
  let f := (F.sq.app (E.C.obj X)).hom
  let h := (H.sq.app (F.C.obj (E.C.obj X))).hom
  change H.G.map (F.G.map e) ∘ₒ H.G.map f ∘ₒ h = H.G.map (F.G.map e ∘ₒ f) ∘ₒ h
  rw [H.G.map_comp, Hom.assoc]

end Map

namespace Strong

variable {A B C D : AC} [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]

theorem ext {F H : Strong A B} (hf : F.toMap = H.toMap)
    (hg : HEq (inferInstance : F.G.Monoidal) (inferInstance : H.G.Monoidal))
    (hc : HEq (inferInstance : F.C.Monoidal) (inferInstance : H.C.Monoidal)) :
    F = H := by
  rcases F with @⟨_, @⟨_, _, _⟩, _, _, _⟩
  rcases H with @⟨_, @⟨_, _, _⟩, _, _, _⟩
  cases hf
  cases hg
  cases hc
  rfl

@[implicit_reducible] def id (A : AC) [A.Tensor] : Strong A A where
  toMap := Map.id A

@[implicit_reducible] def comp (H : Strong B C) (F : Strong A B) : Strong A C where
  toMap := H.toMap.comp F.toMap

theorem id_comp (F : Strong A B) : (id B).comp F = F := rfl

theorem comp_id (F : Strong A B) : F.comp (id A) = F :=
  ext (Map.comp_id _)
    (heq_of_eq (AddFun.comp_idMonoidal F.G))
    (heq_of_eq (AddFun.comp_idMonoidal F.C))

theorem comp_assoc (H : Strong C D) (F : Strong B C) (E : Strong A B) :
    (H.comp F).comp E = H.comp (F.comp E) :=
  ext (Map.comp_assoc ..)
    (heq_of_eq (AddFun.compMonoidal_assoc H.G F.G E.G))
    (heq_of_eq (AddFun.compMonoidal_assoc H.C F.C E.C))

variable (F : Strong A B)

theorem braid_scaler (U : A.Bundle) (e : U.obj.braid U.obj = .refl _) :
    (F.bundle U).obj.braid (F.bundle U).obj = .refl _ := by
  let l := (F.root U).obj
  exact (l.rel_braid l).congr_eq (l.tens l).rel_refl e

@[implicit_reducible] def scaler {r : ℝ} (s : A.Scaler r) : B.Scaler r where
  U := F.bundle s.U
  V := F.bundle s.V
  rank_U := (F.root s.U).rank_eq.trans s.rank_U
  rank_V := (F.root s.V).rank_eq.trans s.rank_V
  neutral_U := (F.root s.U).neutral_iff.mpr s.neutral_U
  neutral_V := (F.root s.V).neutral_iff.mpr s.neutral_V
  braid_U := F.braid_scaler s.U s.braid_U
  braid_V := F.braid_scaler s.V s.braid_V
  iso := ((F.root s.U).tens (F.root s.V)).mapIso F.unitLink s.iso

include F in
theorem scalable [A.Scalable] : B.Scalable where
  has r h := ⟨F.scaler (A.scaler r h)⟩

end Strong

namespace Map.Link

variable {A A' : AC} {F : Map A A'} [F.PresTilt]
variable {X : A.Bundle} {x : A'.Bundle} (l : F.Link X x)

theorem penalize_law (p : Penalty X.Cut) :
    (x.D.penalize (p.push l.fiber.cut)).law = (X.D.penalize p).law :=
  BSD.Degree.law_congr _ (l.penalize_call p)

include l in
theorem law_eq : x.law = X.law :=
  x.D.law_congr l.call_eq

end Map.Link
end OAI.NumberTheory.BSD.AC
