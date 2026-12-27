module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Shuttle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GapTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor

/-!
# Amplifying presentations by a neutral
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

namespace Shuttle

variable {T : Tape A} (P : T.Shuttle F X)

def Paired : Prop := ∃ g : P.N ≅ X ⊞ X, g.hom ≫ biprod.fst = P.f

def adjust (e : X ≅ Y) : T.Shuttle F Y :=
  { P with f := P.f ≫ e.hom, inj := by rw [pullCut_comp, pullCut_bot_of_mono, P.inj] }

lemma paired_adjust {P : T.Shuttle F X} (h : P.Paired) (e : X ≅ Y) :
    (P.adjust e).Paired := by
  obtain ⟨g, eq⟩ := h
  exact ⟨g ≪≫ biprod.mapIso e e, by simp [adjust, ← eq]⟩

lemma thread_adjust (e : X ≅ Y) (y : TimeAxis) :
    (P.adjust e).thread y = (P.thread y).push e.hom := Subobject.push_comp ..

variable [Shifts A] [H.Good A] [T.Good] (Y : A.C) [Neutral Y]

def amplify : T.Shuttle F (Y ⊗ X) where
  N := Y ⊗ P.N
  neutral := inferInstance
  s := cylR Y P.s
  core := P.core.cylR Y
  rat := (rational_top Y).tensor P.rat
  f := Y ◁ P.f
  inj := by
    rw [← tensorCut_bot (⊤ : Cut Y) X, pullCut_whiskerLeft,
      cylR, ← tensorCut_inf, P.inj, tensorCut_bot]

lemma paired_amplify {P : T.Shuttle F X} (h : P.Paired) :
    (P.amplify Y).Paired := by
  obtain ⟨g, eq⟩ := h
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft Y)
  refine ⟨(tensorLeft Y).mapIso g ≪≫ (tensorLeft Y).mapBiprod X X, ?_⟩
  let G := tensorLeft Y
  change (G.map g.hom ≫ (G.mapBiprod X X).hom) ≫ biprod.fst = G.map P.f
  rw [← eq, G.map_comp, Category.assoc, G.mapBiprod_hom, biprod.lift_fst]

lemma thread_amplify (y : TimeAxis) :
    (P.amplify Y).thread y = ⊤ ⊗ₛ P.thread y := by
  simp only [thread, amplify]
  rw [P.core.tr_cylR, cylR, ((P.core.rational_tr y).mpr P.rat).sat_top_tensor,
    Subobject.push_tensor_whiskerLeft]

end Shuttle

lemma down_amplify (X Y : A.C) (d : Depth A) :
    d.down (Y ⊗ X) = ⊤ ⊗ₛ d.down X := by
  rw [Depth.down_tensor, Subobject.top_tensor, Depth.down, Subobject.fmap_image]
  rfl

lemma amplify_near {T : Tape A} [Shifts A] [H.Good A] [T.Good] {P : T.Shuttle F X}
    {y : TimeAxis} {d : Depth A} {r : ℝ} (h : DNear (P.thread y) (d.down X) r)
    (Y : A.C) [Neutral Y] (e : Y ⊗ X ≅ Z) :
    DNear (((P.amplify Y).adjust e).thread y) (d.down Z) (mass Y * r) := by
  have k : (d.down _).push e.hom = d.down Z := by
    rw [← d.onSub_top, ← d.onSub_push, Subobject.push_top,
      Subobject.image_eq_top_iff.mpr inferInstance, d.onSub_top]
  rw [Shuttle.thread_adjust, Shuttle.thread_amplify, ← k, down_amplify]
  exact DNear.push ⟨h.fwd.top_tensor Y, h.bwd.top_tensor Y⟩ _

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
