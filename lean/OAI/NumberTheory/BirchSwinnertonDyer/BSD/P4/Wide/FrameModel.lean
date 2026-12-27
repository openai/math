module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.FrameCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelConstruction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}



open Laurent

theorem exists_model_builder (P : Pack C) : Nonempty (Model.Builder V C P) := by
  exact make_model_builder P

section
variable {X : Wide V C}

def Coords.shell (c : X.Coords) (F : X.Frame) (P : Pack C)
    (s : Finset V) (a : Pole V) (hs : s.Nonempty) : Model.Shell c s a hs :=
  (Classical.choice (exists_model_builder P)).build c F s a hs

abbrev Coords.model (c : X.Coords) (F : X.Frame) (P : Pack C)
    (s : Finset V) (a : Pole V) (hs : s.Nonempty) : Model c s a :=
  (c.shell F P s a hs).model

abbrev Frame.coords (F : X.Frame) : X.Coords :=
  ⟨fun v => (F.band v).coords⟩

abbrev Frame.model (F : X.Frame) (P : Pack C)
    (s : Finset V) (a : Pole V) (hs : s.Nonempty) : Model F.coords s a :=
  F.coords.model F P s a hs

lemma Frame.model_gen_none (F : X.Frame) (P : Pack C)
    (s : Finset V) (a : Pole V) (hs : s.Nonempty) :
    (F.model P s a hs).gen none = 𝟙 _ :=
  (F.coords.shell F P s a hs).gen_none

lemma Frame.model_embed (F : X.Frame) (P : Pack C)
    (s : Finset V) (a : Pole V) (hs : s.Nonempty) :
    (F.model P s a hs).embed (radius_high X a hs) (covers_fill ..) =
    (F.model P s a hs).Γ.ιCore none :=
  (F.coords.shell F P s a hs).embed_none
end

variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}
  {F : ∀ i, (X i).Frame}

lemma Frame.Tame.coords (hF : Frame.Tame T h u F) :
    Coords.Tame T h u (fun i => (F i).coords) where
  obj := hF.obj
  bands _ _ r e _ mv := (((hF.reindex r).mono e).band mv).coords

lemma Coords.Tame.model (hc : Coords.Tame T h u c) (hF : Frame.Tame T h u F)
    (P : Pack C) [T.Packs P] (ms : SmallSet h u s) (ma : SmallPole h u a)
    (hs : ∀ i, (s i).Nonempty) :
    Model.Tame T h u (fun i => (c i).model (F i) P (s i) (a i) (hs i)) :=
  (Classical.choice (exists_model_builder P)).tame hc hF ms ma hs

lemma Frame.Tame.model (hF : Frame.Tame T h u F)
    (P : Pack C) [T.Packs P] (ms : SmallSet h u s) (ma : SmallPole h u a)
    (hs : ∀ i, (s i).Nonempty) :
    Model.Tame T h u (fun i => (F i).model P (s i) (a i) (hs i)) :=
  hF.coords.model hF P ms ma hs

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
