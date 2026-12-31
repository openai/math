module

public import OAI.NumberTheory.Langlands.DG.Scope
public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.DG.BarMono
import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx

open _root_.CategoryTheory

theorem injective_map_inc {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (p : C → Prop) : Function.Injective (map (FullDom.inc p)).obj := by
  intro X Y e
  have c {X Y : (cpx C).Obj} (hx : Cover X p) (hy : Cover Y p) (e : X = Y) :
      scope p X hx = scope p Y hy := by subst Y; rfl
  exact c (cover_map_inc X) (cover_map_inc Y) e

theorem qff_map_inc {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (p : C → Prop) : (map (FullDom.inc p)).QFF :=
  fun X Y => Chain.quasiIso_of_bijective _ (bijective_map_inc X Y)

theorem mono_map_inc {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (p : C → Prop) : (map (FullDom.inc p)).bar.Mono :=
  (map (FullDom.inc p)).bar_mono (injective_map_inc p)
    (fun X Y => (bijective_map_inc X Y).injective)

end cpx
end OAI.NumberTheory.Langlands.DG
