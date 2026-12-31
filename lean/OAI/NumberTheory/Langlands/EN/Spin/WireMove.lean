module

public import OAI.NumberTheory.Langlands.Turntable
public import OAI.NumberTheory.Langlands.EN.Socket.Scan
import OAI.CategoryTheory.Langlands.HarmGP.ShearMove

/-!
Analytic scalar graphs as images of sheared windows.
-/

namespace OAI.NumberTheory.Langlands.EN.Spin

open CategoryTheory.Langlands

open scoped Ac

variable {G : Geo finiteKit} [Env] [Control G] [Split G]
  {I : Type} {H : Submodule ℝ (I → ℝ)}

variable (p : Spin H) (S : Socket G) (j : JAction G H)
  {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]

lemma area_good
    (f : I → ALab.Approx S.plan.N (.ofFinite Y) (.ofFinite X))
    (u : ∀ i, Sb (S.W.eval (p.h i) (S.cell X)))
    (good : j.good fun i => push (upperShear (f i)).gate.symm
      ((S.scan (p.h i) X (u i)).state ⊗ₑ 0)) :
    p.Good S j (fun i => HarmGP.area (S.W.dual (p.h i))
      ((S.wireFor Y).dual (S.wireFor X) (f i)) (u i)) := by
  rw [p.view_iff S j ((S.wireFor X).prod (S.wireFor Y))]
  refine j.congr good (fun i => ?_)
  dsimp only
  rw [HarmGP.area,S.view_def]
  erw [(S.W.lens 0 (p.h i)).readWire_shear (S.wireFor Y) (S.wireFor X) (f i),
    ← S.view_def, S.view_prodSb,S.view_bot]
  rfl

lemma cast_read (f : Y →+ X) (t) :
    (S.W.dual t).map ((S.wireFor Y).exact (S.wireFor X) ⟨f,trivial⟩) =
      S.castAt t f := by
  rw [Socket.castAt,S.castMap_def]
  rfl

public theorem via_shear [HeatGrade]
    (d : Y →+ X) (f : I → Y →+ X)
    (u : ∀ i, Sb (S.W.eval (p.h i) (S.cell X)))
    (good : ∀ e : I → Lab.Gate
        ((Lab.ofFinite X).prod (.ofFinite Y)) ((Lab.ofFinite X).prod (.ofFinite Y)),
      (∀ i x y, e i (x,y) = (x + f i y,y)) →
      j.good fun i => push (e i).symm ((S.scan (p.h i) X (u i)).state ⊗ₑ 0))
    (onto : ∀ i, (S.castAt (p.h i) d).push (u i) = ⊤)
    (mono : ∀ i x, x ∈ u i → S.castAt (p.h i) d x = 0 → x = 0)
    {g : ∀ i, Mor (S.W.eval (p.h i) (S.cell Y)) (S.W.eval (p.h i) (S.cell Y))}
    (comm : ∀ i x, x ∈ u i → g i (S.castAt (p.h i) d x) = S.castAt (p.h i) (f i) x) :
    (p.gp S j).Arrow (X := (S.wireFor Y).row) (Y := (S.wireFor Y).row) g := by
  let read (a : Y →+ X) := (S.wireFor Y).exact (S.wireFor X) ⟨a,trivial⟩
  have r (t) a : (S.W.dual t).map (read a) = S.castAt t a := cast_read S a t
  refine (p.gp S j).via_area (read d) (fun i => read (f i)) u ?_ ?_ ?_ ?_
  · exact area_good p S j (fun i => .exact _ ⟨f i,trivial⟩) u (good _ fun _ _ _ => rfl)
  · intro i; rw [r]; exact onto i
  · intro i; rw [r]; exact mono i
  · intro i; rw [r,r]; exact comm i

end OAI.NumberTheory.Langlands.EN.Spin
