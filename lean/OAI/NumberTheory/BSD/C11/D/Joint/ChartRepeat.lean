module

public import OAI.NumberTheory.BSD.C11.D.Joint.Repeat
public import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-!
# Degree splitting formulas in charts
-/

public section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full]

lemma Chart.IsPi.piSplit {P : Palette G} {D : Chart P}
    {ι : Type} [Fintype ι] {x : P.Expr} {a : ι → P.Expr}
    {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}
    (h : D.IsPi x a e) :
    (D.d x).PiSplit (fun i => D.d (a i)) e :=
  ⟨h.extd_cutPi⟩

namespace ColumnChart
variable {X : G.Obj} (D : ColumnChart X)

lemma piSplit (s : Sheet X) [Fintype s.idx] :
    (D.d s).PiSplit (fun _ : s.idx => D.base) s.repr :=
  (D.isPi_one s).piSplit

lemma piSplit_copies (ι : Type) [Fintype ι] :
    (D.copies ι).PiSplit (fun _ : ι => D.base) (.refl _) :=
  (D.isPi_copies ι).piSplit

lemma piSplit_pi {ι : Type} [Fintype ι] (a : ι → Sheet X) :
    (D.d (.pi a)).PiSplit (fun i => D.d (a i)) (.refl _) :=
  (D.isPi_pi a).piSplit

end ColumnChart
end OAI.NumberTheory.BSD
