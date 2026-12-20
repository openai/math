module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Echelon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-! Echelon under PP functors. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link

variable {C D : Sheet} {F : C.Map D} [F.PP]

theorem cut_pinch (l : F.Link) {p : C.Arr} (hp : p :ₒ l.src ⟶ l.src) (U : C.Cut) :
    l.cut (p.pinch U) = (l.arr l p).pinch (l.cut U) := by
  rw [Arr.pinch, Arr.pinch, l.cut_sup, l.cut_inf, l.cut_ker l hp, l.cut_map l U hp]

theorem cut_echelon {ι : Type*} [Finite ι] (l : F.Link) {s : C.Stack ι} {t : D.Stack ι}
    (h : l.src = s.total) (hp : ∀ i, l.arr l (s.proj i) = t.proj i) (U : C.Cut) :
    l.cut (s.echelon U) = t.echelon (l.cut U) := by
  refine s.echelon_rel t (fun u v => l.cut u = v) rfl ?_
  rintro i V _ rfl
  rw [l.cut_pinch (by wt), hp]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link
