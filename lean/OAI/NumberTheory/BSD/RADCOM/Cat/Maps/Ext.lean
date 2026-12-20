module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

/-! Equality of maps (literal strict comparisons). -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} {F G : C.Map D}

theorem ext (dom : ∀ X, F.Dom X ↔ G.Dom X) (arr : ∀ f, F.arr f = G.arr f) : F = G := by
  have ed := funext fun X => propext (dom X)
  have eo : F.ob = G.ob := by
    funext X
    simpa only [src_arr, Ob.src_id] using congrArg Arr.src (arr X.id)
  have ea := funext arr
  cases F; cases G
  cases ed; cases eo; cases ea; rfl

theorem ext_total [F.Total] [G.Total] (arr : ∀ f, F.arr f = G.arr f) : F = G :=
  ext (fun X => iff_of_true (F.dom_all X) (G.dom_all X)) arr

theorem cut_eq_of_arr [C.Reg] [F.Total] [G.Total] [F.PP] [G.PP]
    (arr : ∀ f, F.arr f = G.arr f) (U : C.Cut) : F.cut U = G.cut U := by
  induction U using Cut.induction_sup with
  | single X U h =>
    rw [← Ob.im_incl h, F.cut_im (F.dom_all _) (F.dom_all _),
      G.cut_im (G.dom_all _) (G.dom_all _), arr]
  | sup _ _ ha hb =>
    rw [F.cut_sup, G.cut_sup, ha, hb]

theorem PP.ext {p q : F.PP} (cut : ∀ U, p.cut U = q.cut U) : p = q := by
  have e := funext cut
  cases p; cases q; cases e; rfl

theorem PP.unique [C.Reg] [F.Total] (p q : F.PP) : p = q :=
  PP.ext (@cut_eq_of_arr _ _ F F _ _ _ p q (fun _ => rfl))

variable [C.Tensor] [D.Tensor]

theorem Sym.ext {s t : F.Sym}
    (hu : s.unit = t.unit)
    (hm : ∀ X Y, s.split X Y = t.split X Y) :
    s = t := by
  have em := funext (fun X => funext (hm X))
  rcases s with ⟨⟨⟩,_⟩
  rcases t with ⟨⟨⟩,_⟩
  cases hu; cases em; rfl

theorem Sym.unique_strict [F.Total] (s t : F.Sym)
    (hs : @StrictMul _ _ _ _ F s) (ht : @StrictMul _ _ _ _ F t) : s = t :=
  Sym.ext (hs.unit_one.trans ht.unit_one.symm) fun X Y =>
    (hs.split_id X Y (F.dom_all _) (F.dom_all _)).trans
      (ht.split_id X Y (F.dom_all _) (F.dom_all _)).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
