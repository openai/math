module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Total variants of the reflection API
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_injT [F.Faithful] (p : f.Par g) : F.arr f = F.arr g ↔ f = g :=
  F.arr_inj p (F.dom_all _) (F.dom_all _)

theorem arr_surjT [F.Full] {g : D.Arr} (t : g :ₒ F.ob X ⟶ F.ob Y) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ F.arr f = g :=
  F.arr_surj (F.dom_all _) (F.dom_all _) t

theorem arr_liftArrT [F.Full] {g} (t : g :ₒ F.ob X ⟶ F.ob Y) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr (F.dom_all _) (F.dom_all _) t

theorem liftArr_arrT [F.Faithful] (s : f :ₒ X ⟶ Y) : F.liftArr X Y (F.arr f) = f :=
  F.liftArr_arr (F.dom_all _) (F.dom_all _) s

variable [F.PP]

theorem cut_liftCutT [F.CutSurj] {W} (w : W ≤ (F.ob X).full) : F.cut (F.liftCut X W) = W :=
  F.cut_liftCut (F.dom_all _) w

theorem liftCut_cutT [F.Reflects] (u : U ≤ X.full) : F.liftCut X (F.cut U) = U :=
  F.liftCut_cut (F.dom_all _) u

section
variable [F.CutSurj]

theorem cut_surjT {W : D.Cut} (w : W ≤ (F.ob X).full) : ∃ U, U ≤ X.full ∧ F.cut U = W :=
  F.cut_surj (F.dom_all _) w

end

variable [F.Reflects]

theorem cut_le_cutT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U ≤ F.cut V ↔ U ≤ V :=
  F.cut_le_cut (F.dom_all _) u v

theorem cut_injT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U = F.cut V ↔ U = V :=
  F.cut_inj (F.dom_all _) u v

theorem mono_arr_iffT (f : C.Arr) : (F.arr f).Mono ↔ f.Mono :=
  F.mono_arr_iff (F.dom_all _) (F.dom_all _)

theorem epi_arr_iffT (f : C.Arr) : (F.arr f).Epi ↔ f.Epi :=
  F.epi_arr_iff (F.dom_all _) (F.dom_all _)

theorem iso_arr_iffT (f : C.Arr) : (F.arr f).Iso ↔ f.Iso :=
  F.iso_arr_iff (F.dom_all _) (F.dom_all _)

theorem exact_arr_iffT (m : f.tgt = g.src) : Exact (F.arr f) (F.arr g) ↔ Exact f g :=
  F.exact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arr_iffT (m : f.tgt = g.src) : ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  F.shortExact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
