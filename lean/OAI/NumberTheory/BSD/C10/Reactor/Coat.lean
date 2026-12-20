module
public import OAI.NumberTheory.BSD.C10.Reactor.Reactor
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.Sub
import OAI.NumberTheory.BSD.Cat.InterchangeMore

/-!
# Coherence of coat forms

Tensor and reindex formulas already with `Valid`, without any horizontal
hypotheses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage Obj

namespace AC.Form
variable {A : AC} {C : Stage} {f : AddFun C A.G}
  {X Y Z W : C.Obj} {x y : A.G.Obj}
  (L : A.Form (f.obj X)) (M : A.Form (f.obj Y))

/-- Same form, on another model of the image. -/
abbrev atLink (k : f.Link X x) : A.Form x := L.transport k.iso

theorem atLink_root : L.atLink (f.root X) = L := transport_refl _

theorem integral_atLink {k : f.Link X x} {l : f.Link Y y} {g h} (r : k.relHom l g h) :
    (L.atLink k).Integral (M.atLink l) h ↔ L.Integral M (f.map g) := by
  rw [atLink, atLink, transport_integral_iff, integral_transport_iff, ← r.comm]
  rw [← Hom.assoc]
  simp

theorem transport_atLink {k : f.Link X x} {l : f.Link Y y} {e d} (r : k.relIso l e d) :
    (L.atLink k).transport d = M.atLink l ↔ L.transport (f.mapIso e) = M := by
  rw [transport_eq_iff, transport_eq_iff, integral_atLink _ _ r.hom,
    integral_atLink _ _ r.symm.hom]
  rw [← AddFun.mapIso_symm]
  rfl

variable [A.Tensor] [C.Tensor] [f.Monoidal]

theorem atLink_tensAlong (k : f.Link X x) (l : f.Link Y y) :
    (tensAlong f L M).atLink (k.tens l) = (L.atLink k).tens (M.atLink l) := by
  change ((L.tens M).transport (f.tensIso X Y).symm).transport
    ((f.tensIso X Y).trans (k.iso.tens l.iso)) = _
  rw [transport_trans, transport_symm_transport, transport_tens]

theorem integral_tensAlong
    {L : A.Form (f.obj X)} {M : A.Form (f.obj Y)}
    {N : A.Form (f.obj Z)} {T : A.Form (f.obj W)}
    {a : X ⟶ₒ Z} {b : Y ⟶ₒ W}
    (h : L.Integral N (f.map a)) (k : M.Integral T (f.map b)) :
    (tensAlong f L M).Integral (tensAlong f N T) (f.map (a ⊗ₕ b)) := by
  rw [← integral_atLink _ _ ((f.root_rel_map a).tens (f.root_rel_map b))]
  simp only [atLink_tensAlong, atLink_root]
  exact h.tens k

theorem transport_tensAlong (a : X ≅ₒ Z) (b : Y ≅ₒ W) :
    (tensAlong f L M).transport (f.mapIso (a.tens b)) =
      tensAlong f (L.transport (f.mapIso a)) (M.transport (f.mapIso b)) := by
  rw [← transport_atLink _ _ ((f.root_rel_mapIso a).tens (f.root_rel_mapIso b))]
  simp only [atLink_tensAlong, atLink_root, transport_tens]

theorem transport_assocAlong (N : A.Form (f.obj Z)) :
    (tensAlong f (tensAlong f L M) N).transport (f.mapIso (X.assoc Y Z)) =
      tensAlong f L (tensAlong f M N) := by
  rw [← transport_atLink _ _ ((f.root X).rel_assoc (f.root Y) (f.root Z))]
  simp only [atLink_tensAlong, atLink_root, transport_assoc]

private theorem transport_interchangeAux {z w : A.G.Obj}
    (L : A.Form x) (M : A.Form y) (N : A.Form z) (T : A.Form w) :
    ((L.tens M).tens (N.tens T)).transport (x.interchange y z w) =
      (L.tens N).tens (M.tens T) := by
  simp only [interchange, transport_trans, transport_assoc, transport_tens,
    transport_refl, transport_assoc_symm, transport_braid]

theorem transport_interchangeAlong (N : A.Form (f.obj Z)) (T : A.Form (f.obj W)) :
    (tensAlong f (tensAlong f L M) (tensAlong f N T)).transport
        (f.mapIso (X.interchange Y Z W)) =
      tensAlong f (tensAlong f L N) (tensAlong f M T) := by
  rw [← transport_atLink _ _ ((f.root X).rel_interchange (f.root Y) (f.root Z) (f.root W))]
  simp only [atLink_tensAlong, atLink_root, transport_interchangeAux]

theorem Neutral.tens [A.Ntensor] {L : A.Form x} {M : A.Form y}
    (h : L.Neutral) (k : M.Neutral) : (L.tens M).Neutral :=
  (Bundle.form_neutral _).mpr (Bundle.Neutral.tens h k)

end AC.Form

namespace C10.Carrier.Reactor.Valid
open AC.Form

variable {L M : Stage} [L.Tensor] [M.Tensor] {A : AC} [A.Tensor] {P : Carrier L M}
  {f : AddFun M A.G} [f.Monoidal] {R : P.Reactor f} (h : R.Valid)
include h

theorem coeff_iso {E T : L.Obj} (e : E ≅ₒ T) :
    (R.coeff E).transport (f.mapIso (P.F.mapIso e)) = R.coeff T := by
  rw [transport_eq_iff, ← AddFun.mapIso_symm, ← AddFun.mapIso_symm]
  exact ⟨h.coeff_integral e.hom, h.coeff_integral e.symm.hom⟩

variable (I J : Idx) [Nonempty I] [Nonempty J]

theorem coat_neutral [A.Ntensor] (E : L.Obj) (x : QCol I) :
    (R.coat I E x).Neutral :=
  (neutral_transport ..).mpr ((h.base_neutral I x).tens (h.coeff_neutral E))

theorem coat_integral {E T : L.Obj} (u : E ⟶ₒ T) (x : QCol I) :
    (R.coat I E x).Integral (R.coat I T x) (f.map (P.map I u)) := by
  refine integral_tensAlong (a := (P.pow I).id) ?_ (h.coeff_integral u)
  rw [AddFun.map_id]
  exact Integral.id _

theorem coat_mapIso {E T : L.Obj} (e : E ≅ₒ T) (x : QCol I) :
    (R.coat I E x).transport (f.mapIso (P.mapIso I e)) = R.coat I T x := by
  rw [transport_eq_iff, ← AddFun.mapIso_symm, mapIso, ← AddFun.mapIso_symm]
  exact ⟨h.coat_integral I e.hom _, h.coat_integral I e.symm.hom _⟩

theorem coat_braid (e : I ≃ J) {E T : L.Obj} (a : E ≅ₒ T) (y : QCol J) :
    (R.coat I E (y.submatrix e id)).transport (f.mapIso (P.braid I J e a)) =
      R.coat J T y := by
  rw [braid, coat, transport_tensAlong, h.base_braid, h.coeff_iso]
  rfl

theorem coat_block (E T : L.Obj) (x : QCol I) (y : QCol J) :
    (tensAlong f (R.coat I E x) (R.coat J T y)).transport
        (f.mapIso (P.block I J E T)) =
      R.coat (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y) := by
  unfold coat
  rw [block, AddFun.mapIso_trans, transport_trans, transport_interchangeAlong,
    transport_tensAlong, h.base_block, h.coeff_tens]

theorem coat_boost (E T : L.Obj) (x : QCol I) :
    (tensAlong f (R.coat I E x) (R.coeff T)).transport
        (f.mapIso (P.boost I E T)) =
      R.coat I (E ⊗ₒ T) x := by
  unfold coat
  rw [boost, AddFun.mapIso_trans, transport_trans, transport_assocAlong,
    transport_tensAlong, AddFun.mapIso_refl, transport_refl, h.coeff_tens]

end C10.Carrier.Reactor.Valid

/-! ### Construction from the neutral category -/

namespace AC
variable (A : AC) {X Y : A.N.Obj}

theorem form_nb_transport (e : X ≅ₒ Y) :
    (A.nb X).form.transport (A.nG.mapIso e) = (A.nb Y).form :=
  (A.nbIso e).form_transport

theorem form_nb_tens [A.Tensor] [A.Ntensor] (X Y : A.N.Obj) :
    (A.nb (X ⊗ₒ Y)).form = (A.nb X).form.tens (A.nb Y).form :=
  Bundle.tens_form (A.nb X) (A.nb Y)

theorem tensAlong_nb [A.Tensor] [A.Ntensor]
    {M : Stage} [M.Tensor] (g : AddFun M A.N) [g.Monoidal] (x y : M.Obj) :
    Form.tensAlong (A.nG.comp g) (A.nb (g.obj x)).form (A.nb (g.obj y)).form =
      (A.nb (g.obj (x ⊗ₒ y))).form := by
  rw [Form.tensAlong, ← A.form_nb_tens]
  exact A.form_nb_transport (g.tensIso x y).symm

end AC

namespace C10.Carrier

variable {L M : Stage} [L.Tensor] [M.Tensor] {A : AC} (P : Carrier L M)

section
variable (g : AddFun M A.N)
  (base : ∀ (I : Idx) [Nonempty I] (_x : QCol I),
    A.Form ((A.nG.comp g).obj (P.pow I)))

def reactor : P.Reactor (A.nG.comp g) where
  base := base
  coeff E := (A.nb (g.obj (P.F.obj E))).form

variable [A.Tensor] [A.Ntensor] [g.Monoidal]

theorem reactor_valid (h : (P.reactor g base).BaseValid) :
    (P.reactor g base).Valid where
  toBaseValid := h
  coeff_neutral E := ((A.nb _).form_neutral).mpr (A.nb_neutral _)
  coeff_integral u := (AC.Bundle.form_integral ..).mpr (A.integral_nG_map (g.map (P.F.map u)))
  coeff_deg E u := by
    rw [AddFun.comp_cut]
    exact (AC.Bundle.form_deg ..).trans (A.clear_nG_cut (g.cut (P.F.cut u))).2
  coeff_tens E T := by
    simp only [reactor]
    rw [A.tensAlong_nb]
    exact A.form_nb_transport (g.mapIso (P.F.tensIso E T).symm)

end

section
variable {X : Stage} (g : AddFun M X) (h : AddFun X A.N)
  (base : ∀ (I : Idx) [Nonempty I] (_x : QCol I),
    A.Form (((A.nG.comp h).comp g).obj (P.pow I)))

/-- Same, accepting a two-step lift (monoidal structure on left-associated composite). -/
def reactor₂ : P.Reactor ((A.nG.comp h).comp g) := P.reactor (h.comp g) base

variable [X.Tensor] [A.Tensor] [A.Ntensor] [g.Monoidal] [h.Monoidal]

theorem reactor₂_valid : (P.reactor₂ g h base).BaseValid → (P.reactor₂ g h base).Valid := by
  rw [AddFun.compMonoidal_assoc]
  exact P.reactor_valid (h.comp g) base

end

end C10.Carrier
end OAI.NumberTheory.BSD
