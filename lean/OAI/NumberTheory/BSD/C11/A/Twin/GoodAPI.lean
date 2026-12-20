module

public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI

/-!
# Twin API

Includes fits and witnesses without copies.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness

/-! ## Matches on one copy -/

section Transport

open Stage Obj
variable {C : Stage} [C.Full] {A : AC}
variable {F : AddFun C A.G} {X : C.Obj}
variable {D : Degree X.Cut} {x y : A.G.Obj} {h : A.Form x} {h' : A.Form y}
variable {l : F.Link X x} {m : F.Link X y} {e : x ≅ₒ y}

theorem matches_transport_iff (k : l.relIso m (.refl X) e) (he : h.transport e = h') :
    Matches l.cut D h.D ↔ Matches m.cut D h'.D := by
  have aux (U : X.Cut) : m.cut U = e.cut (l.cut U) := by
    rw [(AddFun.Link.eq_relink ..).mpr k]
    exact AddFun.Link.relink_cut ..
  simp only [Matches, ← he, aux, AC.Form.reg_transport_cut, AC.Form.d_transport_cut]

end Transport

section Column

open Stage Obj
variable {C : Stage} [C.Full] {A : AC}
variable {F : AddFun C A.G} {X : C.Obj} {x : A.G.Obj}

theorem matches_copy_one (l : F.Link X x) (D : Degree X.Cut) (h : A.Form x) :
    Matches (l.copy (.one X)).cut D (h.copies Unit).D ↔ Matches l.cut D h.D :=
  matches_transport_iff l.rel_copy_one (AC.Form.transport_piOne (fun _ : Unit => h))

private theorem neutral_of_copy_one (h : A.Form x) (hh : (h.copies Unit).D.Neutral) :
    h.Neutral := by
  have aux : ((h.copies Unit).transport (x.copiesUnique Unit)).Neutral :=
    (AC.Form.neutral_transport ..).mpr ((AC.Form.neutral_D _).mp hh)
  have e : (h.copies Unit).transport (x.copiesUnique Unit) = h :=
    AC.Form.transport_piOne (fun _ : Unit => h)
  exact e ▸ aux

end Column

variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable {E : D.Shop I} {b : Bool} {X : E.M.Obj} {ι : Type}

theorem Easel.matches_one (e : Easel b E X) (d : Degree X.Cut) (h : E.B.Form e.y) :
    Matches (e.sheet (.one X)).image d (h.copies Unit).D ↔ Matches e.image d h.D := by
  rw [Easel.image, Easel.all_sheet]
  exact matches_copy_one ..

namespace Twins

variable {T : Twins b E ι X} {S : Script X ι}

theorem Good.fits (g : T.Good S) (w f x z) :
    Matches (T.atWord w).image ((S.col w).base.probe (Twin.probe E.u x z))
      (((T.atWord w).rep f x).form z).D :=
  (Easel.matches_one ..).mp (g.fit.unary w (.one _) f x z)

theorem Good.pair_fits (g : T.Good S) (w v f x z f' x' z') :
    Matches ((T.atWord w).tens (T.atWord v).toEasel).image
      ((S.col (w.add v)).base.probe
        (Matrix.fromRows (Twin.probe E.u x z) (Twin.probe E.u x' z')))
      ((((T.atWord w).rep f x).form z).tens (((T.atWord v).rep f' x').form z')).D :=
  (Easel.matches_one ..).mp (g.fit.binary w v (.one _) f x z f' x' z')

theorem Final.neutral_word (h : T.Final S) (w f x z) :
    (((T.atWord w).rep f x).form z).Neutral :=
  neutral_of_copy_one _ (h.neutral.unary w (.one _) f x z)

end Twins

/-! ## Witnesses on one copy -/

open Stage Obj Deck Screen

theorem goodIso_piOne {s : D.Screen I} {f : Facet} [s.Rules f]
    {J : Type} [Unique J] {A : J → s.B.G.Obj} (r : ∀ j, s.Rep f (A j)) :
    (Rep.pi r).GoodIso (r default) (piOne A) where
  hom := Rep.Good.eval r default
  inv := Rep.Good.of_eval fun j => by
    have : j = default := Subsingleton.elim ..
    subst j
    change Rep.Good _ _ ((piOne A).hom ∘ₒ (piOne A).symm.hom)
    rw [Iso.hom_symm_comp]
    exact .id _

section Witness

variable {f : Facet} [E.toScreen.Rules f]

theorem Easel.witness_one (e : Easel b E X) (r : E.toScreen.Rep f e.y) (U : X.Cut) :
    (Rep.pi (fun _ : Unit => r)).Witness ((e.sheet (.one X)).image U) ↔
      r.Witness (e.image U) := by
  have eo : e.image U =
      (e.y.copiesUnique Unit).map ((e.sheet (.one X)).image U) := by
    rw [Easel.image, Easel.image, Easel.all_sheet]
    exact congrArg (·.cut U) ((AddFun.Link.eq_relink ..).mpr e.all.rel_copy_one) |>.trans
      (AddFun.Link.relink_cut ..)
  rw [eo]
  exact ((goodIso_piOne (fun _ : Unit => r)).witness_map_iff _).symm

end Witness

namespace Twins

variable {T : Twins b E ι X} {S : Script X ι}

theorem Good.witness (g : T.Good S) (w) (f : Facet) [E.toScreen.Rules f] (x U)
    (hU : (S.col w).base.reg U) :
    ((T.atWord w).rep f x).Witness ((T.atWord w).image U) :=
  (Easel.witness_one ..).mp (g.wit w (.one _) f x U hU)

theorem Good.pair_witness (g : T.Good S)
    (w v : Word X ι) (f : Facet) [E.toScreen.Rules f] (x x' U)
    (hU : (S.col (w.add v)).base.reg U) :
    (((T.atWord w).rep f x).tens ((T.atWord v).rep f x')).Witness
      (((T.atWord w).tens (T.atWord v).toEasel).image U) :=
  (Easel.witness_one ((T.atWord w).tens (T.atWord v).toEasel) _ U).mp
    (g.pairWit w v (.one _) f x x' U hU)

end Twins

/-! ## Neutral variants -/

namespace Easel

variable {b' : Bool} {Y : E.M.Obj}
variable (e : Easel b E X) (d : Easel b' E Y) (f : Facet)

theorem vol_n : e.n.vol = X.vol := e.via.vol

theorem vol_y : e.y.vol = X.vol := e.all.vol

theorem neut_valid : (e.neut f).Valid 0 :=
  (E.valid_neut f e.n).rebase e.gen.iso

theorem neut_form (z) :
    (e.neut f).form z =
      (E.B.nb (E.lift.obj e.n)).form.transport e.gen.iso := by
  rw [neut, Rep.rebase_form, E.neut_form]

theorem neut_neutral (z) : ((e.neut f).form z).Neutral := by
  rw [neut_form, AC.Form.neutral_transport, AC.Bundle.form_neutral]
  exact E.B.nb_neutral _

theorem neut_law (z) (hX : X.vol = 1) :
    ((e.neut f).form z).D.law = 1 := by
  have n := (AC.Form.neutral_D _).mpr (e.neut_neutral f z)
  have vol : HeckeWeil.AR.total e.y.Cut = 1 := e.vol_y.trans hX
  apply Law.ext_call
  rw [AC.Form.closed_D _ |>.call_law]
  intro s
  rw [n.call, vol]
  simp

theorem neut_tens [DiagramAPI] (e' : Easel b E Y) :
    ((e.tens e').neut f).GoodIso ((e.neut f).tens (e'.neut f)) (.refl _) :=
  E.neut_tens_rebase f e.gen e'.gen

variable [E.toScreen.Rules f]

theorem neut_sheet (s : Sheet X) :
    ((e.sheet s).neut f).GoodIso (Rep.pi (fun _ : s.idx => e.neut f)) (.refl _) :=
  E.neut_pi_rebase f (fun _ : s.idx => e.gen)

theorem good_neut (a : e.n ⟶ₒ d.n) :
    (e.neut f).Good (d.neut f) (e.gen.map d.gen a) :=
  E.good_neut_rel f (e.gen.rel_map d.gen a)

end Easel

end OAI.NumberTheory.BSD.C11
