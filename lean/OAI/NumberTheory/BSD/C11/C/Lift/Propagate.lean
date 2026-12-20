module

public import OAI.NumberTheory.BSD.C11.C.Lift.Restriction
public import OAI.NumberTheory.BSD.C12.Amp.VB
import OAI.NumberTheory.BSD.C11.C.Lift.RepPi
import OAI.NumberTheory.BSD.C06.Decor.Base
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C06.LexCut.Exact
import OAI.NumberTheory.BSD.C12.Amp.Subquot
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.C09.Chart.Pi

/-!
# Propagation from any line

For valid reps, on spaces where lines cogenerate:
* natural transformations integral on a line are integral;
* hence uniqueness up to isometry from a single line;
* cut regularity is also detected on a single line.

Unicity is up to isometry *via the identity*.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.LexMod

open AG ShaFiniteness Stage

variable {C : Stage} {S : LexChart} {F G : LexMod S C}
variable {P : Palette C} {R : P.Domain}

lemma Cut.map_surj (X : F.Cut) (h : X.Exact)
    (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Surj) :
    (F.map U V f).map (X.obj U) = X.obj V := by
  apply le_antisymm (X.map_le ..)
  intro x hx
  obtain ⟨y,hy⟩ := Exact.map_surj h U V hf ⟨x,hx⟩
  exact ⟨_,y.2,congrArg Subtype.val hy⟩

variable [C.Full]

namespace Rep.Valid

section

variable {D : Chart R.palette} {A : F.Rep R} {B : G.Rep R} (ha : A.Valid D)

include ha

lemma integral_nt (hb : B.Valid D) (hs : S.X.HasLines) (t : F.Hom G) (L : Line S.X)
    (hL : D.Integral (A.sec L).expr (B.sec L).expr (t.on L.vb)) (V : S.Obj) :
    D.Integral (A.obj V).expr (B.obj V).expr (t.app V) := by
  have hp : PropLaw F G (fun U V => D.Integral (A.obj U).expr (B.obj V).expr) :=
    { zero U V := D.integral_zero ..
      add := fun h g => h.add g
      pre U V W f _ h := h.comp (ha.integral U V f)
      post U V W f _ h := (hb.integral V W f).comp h
      cancel_post U V W _ _ hf := (hb.satMono V W hf).integral_comp.mp
      cancel_pre U V W _ _ hf := (ha.strictEpi U V hf).integral_comp.mp }
  exact hp.of_line t hs L hL V

lemma isom_nt (hb : B.Valid D) (hs : S.X.HasLines) (t : F.Iso G) (L : Line S.X)
    (hL : D.Isom (A.sec L).expr (B.sec L).expr (t.on L.vb)) (V : S.Obj) :
    D.Isom (A.obj V).expr (B.obj V).expr (t.app V) :=
  ⟨ha.integral_nt hb hs t.hom L hL.hom V,
    hb.integral_nt ha hs t.symm.hom L hL.symm_hom V⟩

lemma unique {A' : F.Rep R} (ha' : A'.Valid D) (hs : S.X.HasLines) (L : Line S.X)
    (hL : D.Isom (A.sec L).expr (A'.sec L).expr (.refl _)) (V : S.Obj) :
    D.Isom (A.obj V).expr (A'.obj V).expr (.refl _) :=
  ha.isom_nt ha' hs (.refl F) L hL V

lemma reg_cut (hs : S.X.HasLines) {X : F.Cut} (L : Line S.X)
    (hL : (D.d (A.sec L).expr).reg (X.sec L)) (V : S.Obj) :
    (D.d (A.obj V).expr).reg (X.obj V) := by
  obtain ⟨W,ι,ft,de,i,q,hi,hq⟩ := hs.subquot V.vb L
  rw [← X.map_surj (ha.exact.cut hs X) (.ofVB W) V hq]
  apply (ha.integral (.ofVB W) V q).reg_map
  rw [← X.comap_inj (.ofVB W) (.ofVB _) hi]
  apply (ha.integral_hom i).reg_comap
  have hr := ((ha.isPi (fun _ : ι => L.vb)).reg_cutPi _).mpr (fun _ => hL)
  rw [← X.piIso_cut (fun _ : ι => L.vb)] at hr
  simpa using hr

end

lemma reg_line {D : Chart P} {A : F.Rep D.domain} (h : A.Valid D.win)
    (hs : S.X.HasLines) {X : F.Cut} (L : Line S.X)
    (hr : (A.sec L).Reg (X.sec L)) : A.Reg X :=
  h.reg_cut hs L hr

end Rep.Valid

lemma Rep.QValid.reg_line {ι : Type} [Fintype ι] {D : QChart ι P}
    {A : F.Rep D.domain} (h : A.QValid D.win)
    (hs : S.X.HasLines) {X : F.Cut} (L : Line S.X)
    (hr : (A.sec L).Reg (X.sec L)) : A.Reg X :=
  (h 0).reg_cut hs L hr

end OAI.NumberTheory.BSD.LexMod
