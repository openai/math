module

public import OAI.NumberTheory.BSD.C06.Decor.IntegralBase
public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C03.Regular
import OAI.NumberTheory.BSD.C03.RegularDescent
import OAI.NumberTheory.BSD.C03.RegularOps
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.AG.VB.Subquot
import OAI.NumberTheory.BSD.C12.Amp.Subquot

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

open AG

section regularity

namespace BLex

variable {S : LexChart} {A : AC} [A.Tensor]
variable (B C : BLex S A) (v : A.Place)

/-- Regularity at one place, for a generic transformation. -/
def RegularAt (t : B.gen.Hom C.gen) : Prop :=
  ∀ U : S.Obj, v.Regular (B.obj U) (C.obj U) (t.app U)

/-- Biregularity of a generic isomorphism. -/
def Bireg (t : B.gen.Iso C.gen) : Prop :=
  ∀ U : S.Obj, v.Bireg (B.obj U) (C.obj U) (t.app U)

theorem bireg_iff (t : B.gen.Iso C.gen) :
    Bireg B C v t ↔ RegularAt B C v t.hom ∧ RegularAt C B v t.symm.hom :=
  forall_congr' (fun _ => AC.Place.bireg_iff) |>.trans forall_and

/-- Propagating from cogenerators. -/
theorem regular_cogenLaw :
    LexMod.CogenLaw B.gen C.gen (fun U V => v.Regular (B.obj U) (C.obj V)) where
  zero U V := v.regular_zero _ _
  add := AC.Place.Regular.add
  pre U V _ f _ h := h.comp (v.regular_fiber (B.map U V f))
  post _ V W f _ h := (v.regular_fiber (C.map V W f)).comp h
  cancel_post _ V W f _ hf := by
    apply ((v.regular_fiber (C.map V W f)).comp_iff_of_injective _).mp
    intro t
    rw [v.rhom_fiber]
    obtain ⟨Z, g, s⟩ := hf.coker
    exact v.red_injective t (C.over.map_ses V W (.ofVB Z) s) (C.free _)

variable {B}

theorem regular_propLaw (h : B.Exact) :
    LexMod.PropLaw B.gen C.gen (fun U V => v.Regular (B.obj U) (C.obj V)) where
  toCogenLaw := B.regular_cogenLaw C v
  cancel_pre U V _ f _ hf := by
    apply ((v.regular_fiber (B.map U V f)).comp_iff_of_surjective _).mp
    intro t
    rw [v.rhom_fiber]
    obtain ⟨Z, g, s⟩ := hf.ker
    exact (v.red_short t (h.over.map_ses (.ofVB Z) U V s) (B.free V)).2.2

variable {C v} {t : B.gen.Hom C.gen}

theorem regular_iff_cogen {I : Type*} {b : I → S.Obj} (hb : LexMod.Cogen b) :
    B.RegularAt C v t ↔
      ∀ i, v.Regular (B.obj (b i)) (C.obj (b i)) (t.app (b i)) :=
  ⟨fun h i => h (b i), (B.regular_cogenLaw C v).of_cogen t hb⟩

variable (h : S.X.HasLines) (hB : B.Exact)
include h hB

theorem regular_iff_line (L : Line S.X) :
    B.RegularAt C v t ↔ v.Regular (B.sec L) (C.sec L) (t.on L.vb) :=
  ⟨fun a => a _, (regular_propLaw C v hB).of_line t h L⟩

theorem regular_iff_base :
    B.RegularAt C v t ↔ v.Regular B.base C.base t.base :=
  regular_iff_line h hB 0

end BLex
end regularity

/-! ## Width wrappers -/

variable {E : Geo} {J : Scope}

namespace LexMod

variable {C : Stage} {F G : LexMod (widthChart E J) C}

/-- Propagate from any width tag (as from any line). -/
theorem PropLaw.of_eval {P} (hP : PropLaw F G P)
    (t : F.Hom G) (h : (widthChart E J).X.HasLines) (W : Width)
    (ht : P _ _ (t.eval W)) (U) : P U U (t.app U) := by
  obtain ⟨V,ι,_,_,i,p,hi,hp⟩ := h.subquot U.vb (tagLine E J W)
  exact hP.of_subquot t (fun _ => .ofTag W) (fun _ => ht) U hi hp

variable (h : (widthChart E J).X.HasLines) (hF : F.Exact) (W : Width)
include h hF

theorem Hom.ext_eval {t t' : F.Hom G} (e : t.eval W = t'.eval W) : t = t' := by
  apply Hom.ext_line h hF (tagLine E J W)
  refine Obj.Hom.ext (fun x => ?_)
  obtain ⟨y,rfl⟩ := (F.toVB (.ofTag W)).surjective x
  exact (t.on_toVB (.ofTag W) y).trans
    ((congrArg (G.toVB (.ofTag W)) (DFunLike.congr_fun e y)).trans
      (t'.on_toVB (.ofTag W) y).symm)

theorem Iso.ext_eval {t t' : F.Iso G} (e : t.eval W = t'.eval W) : t = t' :=
  hom_injective (Hom.ext_eval h hF W (congrArg Obj.Iso.hom e))

end LexMod

variable {A : AC} {F G : LexMod (widthChart E J) A.G}

namespace BLex

namespace Form

variable {m m' : Form A F} {n : Form A G} {t : F.Hom G}
variable (h : (widthChart E J).X.HasLines) (hm : m.Exact)
include h hm

theorem integral_iff_eval (W : Width) :
    m.Integral n t ↔ (m.eval W).Integral (n.eval W) (t.eval W) :=
  ⟨fun a => a _, (integral_propLaw hm n).of_eval t h W⟩

theorem le_iff_eval (W : Width) :
    m ≤ m' ↔ m.eval W ≤ m'.eval W :=
  integral_iff_eval (t := F.id) h hm W

theorem ext_eval (hm' : m'.Exact) (W : Width) (e : m.eval W = m'.eval W) : m = m' :=
  le_antisymm ((le_iff_eval h hm W).mpr e.le) ((le_iff_eval h hm' W).mpr e.ge)

end Form

variable {B C : BLex (widthChart E J) A} {t : B.gen.Hom C.gen}
variable (h : (widthChart E J).X.HasLines) (hB : B.Exact)
include h hB

theorem integral_iff_eval (W : Width) :
    B.Integral C t ↔ (B.eval W).Integral (C.eval W) (t.eval W) := by
  rw [← form_integral, Form.integral_iff_eval h (B.form_exact.mpr hB) W]
  exact (B.eval W).form_integral ..

theorem Hom.ext_eval (W : Width) {t t' : B.Hom C} (e : t.eval W = t'.eval W) : t = t' :=
  Hom.ext (LexMod.Hom.ext_eval h hB.over W (congrArg AC.Bundle.Hom.obj e))

theorem Iso.ext_eval (W : Width) {t t' : B.Iso C} (e : t.eval W = t'.eval W) : t = t' :=
  Iso.ext (LexMod.Iso.ext_eval h hB.over W (congrArg AC.Bundle.Iso.obj e))

variable [A.Tensor] {v : A.Place}

theorem regular_iff_eval (W : Width) :
    B.RegularAt C v t ↔ v.Regular (B.eval W) (C.eval W) (t.eval W) :=
  ⟨fun a => a _, (regular_propLaw C v hB).of_eval t h W⟩

theorem bireg_iff_eval (hC : C.Exact) (W : Width) {e : B.gen.Iso C.gen} :
    B.Bireg C v e ↔ v.Bireg (B.eval W) (C.eval W) (e.eval W) := by
  rw [bireg_iff, regular_iff_eval h hB W, regular_iff_eval h hC W]
  exact AC.Place.bireg_iff.symm

end BLex

namespace AC.Decor.Lift

variable {D : A.Decor} [D.Lawful] {d d' : D.Lift F} {e : D.Lift G} {t : F.Hom G}
variable (h : (widthChart E J).X.HasLines)
include h

theorem allows_iff_eval (W : Width) :
    d.Allows e t ↔ (d.eval W).Allows (e.eval W) (t.eval W) :=
  ⟨fun a => a _, (d.allows_propLaw e).of_eval t h W⟩

theorem le_iff_eval (W : Width) :
    d ≤ d' ↔ d.eval W ≤ d'.eval W :=
  allows_iff_eval (t := F.id) h W

theorem ext_eval (W : Width) (he : d.eval W = d'.eval W) : d = d' :=
  le_antisymm ((le_iff_eval h W).mpr he.le) ((le_iff_eval h W).mpr he.ge)

end AC.Decor.Lift
end OAI.NumberTheory.BSD
