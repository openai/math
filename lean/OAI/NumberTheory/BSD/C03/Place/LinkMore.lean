module
public import OAI.NumberTheory.BSD.C03.Place.Link
public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.C03.Place.Prefix
public import OAI.NumberTheory.BSD.C03.Strong.Form
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.C03.Place.Unit
import OAI.NumberTheory.BSD.C03.Place.Coprime
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Links of places (more)

Test on unit, compatibility with tensor reductions, transport
coprimality and cylinders.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' : AC} {F : Map A A'} {v : A.BarePlace} {w : A'.BarePlace}
  {B D : A.Bundle} {B' D' : A'.Bundle}

theorem BarePlaceLink.shift (h : F.BarePlaceLink v w) (t)
    {X : A.G.Obj} {x : A'.G.Obj} {L : A.Form X} {l : A'.Form x}
    {g : F.G.Link X x} (r : F.relForm g L l) :
    F.relForm g (v.shift t L) (w.shift t l) := by
  have s := (r.link.tw h t).form
  rw [BarePlace.form_tw, BarePlace.form_tw, Form.bundle_form, Form.bundle_form] at s
  exact s

theorem barePlaceLink_of_shift (F : Map A A') (v : A.BarePlace) (w : A'.BarePlace)
    (n_eq : w.n = v.n)
    (test : ∀ t {X x L l} {g : F.G.Link X x}, F.relForm g L l →
      F.relForm g (v.shift t L) (w.shift t l)) :
    F.BarePlaceLink v w := by
  apply F.barePlaceLink_of_twist v w n_eq
  intro t B B' l
  apply (F.relForm_iff_link ..).mp
  rw [BarePlace.form_tw, BarePlace.form_tw]
  exact test t l.form

theorem BarePlaceLink.transHom (h : F.BarePlaceLink v w) {s t : ℝ} (hst : s ≤ t)
    (l : F.Link B B') :
    (l.tw h s).relHom (l.tw h t) (v.transHom hst B) (w.transHom hst B') :=
  (Link.relHom_iff_fiber ..).mpr l.fiber.rel_id

theorem BarePlaceLink.initial (h : F.BarePlaceLink v w) {s r t : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r)
    (l : F.Link B B') :
    ((l.tw h (-s)).red h r).relHom (l.red h t)
      (v.initial hs hr e B.obj) (w.initial hs hr e B'.obj) := by
  apply (h.proj r (l.tw h (-s)).obj).cancel_right (w.proj_surjective _ _)
  erw [v.initial_comp_proj, w.initial_comp_proj]
  exact (h.proj t l.obj).comp (h.enterHom (neg_nonpos.mpr hs) l).obj

variable [A.Tensor] [A'.Tensor]

theorem BarePlaceLink.line [F.Monoidal] (h : F.BarePlaceLink v w) (t) :
    F.relForm F.G.unitLink (v.line t) (w.line t) :=
  h.shift t relForm.unit

theorem barePlaceLink_of_unit (F : Map A A') [F.Monoidal]
    (v : A.BarePlace) (w : A'.BarePlace) [v.IsMonoidal] [w.IsMonoidal]
    (n_eq : w.n = v.n)
    (test : ∀ t, F.relForm F.G.unitLink (v.line t) (w.line t)) :
    F.BarePlaceLink v w := by
  apply F.barePlaceLink_of_shift v w n_eq
  intro t X x L l g r
  rw [v.shift_eq, w.shift_eq]
  exact (test t).twist r

namespace BarePlaceLink

variable (h : F.BarePlaceLink v w)

include h in
theorem coprime [F.C.Monoidal] {v' : A.BarePlace} {w' : A'.BarePlace}
    [w.IsMonoidal] [w'.IsMonoidal] (h' : F.BarePlaceLink v' w') (co : v.coprime v') :
    w.coprime w' := by
  apply w.coprime_of_unit w' (fun s t _ L => w.shift_commute w' s t L)
  intro s _ t _
  let l := F.C.unitLink
  exact ((h.ideal s l).sup (h'.ideal t l)).congr_eq l.rel_top (co.sup_ideal s t _)

section
variable [F.C.Monoidal] [v.IsMonoidal] [w.IsMonoidal]
  (t : ℝ) {X Y : A.C.Obj} {x y : A'.C.Obj}
  (l : F.C.Link X x) (m : F.C.Link Y y)

theorem redLeft :
    (h.red t (l.tens m)).relIso ((h.red t l).tens m)
      (v.redLeft t X Y) (w.redLeft t x y) := by
  apply (h.proj t (l.tens m)).cancel_right (w.proj_surjective _ _)
  rw [v.redLeft_comp_proj, w.redLeft_comp_proj]
  exact (h.proj t l).tens m.rel_id

theorem redRight :
    (h.red t (l.tens m)).relIso (l.tens (h.red t m))
      (v.redRight t X Y) (w.redRight t x y) := by
  apply (h.proj t (l.tens m)).cancel_right (w.proj_surjective _ _)
  rw [v.redRight_comp_proj, w.redRight_comp_proj]
  exact l.rel_id.tens (h.proj t m)

theorem redTens :
    (h.red t (l.tens m)).relIso ((h.red t l).tens (h.red t m))
      (v.redTens t X Y) (w.redTens t x y) := by
  apply (h.proj t (l.tens m)).cancel_right (w.proj_surjective _ _)
  rw [v.redTens_comp_proj, w.redTens_comp_proj]
  exact (h.proj t l).tens (h.proj t m)
end

variable [F.Monoidal]

theorem cyl (t) (l : F.Link B B') (m : F.Link D D')
    {U : (v.R t B).Cut} {u : (w.R t B').Cut}
    (hu : (l.red h t).relCut U u) :
    ((l.tens m).red h t).relCut (v.cyl t B D U) (w.cyl t B' D' u) := by
  rw [BarePlace.cyl, BarePlace.cyl, tensRight_cut, tensRight_cut]
  apply (h.proj t (l.obj.tens m.obj)).map
  exact ((h.proj t l.obj).comap hu).tens m.obj.rel_top

theorem cyl' (t) (l : F.Link B B') (m : F.Link D D')
    {U : (v.R t D).Cut} {u : (w.R t D').Cut}
    (hu : (m.red h t).relCut U u) :
    ((l.tens m).red h t).relCut (v.cyl' t B D U) (w.cyl' t B' D' u) := by
  rw [BarePlace.cyl', BarePlace.cyl', tensLeft_cut, tensLeft_cut]
  apply (h.proj t (l.obj.tens m.obj)).map
  exact l.obj.rel_top.tens ((h.proj t m.obj).comap hu)

end BarePlaceLink
end OAI.NumberTheory.BSD.AC.Map
