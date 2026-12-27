module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Platform.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mail

/-!
# Radio

Fix a platform and precision. Work **before sections** on sensor components;
`Scope` is a viewer after taking sections.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
open Platform

structure Radio (s : Setting) where
  P : Platform s
  n : ℕ

namespace Radio
variable {s : Setting} (r : Radio s)

abbrev p : r.P.W.Probe := ⟨r.P.i,s.p,r.n⟩
abbrev y : Sense s.R s.p r.P.W.I := r.p.sense
abbrev Tz := STw s.p r.P.W.I

abbrev tw := r.p.tw r.P.W.dial
abbrev t : r.Tz := r.tw r.P.d
abbrev cuts := r.p.cuts r.P.W.dial

abbrev raw := r.p.raw

abbrev slot (w : r.P.Word) (ps : r.P.Cuts) := r.y.slot w (r.cuts ps)
/-- Component at the given sensor twist. -/
abbrev bit (w : r.P.Word) (ps : r.P.Cuts) (z : r.Tz) := (r.slot w ps).obj z

abbrev Sheet := Chart r.P.W.I ⥤ Obj r.y.P
abbrev Chip := r.p.Chip
abbrev gamut : r.Sheet ⥤ Obj r.y.P := sections _ _

/-- Reader of a finite matrix via sections. -/
structure Scope (X : r.Sheet) (x : r.Chip) where
  viewer : Viewer r.p.forget (r.gamut.obj X) x

namespace Scope

variable {r} {X Y Z : r.Sheet} {x y z : r.Chip}
    (a : r.Scope X x) (b : r.Scope Y y) (c : r.Scope Z z)

/-- Finite reading. -/
def hear : (X ⟶ Y) →+ (x ⟶ y) where
  toFun f := a.viewer.peer b.viewer (r.gamut.map f)
  map_zero' := by simp
  map_add' := by simp

lemma hear_id : a.hear a (𝟙 _) = 𝟙 _ := by simp [hear]

lemma hear_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    a.hear c (f ≫ g) = a.hear b f ≫ b.hear c g := by
  simp [hear, Viewer.peer_comp _ b.viewer]

def Gives (f : X ⟶ Y) (m : x ⟶ y) : Prop :=
  a.hear b f = m

lemma gives (f : X ⟶ Y) : a.Gives b f (a.hear b f) := rfl

lemma gives_id : a.Gives a (𝟙 _) (𝟙 _) := a.hear_id

def onto (i : x ≅ y) : r.Scope X y := ⟨a.viewer.post i⟩

lemma gives_onto (i : x ≅ y) : a.Gives (a.onto i) (𝟙 _) i.hom := by
  simp only [Gives, hear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Viewer.peer, CategoryTheory.Functor.map_id]
  exact (a.viewer.rel_post i).send

variable {a b c}

lemma Gives.comp {f m g n} (h : a.Gives b f m) (k : b.Gives c g n) :
    a.Gives c (f ≫ g) (m ≫ n) :=
  (a.hear_comp b c ..).trans (congrArg₂ _ h k)

lemma Gives.same {f m g n} (h : a.Gives b f m) (k : a.Gives b g n)
    (e : f = g) : m = n :=
  h.symm.trans (e ▸ k)

lemma Gives.suffix {d : r.Scope Z y} {f m g}
    (h : a.Gives d (f ≫ g) m) (k : b.Gives d g (𝟙 _)) :
    a.Gives b f m :=
  (Category.comp_id _).symm.trans (((a.gives b f).comp k).same h rfl)

lemma Gives.prefix {d : r.Scope Y x} {f m g}
    (h : a.Gives c (f ≫ g) m) (k : a.Gives d f (𝟙 _)) :
    d.Gives c g m :=
  (Category.id_comp _).symm.trans ((k.comp (d.gives c g)).same h rfl)

/-- Across a square with identity readings on the verticals. -/
lemma Gives.through {X' Y' : r.Sheet} {a' : r.Scope X' x} {b' : r.Scope Y' y} {f f' g k m}
    (h : a.Gives b f m) (l : a.Gives a' g (𝟙 _)) (u : b.Gives b' k (𝟙 _))
    (e : f ≫ k = g ≫ f') :
    a'.Gives b' f' m := by
  have v := h.comp u
  rw [Category.comp_id,e] at v
  exact v.prefix l

end Scope

variable {ps qs us : r.P.Cuts} {z z' z'' : r.Tz}

/-- Component restriction. -/
abbrev res (w : r.P.Word) (h : r.P.Restr ps qs) (z) : r.bit w ps z ⟶ r.bit w qs z :=
  (r.y.res w (h r.p)).app z

/-- Component increase. -/
abbrev inc (w : r.P.Word) (ps : r.P.Cuts) (e : z ≤ z') : r.bit w ps z ⟶ r.bit w ps z' :=
  (r.slot w ps).map (homOfLE e)

variable {r} {v w : r.P.Word}

lemma res_id (h : r.P.Restr ps ps) : r.res w h z = 𝟙 _ := by
  rw [res, Sense.res_self]; rfl

@[reassoc] lemma res_res (h : r.P.Restr ps qs) (k : r.P.Restr qs us) :
    r.res w h z ≫ r.res w k z = r.res w (h.trans k) z :=
  r.y.res_comp_app ..

lemma inc_id (e : z ≤ z) : r.inc w ps e = 𝟙 _ :=
  (r.slot w ps).map_id _

@[reassoc] lemma inc_inc (e : z ≤ z') (f : z' ≤ z'') :
    r.inc w ps e ≫ r.inc w ps f = r.inc w ps (e.trans f) :=
  ((r.slot w ps).map_comp ..).symm

@[reassoc] lemma inc_res (e : z ≤ z') (h : r.P.Restr ps qs) :
    r.inc w ps e ≫ r.res w h z' = r.res w h z ≫ r.inc w qs e :=
  (r.y.res ..).naturality _

variable (r) {A E : Dress s.C}

/-- Reader at the nominal twist. -/
abbrev dial (a : r.P.Medal w ps A) :
    r.Scope (r.bit w ps r.t) (r.raw.obj A.raw) :=
  ⟨a.chart r.p⟩

lemma gives_pass {a : r.P.Medal w ps A} {b : r.P.Medal w qs E} {k f}
    (h : Pass a b k f) :
    (r.dial a).Gives (r.dial b) (r.res w k r.t) (r.raw.map f) := by
  have s : (r.P.cell w ps).Sends (r.P.cell w qs) :=
    WX.Box.SendsG.of_restr rfl (b.solid.restr k) le_rfl
  have e : s.hom = pass b.solid k := s.hom_eq_res_same
  have u : r.y.Step (r.cuts ps) r.t (r.cuts qs) r.t :=
    r.y.step_self.mpr (k r.p)
  have t : WX.Box.Tracks r.p a.solid b.solid (pass b.solid k) (u.sec w) := by
    rw [← e]
    exact WX.Box.tracks_mail _ _ _ s u
  rw [u.sec_res] at t
  exact (a.peer_send r.p b t).trans (congrArg r.raw.map h)

end Radio

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
