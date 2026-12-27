module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Recital
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# The positive complex at finite cutoff

`Tempo.Composition.score`: actual section diagram using Ribbon restrictions.
Edges vertex fees paid exactly; no further spacing needed.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P4.Snake

open Log

namespace Tempo.Composition

variable {T : Tempo} {C : Context} {K J : Finset ℝ} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (Place ℚ)}

variable (h : T.Composition C K coeff cap)
variable {s t : Faces K}

include h in
lemma highE (s : Faces K) :
    ((T.ribbon C coeff s).wide C).High (cap (faceTop s)) := h.high s

include h in
lemma link (e : s ≤ t) : Ribbon.Link C (T.ribbon C coeff s) (T.ribbon C coeff t) :=
  (h.switch e).link (h.valid s) (h.valid t)

include h in
lemma allows (e : s ≤ t) :
    (Ribbon.res C (T.ribbon C coeff s) (T.ribbon C coeff t)).Allows
      (cap (faceTop s)) (cap (faceTop t)) :=
  ((h.switch e).fits (h.valid s) (h.valid t)).allows (h.pay e)

/-- Positive finite face system. -/
@[instance_reducible] noncomputable
def score : Faces K ⥤ Raw C.R.A where
  obj s := ((T.ribbon C coeff s).wide C).E (cap (faceTop s))
  map {s t} f := (Ribbon.res C _ _).onE (h.highE s) (h.highE t) (h.allows (leOfHom f))
  map_id s := by
    rw [Wide.Hom.congr_onE (Ribbon.res_self (h.valid s)), Wide.Hom.onE_id_self]
  map_comp f g := by
    rw [Wide.Hom.onE_onE, Wide.Hom.congr_onE
      ((h.link (leOfHom f)).comp (h.link (leOfHom g)))]

lemma score_obj (s : Faces K) :
    h.score.obj s = ((T.ribbon C coeff s).wide C).E (cap (faceTop s)) := rfl

lemma score_map (f : s ⟶ t) :
    h.score.map f = (Ribbon.res C _ _).onE (h.highE s) (h.highE t)
      (h.allows (leOfHom f)) := rfl

@[simp]
lemma score_sub (u : J ⊆ K) :
    (simplexFaceMap u).functor ⋙ h.score = (h.sub u).score := rfl

lemma score_obj_over (s : Faces K) : (h.score.obj s).over (C.inBlock ↑s.val) := by
  simpa only [score_obj,ribbon_axes] using (h.valid s).over_E (h.highE s)

lemma score_map_over (f : s ⟶ t) : (h.score.map f).over (C.inBlock ↑t.val) := by
    have o := (h.switch (leOfHom f)).over (h.valid s) (h.valid t)
    have st : (s.val : Set ℝ) ⊆ t.val := show s.val ⊆ t.val from leOfHom f
    rw [ribbon_axes,ribbon_axes,Set.union_eq_self_of_subset_left st] at o
    exact o.onE (h.highE s) (h.highE t) (h.allows (leOfHom f))

/-- Regard the positive face system over any ring block containing K. -/
@[instance_reducible] noncomputable
def within {S : Subring C.R.A} (inc : C.inBlock ↑K ≤ S) :
    Faces K ⥤ RawOver S :=
  RawOver.liftFunctor h.score fun {_ t} f i j =>
    inc (C.inBlock_mono (show (↑t.val : Set ℝ) ⊆ ↑K from t.property.1)
      (h.score_map_over f i j))

variable {S S' : Subring C.R.A} (inc : C.inBlock ↑K ≤ S)

@[simp]
lemma within_forget : h.within inc ⋙ RawOver.forget S = h.score := rfl

@[simp]
lemma within_obj_raw (s : Faces K) : ((h.within inc).obj s).raw = h.score.obj s := rfl

lemma within_map_raw (f : s ⟶ t) : ((h.within inc).map f).raw = h.score.map f := rfl

@[simp]
lemma within_sub (u : J ⊆ K) :
    (simplexFaceMap u).functor ⋙ h.within inc =
      (h.sub u).within ((C.inBlock_mono u).trans inc) := rfl

@[simp]
lemma within_enlarge (inc' : S ≤ S') :
    h.within inc ⋙ RawOver.enlarge inc' = h.within (inc.trans inc') := rfl

end Tempo.Composition
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
