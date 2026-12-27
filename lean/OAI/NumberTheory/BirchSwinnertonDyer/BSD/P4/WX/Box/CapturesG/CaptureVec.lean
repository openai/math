module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SeeVec

/-!
# Section vectors of captured cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W V : WX C} {g : Glass C.R}
variable {x : W.Box} {X : W.α → Dress C}
variable (h : x.CapturesG g X)

/-- Family representative of a section vector. -/
def vec (v : Vec (x.secG g)) : Vec h.vp := h.rep.vec v

lemma vec_surjective : Function.Surjective h.vec := h.rep.vec_surjective
lemma vec_injective : Function.Injective h.vec := fun _ _ => h.rep.vec_inj.mp

lemma eval_vec (i) (v) : Vec.push (VP.eval i) (h.vec v) = (h.sees i).vec v := by
  rw [vec, ← RepBy.vec_change, h.change_eval]
  rfl

lemma vec_ext {v w} (e : ∀ i, (h.sees i).vec v = (h.sees i).vec w) : v = w :=
  h.vec_injective (Vec.ext (VP.Hom.ext fun i =>
    congrArg Vec.hom ((h.eval_vec i v).trans ((e i).trans (h.eval_vec i w).symm))))

lemma vec_step (s : W.Step V) {y : V.Box} (e : s.MatchBox x y) (hy : y.BlankG g) (v) :
    (h.step e hy).vec (s.vec h.sound.blank hy e v) =
      (Vec.push (s.pullG g) (h.vec v)).ap (h.stepIso s e hy).hom := by
  rw [vec, vec, ← RepBy.vec_change]
  exact ((h.step_rel s e hy).ap_vec (Vec.push (s.obsG g) v)).symm

lemma vec_more (k : g.Over) (v) :
    (h.more k).vec (x.moreVec g k v) =
      (Vec.push (k.pushVP W) (h.vec v)).ap (h.moreIso k).hom := by
  rw [vec, vec, ← RepBy.vec_change]
  exact ((h.more_rel k).ap_vec (Vec.push (k.change W) v)).symm


variable {p : W.vpG g} {r : RepBy (x.secG g) p} {h}

lemma calibrated_iff_vec (e : ∀ i, p.raw i = (X i).rawG g) :
    h.Calibrated r ↔ ∀ i v, (h.sees i).vec v =
      (Vec.push (VP.eval i) (r.vec v)).ap (eqToHom (e i)) := by
  rw [h.calibrated_iff e]
  refine ⟨fun k i v => ?_, fun k i => ?_⟩
  · rw [(h.sees i).vec_cmp r, k i]
  apply ((Vec.span_univ p).push (VP.eval i)).ext (Vec.span_univ _)
  rintro _ ⟨v,_,rfl⟩
  obtain ⟨v,rfl⟩ := r.vec_surjective v
  exact ((h.sees i).vec_cmp r v).symm.trans (k i v)

lemma Calibrated.eval_vec (c : h.Calibrated r) (i v) :
    (Vec.push (VP.eval i) (r.vec v)).ap (eqToHom (c.raw i)) = (h.sees i).vec v :=
  ((calibrated_iff_vec c.raw).mp c i v).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG
