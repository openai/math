module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SecVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Pointwise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Sighting section vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Skip

attribute [local instance] Vec.pushComp Vec.pushId

variable {C : Context} {W V : WX C} {g : Glass C.R}

lemma Step.same_eval (s : W.Step V) (g : Glaze) (j : V.α) :
    Vec.SamePush (s.pullIn g ⋙ VP.eval j) (VP.eval (s.r j)) :=
  .of_unit (s.pullIn_eval _ _) .rfl

lemma same_more_eval (W : WX C) {g : Glaze} (k : g.Chg) (i : W.α) :
    Vec.SamePush (k.pushVP W ⋙ VP.eval i) (VP.eval i ⋙ k.push) :=
  .of_unit (k.pushVP_eval W i) .rfl

lemma Step.same_obs_test (s : W.Step V) (g : Glass C.R) (j : V.α) :
    Vec.SamePush (s.obsG g ⋙ V.test g j) (W.test g (s.r j)) :=
  (Vec.SamePush.change_comp _ _).symm.trans
    ((s.same_eval g.toGlaze j).change)

lemma same_more_test (W : WX C) (g : Glass C.R) (k : g.Over) (i : W.α) :
    Vec.SamePush (k.change W ⋙ W.test (g.trans k) i) (W.test g i ⋙ Obj.change k.push) :=
  (Vec.SamePush.change_comp _ _).symm.trans
    (((same_more_eval W k i).change).trans (.change_comp _ _))

namespace Box.SeesG

variable {x y : W.Box} {X Y : Dress C} {i : W.α}
variable (h : x.SeesG g i X) (l : y.SeesG g i Y)

/-- The image of a section vector under the sighting. -/
def vec (v : Vec (x.secG g)) : Vec (X.rawG g) :=
  h.see.vec (Vec.push (W.test g i) v)

lemma travel (v) :
    h.ray.Travel (W.test g i) v (Vec.push (reps _) (h.vec v)) :=
  h.see.travel_ray _ _

lemma vec_step (s : W.Step V) {j : V.α} {y : V.Box}
    (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g j X) (e : s.MatchBox x y) (v) :
    hy.vec (s.vec hx.blank hy.blank e v) = hx.vec v :=
  Vec.push_injective (reps _) <|
    ((s.travel _ _ e v).seq (hy.travel _)).compare (hx.travel v)
      (s.same_obs_test g j) (hx.step_ray s hy e)

lemma vec_more (k : g.Over) (v) :
    (h.more k).vec (x.moreVec g k v) = Vec.push k.push (h.vec v) :=
  Vec.push_injective (reps _) <|
    ((x.travel g k v).seq ((h.more k).travel _)).compare
      ((h.travel v).seq (travel_rep_id _ _)) (same_more_test ..) (h.more_ray k)

lemma vec_regauge {a : Gauge X.raw} (ha : a.Over (C.inBlock X.support)) (v) :
    (h.regauge ha).vec v = (h.vec v).ap (g.push.map a.hom) :=
  Vec.push_injective (reps _) <|
    ((h.regauge ha).travel v).congr ((h.travel v).rep_ap _) (h.regauge_ray ha)

lemma ap_send (f : x.secG g ⟶ y.secG g) (v) :
    (h.vec v).ap (h.send l f) = l.vec (v.ap f) :=
  Vec.push_injective (reps _) <|
    ((h.travel v).rep_ap _).congr (l.travel (v.ap f)).pre (h.send_ray l f).symm

lemma vec_cmp {p : W.vpG g} (r : RepBy (x.secG g) p) (v) :
    h.vec v = (Vec.push (VP.eval i) (r.vec v)).ap (h.cmp r).hom := by
  rw [vec, ← h.post_change_cmp r, RepBy.vec_post]
  rw [← RepBy.vec_change]

@[simp] lemma vec_zero : h.vec 0 = 0 := by simp [vec]

@[simp] lemma vec_add (v w) : h.vec (v + w) = h.vec v + h.vec w := by simp [vec]

@[simp] lemma vec_neg (v) : h.vec (-v) = -h.vec v := by simp [vec]

@[simp] lemma vec_sub (v w) : h.vec (v - w) = h.vec v - h.vec w := by simp [vec]

@[simp] lemma vec_sum {ι : Type*} (s : Finset ι) (v : ι → Vec (x.secG g)) :
    h.vec (∑ j ∈ s, v j) = ∑ j ∈ s, h.vec (v j) := by simp [vec]


private lemma presentation (hx : x.SoundG g) :
    ∃ p, Nonempty (RepBy (x.secG g) p) :=
  RepBy.exists_repBy (hx.blank.pm.repr hx.conc)

private lemma over_sound (hx : x.SoundG g) (v) :
    (h.vec v).hom.over (g.live (W.support i)) := by
  obtain ⟨p,⟨r⟩⟩ := presentation hx
  rw [h.vec_cmp r]
  exact ((r.vec v).hom.over i).comp (h.cmp_over r).1

lemma vec_over (v) : (h.vec v).hom.over (g.live (W.support i)) := by
  let s := W.spotStep i
  let e := s.match_box x
  have m := W.covers_spot i
  have k := (h.valid.sees X (m.mono h.subset) ((e.addr ()).symm.trans h.addr)).push g
  rw [← vec_step s h k e]
  exact k.over_sound (k.sound m.one) _


lemma span_vec (hx : x.SoundG g) : Vec.Span (Set.range h.vec) := by
  obtain ⟨p,⟨r⟩⟩ := presentation hx
  apply (((Vec.span_univ p).push (VP.eval i)).iso (h.cmp r)).mono
  rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
  obtain ⟨w,rfl⟩ := r.vec_surjective v
  exact ⟨w,h.vec_cmp r w⟩

lemma detect (hx : x.SoundG g) {Z : Raw g.K} {f a : X.rawG g ⟶ Z}
    (e : ∀ v, (h.vec v).ap f = (h.vec v).ap a) : f = a :=
  (h.span_vec hx).ext (Vec.span_univ _) (by rintro _ ⟨v,rfl⟩; exact e v)

lemma send_eq_of_vec (hx : x.SoundG g)
    {f : x.secG g ⟶ y.secG g} {a : X.rawG g ⟶ Y.rawG g}
    (e : ∀ v, l.vec (v.ap f) = (h.vec v).ap a) :
    h.send l f = a :=
  h.detect hx (fun v => (h.ap_send l f v).trans (e v))

lemma vec_injective (one : Subsingleton W.α) : Function.Injective h.vec := by
  obtain ⟨p,⟨r⟩⟩ := presentation (h.sound one)
  intro v w eq
  rw [h.vec_cmp r,h.vec_cmp r] at eq
  have e := Vec.ap_injective _ eq
  apply r.vec_inj.mp
  exact Vec.ext (VP.Hom.ext fun j => by
    rw [one.elim j i]
    exact congrArg Vec.hom e)

lemma send_injective (one : Subsingleton W.α) : Function.Injective (h.send l) := by
  obtain ⟨_,⟨r⟩⟩ := presentation (h.sound one)
  obtain ⟨_,⟨s⟩⟩ := presentation (l.sound one)
  intro f a e
  exact r.spanned.ext s.spanned (fun v _ =>
    l.vec_injective one (by rw [← h.ap_send,← h.ap_send,e]))


private lemma lift [g.plot.HasPoints] {p : W.vpG g} {w : Vec (p.raw i)}
    (hw : w.hom.over (g.live (W.support i))) :
    ∃ v : Vec p, Vec.push (VP.eval i) v = w := by
  let w' : Vec ((VP.evalOver i).obj p) := Vec.mk (RawOver.liftHom w.hom hw)
  obtain ⟨v,hv⟩ := Vec.push_surjective (VP.evalOver i) w'
  exact ⟨v, Vec.ext (congrArg (fun z => z.hom.raw) hv)⟩

lemma mem_vec [g.plot.HasPoints] (hx : x.SoundG g) {w : Vec (X.rawG g)}
    (hw : w.hom.over (g.live (W.support i))) :
    ∃ v, h.vec v = w := by
  obtain ⟨p,⟨r⟩⟩ := presentation hx
  obtain ⟨v,hv⟩ := lift (w := w.ap (h.cmp r).inv) (hw.comp (h.cmp_over r).2)
  exact ⟨r.liftVec v,by rw [h.vec_cmp r,r.vec_liftVec,hv,Vec.ap_hom_ap_inv]⟩

include h in
lemma raw_over : (X.rawG g).over (g.live (W.support i)) := by
  have e := h.send_over h (𝟙 _)
  rw [h.send_id] at e
  exact e

end Box.SeesG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
