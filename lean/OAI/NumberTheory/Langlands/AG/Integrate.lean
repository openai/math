module

public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Integration with respect to a bivariant operation
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
variable {X Y Z T U : C} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
variable {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

/-- For proper `f : Y ⟶ X`, integrate a cohomology class from Y to X relative
to an operation `α` (oriented pullback). -/
@[expose] def integral (α : Op f) : A Y →ₗ[ℚ] A X :=
  (postₗ f (Category.comp_id f)).comp (thenAsₗ (Category.id_comp f) α)

lemma integral_def (α : Op f) (a : A Y) :
    α.integral a =
      (α.thenAs a (Category.id_comp f)).post f (Category.comp_id f) := rfl

lemma HasDegree.integral {α : Op f} {a : A Y} {i j : ℤ}
    (ha : α.HasDegree i) (hd : a.HasDegree j) :
    (α.integral a).HasDegree (i + j) :=
  (ha.thenAs hd (Category.id_comp f)).post _

lemma cap_integral [Good T] [Good U] (α : Op f) (hf : BProper f)
    (sq : IsPullback v p f u) (a : A Y) (x : CH T) :
    A.cap u (α.integral a) x = push p (A.cap v a (α.act sq x)) := by
  rw [integral_def, A.cap_apply, post_act _ hf (.id _) _ sq (Category.comp_id p) sq,
    thenAs_act _ _ hf.rep (.id _) sq (.id_vert v) (Category.id_comp p)]
  rfl

lemma pull_integral (α : Op f) (hf : BProper f)
    (sq : IsPullback v p f u) (a : A Y) :
    A.pull u (α.integral a) = (α.base sq).integral (A.pull v a) := by
  rw [integral_def, A.pull_apply,
    post_base _ hf (.id _) _ sq (Category.comp_id p) sq,
    thenAs_base _ _ hf.rep (.id _) sq (.id_vert v) (Category.id_comp p)]
  rfl

lemma integral_pull_mul (α : Op f) (hf : BProper f) (a : A X) (b : A Y) :
    α.integral (A.pull f a * b) = a * α.integral b := by
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,sq⟩ := obtain_pb f u
  have := hf.rep sq
  rw [map_mul (A.cap u), Module.End.mul_apply, cap_integral _ hf sq, cap_integral _ hf sq,
    A.cap_push (hf.base sq), map_mul, Module.End.mul_apply, A.cap_pull, sq.w]

lemma integral_thenAs (α : Op f) (β : Op g) (hf : BProper f) (hg : BProper g)
    (e : g ≫ f = h) (c : A Z) :
    (α.thenAs β e).integral c = α.integral (β.integral c) := by
  subst h
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  obtain ⟨V,w,q,t⟩ := obtain_pb g v
  have := hf.rep s
  have := hg.rep t
  rw [cap_integral _ (hg.comp hf) (t.paste_vert s), cap_integral _ hf s, cap_integral _ hg t,
    push_comp (hg.base t) (hf.base s), thenAs_act _ _ hf.rep hg.rep s t rfl]

lemma integral_post (α : Op h) (hf : BProper f) (hg : BProper g)
    (e : g ≫ f = h) (b : A Y) :
    (α.post g e).integral b = α.integral (A.pull g b) := by
  subst h
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  obtain ⟨V,w,q,t⟩ := obtain_pb g v
  have := hf.rep s
  have := hg.rep t
  rw [cap_integral _ hf s, post_act _ hg hf.rep s t rfl (t.paste_vert s),
    cap_integral _ (hg.comp hf) (t.paste_vert s), A.cap_push (hg.base t),
    push_comp (hg.base t) (hf.base s), A.cap_pull, t.w]

lemma _root_.OAI.NumberTheory.Langlands.AG.BEquiv.integral_one (eq : BEquiv f) : eq.op.integral 1 = 1 := by
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  have := eq.proper.rep s
  rw [cap_integral _ eq.proper s, map_one, map_one, Module.End.one_apply,
    Module.End.one_apply, eq.push_op]

end OAI.NumberTheory.Langlands.AG.Op
