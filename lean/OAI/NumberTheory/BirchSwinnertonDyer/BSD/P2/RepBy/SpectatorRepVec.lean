module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

/-!
# Vectors in a presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
open SharedCat _root_.CategoryTheory CategoryTheory

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [HasVectors P] [HasVectors Q] [HasVectors R]

section
variable {X Y : Obj P} {x y : P}
variable (r : RepBy X x) (s : RepBy Y y)

/-- Write vectors in presented coordinates. -/
def vector : Vec X ≃+ Vec x := (refl (vunit P)).equiv r

def vec (v : Vec X) : Vec x := r.vector v
def liftVec (v : Vec x) : Vec X := r.vector.symm v

lemma rel_vec (v : Vec X) : (refl (vunit P)).Rel r v.hom (r.vec v).hom :=
  rel_send ..

lemma push_vec (v : Vec X) : Vec.push (reps P) (r.vec v) = v.ap r.iso.hom :=
  Vec.ext (((Category.id_comp _).symm).trans (r.rel_vec v).hom.symm)

lemma vec_eq {v : Vec X} {w : Vec x} :
    r.vec v = w ↔ v.ap r.iso.hom = Vec.push (reps P) w := by
  rw [← push_vec, (Vec.push_injective _).eq_iff]

lemma Rel.ap_vec {r : RepBy X x} {s : RepBy Y y} {f a}
    (h : r.Rel s f a) (v : Vec X) :
    (r.vec v).ap a = s.vec (v.ap f) :=
  Vec.ext (((r.rel_vec v).comp h).send.symm)

lemma ap_send (f : X ⟶ Y) (v : Vec X) :
    (r.vec v).ap (r.send s f) = s.vec (v.ap f) :=
  (r.rel_send s f).ap_vec v

@[simp] lemma liftVec_vec (v) : r.liftVec (r.vec v) = v := r.vector.symm_apply_apply _
@[simp] lemma vec_liftVec (v) : r.vec (r.liftVec v) = v := r.vector.apply_symm_apply _

lemma vec_surjective : Function.Surjective r.vec := r.vector.surjective

@[simp] lemma vec_inj {v w} : r.vec v = r.vec w ↔ v = w := r.vector.injective.eq_iff

@[simp] lemma vec_zero : r.vec 0 = 0 := map_zero r.vector

@[simp] lemma vec_add (v w) : r.vec (v + w) = r.vec v + r.vec w :=
  map_add r.vector _ _
@[simp] lemma vec_neg (v) : r.vec (-v) = - r.vec v :=
  map_neg r.vector _
@[simp] lemma vec_sub (v w) : r.vec (v - w) = r.vec v - r.vec w :=
  map_sub r.vector _ _
@[simp] lemma vec_sum {ι : Type*} (s : Finset ι) (v : ι → Vec X) :
    r.vec (∑ i ∈ s, v i) = ∑ i ∈ s, r.vec (v i) :=
  map_sum r.vector _ _

lemma ap_back (a : x ⟶ y) (v : Vec x) :
    (r.liftVec v).ap (r.back s a) = s.liftVec (v.ap a) := by
  apply s.vector.injective
  change s.vec _ = s.vec _
  rw [← (r.rel_back s a).ap_vec]
  simp

@[simp] lemma vec_pre (e : Y ≅ X) (v) : (r.pre e).vec v = r.vec (v.ap e.hom) := by
  simpa using (r.rel_pre e).ap_vec v

@[simp] lemma vec_post (e : x ≅ y) (v) : (r.post e).vec v = (r.vec v).ap e.hom := by
  simpa using ((r.rel_post e).ap_vec v).symm

lemma ap_cmp (t : RepBy X y) (v) : (r.vec v).ap (r.cmp t).hom = t.vec v := by
  simpa using (r.rel_cmp t).ap_vec v

@[simp] lemma vec_refl (v : Vec x) : (refl x).vec (Vec.push (reps P) v) = v :=
  vec_eq .. |>.mpr (Vec.ap_id _)

@[simp] lemma vec_change (F : P ⥤ Q) [F.Additive] [Vec.Push F] (v) :
    (r.change F).vec (Vec.push (Obj.change F) v) = Vec.push F (r.vec v) := by
  rw [vec_eq, ← Obj.vec_change_reps, push_vec]
  exact Vec.push_ap (Obj.change F) v r.iso.hom

variable [VectorSpan P]

include r in
lemma spanned [VectorSpanned P] : Vec.Spanned X :=
  (Obj.spanned_iff X).mpr r.represented

lemma span {s : Set (Vec x)} (h : Vec.Span s) :
    Vec.Span (r.liftVec '' s) := by
  apply ((h.push (reps P)).iso r.iso.symm).mono
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨v,hv,?_⟩
  rw [← r.vec_inj, vec_liftVec]
  symm
  exact (vec_eq _).mpr (Vec.ap_hom_ap_inv ..)

lemma vec_ext [VectorSpanned P] {r s : RepBy X x} (h : ∀ v, r.vec v = s.vec v) :
    r = s :=
  RepBy.ext (Iso.ext (r.spanned.ext (refl _).spanned (fun v _ => by
    rw [← push_vec, ← push_vec, h])))

end

variable {X : Obj P} {Y : Obj Q} {x : P} {y : Q}

@[simp] lemma vec_day (r : RepBy X x) (s : RepBy Y y)
    (μ : BiAdd P Q R) [Vec.Prod μ] (v w) :
    (r.day s μ).vec (Vec.prod μ.day v w) = Vec.prod μ (r.vec v) (s.vec w) := by
  rw [vec_eq, ← Obj.vec_day_reps, push_vec, push_vec]
  exact Vec.prod_ap μ.day v w r.iso.hom s.iso.hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
