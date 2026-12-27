module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.KnotVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RelaxedStrict

/-!
# Reading tensor product coordinates in VP
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
open CategoryTheory

variable {R : Type*} [Ring R] {I : Type} {L : Plot R} {b : Budget I}
variable {S T U : I → Subring R} {X X' : VP L b S} {Y Y' : VP L b T} {Z Z' : VP L b U}

/-- Strictness from a concrete object via controlled retraction. -/
lemma IsConcrete.retract (hz : Z.IsConcrete) {f : Z' ⟶ Z} {g : Z ⟶ Z'}
    (r : f ≫ g = 𝟙 _) (hf : L.Good b (matrices f.raw)) (hg : L.Good b (matrices g.raw)) :
    Z'.RelaxedStrict := by
  intro p hp
  unfold matrices at hf hg
  rw [← present_taut] at hf hg
  rw [show (fun _ => 𝟙 _) = VP.Hom.raw (𝟙 Z') from rfl, ← r]
  exact ⟨chart_join hf (g.good hz hp), chart_join (f.good hp hz) hg⟩

variable {h : ∀ i, Cross (S i) (T i) (U i)}
variable (e : (tensor h).obj X Y ≅ Z)

/-- Actual tensor product coordinates read into a knot. -/
@[instance_reducible] def knot (i : I) : Knot (X.raw i) (Y.raw i) (Z.raw i) :=
  Knot.ofIso (h i) (A := X.overObj i) (B := Y.overObj i) ((eval i).mapIso e)

lemma knot_tight (i) : (knot e i).Tight := Knot.tight_ofIso ..

lemma knot_over (i) : (knot e i).Over (U i) := ⟨e.hom.over i, e.inv.over i⟩

lemma knot_tame (hx : X.IsConcrete) (hy : Y.IsConcrete) (hz : Z.IsConcrete) :
    Knot.Tame L b (knot e) :=
  ⟨(good_iff_concrete (hx.tensor h hy) hz _).mp e.hom.good,
    (good_iff_concrete hz (hx.tensor h hy) _).mp e.inv.good⟩

lemma relaxed_of_knot (hx : X.IsConcrete) (hy : Y.IsConcrete) (t : Knot.Tame L b (knot e)) :
    Z.RelaxedStrict :=
  (hx.tensor h hy).retract e.inv_hom_id t.inv t.hom

lemma knot_map (e' : (tensor h).obj X' Y' ≅ Z') (f : X ⟶ X') (g : Y ⟶ Y') (i) :
    (knot e i).map (knot e' i) (f.raw i) (g.raw i) =
      (e.inv ≫ (tensor h).map f g ≫ e'.hom).raw i :=
  rfl

lemma knot_vec (v : Vec X) (w : Vec Y) (i) :
    (knot e i).vec (Vec.push (eval i) v) (Vec.push (eval i) w) =
      Vec.push (eval i) ((Vec.prod (tensor h) v w).ap e.hom) :=
  rfl

lemma knot_eq {i} {K : Knot (X.raw i) (Y.raw i) (Z.raw i)} (hk : K.Tight)
    (eq : ∀ (v : Vec X) (w : Vec Y),
      (knot e i).vec (Vec.push (eval i) v) (Vec.push (eval i) w) =
        K.vec (Vec.push (eval i) v) (Vec.push (eval i) w)) :
    knot e i = K := by
  have span := ((Vec.span_univ X).prod (Vec.span_univ Y) (tensor h)).push (eval i)
  have a : e.hom.raw i = hk.iso.hom := by
    apply span.ext (Vec.span_univ _)
    rintro _ ⟨_,⟨v,_,w,_,rfl⟩,rfl⟩
    exact eq v w
  have m := congrArg Proj.Hom.matrix a
  exact (knot_tight ..).ext hk (Proj.Hom.ext_matrix m)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
