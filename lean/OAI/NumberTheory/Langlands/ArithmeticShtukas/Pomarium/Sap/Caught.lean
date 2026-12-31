module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge

/-! # We can check squares of catchEdge by year -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications PIT Shuttle Filter

variable {I : Type} {M : Machine I} {H : Hedge M} {V : Viewer M}

variable {x y z : Grain M.N}

lemma catchYear_seq (V : Viewer M) (f : Shoot M x y) (g : Shoot M y z) (i) :
    Ent.seq (catchYear V f i) (catchYear V g i) =
      catchYear V (f.seq g) i := by
  apply Car.ext
  simp only [catchYear, Shoot.val, Shoot.seq, Ent.seq, Car.arr_thenTo, Car.arr_mk, Car.act,
    Bench.Eye.map_seq, Bench.Eye.map_wr, Bench.Eye.map_passive]

lemma catchYear_id (V : Viewer M) (x : Grain M.N) (i) :
    catchYear V (.id _ x) i = Ent.id .. := by
  simp only [catchYear, Shoot.val, Shoot.id, Ent.id, Ent.ofEq]
  apply Car.ext
  generalize_proofs h
  generalize (x.atom i).g - (x.atom i).g = d at *
  subst d
  simp only [Car.arr_mk, Car.regrade_rfl, Car.arr_pure, Bench.Eye.map_seq, Bench.Eye.map_aid,
    Bench.Eye.map_passive]

variable {a b b' c : Raw H V}

lemma yearCatch_comp (f : H.Arrow a.grain b.grain) (g : H.Arrow b.grain c.grain) :
    ∀ᶠ i in H.st.U.f, Yard.year (catchEdge a b f ≫ catchEdge b c g) i =
      catchYear V (f.shoot.seq g.shoot) i := by
  filter_upwards [Yard.year_comp (catchEdge a b f) (catchEdge b c g),
    yearCatch (a := a) (b := b) f, yearCatch (a := b) (b := c) g] with i hi hf hg
  rw [hi, hf, hg, catchYear_seq]

lemma catch_square (f : H.Arrow a.grain b.grain) (g : H.Arrow b.grain c.grain)
    (f' : H.Arrow a.grain b'.grain) (g' : H.Arrow b'.grain c.grain)
    (h : Shoot.Same H.st.U (f.shoot.seq g.shoot) (f'.shoot.seq g'.shoot)) :
    catchEdge a b f ≫ catchEdge b c g = catchEdge a b' f' ≫ catchEdge b' c g' := by
  apply Yard.year_ext
  filter_upwards [yearCatch_comp (a := a) (b := b) (c := c) f g,
    yearCatch_comp (a := a) (b := b') (c := c) f' g', h] with i e e' h
  rw [e, e', catchYear, h]
  rfl

lemma catch_twice (f : H.Arrow a.grain b.grain) (g : H.Arrow b.grain a.grain)
    (h : f.shoot.seq g.shoot = .id _ _) :
    catchEdge a b f ≫ catchEdge b a g = 𝟙 a := by
  apply Yard.year_ext
  filter_upwards [yearCatch_comp (a := a) (b := b) (c := a) f g, Yard.year_id a] with i e t
  rw [e, t, h, catchYear_id]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
