module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBandRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation

/-!
# Smooth naturality on good bands

Prove naturality *without* requiring a qualification of the smooth map
by any propagation bounds. We use the same focusing test, but just on
the finite band. As an extra consequence we need shortness only for the
target: the sector arrow is available for the source too (not necessarily
strict), and the only reason to use a good band is for detection on the
target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace Ribbon.Valid

open _root_.CategoryTheory CategoryTheory Time Rays

variable {C : Context} {X Y Z : Ribbon}
    {K : Finset ℝ} {s : Times} {p : Nat.Primes}
    (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)

/-- Naturality for a sector on a prime's band, regardless
of whether either action is strict there. -/
def Chromatic (p : Nat.Primes) (s : Times) (f : X.wide C ⟶ Y.wide C) : Prop :=
  (hx.finitePrism p).cut s ≫ f.localMap (.finite p) =
    f.localMap (.finite p) ≫ (hy.finitePrism p).cut s

namespace Chromatic

variable {hx hy hz} {f : X.wide C ⟶ Y.wide C}

@[reassoc] lemma band (h : hx.Chromatic hy p s f) :
    (hx.finitePrism p).cut s ≫ f.localMap (.finite p) =
      f.localMap (.finite p) ≫ (hy.finitePrism p).cut s :=
  h

lemma comp (h : hx.Chromatic hy p s f)
    {g} (j : hy.Chromatic hz p s g) :
    hx.Chromatic hz p s (f ≫ g) := by
  rw [Chromatic, Wide.Hom.localMap_comp, h.band_assoc, j.band, Category.assoc]

@[reassoc] lemma app (h : hx.Chromatic hy p s f)
    (hp : X.ShortAt p) (hq : Y.ShortAt p) {k l a b}
    (hk : (f.localMap (.finite p)).Allows k a)
    (hl : (f.localMap (.finite p)).Allows l b) :
    (hx.bandPrism hp k l).cut s ≫ (f.localMap (.finite p)).app hk hl =
      (f.localMap (.finite p)).app hk hl ≫ (hy.bandPrism hq a b).cut s :=
  hx.bandPrism_app hy hp hq h hk hl

end Chromatic

lemma chromatic_of_sail {f : X.wide C ⟶ Y.wide C} {h : hx.atl.Lifts hy.atl f}
    (sq : hx.prism.cut s ≫ hx.sail hy f h = hx.sail hy f h ≫ hy.prism.cut s)
    (p : Nat.Primes) :
    hx.Chromatic hy p s f :=
  congrArg ((harbor C p).map) sq

lemma chromatic_restrict (w : X.Restrict Y)
    (hs : IsSector X.star.face s) (p : Nat.Primes) :
    hx.Chromatic hy p s (res C X Y) :=
  hx.chromatic_of_sail hy (hx.prism_restrict hy w hs) p

lemma chromatic (hq : Y.ShortAt p)
    (hxK : K ⊆ X.star.face) (hyK : K ⊆ Y.star.face)
    (hs : IsSector K s) {f : X.wide C ⟶ Y.wide C} (test : Testable K f) :
    hx.Chromatic hy p s f := by
  refine SectorProj.locality _ _ (hy.finitePrism_tight p)
    (@finitePrism_free _ _ _ hy hq _) hxK hyK ?_ hs
  intro t ε hε
  obtain ⟨r, pos, g, sq⟩ := test t ε hε
  let F := harbor C p
  let c := Y.clip_focus Y.star.face t r
  refine ⟨r/4, by positivity, SectorProj.locality_test _ _
    (F.map (spot hx K t ε)) (F.map (spot hy _ t r))
    (F.map (hy.unclip (hy.focus_stays ..) c)) (g.localMap (.finite p)) ?_ ?_ ?_⟩
  · exact congrArg F.map (hx.prism_trim_of_times (hx.focus_stays ..)
      (X.shrink_focus ..) (IsSector.ball.mono hxK) (X.times_focus t hxK hε))
  · exact congrArg F.map (hy.trim_unclip (hy.focus_stays ..) c)
  · exact congrArg (fun f => Wide.Hom.localMap f (.finite p)) sq

lemma chromatic_switch (w : X.Switch Y)
    (hs : IsSector X.star.face s) (hq : Y.ShortAt p) :
    hx.Chromatic hy p s (res C X Y) :=
  hx.chromatic hy hq Finset.Subset.rfl w.star.1 hs (hx.testable_switch hy w)

lemma chromatic_reset {v} (w : X.Reset Y v)
    (hs : IsSector X.star.face s) (hq : Y.ShortAt p) :
    hx.Chromatic hy p s (res C X Y) :=
  hx.chromatic hy hq Finset.Subset.rfl (by rw [w.star]) hs (hx.testable_reset hy w)

lemma chromatic_ktrivial {A : Primary}
    (st : X.star ≤ Y.star) (b : X.base ≤ Y.base) (k : A.obj.KTrivial) (q r)
    (hs : IsSector X.star.face s) (hq : Y.ShortAt p) :
    (hx.asPrim A q).Chromatic (hy.asPrim A r) p s
      (res C (X.prim A q) (Y.prim A r)) :=
  (hx.asPrim A q).chromatic (hy.asPrim A r) hq
    Finset.Subset.rfl st.1 hs (hx.testable_ktrivial hy st b k q r)

section Unary
variable {x y : Wrd Unit} {f : Matrix y.ι x.ι ℤ}

lemma chromatic_paint (u : Wrd.Unary x y f)
    (hs : IsSector X.star.face s) (hp : X.ShortAt p) :
    (hx.retag x).Chromatic (hx.retag y) p s
      (paint C (X.tag x) (X.tag y) f) :=
  (hx.retag x).chromatic (hx.retag y) hp Finset.Subset.rfl
    Finset.Subset.rfl hs (testable_paint (X:=X) hx u)

lemma chromatic_arrow (u : Wrd.Unary x y f)
    (e : x.coeff.IsEquivariant y.coeff f)
    (hs : IsSector X.star.face s) (hp : X.ShortAt p) :
    (hx.retag x).Chromatic (hx.retag y) p s
      (arrow C (X.tag x) (X.tag y) f) := by
  rw [← paint_eq_arrow (X:=X.tag x) (Y:=X.tag y) rfl e]
  exact hx.chromatic_paint u hs hp

lemma chromatic_coeff {A B : Primary} (m : A.obj ⟶ B.obj) (q)
    (hs : IsSector X.star.face s) (hp : X.ShortAt p) :
    (hx.asPrim A q).Chromatic (hx.asPrim B q) p s
      (arrow C (X.prim A q) (X.prim B q) m.matrix) :=
  hx.chromatic_arrow (.primary m q) m.isEquivariant hs hp

end Unary

lemma chromatic_remove {b : Branch} (w : b.Fits X Y)
    (hs : IsSector Y.star.face s) (hq : Y.ShortAt p) :
    hx.Chromatic hy p s (remove C X Y b) :=
  hx.chromatic hy hq w.le.1 Finset.Subset.rfl hs (w.run hx hy).testable

section Ghost
include hx
variable (S : Set ℝ)

/-- Variant returning Valid rather than Good. -/
lemma asGhost (v S) : (X.ghost v S).Valid C :=
  hx.ghost v S

lemma chromatic_ghost (v : Place ℚ)
    (hs : IsSector (X.ghost v S).star.face s) (hp : X.ShortAt p) :
    (hx.asGhost v S).Chromatic hx p s (res C (X.ghost v S) X) := by
  let a : (X.patch v.spare S).Valid C := hx.patch ..
  let w := Restrict.keep (X.patch v.spare S) S
  let y := (Reset.patch X v.spare S).symm
  rw [← (w.link (hx.asGhost v S) a).comp (y.link a hx)]
  exact ((hx.asGhost v S).chromatic_restrict a w hs p).comp
    (a.chromatic_reset hx y (hs.mono w.star.1) hp)

lemma finitePrism_ghost
    (hs : IsSector (X.ghost (.finite p) S).star.face s)
    (hp : X.ShortAt p) :
    (((hx.asGhost (.finite p) S).finitePrism p).cut s).Same
      ((hx.finitePrism p).cut s) :=
  (hx.ghost_eq _ S).square (hx.ghost_eq ..) (hx.chromatic_ghost _ _ hs hp).band

@[reassoc] lemma bandPrism_ghost
    (hs : IsSector (X.ghost (.finite p) S).star.face s)
    (hp : X.ShortAt p) (k l) :
    ((hx.asGhost (.finite p) S).bandPrism (hp.keep S) k l).cut s ≫
      eqToHom ((hx.ghost_eq (.finite p) S).B k l) =
    eqToHom ((hx.ghost_eq (.finite p) S).B k l) ≫ (hx.bandPrism hp k l).cut s :=
  (hx.finitePrism_ghost S hs hp).app_comm _ _ _ _

end Ghost
end Ribbon.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
