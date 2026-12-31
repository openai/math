module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Lantern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Wick.Ignite

/-! Chern class calculation from Kummer and crystal. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Inf

variable {R A : Type} [CommRing R] [CommRing A]

abbrev string (s : R) (d) := (coeff s d).extend
abbrev lower {s t : R} {d e} (h : t ∣ s) (l : e ≤ d) :
    (string s d).Hom (string t e) := (drop h l).extend

namespace Wick

variable {X : Spc} (u : X ⟶ spec R)

abbrev Kindles (s : R) : Prop :=
  Coeff.LocalSES zariski ((inclU s).extend.pull u) ((projU s).extend.pull u)

def Port : Prop :=
  ∀ ⦃U⦄ (v : U ⟶ X), properSite.Chart v → ∀ s, Kindles (v ≫ u) s

lemma off (s : R) :
    (projU s).extend.comp (inclU s).extend = 0 := by
  ext U v i z
  apply (redU s).ext_pt (v ≫ sp (.id R))
  intro A _ x
  rw [Coeff.Hom.comp_app,Cx.Hom.comp_f,AddMonoidHom.comp_apply,
    (projU s).at_app,(inclU s).at_app]
  exact ((ses _).comp _).trans (map_zero _).symm

variable {u} (o : Port u)

def light (o : Port u) (s) : Lantern ((string s 2).pull u) where
  J := (gr s 1).extend.pull u
  Box := (boxU s).extend.pull u
  Red := (redU s).extend.pull u
  j := (injectGr s 1).extend.pull u
  incl := (inclU s).extend.pull u
  proj := (projU s).extend.pull u
  seed := (seed s).pull u
  zero := congrArg (·.pull u) (off s)
  ok _ v hv := o v hv s

def beacon (s) (z) := (light o s).flame z

variable {s t : R}

lemma square {A B C D : AffCoeff R}
    (f : A.Hom B) (g : B.Hom D) (a : A.Hom C) (b : C.Hom D)
    (h : ∀ {A} [CommRing A] (x : R →+* A) (i z),
      (g.app x).f i ((f.app x).f i z) = (b.app x).f i ((a.app x).f i z)) :
    g.extend.comp f.extend = b.extend.comp a.extend := by
  ext U v i z
  apply D.ext_pt (v ≫ sp (.id R))
  intro R _ x
  simp only [Coeff.Hom.comp_app,Cx.Hom.comp_f,AddMonoidHom.comp_apply]
  rw [g.at_app,f.at_app,b.at_app,a.at_app]
  exact h ..

lemma beacon_lower (h : t ∣ s) (z) :
    ((lower h (le_refl 2)).pull u).HH zariski 2 (beacon o s z) = beacon o t z :=
  (light o s).flame_change (light o t) _ ((grDrop h).extend.pull u)
    ((boxDrop h).extend.pull u) ((redDrop h).extend.pull u)
    (congrArg (·.pull u) (square _ _ _ _ (incl_drop h)))
    (congrArg (·.pull u) (square _ _ _ _ (proj_drop h)))
    (congrArg (·.pull u) (square (injectGr s 1) (drop h le_rfl)
      (grDrop h) (injectGr t 1) (by intros; rfl)))
    (congrArg (·.pull u) (seed_drop h)) z

variable {n : ℕ} (k : s ∣ (n : R))

lemma beacon_matches_raw (c : Spark X n) (f : (cache X (.residue n)).Hom ((string s 2).pull u))
    (w : ((gr s 1).extend.val u).X 0)
    (cw : ((gr s 1).extend.val u).d 0 w = 0) (kw : n • w = 0)
    (iw : ((inclU s).extend.app u).f 0 w = ((pow k).app u).f 0 c.root)
    (jw : ((injectGr s 1).extend.app u).f 0 w = item f 1)
    {x z} (h : c.Lit x z) : Matches f x (beacon o s z) :=
  (light o s).flame_matches h ((pow k).pull u)
    (congrArg (·.pull u) (pow_square k)) f w cw kw iw jw

variable (r : R →+* A)

lemma incl_inj (s : R) (i) : Function.Injective (((inclU s).extend.app (sp r)).f i) := by
  intro x y h
  apply (((gr s 1).ev_bijective r i).1)
  apply (ses (dg s 1 r) i).inj
  have e := congrArg (((boxU s).ev r).f i) h
  erw [(inclU s).at_app (sp r) (𝟙 _), (inclU s).at_app (sp r) (𝟙 _)] at e
  exact e

variable (c : Spark (spec A) n)
    (f : (cache (spec A) (.residue n)).Hom ((string s 2).pull (sp r)))

/-- Condition in the envelope over A. If z lifts the root, the crystal element
must be z^n-1. -/
def Touch : Prop :=
  ∃ z, Env.red s 1 r (V 0) z = Red.mk s r (val (Gm.test (𝟙 _) c.root)) ∧
    entry s 2 r 0 (((coeff s 2).ev r).f 0 (item f 1)) = z^n - 1

lemma touch_pow (h : Touch r c f) :
    1 + entry s 2 r 0 (((coeff s 2).ev r).f 0 (item f 1)) =
      val (((boxU s).ev r).f 0 (((pow k).app (sp r)).f 0 c.root)).down := by
  rw [pow_eval]
  obtain ⟨z,hz,e⟩ := h
  rw [e,add_sub_cancel]
  have zu : IsUnit z := is (Env.tube s 1 r _) (by
    change IsUnit (Env.red s 1 r _ z)
    rw [hz]
    exact (Gm.test (𝟙 _) c.root).toMul.isUnit.map _)
  exact congrArg val (same r k 0 (Additive.ofMul zu.unit) (pick s r (Gm.test _ c.root))
    (by rw [pick_red]; exact ext hz))

lemma pre :
    ∃ w : ((gr s 1).extend.val (sp r)).X 0, ((inclU s).extend.app (sp r)).f 0 w = ((pow k).app (sp r)).f 0 c.root := by
  let b := ((pow k).app (sp r)).f 0 c.root
  have e := congrArg (fun x => (x.app (sp r)).f 0 c.root) (pow_square k)
  change ((projU s).extend.app (sp r)).f 0 b = ((seed s).app (sp r)).f 0 (n • c.root) at e
  rw [c.kill,map_zero] at e
  obtain ⟨y,hy⟩ := (ses (dg s 1 r) 0).exact (((boxU s).ev r).f 0 b) |>.mp
    (((projU s).at_app (sp r) (𝟙 _) _ b).symm.trans (by rw [e]; exact map_zero _))
  obtain ⟨w,rfl⟩ := ((gr s 1).ev_bijective r 0).2 y
  exact ⟨w, ((boxU s).ev_bijective r 0).1
    (((inclU s).at_app (sp r) (𝟙 _) _ w).trans hy)⟩

lemma earn (t : Touch r c f) (w)
    (e : ((inclU s).extend.app (sp r)).f 0 w = ((pow k).app (sp r)).f 0 c.root) :
    ((injectGr s 1).extend.app (sp r)).f 0 w = item f 1 := by
  apply ((coeff s 2).ev_bijective r 0).1
  apply (entry ..).injective
  apply add_left_cancel (a := 1)
  erw [touch_pow k r c f t, ← e, (inclU s).at_app (sp r) (𝟙 _) 0 w,
    (injectGr s 1).at_app (sp r) (𝟙 _) 0 w]
  rfl

include k in
lemma beacon_matches (t : Touch r c f) (v : X ⟶ spec A)
    (o : Port (v ≫ sp r)) {x z} (h : (c.pull v).Lit x z) :
    Matches (f.pull v) x (beacon o s z) := by
  obtain ⟨w,e⟩ := pre k r c
  have cw : ((gr s 1).extend.val (sp r)).d 0 w = 0 := by
    apply incl_inj r s
    erw [map_zero, ← Cx.Hom.comm, e, Cx.Hom.comm]
    exact map_zero (((pow k).app (sp r)).f _)
  have kw : n • w = 0 := by
    apply incl_inj r s
    erw [map_zero,map_nsmul,e,← map_nsmul,c.kill,map_zero]
    rfl
  let g := (gr s 1).extend.r (sp r) v
  refine beacon_matches_raw o k (c.pull v) (f.pull v) (g.f 0 w) ?_ ?_ ?_ ?_ h
  · rw [Cx.Hom.comm,cw,map_zero]
  · rw [← map_nsmul,kw,map_zero]
  · refine ((inclU s).extend.natural (sp r) v 0 w).symm.trans ?_
    rw [e]
    exact (pow k).natural (sp r) v 0 c.root
  · refine ((injectGr s 1).extend.natural (sp r) v 0 w).symm.trans ?_
    rw [earn k r c f t w e,item_pull]
    rfl

end Wick
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
