module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Scale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Wing

/-!
# Sounding two years together

Criterion for compatibility of the two raw actions. To compare
on a raw arrow, move the meter readings between the years. On the
sensor side one only has to check compatibility on raw arrows of
the joint script presentation. These in turn can be checked by
annual calculation. This avoids extending a global comparison over
a family of sensors.

Provides a stitched pair of actions in a `Wing`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG DG.Brand Hall Octave

set_option backward.isDefEq.lazyProjDelta false

section Word

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- Tracking two readings. -/
def Tracks (F G : C ⥤ D) (w : C → Brand D) : Prop :=
  ∀ {x y} (u : x ⟶ y), Across (w x) (w y) (F.map u) (G.map u)

lemma Tracks.fits {F G : C ⥤ D} {w} (t : Tracks F G w) (x) :
    Fits (w x) (F.obj x) (G.obj x) := (t (𝟙 x)).left

end Word

namespace Duet

variable {X U Y X' U' Y' : DGCat.{0}}
    [Stable X] [Stable U] [Stable Y] [Stable X'] [Stable U'] [Stable Y']
    {J : DGCat.{0}} {r : Type} [SmallCategory r]
    (o : Octave X U Y) (o' : Octave X' U' Y')
    (g : Enh X X') (h : Enh U U')

/-- Sensor bridge word, in the second meter's target. -/
def bridge
    (d : o.Score J r) (d' : o'.Score J r)
    (F : r → Enh X U) (F' : r → Enh X' U') (w : r → Brand (Enh X U'))
    (i : o.choir.Index) (i' : o'.choir.Index) (ξ : Brand X'.Obj)
    (p : o.stops.Pos) (p' : o'.stops.Pos)
    (t : o.tuner.Label) (t' : o'.tuner.Label)
    (G : o.tuner.Z.Obj ⥤ o'.tuner.Z.Obj) (m : U.Obj → Brand o'.tuner.Z.Obj)
    (q : r) : Brand o'.tuner.Z.Obj :=
  (Brand.map G (d.word (i,p) t q))⁻¹ *
    (m ((F q).ob (o.vv i)) *
     (Brand.map (o'.note p' t')
        (vertex (o.vv i) (w q) * push (F' q) ξ) *
      d'.word (i',p') t' q))

structure Resonant (a : r ⥤ J.Obj)
    (d : o.Score J r) (d' : o'.Score J r)
    (F : r → Enh X U) (F' : r → Enh X' U')
    (w : r → Brand (Enh X U')) : Prop where
  bound : o.x.MapBounded o'.x g.h
  fits (q) : Fits (w q) (h.comp (F q)) ((F' q).comp g)
  compare (i) :
    ∃ i' ξ, Fits ξ (g.ob (o.vv i)) (o'.vv i') ∧ ∀ p' t', ∃ p t G m,
      Tracks (o.note p t ⋙ G) (h.h ⋙ o'.note p' t') m ∧
      Tracks (a ⋙ (d.scan (i,p) t).h ⋙ G) (a ⋙ (d'.scan (i',p') t').h)
        (bridge o o' d d' F F' w i i' ξ p p' t t' G m)

variable {o o' g h}
    {a : r ⥤ J.Obj} {d : o.Score J r} {d' : o'.Score J r}
    {F : r → Enh X U} {F' : r → Enh X' U'}
    {w : r → Brand (Enh X U')}
    [RoofLaw]

lemma Resonant.ties (z : Resonant o o' g h a d d' F F' w)
    (t : o.Tuned) (t' : o'.Tuned)
    (c : ∀ q, o'.Clear (F' q)) (q r') :
    Ties o.choir.seed ((F' q).comp g) ((F' r').comp g) := by
  apply t'.up.ties t.rep t'.yp ((c q).bounded.pre z.bound) ((c r').bounded.pre z.bound)
  intro i j
  obtain ⟨i',_,e,_⟩ := z.compare i
  obtain ⟨j',_,f,_⟩ := z.compare j
  have n := (((c q).rings i').focus ((c r').rings j') t').noNeg
  exact n.of_iso (e.push (F' q)).iso.symm (f.push (F' r')).iso.symm

omit [RoofLaw] in
private lemma hor {C : Type} [SmallCategory C]
    {x y x' y' t u t' u' r s : C} {a b m n c d α β : Brand C}
    {f : x ⟶ y} {f' : x' ⟶ y'} {g : t ⟶ u} {g' : t' ⟶ u'} {k : r ⟶ s}
    (e : Across a b f f')
    (p : Across m n f k)
    (h : Across (a⁻¹ * (m * (α * c))) (b⁻¹ * (n * (β * d))) f' g')
    (i : Across c d g g') :
    Across α β k g :=
  across_strip' i (across_strip p (by simpa using e.trans h))

lemma Resonant.stitched (z : Resonant o o' g h a d d' F F' w)
    (t : o.Tuned) (t' : o'.Tuned)
    (c : ∀ q, o'.Clear (F' q))
    {x y : r} (u : x ⟶ y)
    {f : F x ⟶ F y} {f' : F' x ⟶ F' y}
    (k : ∀ i, d.Reads o.rail o.tuner.read a.obj F i (a.map u) ((o.rail.see i).map f))
    (k' : ∀ i, d'.Reads o'.rail o'.tuner.read a.obj F' i (a.map u) ((o'.rail.see i).map f')) :
    Across (w x) (w y) (postMap h f) (preMap g f') := by
  refine post_pre_reflect (z.ties t t' c x y) (z.fits x) (z.fits y) _ _ fun i => ?_
  obtain ⟨i',ξ,e,v⟩ := z.compare i
  have b q : Fits (vertex (o.vv i) (w q) * push (F' q) ξ)
      (h.ob ((F q).ob (o.vv i))) ((F' q).ob (o'.vv i')) :=
    ((z.fits q).vertex _).trans (e.push _)
  refine ⟨_,ξ,e,note_reflect t' ((c x).rings i') ((c y).rings i') (b x) (b y) fun p' j' => ?_⟩
  obtain ⟨p,j,G,m,r,s⟩ := v p' j'
  exact hor ((Dial_reads_note (k (i,p)) j).map G) (r _) (s u)
    (Dial_reads_note (k' (i',p')) j')

open Carousel

variable [Preadditive r] [Linear ℚ r]


lemma Resonant.stitch
    {A : Act (cpx r) X U} {A' : Act (cpx r) X' U'}
    (z : Resonant o o' g h a d d' (cells A).obj (cells A').obj w)
    (t : o.Tuned) (t' : o'.Tuned)
    (c : ∀ q, o'.Clear ((cells A').obj q))
    (m : d.Matches o.rail o.tuner.read a (cells A))
    (m' : d'.Matches o'.rail o'.tuner.read a (cells A')) :
    ∃ v, Fits v (send h A) (pull g A') ∧ ∀ q, vertex (cpx.single r q) v = w q := by
  refine cpxBrand w (fun x y => ?_) ?_
  · rw [send_cell, send_cell]
    exact (z.ties t t' c x y).noNeg.of_iso (z.fits x).iso.symm (z.fits y).iso.symm
  · intro x y u
    rw [send,pull,cells_post,cells_post, Strict.enh_h,Functor.comp_map,Functor.comp_map]
    exact (z.stitched t t' c u (m u) (m' u)).adapt (postMap_aligned ..) (preMap_aligned ..)

end Duet

open Carousel Probe LatticeModifications Cache Duet

variable {J : DGCat.{0}} [Stable J] {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {X U Y : Pier} [Stable X.A] [Stable U.A] [Stable Y.A] [Stable X.O] [Stable U.O] [Stable Y.O]
    [RoofLaw] [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {o : Octave X.A U.A Y.A} {o' : Octave X.O U.O Y.O}
    {d : o.Score J r} {d' : o'.Score J r}
    {f : r → Leg X U} {e : Leg U Y}

/-- Play both octaves as one wing. -/
theorem fly {p : Price J.triCat} {a : Enh (cpx r) J}
    (t : o.Tuned) (t' : o'.Tuned) (c : p.DirectComplete)
    (h : o.Plays p (cells a) (fun q => (f q).a) d)
    (h' : o'.Plays p (cells a) (fun q => (f q).o) d')
    (z : Resonant o o' X.η U.η (cells a) d d'
      (fun q => (f q).a) (fun q => (f q).o) (fun q => (f q).tag))
    {Ω : M} {q : r} {k : Row M J.Obj} {l w l' w'}
    (fare : o.Fare Ω d k q (f q).a e.a l w)
    (fare' : o'.Fare Ω d' k q (f q).o e.o l' w')
    {s : Keel (cpx r) J M} (sail : s.Sails a (cpx.single r q) k p) :
    ∃ b : Wing r s.K X U Y, b.Flies f e s.S s.j o.y o'.y ∧
      PaySrc (charge b.bodyA s.κ) l (b.paysA e q * w) ∧
      PaySrc (charge b.bodyO s.κ) l' (b.paysO e q * w') := by
  obtain ⟨A,g,m,G,u,pA,cA⟩ := h.perform t c fare sail
  obtain ⟨A',g',m',G',u',pO,cO⟩ := h'.perform t' c fare' sail
  rw [← g, ← g'] at z
  obtain ⟨v,fits,tag⟩ := z.stitch t t' (by rw [g']; exact h'.clear) m m'
  let b : Wing r s.K X U Y :=
    ⟨A,A',v,fun _ => 1,fun _ => 1,G,G',u,u'⟩
  refine ⟨b,⟨fits,(fun x => ?_),pA,pO⟩,?_,?_⟩
  · have eq : b.cell x = f x := by
      unfold Wing.cell
      dsimp only [b]
      rw [g,g',tag]
    rw [eq]
    exact Leg.Compares.refl _
  · simpa only [Wing.paysA,b,map_one,mul_one] using cA
  · simpa only [Wing.paysO,b,map_one,mul_one] using cO

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
