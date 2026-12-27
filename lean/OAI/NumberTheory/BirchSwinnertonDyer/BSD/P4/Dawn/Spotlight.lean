module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Coupling

/-!
# Positive coefficients and spectator projective models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open Category _root_.HomologicalComplex HomologicalComplex BSD.P4.Maneuver BSD.P4.Snake

namespace BSD.P4.Dawn
open Cell BiAdd
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v k l r s
variable {A B D : Room.{u,v,k,l,r,s}} {I J : Finset ℝ} {S : Scene ℝ Form}
  {p d : ℤ}



namespace Arc
variable (A) (x : Arc A.P p I)

/-- Positive model. -/
def shadow : A.View := (A.rep.mapHomologicalComplex _).obj x.curve

instance (n) : Projective ((x.shadow A).X n) :=
  A.proj_rep _

instance : CochainLower (x.shadow A) := (x.frame.map A.rep).lower
instance : CochainUpper (x.shadow A) := (x.frame.map A.rep).upper

abbrev lamp : Tracks.Replace A.rep x.curve (x.shadow A) :=
  Iso.refl _

lemma shaded (n) : A.rep.essImage ((x.shadow A).X n) :=
  ⟨x.curve.X n, ⟨((x.lamp A).term n).symm⟩⟩

end Arc

/-- Positive model data. -/
structure Seat (A : Room) (X : PosSys S A.Ch I) (p : ℤ) where
  x : Arc A.P p I
  stamps : Stamps A x.faces (A.picture X 0) p

namespace Seat
variable {X : PosSys S A.Ch I} (s : Seat A X p)

abbrev scene := s.x.shadow A
abbrev crest : (fan I).Crest (A.picture X 0) p s.scene :=
  ((s.x.frame.map A.rep).change s.stamps.nat).crest

abbrev coin := s.stamps.cell

include s in
lemma row : SingleRow (A.picture X 0) p :=
  fun i => (s.coin i).thin

def rise : Rising s.crest (A.day X) :=
  have := A.day_qi X
  (Rising.exists fan_deg_mono s.row s.crest (A.day X)).some

lemma π (n) (i : (fan I).Spots p n) :
    Tracks ((s.x.lamp A).term n) (s.coin i).iso.symm
      (s.x.frame.π n i) ((s.crest.parts n).π i) := by
  change (A.rep.map _ ≫ (s.coin i).iso.hom) ≫ (s.coin i).iso.inv =
    𝟙 _ ≫ A.rep.map _
  rw [assoc, Iso.hom_inv_id]
  erw [comp_id, id_comp]

lemma ι (n) (i : (fan I).Spots p n) :
    Tracks (s.coin i).iso.symm ((s.x.lamp A).term n)
      (s.x.frame.ι n i) ((s.crest.parts n).ι i) :=
  comp_id _

end Seat

/-- Positive joint model, stamps inferred a loft higher. -/
structure Balcony (A : Room) (X : PosSys S A.Ch I) (p d : ℤ) where
  x : Arc A.P p I
  stamps : Stamps A x.faces (A.picture X 0) (p+d)
  even : Even d

namespace Balcony
variable {X : PosSys S A.Ch I} (s : Balcony A X p d)

abbrev scene := s.x.shadow A
abbrev crest : (fan I).Crest (A.picture X 0) (p+d) ((loft d).obj s.scene) :=
  (((s.x.frame.map A.rep).change s.stamps.nat).rise s.even p).crest

abbrev coin := s.stamps.cell

include s in
lemma row : SingleRow (A.picture X 0) (p+d) :=
  fun i => (s.coin i).thin

def rise : Rising s.crest (A.day X) :=
  have := A.day_qi X
  have := loft_upper d s.scene
  have := loft_projective d s.scene
  (Rising.exists fan_deg_mono s.row s.crest (A.day X)).some

lemma π (n) (i : (fan I).Spots (p+d) n) :
    Tracks ((s.x.lamp A).term (n + -d)) (s.coin i).iso.symm
      (s.x.frame.π (n + -d) i) ((s.crest.parts n).π i) := by
  change (A.rep.map _ ≫ (s.coin i).iso.hom) ≫ (s.coin i).iso.inv =
    𝟙 _ ≫ A.rep.map _
  rw [assoc, Iso.hom_inv_id]
  erw [comp_id, id_comp]

end Balcony

/-- Negative vacuum, in particular producing the pure model Wick. -/
structure Ticket (A : Room) (Y : Bundle S A.Ch) (d : ℤ) where
  y : A.P
  coin : Stamp A y (A.view Y 0) d

namespace Ticket
variable {Y : Bundle S A.Ch} (t : Ticket A Y d)

abbrev credit := t.coin.native

def wick : Wick A.O (Y.obj.obj 0) d :=
  have := t.coin.proj
  (Wick.exists A.O t.coin.thin).some

abbrev light : t.wick.lamp.X d ≅ A.rep.obj t.y :=
  t.wick.prism ≪≫ t.coin.iso.symm

lemma prism : t.light.hom ≫ t.coin.iso.hom = t.wick.prism.hom := by
  erw [Iso.trans_hom, assoc, Iso.symm_hom, Iso.inv_hom_id, comp_id]

lemma paid : t.wick.decor.Fits t.credit t.light.hom :=
  Decor.Fits.comp (Decor.fits_along _ _) (t.coin.decorate_fits_inv _)

end Ticket

/-! ## Doorway to the endpoint theorem -/

namespace Door
open Tracks

variable {X : PosSys S A.Ch I} {Y : Bundle S B.Ch} {Z : PosSys S D.Ch J}
  (m : Socket Form A B D)
  (s : Seat A X p) (t : Ticket B Y d) (u : Balcony D Z p d)
  {w : I ⊆ J} (h : Hook w m.μ s.x t.y u.x)

/-- Comparing endpoint targets. -/
abbrev pass : Replace D.rep (stop m.μ s.x.curve t.y)
    (stop m.F s.scene (t.wick.lamp.X d)) :=
  .ofTerm (fun i => m.cmp.pair ((s.x.lamp A).term i) t.light)
    (fun _ => m.cmp.tracks ((s.x.lamp A).tracks_d ..) (.id _))

/-- The endpoint arrow on model objects, from Hook via `rep`. -/
def echo : u.scene ⟶ stop m.F s.scene (t.wick.lamp.X d) :=
  out (u.x.lamp D) (pass m s t) h.pull

lemma tracks : Tracks (u.x.lamp D) (pass m s t) h.pull (echo m s t u h) :=
  out_tracks ..

abbrev coin (i : Faces I) : Stamp D (m.μ.obj (s.x.faces.obj i) t.y)
    ((D.picture (Z.sub w) 0).obj i) (p+d) :=
  (u.coin _).along (h.bell i)

abbrev join (i) :=
  Stamp.join m (s.coin i) t.coin (coin m s t u h i)

lemma bell (i) :
    Tracks (m.cmp.pair (s.coin i).iso.symm t.coin.iso.symm)
      (u.coin (subfan w i)).iso.symm (h.bell i).hom (join m s t u h i) := by
  change (_ ≫ (D.rep.map _ ≫ (u.coin _).iso.hom)) ≫ (u.coin _).iso.inv = _
  erw [assoc, assoc (D.rep.map _), Iso.hom_inv_id, comp_id]
  rfl

lemma tracks_prism : Tracks t.light t.coin.iso.symm (𝟙 _) t.wick.prism.hom := by
  unfold Tracks
  rw [B.rep.map_id, comp_id]
  rfl

lemma sq (n) (i : (fan I).Spots (p+d) n) :
    (u.crest.parts n).π ⟨subfan w i, i.prop⟩ =
      (echo m s t u h).f (n + -d) ≫
        m.F.map ((s.crest.parts _).π ⟨i, by have := i.prop; omega⟩) t.wick.prism.hom ≫
        join m s t u h i :=
  (u.π n _).eq
    (((tracks m s t u h).term _).comp
      ((m.cmp.tracks (s.π _ ⟨i, by have := i.prop; omega⟩) (tracks_prism t)).comp
        (bell m s t u h i)))
    (h.square _ _).symm

variable (g : m.split.Plus X Y (Z.sub w))

/-- Calibration condition on the endpoint faces. -/
def Opens : Prop :=
  ∀ i, Stamp.Cross m (s.coin i) t.coin (coin m s t u h i)
    (m.raw (m.pane g i) .zero).hom

variable [∀ i, CochainLower ((A.picture X 0).obj i)] [CochainLower (A.view X.tuple 0)]
  [CochainLower (B.view Y 0)]

lemma endpoint (c : Opens m s t u h g) :
    Endpoint u.rise.tuple (D.see.map ((Z.res w).hom.app 0))
      (m.F.boxMap s.rise.tuple t.wick.shine ≫ (m.top g).hom)
      ((loft d).map (echo m s t u h) ≫ (loftStop m.F s.scene u.even t.wick.thin).hom) := by
  have day := D.day_qi (Z.sub w)
  have k := m.F.box_qi (.inl ⟨m.flat₁ (A.mild_rep (s.x.shaded A)), m.flat₂ (g.calm 0)⟩)
    s.rise.tuple t.wick.shine
  apply (D.port Z w).endpoint fan_deg_mono u.row u.rise s.rise u.even t.wick.thin
    t.wick.shine t.wick.spectra (m.through g) (μ := join m s t u h)
  · exact fun i => (c i).cup
  · intro n i
    change (u.crest.parts n).π ⟨subfan w i, i.prop⟩ ≫ homologyMap (𝟙 _) _ = _
    rw [homologyMap_id, comp_id]
    exact sq m s t u h n i

end Door

lemma calm_pix {X : PosSys S A.Ch I} (h : A.temp.CalmPos X) (i) :
    CochainLower ((A.picture X 0).obj i) :=
  A.lower (A.picture_mild _ h _ _)

lemma calm_tuple {X : PosSys S A.Ch I} (h : A.temp.CalmPos X) :
    CochainLower (A.view X.tuple 0) :=
  A.lower (h.tuple 0)

namespace Door
variable {X : PosSys S A.Ch I} {Y : Bundle S B.Ch} {Z : PosSys S D.Ch J}
  (s : Seat A X p) (t : Ticket B Y d) (u : Balcony D Z p d) {w : I ⊆ J}

lemma right (m : Merge Form A B D) (h : Hook w m.μ s.x t.y u.x)
    (g : m.split.Plus X Y (Z.sub w)) (calm : A.temp.CalmPos X)
    (c : Opens m.forward s t u h g) :
    Endpoint u.rise.tuple (D.see.map ((Z.res w).hom.app 0))
      (m.F.boxAll.map s.rise.tuple t.wick.shine ≫ (m.stamp g.tuple .zero).hom)
      ((loft d).map (echo m.forward s t u h) ≫
        (loftStop m.F s.scene u.even t.wick.thin).hom) := by
  have := calm_pix calm
  have := calm_tuple calm
  have : CochainLower (B.view Y 0) := B.lower (g.calm 0)
  erw [← m.boxAt_stamp]
  exact endpoint m.forward s t u h g c

lemma left (m : Merge Form B A D) (h : Hook w m.μ.flip s.x t.y u.x)
    (g : m.split.flip.Plus X Y (Z.sub w)) (calm : A.temp.CalmPos X)
    (c : Opens m.rev s t u h g) :
    Endpoint u.rise.tuple (D.see.map ((Z.res w).hom.app 0))
      (m.F.boxAll.map t.wick.shine s.rise.tuple ≫ (m.stamp g.tuple.flip .zero).hom)
      ((loft d).map (echo m.rev s t u h) ≫
        (loftStart m.F s.scene u.even t.wick.thin).hom) := by
  have := calm_pix calm
  have := calm_tuple calm
  have : CochainLower (B.view Y 0) := B.lower (g.calm 0)
  refine Endpoint.unflip (G := m.F) (u := t.wick.shine) (v := s.rise.tuple)
    (k := echo m.rev s t u h) (j := (m.stamp g.tuple.flip .zero).hom)
    (ed := u.even) (hu := t.wick.thin) ?_
  have k := endpoint m.rev s t u h g c
  erw [m.boxAt_rev g.tuple.flip .zero] at k
  exact k

end Door
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
