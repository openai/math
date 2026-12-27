module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Spotlight

/-!
# Negative wick: the model on the tape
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
variable {A B D : Room.{u,v,k,l,r,s}} {I J : Finset ℝ}
  {p : ℤ} {T : Theme}



abbrev horizon (T : Theme) (p : ℤ) := d T - p

namespace Notehead
variable {n : ℤ}

abbrev dot (a : Notehead T p n) : Dot T.A (horizon T p) (d T-n) :=
  ⟨a.a, a.mem, by have := a.note_eq; unfold note at this; unfold horizon; omega⟩

lemma gap (h : ¬ Nonempty (Notehead T p n)) :
    ¬ Nonempty (Dot T.A (horizon T p) (d T-n)) := by
  rintro ⟨q⟩
  apply h
  exact ⟨q.i, q.mem, by have := q.eqn; unfold horizon at this; unfold note; omega⟩

end Notehead

structure Spoke (A : Room) (T : Theme) (p : ℤ) where
  Y : NegSys T.scene A.Ch T.A
  back : ℤ → A.P
  off {n} : ¬ Nonempty (Notehead T p n) → IsZero (back n)
  coin {n} (a : Notehead T p n) :
    Stamp A (back n) (A.view (Y.v a.mem) (T.scene.prev T.A a.a)) (d T-n)

def Stamp.hush {x : A.P} (hx : IsZero x) {X : A.View} (hX : IsZero X) (b : ℤ) :
    Stamp A x X b where
  iso := (A.rep.map_isZero hx).iso ((homologyFunctor _ _ b).map_isZero hX)
  thin j _ := (homologyFunctor _ _ j).map_isZero hX

namespace Spoke
variable (w : Spoke A T p) {n : ℤ}

abbrev tape := w.Y.tape0 (horizon T p)

def ribbon : Tail (A.view w.Y.tuple 0) := w.tape.map A.see

abbrev wheel (a : Notehead T p n) := w.Y.spindle0 a.dot

lemma wheel_off (h : ¬ Nonempty (Notehead T p n)) : IsZero (w.ribbon.G (d T-n)) :=
  A.see.map_isZero (w.Y.tape0_off (Notehead.gap h))

open Classical in
def stamp (n : ℤ) : Stamp A (w.back n) (w.ribbon.G (d T-n)) (d T-n) :=
  if h : Nonempty (Notehead T p n) then
    (w.coin h.some).move (A.see.mapIso (w.wheel h.some).symm)
  else .hush (w.off h) (w.wheel_off h) _

lemma stamp_on (a : Notehead T p n) :
    w.stamp n = (w.coin a).move (A.see.mapIso (w.wheel a).symm) := by
  have h : Nonempty (Notehead T p n) := ⟨a⟩
  obtain rfl := Subsingleton.elim h.some a
  rw [stamp, _root_.dite_eq_left h]

abbrev model := w.ribbon.cell

abbrev key (n : ℤ) : w.model.X (d T-n) ≅ A.rep.obj (w.back n) :=
  (w.stamp n).iso.symm

lemma on_staff (T : Theme) (b : ℤ) : ∃ n, d T - n = b := ⟨d T - b, by omega⟩

lemma image (b) : A.rep.essImage (w.model.X b) := by
  obtain ⟨n,rfl⟩ := on_staff T b
  exact (w.stamp n).image

instance : w.ribbon.Prime where
  purity := by
    refine ⟨(w.Y.tape_finite _ (by simp)).map _, fun b => ?_⟩
    obtain ⟨n,rfl⟩ := on_staff T b
    exact (w.stamp n).thin
  proj b := A.projective (w.image b)

abbrev credit (a : Notehead T p n) := (w.coin a).native
abbrev paper (b) : Decor A.O (w.model.X b) := ornament A.O (w.tape.G b) b

lemma paid (a : Notehead T p n) :
    (w.paper (d T-n)).Fits (w.credit a) (w.key n).hom := by
  unfold key
  rw [w.stamp_on a]
  apply Decor.Fits.comp
  · exact Decor.Fits.homology (Decor.fits_map ..) _
  · exact (w.coin a).decorate_fits_inv _

lemma paper_d (i j) (h : i+1=j) :
    (w.paper i).Fits (w.paper j) (w.model.d i j) := by
  cases h
  rw [Tail.cell_d]
  exact (w.tape.mapExhibit A.O).fits_boundary i

lemma turn (n : ℤ) :
    (w.paper (d T-(n+1))).Fits (w.paper (d T-n)) (takeδ w.model (d T) n) :=
  (w.paper_d _ _ (by omega)).zsmul _

end Spoke

lemma settle {a b : A.P} {x y : A.H} {e : x ≅ A.rep.obj a} {k : y ≅ A.rep.obj b}
    {v : Decor A.O x} {r : Decor A.O y} {p : Credit A a} {q : Credit A b}
    {f : a ⟶ b} {g : x ⟶ y}
    (hv : v.Fits p e.hom) (hr : r.Fits q k.hom)
    (hg : v.Fits r g) (tr : Tracks e k f g) :
    p.Fits q (A.rep.map f) := by
  rw [← (e.inv_comp_eq).mpr tr.square]
  exact hv.inv.comp (hg.comp hr)

lemma Spoke.settled (w : Spoke A T p) {n} (a : Notehead T p (n+1)) (b : Notehead T p n)
    {f : w.back (n+1) ⟶ w.back n}
    (tr : Tracks (w.key _) (w.key _) f (takeδ w.model (d T) n)) :
    (w.credit a).Fits (w.credit b) (A.rep.map f) :=
  settle (w.paid a) (w.paid b) (w.turn n) tr

private lemma project {K C : Type*} [Category* C] [Preadditive C] {V : K → C} {U : C}
    (r : Parts V U) (h : ∀ i, Projective (V i)) : Projective U where
  factors f g _ := by
    refine ⟨r.desc (fun i => Projective.factorThru (r.ι i ≫ f) g), r.ι_ext (fun i => ?_)⟩
    rw [Parts.ι_desc_assoc, Projective.factorThru_comp]

lemma box_project {X : PosSys T.scene A.Ch I}
    (m : Merge Form A B D) (s : Seat A X p) (w : Spoke B T p) (n : ℤ) :
    Projective ((m.F.box s.scene w.model).X n) :=
  project (m.F.boxParts ..)
    (fun _ => D.projective (m.rep_product (s.x.shaded A _) (w.image _)))

/-! ## Painting: calibration at the grades -/

variable {X : PosSys T.scene A.Ch I} {G : PGrid T.scene D.Ch I T.A}
  {m : Socket Form A B D} {s : Seat A X p} {w : Spoke B T p}

abbrev Notehead.prev {n} (a : Notehead T p n) : Form := T.scene.prev T.A a.a

variable (m s w) in
structure Paint (g : m.split.GridX X w.Y G) where
  spot {n} (a : Notehead T p n) : m.Spot a.prev 0 a.prev a.prev
  coin {n} (a : Notehead T p n) (i : Faces I) :
    Stamp D (m.μ.obj (s.x.faces.obj i) (w.back n))
      ((D.picture (G.row a.mem) a.prev).obj i) (p+(d T-n))
  cross {n} (a : Notehead T p n) (i) :
    Stamp.Cross m (s.coin i) (w.coin a) (coin a i)
      (m.raw (m.pane (g.row a.mem) i) (spot a)).hom

namespace Paint
variable {g : m.split.GridX X w.Y G} (c : Paint m s w g)
  {n : ℤ}

abbrev credit (a : Notehead T p n) (i) := (c.coin a i).native

abbrev film (G : PGrid T.scene D.Ch I T.A) (p) (i) := G.swap.film (horizon T p) i

abbrev wheel (G : PGrid T.scene D.Ch I T.A) (a : Notehead T p n) (i) :=
  (G.swap.row (apex_in i)).spindle (forest_rays i) a.dot

lemma blank (i) (h : ¬ Nonempty (Notehead T p n)) :
    IsZero ((film G p i).G (d T-n)) :=
  (G.swap.row (apex_in i)).tape_off (forest_rays i) (Notehead.gap h)

open Classical in
def stamp (n) (i) :
    Stamp D (m.μ.obj (s.x.faces.obj i) (w.back n))
      (D.see.obj ((film G p i).G (d T-n))) (p+(d T-n)) :=
  if h : Nonempty (Notehead T p n) then
    (c.coin h.some i).move (D.see.mapIso (wheel G h.some i).symm)
  else .hush ((m.μ.left _).map_isZero (w.off h)) (D.see.map_isZero (blank i h)) _

lemma stamp_on (a : Notehead T p n) (i) :
    c.stamp n i = (c.coin a i).move (D.see.mapIso (wheel G a i).symm) := by
  have h : Nonempty (Notehead T p n) := ⟨a⟩
  obtain rfl := Subsingleton.elim h.some a
  rw [stamp, _root_.dite_eq_left h]

variable (m s w) in
abbrev key (n) (i) :=
  m.cmp.pair (s.coin i).iso.symm (w.key n)

/-- Hue color. -/
abbrev swatch (n) (i) :=
  key m s w n i ≪≫ (c.stamp n i).iso

lemma paid (a : Notehead T p n) (i) :
    ((ornament D.O _ _).along (c.swatch n i)).Fits
      (c.credit a i) (key m s w n i).hom := by
  have h : (ornament D.O _ _).Fits (c.credit a i) (c.stamp n i).iso.inv := by
    rw [c.stamp_on a i]
    exact (Decor.Fits.homology (Decor.fits_map ..) _).comp ((c.coin a i).decorate_fits_inv _)
  have k := (Decor.fits_along _ (c.swatch n i)).comp h
  erw [Iso.trans_hom, assoc, Iso.hom_inv_id, comp_id] at k
  exact k

abbrev rel (a : Notehead T p n) (i) :=
  m.raw (m.pane (g.row a.mem) i) (c.spot a)

open Classical in
def brush (n) (i) :
    m.outer.obj ((A.picture X 0).obj i) (w.ribbon.G (d T-n)) ⟶
      D.see.obj ((film G p i).G (d T-n)) :=
  if h : Nonempty (Notehead T p n) then
    m.outer.map (𝟙 _) (B.see.map (w.wheel h.some).hom) ≫
      (c.rel h.some i).hom ≫ D.see.map (wheel G h.some i).inv
  else 0

lemma brush_eq (a : Notehead T p n) (i) :
    c.brush n i = m.outer.map (𝟙 _) (B.see.map (w.wheel a).hom) ≫
      (c.rel a i).hom ≫ D.see.map (wheel G a i).inv := by
  have h : Nonempty (Notehead T p n) := ⟨a⟩
  obtain rfl := Subsingleton.elim h.some a
  rw [brush, _root_.dite_eq_left h]
  rfl

lemma brush_on (a : Notehead T p n) (i) :
    c.brush n i ≫ D.see.map (wheel G a i).hom =
      m.outer.map (𝟙 _) (B.see.map (w.wheel a).hom) ≫ (c.rel a i).hom := by
  rw [c.brush_eq a]
  erw [assoc, assoc, ← D.see.map_comp, Iso.inv_hom_id, D.see.map_id, comp_id]

private lemma trivial_class {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (hk : IsZero K) {i} {P : C}
    {f : P ⟶ K.X i} {x : P ⟶ K.homology i} : IsClass f x := by
  have hf : f = 0 := ((eval _ _ i).map_isZero hk).eq_of_tgt _ _
  have hx : x = 0 := ((homologyFunctor _ _ i).map_isZero hk).eq_of_tgt _ _
  rw [hf, hx]
  exact .zero ..

lemma traced (n : ℤ) (i) :
    Stamp.Cross m (s.coin i) (w.stamp n) (c.stamp n i) (c.brush n i) := by
  by_cases h : Nonempty (Notehead T p n)
  · obtain ⟨a⟩ := h
    rw [w.stamp_on a, c.stamp_on a]
    have := calm_pix g.calmPos i
    have : CochainLower (B.view (w.Y.v a.mem) a.prev) := B.lower (g.calmNeg a.mem _)
    refine (c.cross a i).travel (𝟙 _) (B.see.map (w.wheel a).inv)
      (D.see.map (wheel G a i).inv) ?_ ?_ rfl rfl
    · rw [c.brush_eq a]
      erw [comp_map_assoc, id_comp, ← B.see.map_comp, Iso.inv_hom_id, B.see.map_id,
        BiAdd.map_id, id_comp]
    · rw [homologyMap_id, comp_id]
  · exact ⟨rfl, ⟨fun _ _ => trivial_class (D.see.map_isZero (blank i h))⟩⟩

end Paint
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
