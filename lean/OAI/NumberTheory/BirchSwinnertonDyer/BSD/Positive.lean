module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Positive-list realizations and endpoints

Given positive-list augmentations of tuples to simplex totals, we
realize the positive models, lift to tuples, and show endpoint
compatibility in the derived category. Use order positive then spectator
and flip explicitly in one case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Maneuver

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BiAdd Cell

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type*} [Preorder I] [Finite I] {c : Cell I}
  {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  {p d : ℤ}
  {V P : CochainComplex A ℤ}
  {X : ChDiagram I A} {s : c.Crest X p V} {a : P ⟶ c.total X}

/-- Realize a compressed positive model V both in the total and
in the tuple, compatibly up to homotopy. -/
structure Rising (s : c.Crest X p V) (a : P ⟶ c.total X) where
  tuple : V ⟶ P
  simplex : V ⟶ c.total X
  realizes : s.Realizes simplex
  [qi : QuasiIso tuple]
  lift : Nonempty (Homotopy (tuple ≫ a) simplex)

attribute [instance] Rising.qi


lemma Rising.exists (mono : Monotone c.deg) (row : SingleRow X p)
    [CochainUpper V] [∀ i, Projective (V.X i)]
    (s : c.Crest X p V) (a : P ⟶ c.total X) [QuasiIso a] :
    Nonempty (Rising s a) := by
  obtain ⟨f,hf⟩ := s.exists_realizes mono row
  have := hf.qi mono row
  obtain ⟨t, ⟨k⟩⟩ := StdD.over_homotopy a f
  have : QuasiIso t := by
    rw [← quasiIso_iff_comp_right t a]
    refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap ..).mpr ?_⟩
    rw [k.homologyMap_eq]
    infer_instance
  exact ⟨⟨t, f, hf, ⟨k⟩⟩⟩

@[reassoc]
lemma Rising.aug (v : Rising s a) :
    locD.map v.tuple ≫ locD.map a = locD.map v.simplex := by
  rw [← locD.map_comp, StdD.map_eq v.lift.some]


variable {F : BiAdd A B C} {U Q : CochainComplex B ℤ}
  {Z : ChDiagram I C} {R : CochainComplex C ℤ}
  [CochainLower Q] [CochainLower P] [∀ i, CochainLower (X.obj i)]

/-- Exterior identification commutes with positive augmentation.
`R` is the tuple with spectator, `c.total Z` its simplex. -/
def Augments (e : F.CellBox c X Q Z)
    (a : P ⟶ c.total X) (i : F.box P Q ⟶ R) (b : R ⟶ c.total Z) : Prop :=
  i ≫ b = F.boxMap a (𝟙 Q) ≫ e.interchange.hom

variable {e : F.CellBox c X Q Z}
  {i : F.box P Q ⟶ R} {b : R ⟶ c.total Z}

lemma Augments.qi (h : Augments e a i b)
    [QuasiIso a] [QuasiIso i] (flat : F.Flat₂ Q) : QuasiIso b := by
  have := F.box_qi₁ flat a
  rw [← quasiIso_iff_comp_left i b, show i ≫ b = _ from h]
  infer_instance

variable [CochainLower V] [CochainLower U]

@[reassoc]
lemma Augments.sound (h : Augments e a i b) (v : Rising s a) (u : U ⟶ Q) :
    locD.map (F.boxMap v.tuple u ≫ i) ≫ locD.map b =
      locD.map (F.boxMap v.simplex u ≫ e.interchange.hom) := by
  rw [← locD.map_comp, assoc, show i ≫ b = _ from h, comp_boxMap_assoc, comp_id]
  exact StdD.map_eq ((F.boxHomotopy v.lift.some (.refl u)).compRight _)

variable {J : Type*} [Preorder J] [Finite J] {c' : Cell J}
    {Y : ChDiagram J C}

/-- Restriction from the joint positive list to one endpoint,
including the compatibility square with augmentations. -/
structure Port {S : CochainComplex C ℤ}
    (a' : S ⟶ c'.total Y) (r : S ⟶ R) (b : R ⟶ c.total Z) where
  idx : I → J
  degree (t) : c'.deg (idx t) = c.deg t
  comp (t) : Y.obj (idx t) ≅ Z.obj t
  res : c'.total Y ⟶ c.total Z
  proj (t n q) : res.f n ≫ c.totalπ Z n q t =
    c'.totalπ Y n q (idx t) ≫ (comp t).hom.f q
  comm : r ≫ b = a' ≫ res

variable {W S : CochainComplex C ℤ}
    {a' : S ⟶ c'.total Y} {r : S ⟶ R} (l : Port a' r b)

lemma Port.leading {q} {t : c'.Crest Y q W}
    (w : Rising t a') (n) :
    c.Leading Z q n (w.simplex ≫ l.res |>.f n)
      (fun j => (t.parts n).π ⟨l.idx j, by rw [l.degree]; exact j.prop⟩ ≫
        homologyMap (l.comp j).hom q) where
  low j k h := by
    rw [comp_f, assoc, l.proj, ← assoc, (w.realizes n).low _ _ h, zero_comp]
  top j := by
    rw [comp_f, assoc, l.proj, ← assoc]
    exact ((w.realizes n).top ⟨_, by rw [l.degree]; exact j.prop⟩).map (l.comp j).hom



include l in
lemma Port.row {q} (hy : SingleRow Y q) : SingleRow Z q := by
  intro j t h
  exact (hy (l.idx j) t h).of_iso ((homologyFunctor _ _ t).mapIso (l.comp j).symm)

set_option backward.isDefEq.respectTransparency false

theorem Port.endpoint {t : c'.Crest Y (p+d) ((loft d).obj W)}
    (mono : Monotone c.deg) (row : SingleRow Y (p+d))
    (w : Rising t a') (v : Rising s a)
    (ed : Even d) (hu : Thin U d) (u : U ⟶ Q)
    {χ} (hc : IsClass (u.f d) χ)
    (ha : Augments e a i b)
    [Projective (U.X d)] [∀ n, Projective (V.X n)] [∀ n, Projective (W.X n)]
    [QuasiIso b] [QuasiIso (F.boxMap v.tuple u ≫ i)]
    {μ : ∀ j, F.obj ((X.obj j).homology p) (Q.homology d) ⟶ (Z.obj j).homology (p+d)}
    (cup : ∀ j, Cup (e.localIso j).hom p d (p+d) rfl (μ j))
    (k : W ⟶ stop F V (U.X d))
    (fits : ∀ n (j : c.Spots (p+d) n),
      (t.parts n).π ⟨l.idx j, by rw [l.degree]; exact j.prop⟩ ≫ homologyMap (l.comp j).hom (p+d) =
      k.f (n + -d) ≫
        F.map ((s.parts _).π ⟨j, by have := j.prop; omega⟩) χ ≫ μ j) :
    Endpoint w.tuple r (F.boxMap v.tuple u ≫ i)
      ((loft d).map k ≫ (loftStop F V ed hu).hom) := by
  refine ⟨inferInstance, ?_⟩
  rw [← cancel_mono (locD.map b), assoc, ← locD.map_comp r, l.comm, locD.map_comp,
    w.aug_assoc, assoc, ha.sound, ← locD.map_comp, ← locD.map_comp]
  have : ∀ n, Projective (((loft d).obj W).X n) := fun n =>
    inferInstanceAs (Projective (W.X (n + -d)))
  apply Nonempty.elim _ (fun h => StdD.map_eq h)
  apply Leading.homotopy mono (l.row row) (l.leading w)
  intro n
  have h := (e.leading (show n+-d+d=n by omega) hu (v.realizes _) hc cup).pre
    (k.f (n + -d) ≫ F.boxι V U (n + -d) d n (by omega))
  simp only [assoc, boxι_π_assoc] at h
  simp only [fits, comp_f, assoc]
  exact h

lemma loftStart_flip (G : BiAdd B A C) (ed : Even d) (hu : Thin U d) :
    (loftStart G V ed hu).hom ≫ (G.boxFlip U V).hom =
      (loftStop G.flip V ed hu).hom := by
  ext n
  change G.boxι U V d (n + -d) n (by omega) ≫ _ =
    G.flip.boxι V U (n + -d) d n (by omega)
  rw [boxι_flip, Int.negOnePow_even _ (ed.mul_right _), Units.val_one, one_smul]

/-- Convert the endpoint lemma on the flipped box. -/
lemma Endpoint.unflip {G : BiAdd B A C} {ed : Even d} {hu : Thin U d}
    {u : U ⟶ Q} {v : V ⟶ P} {j : G.box Q P ⟶ R}
    {y : (loft d).obj W ⟶ S} {k : W ⟶ start G (U.X d) V}
    (h : Endpoint y r (G.flip.boxMap v u ≫ (G.boxFlip Q P).inv ≫ j)
      ((loft d).map k ≫ (loftStop G.flip V ed hu).hom)) :
    Endpoint y r (G.boxMap u v ≫ j)
      ((loft d).map k ≫ (loftStart G V ed hu).hom) := by
  have eq : G.boxMap u v ≫ j =
      (G.boxFlip U V).hom ≫ G.flip.boxMap v u ≫ (G.boxFlip Q P).inv ≫ j := by
    rw [← boxFlip_nat_assoc, Iso.hom_inv_id_assoc]
  rw [eq]
  have := h.qi
  refine ⟨inferInstance, ?_⟩
  rw [h.square, ← loftStart_flip, ← locD.map_comp, ← locD.map_comp]
  simp only [assoc]

@[reassoc]
lemma Augments.sound_flip {G : BiAdd B A C} {j : G.box Q P ⟶ R}
    {e : G.flip.CellBox c X Q Z}
    (h : Augments e a ((G.boxFlip Q P).inv ≫ j) b)
    (v : Rising s a) (u : U ⟶ Q) :
    locD.map (G.boxMap u v.tuple ≫ j) ≫ locD.map b =
      locD.map ((G.boxFlip U V).hom ≫ G.flip.boxMap v.simplex u ≫ e.interchange.hom) := by
  rw [locD.map_comp (G.boxFlip U V).hom, ← h.sound, ← assoc, ← locD.map_comp (G.boxFlip U V).hom,
    ← boxFlip_nat_assoc, Iso.hom_inv_id_assoc]

end BSD.P4.Maneuver

/-!
# Build crests from frames

The cellular cochains on cohomology are conveniently presented
by the standard frame data.
-/


open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.Cell.Frame

variable {I C : Type*} [Preorder I] [Finite I] [Category* C] {c : Cell I}

section

variable [Preadditive C] {X : I ⥤ C} {V : CochainComplex C ℤ}
  (s : c.Frame X V)

def pieces (n) : Parts (fun i : {i // c.deg i = n} => X.obj i) (V.X n) where
  ι i := s.ι n i
  π i := s.π n i
  ι_π i := s.ι_π i.prop
  ι_π_ne h := s.ι_π_ne n (Subtype.coe_injective.ne h)
  sum_id := by
    let := Fintype.ofFinite I
    refine ⟨Finset.univ, s.ι_ext fun j hj => ?_⟩
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem ⟨j,hj⟩ (Finset.mem_univ _) (fun i _ h => by
      rw [s.ι_π_ne_assoc n (Subtype.coe_injective.ne h.symm), zero_comp])]
    rw [s.ι_π_assoc hj, comp_id]

include s in
lemma lower : CochainLower V := by
  obtain ⟨k,h⟩ := s.finite_support.bddBelow
  refine ⟨k, (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi => ?_⟩
  by_contra hi'
  exact (not_le_of_gt hi) (h hi')

include s in
lemma upper : CochainUpper V := by
  obtain ⟨k,h⟩ := s.finite_support.bddAbove
  refine ⟨k, (CochainComplex.isStrictlyLE_iff ..).mpr fun i hi => ?_⟩
  by_contra hi'
  exact (not_le_of_gt hi) (h hi')

/-- Frame with degrees and incidence replaced by equal ones,
retaining the maps literally. -/
@[simps]
def recell {c' : Cell I} (hdeg : ∀ i, c'.deg i = c.deg i)
    (hinc : ∀ i j, c'.inc i j = c.inc i j) : c'.Frame X V where
  π := s.π
  ι := s.ι
  π_zero h := s.π_zero (by rwa [← hdeg])
  ι_zero h := s.ι_zero (by rwa [← hdeg])
  ι_π h := s.ι_π (by rwa [← hdeg])
  ι_π_ne := s.ι_π_ne
  total := s.total
  matrix n i j h := by
    rw [s.matrix _ _ _ (by rwa [← hdeg])]
    simp [edge, hinc]

open BSD.P4.Maneuver

set_option backward.isDefEq.respectTransparency false

@[simps]
def rise {d : ℤ} (ed : Even d) (p : ℤ) (s : (c.offset p).Frame X V) :
    (c.offset (p+d)).Frame X ((loft d).obj V) where
  π n := s.π (n + -d)
  ι n := s.ι (n + -d)
  π_zero h := s.π_zero (by simp only [offset_deg] at *; omega)
  ι_zero h := s.ι_zero (by simp only [offset_deg] at *; omega)
  ι_π h := s.ι_π (by simp only [offset_deg] at *; omega)
  ι_π_ne _ := s.ι_π_ne _
  total _ := s.total _
  matrix n i j h := by
    rw [loft_d _ ed]
    change s.ι _ i ≫ V.d _ _ ≫ s.π _ j = (c.offset p).edge X i j
    rw [add_right_comm n, s.matrix _ _ _ (by simp only [offset_deg] at *; omega)]

end

variable [Abelian C] {Y : ChDiagram I C} {V : CochainComplex C ℤ}
  {p : ℤ}
  (s : (c.offset p).Frame (Y ⋙ homologyFunctor _ _ p) V)

/-- Crest with specified frame legs. -/
def crest : c.Crest Y p V where
  parts := s.pieces
  entry n i j := (s.matrix n i j i.prop).trans (c.map_edge (homologyFunctor _ _ p) Y i j).symm

lemma crest_π (n i) : (s.crest.parts n).π i = s.π n i := rfl

lemma crest_ι (n i) : (s.crest.parts n).ι i = s.ι n i := rfl


include s in
lemma projective_cell [∀ n, Projective (V.X n)] (i : I) :
    Projective ((Y.obj i).homology p) :=
  Retract.projective (Y := V.X (c.deg i + p))
    ⟨s.ι _ i, s.π _ i, s.ι_π rfl⟩

end BSD.SharedCat.Cell.Frame

namespace BSD.P4.Maneuver

variable {C : Type*} [Category* C] [Preadditive C]
  (d : ℤ) (X : CochainComplex C ℤ)

/-- Bounds and projectivity for larger joint model after placing. -/
lemma loft_upper [CochainUpper X] : CochainUpper ((loft d).obj X) := by
  obtain ⟨n,_⟩ := CochainUpper.bound (X := X)
  exact ⟨n+d, (CochainComplex.isStrictlyLE_iff ..).mpr (fun i hi =>
    X.isZero_of_isStrictlyLE n (i + -d) (by omega))⟩

lemma loft_projective [∀ i, Projective (X.X i)] (i) :
    Projective (((loft d).obj X).X i) :=
  inferInstanceAs (Projective (X.X (i + -d)))

end BSD.P4.Maneuver

end OAI.NumberTheory.BirchSwinnertonDyer
