module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Positive

/-!
# Obstructions to strict lifts

Here are the obstruction classes `UpCut`, `DownCut` to be killed
later by the stage argument, and what they imply for strict representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Maneuver

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {V P K T : CochainComplex D ℤ}

/-- The coevaluation span dies projecting off the level d
filtration of K. -/
def UpCut (fwd : V ⟶ T) (back : P ⟶ T) (aug : P ⟶ K)
    (S : Tail K) (d : ℤ) : Prop :=
  ∀ x : locD.obj V ⟶ locD.obj P, x ≫ locD.map back = locD.map fwd →
    x ≫ locD.map aug ≫ locD.map (S.π d) = 0

/-- The evaluation span dies restricting to level (d+1). -/
def DownCut (back : T ⟶ P) (fwd : T ⟶ V) (aug : P ⟶ K)
    (S : Tail K) (d : ℤ) : Prop :=
  ∀ x : locD.obj K ⟶ locD.obj V,
    locD.map back ≫ locD.map aug ≫ x = locD.map fwd →
      locD.map (S.inc (d+1)) ≫ x = 0

variable (O : D ⥤ C) [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
  {L U X : CochainComplex C ℤ} {d : ℤ}

/-- Vacuum model. -/
structure Wick (V : CochainComplex D ℤ) (d : ℤ) where
  lamp : CochainComplex C ℤ
  thin : Thin lamp d
  shine : lamp ⟶ (cc O).obj V
  [qi : QuasiIso shine]
  prism : lamp.X d ≅ ((cc O).obj V).homology d
  spectra : IsClass (shine.f d) prism.hom
  [projective : Projective (lamp.X d)]

attribute [instance] Wick.qi Wick.projective

omit [PreservesFiniteLimits O] [PreservesFiniteColimits O] in
lemma Wick.exists (hv : ThinH ((cc O).obj V) d)
    [Projective (((cc O).obj V).homology d)] :
    Nonempty (Wick O V d) := by
  obtain ⟨U,hu,⟨e⟩⟩ := Thin.exists_one (((cc O).obj V).homology d) d
  have := Projective.of_iso e.symm inferInstance
  obtain ⟨u,h,_⟩ := hu.exists_qi hv e
  exact ⟨⟨U,hu,u,e,h⟩⟩

/-- Decoration on cohomology of a complex over D. -/
def ornament (V : CochainComplex D ℤ) (i : ℤ) :
    Decor O (((cc O).obj V).homology i) :=
  (Decor.given (cc O) V).homology i

variable {O} {S : Tail K} {R : Tail L} (w : Wick O V d)

instance : CochainLower w.lamp := w.thin.lower
instance : CochainUpper w.lamp := w.thin.upper

def Wick.decor : Decor O (w.lamp.X d) :=
  (ornament O V d).along w.prism

variable (e : Tail.Exhibit O R S)

/-- Comparison with augmentation compatibly with both exterior
and the decorated coefficient change. -/
def FitsAug (aug : P ⟶ K) (tuple : X ⟶ (cc O).obj P) (model : X ⟶ L) : Prop :=
  locD.map tuple ≫ locD.map ((cc O).map aug) ≫ locD.map e.whole.inv =
    locD.map model

variable {aug : P ⟶ K} [QuasiIso aug]
  {tuple : X ⟶ (cc O).obj P} {model : X ⟶ L}
  {s : ∀ i, X.X i ≅ R.term i}
  (symbol : R.HasSymbol model (fun i => (s i).hom))
  (ha : FitsAug e aug tuple model)

include symbol ha
open StdD

set_option backward.isDefEq.respectTransparency false

theorem lift_up (fwd : V ⟶ T) (back : P ⟶ T) [QuasiIso back]
    (pure : R.Pure) :
    ∃ g : w.lamp ⟶ X, UpSound ((cc O).map fwd) ((cc O).map back) w.shine tuple g ∧
      (UpCut fwd back aug S d → w.decor.Fits (e.term d) (g.f d ≫ (s d).hom)) := by
  let x := locD.map fwd ≫ inv (locD.map back)
  have hx : x ≫ locD.map back = locD.map fwd := by simp [x]
  obtain ⟨g,hg,hcut⟩ := e.liftUp (Decor.given (cc O) V) pure symbol w.thin w.spectra
    (x ≫ locD.map aug)
  refine ⟨g, ?_, fun h => hcut (by rw [assoc, h x hx])⟩
  have wpx : push O x = locD.map ((cc O).map fwd) ≫ inv (locD.map ((cc O).map back)) := by
    rw [← cancel_mono (locD.map ((cc O).map back)), assoc, IsIso.inv_hom_id,
      comp_id, ← push_map, ← push_comp, hx, push_map]
  have := w.thin.projective w.projective
  apply UpSound.of_loc
  unfold FitsAug at ha
  rw [← cancel_mono (locD.map ((cc O).map aug) ≫ locD.map e.whole.inv),
    assoc, ha, hg, Decor.carry, push_comp, push_map, wpx]
  simp only [Decor.given, Iso.refl_hom, assoc]
  rw [locD.map_id, id_comp]

theorem lift_down [CochainUpper X] [∀ i, Projective (X.X i)]
    (back : T ⟶ P) (fwd : T ⟶ V) [QuasiIso back] :
    ∃ g : X ⟶ w.lamp, DownSound ((cc O).map back) ((cc O).map fwd) tuple w.shine g ∧
      (DownCut back fwd aug S d → (e.term d).Fits w.decor ((s d).inv ≫ g.f d)) := by
  let x := inv (locD.map aug) ≫ inv (locD.map back) ≫ locD.map fwd
  have hx : locD.map back ≫ locD.map aug ≫ x = locD.map fwd := by simp [x]
  obtain ⟨g,hg,hcut⟩ := e.liftDown (Decor.given (cc O) V) symbol w.thin w.spectra x
  refine ⟨g, DownSound.of_loc ?_, fun h => hcut (h x hx)⟩
  have wpx : locD.map ((cc O).map aug) ≫ push O x =
      inv (locD.map ((cc O).map back)) ≫ locD.map ((cc O).map fwd) := by
    rw [← cancel_epi (locD.map ((cc O).map back)), IsIso.hom_inv_id_assoc,
      ← push_map, ← push_map, ← push_comp, ← push_comp, hx, push_map]
  unfold FitsAug at ha
  rw [hg, Decor.carry, ← ha]
  simp only [Decor.given, Iso.refl_inv, assoc, Tail.Exhibit.base]
  rw [locD.map_id, comp_id, ← locD.map_comp_assoc e.whole.inv, Iso.inv_hom_id,
    locD.map_id, id_comp, wpx]

end BSD.P4.Maneuver

namespace BSD.SharedCat.Tail

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K : CochainComplex C ℤ} (T : Tail K)

lemma cell_d (i) : T.cell.d i (i+1) = T.boundary i := by
  simp [cell]

/-- Purity and projectivity of all cells. -/
class Prime : Prop where
  purity : T.Pure
  proj (i) : Projective (T.term i)

variable [T.Prime]

lemma prime : T.Pure := Prime.purity

instance : CochainLower T.cell := by
  obtain ⟨n,hn⟩ := T.prime.low
  exact ⟨n, (CochainComplex.isStrictlyGE_iff ..).mpr fun i hi =>
    (homologyFunctor _ _ i).map_isZero (T.isZero_G_low _ (hn _ (by omega)))⟩

instance : CochainUpper T.cell := by
  obtain ⟨n,hn⟩ := T.prime.high
  exact ⟨n, (CochainComplex.isStrictlyLE_iff ..).mpr fun i hi =>
    (homologyFunctor _ _ i).map_isZero (T.isZero_G _ (hn _ (by omega)))⟩

instance (i) : Projective (T.cell.X i) := Prime.proj (T := T) i

set_option backward.isDefEq.respectTransparency false
lemma lift_cell : ∃ f : T.cell ⟶ K, T.HasSymbol f (fun _ => 𝟙 _) := by
  apply T.prime.lift
  intro i
  rw [cell_d, id_comp, comp_id]


def launch : T.cell ⟶ K := T.lift_cell.choose

lemma launch_symbol : T.HasSymbol T.launch (fun _ => 𝟙 _) :=
  T.lift_cell.choose_spec

instance : QuasiIso T.launch := T.launch_symbol.qi T.prime (fun _ => by
  change IsIso (𝟙 _)
  infer_instance)

end BSD.SharedCat.Tail


/-!
# Factors over a pair of lists

Combine cut argument and weave lemma. Prisms determine decorations,
and if the obstruction vanishes every cellwise factor through the
double mark respects these decorations.
-/


namespace BSD.P4.Maneuver

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BiAdd Cell

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type*} [Preorder I] [Finite I]
  {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (c : Cell I) (O : D ⥤ C) [O.Additive] [PreservesFiniteLimits O]
  [PreservesFiniteColimits O]

section

variable {Z : ChDiagram I D} {P : CochainComplex D ℤ}

/-- Forgetting decorations on the augmentation. -/
def peel (aug : P ⟶ c.total Z) :
    (cc O).obj P ⟶ c.total (Z ⋙ cc O) :=
  (cc O).map aug ≫ (c.totalIso O Z).hom

lemma cc_reflects_qi [O.ReflectsIsomorphisms] {K L : CochainComplex D ℤ}
    (f : K ⟶ L) (h : QuasiIso ((cc O).map f)) : QuasiIso f := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap ..).mpr ?_⟩
  have : IsIso (O.map (homologyMap f i)) := by
    rw [← isIso_comp_left_iff (K.mapHomologyIso O i).hom,
      ← mapHomologyIso_hom_naturality]
    infer_instance
  exact isIso_of_reflects_iso _ O

lemma peel_reflects_qi [O.ReflectsIsomorphisms] {aug : P ⟶ c.total Z}
    (h : QuasiIso (peel c O aug)) :
    QuasiIso aug :=
  cc_reflects_qi O _ ((quasiIso_iff_comp_right _ (c.totalIso O Z).hom).mp h)

lemma peel_fits (S : Tail Z) {aug : P ⟶ c.total Z}
    {X} {tuple : X ⟶ (cc O).obj P} {model : X ⟶ c.total (Z ⋙ cc O)}
    (h : locD.map tuple ≫ locD.map (peel c O aug) = locD.map model) :
    FitsAug (S.whiskerExhibit O c) aug tuple model := by
  rw [peel, Functor.map_comp] at h
  exact h

end

variable {F : BiAdd A B C} {p d : ℤ} {c O}
  {X : ChDiagram I A} {Y : CochainComplex B ℤ}
  {Z : ChDiagram I D}
  [∀ i, CochainLower (X.obj i)] [CochainLower Y]

/-- A decorated weave. -/
structure Stitch (e : F.CellBox c X Y (Z ⋙ cc O)) (T : Tail Y)
    (S : Tail Z) (p : ℤ) extends Weave e T (S.whisker O) p where
  silent : S.Quiet c

namespace Stitch

variable {e : F.CellBox c X Y (Z ⋙ cc O)} {T : Tail Y} {S : Tail Z}
  (h : Stitch e T S p)

/-- Decoration of the cell-product term, transported via
the graded-piece cup isomorphism in `color`. -/
def shade (i b n) (k : c.deg i + p + b = n) :
    Decor O (F.obj ((X.obj i).homology p) (T.term b)) :=
  (ornament O _ _).along (h.hue i b n k).color

variable {V P : CochainComplex A ℤ} {R M N : CochainComplex D ℤ}
  [T.Prime] [CochainLower V]
  (s : c.Crest X p V) (w : Wick O M d)

abbrev glyph (n) :
    (F.box V T.cell).X n ≅ ((S.whisker O).total c).term n :=
  h.toWeave.symbol s (fun _ => Iso.refl _) n

set_option backward.isDefEq.respectTransparency false

lemma strict_up
    {f : w.lamp ⟶ F.box V T.cell}
    (hf : w.decor.Fits ((S.whiskerExhibit O c).term d)
      (f.f d ≫ (h.glyph s d).hom))
    (n) (i : c.Spots p n) :
    w.decor.Fits (h.shade i (d-n) d (by have := i.prop; omega))
      (takeη d f n ≫ F.map ((s.parts n).π i) (𝟙 _)) := by
  have hi := i.prop
  have a := (hf.comp (h.silent.fits_π O d (p + (d-n)) i (by omega))).comp
    (Decor.fits_along_inv _ (h.hue i (d-n) d (by omega)).color)
  rw [assoc (f.f d), glyph, h.toWeave.symbol_π _ _ n (d-n) d (by omega) i, Iso.refl_hom] at a
  simp only [assoc, Iso.hom_inv_id, comp_id] at a
  rw [takeη, assoc]
  exact a


lemma strict_down
    {f : F.box V T.cell ⟶ w.lamp}
    (hf : ((S.whiskerExhibit O c).term d).Fits w.decor
      ((h.glyph s d).inv ≫ f.f d))
    (n) (i : c.Spots p n) :
    (h.shade i (d-n) d (by have := i.prop; omega)).Fits w.decor
      (F.map ((s.parts n).ι i) (𝟙 _) ≫ F.boxι V T.cell n (d-n) d (by omega) ≫ f.f d) := by
  have hi := i.prop
  have a := (Decor.fits_along _ (h.hue i (d-n) d (by omega)).color).comp
    ((h.silent.fits_ι O d (p + (d-n)) i (by omega)).comp hf)
  rw [glyph, h.toWeave.ι_symbol_assoc _ _ n (d-n) d (by omega) i,
    Iso.refl_inv, Iso.hom_inv_id_assoc] at a
  exact a


variable {s} [CochainLower P] [∀ n, Projective (V.X n)]
    {a : P ⟶ c.total X} {aug : R ⟶ c.total Z} [QuasiIso aug]

theorem up (v : Rising s a)
    (fwd : M ⟶ N) (back : R ⟶ N) [QuasiIso back]
    {i : F.box P Y ⟶ (cc O).obj R}
    (ha : Augments e a i (peel c O aug)) :
    ∃ f : w.lamp ⟶ F.box V T.cell,
      UpSound ((cc O).map fwd) ((cc O).map back) w.shine
        (F.boxMap v.tuple T.launch ≫ i) f ∧
      (UpCut fwd back aug (S.total c) d →
        ∀ n (j : c.Spots p n),
          w.decor.Fits (h.shade j (d-n) d (by have := j.prop; omega))
            (takeη d f n ≫ F.map ((s.parts n).π j) (𝟙 _))) := by
  obtain ⟨f,hf,k⟩ := lift_up w _
    (h.toWeave.hasSymbol s (fun _ => Iso.refl _) v.realizes T.launch_symbol)
    (peel_fits c O S (ha.sound v T.launch)) fwd back h.toWeave.pure
  exact ⟨f,hf,fun hc => h.strict_up s w (k hc)⟩


theorem down [CochainUpper V]
    {G : BiAdd B A C} {e : G.flip.CellBox c X Y (Z ⋙ cc O)}
    (h : Stitch e T S p)
    [∀ n, Projective ((G.flip.box V T.cell).X n)]
    (v : Rising s a)
    (back : N ⟶ R) (fwd : N ⟶ M) [QuasiIso back]
    {i : G.box Y P ⟶ (cc O).obj R}
    (ha : Augments e a ((G.boxFlip Y P).inv ≫ i) (peel c O aug)) :
    ∃ g : G.box T.cell V ⟶ w.lamp,
      DownSound ((cc O).map back) ((cc O).map fwd)
        (G.boxMap T.launch v.tuple ≫ i) w.shine g ∧
      (DownCut back fwd aug (S.total c) d →
        ∀ n (j : c.Spots p n),
          (h.shade j (d-n) d (by have := j.prop; omega)).Fits w.decor
            (G.map (𝟙 _) ((s.parts n).ι j) ≫ takeE d g n)) := by
  obtain ⟨f,⟨t,⟨ht⟩,⟨hf⟩⟩,k⟩ := lift_down w _
    (h.toWeave.hasSymbol s (fun _ => Iso.refl _) v.realizes T.launch_symbol)
    (peel_fits c O S (ha.sound v T.launch)) back fwd
  refine ⟨(G.boxFlip T.cell V).hom ≫ f, ⟨(G.boxFlip T.cell V).hom ≫ t, ?_, ?_⟩, ?_⟩
  · have a := ht.compLeft (G.boxFlip T.cell V).hom
    rw [← boxFlip_nat_assoc, Iso.hom_inv_id_assoc] at a
    rw [assoc]
    exact ⟨a⟩
  · rw [assoc, assoc]
    exact ⟨hf.compLeft _⟩
  intro hc n j
  rw [takeE, comp_f, boxι_flip_assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact (h.strict_down s w (k hc) n j).zsmul _

end Stitch
end BSD.P4.Maneuver

end OAI.NumberTheory.BirchSwinnertonDyer
