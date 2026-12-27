module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Global

/-!
# Sliding global arrows

For a motion test `R`, a deck shape (in the sea of global arrows),
and a region, use edges in the raw bimodule over the sampled shape
as "colors". A global arrow slides between two colors if it admits a
representative in that region, whose jet window intertwines the
edges (tensored with jet spectators). This is our currency of
equivariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open Log Motion

variable (R : Ray W) (s : Region W)

abbrev foil (s : Region W) (X : Deck W) : s.arch.Cat :=
  Proj.free _ _ X.size

abbrev swatch (X : Deck W) : (R.row s).FCat (Cab R.t) :=
  ⟨_, (R.funnel s false).reindex.size X.size⟩

abbrev dye := R.G.raw (R.row s)

/-- Ambient color on a shape. -/
abbrev Color (X : Deck W) :=
  (dye R s).Hom (swatch R s X) (swatch R s X)

variable {R s} {t u : Region W}
variable {X Y Z U : Deck W}

abbrev ink (a : Color R s X) : R.Act s (foil s X) :=
  ⟨a, (dye R s).id_pre _, (dye R s).post_id _⟩

/-- Free realization in PM. -/
abbrev sheet (s : Region W) (X : Deck W) :=
  (s.static false).obj (foil s X)

lemma sheet_e (s : Region W) (X : Deck W) : (sheet s X).e = 1 := by
  change PMBase.staticMF (m := X.sh) 1 = 1
  funext i x y
  simp only [PMBase.staticMF_apply,MF.one_apply,Matrix.one_apply]
  split <;> simp only [map_one,map_zero]

lemma view_sheet_id (s : Region W) (X : Deck W) : view (𝟙 (sheet s X)) = 1 :=
  (view_identity _).eq .one (sheet_e s X)

def sheetRep {f : PMMF W Y.sh X.sh} (hf : (s.pm false).Good f) :
    Proj.Rep (sheet s X) (sheet s Y) where
  mat := f
  good := hf
  left := .of_eq Y.size X.size (by rw [sheet_e]; exact MF.one_mul f)
  right := .of_eq Y.size X.size (by rw [sheet_e]; exact MF.mul_one f)

/-- Arrow lifts over this region and obeys the intertwined jet test for the colors. -/
def Slides (a : Color R s X) (b : Color R s Y) (f : QMat X Y) : Prop :=
  ∃ g : sheet s X ⟶ sheet s Y, view g = f ∧ R.Test s false (ink a) (ink b) g

lemma view_zero {A B : (s.pm false).Cat} : view (0 : A ⟶ B) = 0 := by
  rw [view,QMat.ambient_zero,QMat.pull_zero]

namespace Slides

variable {a : Color R s X} {b : Color R s Y} {c : Color R s Z} {f g : QMat X Y}

lemma zero : Slides a b 0 :=
  ⟨0,view_zero,Bimod.Square.zero ..⟩

lemma one (a : Color R s X) : Slides a a 1 :=
  ⟨𝟙 _,view_sheet_id ..,Bimod.Square.id ..⟩

lemma add (hf : Slides a b f) (hg : Slides a b g) : Slides a b (f+g) := by
  obtain ⟨i,rfl,h⟩ := hf
  obtain ⟨j,rfl,k⟩ := hg
  exact ⟨_,view_add i j,h.add k⟩

lemma sub (hf : Slides a b f) (hg : Slides a b g) : Slides a b (f-g) := by
  obtain ⟨i,rfl,h⟩ := hf
  obtain ⟨j,rfl,k⟩ := hg
  exact ⟨_,view_sub i j,h.sub k⟩

lemma mul {g : QMat Y Z} (hg : Slides b c g) (hf : Slides a b f) :
    Slides a c (g*f) := by
  obtain ⟨i,rfl,h⟩ := hf
  obtain ⟨j,rfl,k⟩ := hg
  exact ⟨_,view_comp i j,h.comp k⟩

lemma sum {I : Type*} [Fintype I] {f : I → QMat X Y} (h : ∀ i, Slides a b (f i)) :
    Slides a b (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

end Slides

section

variable {A B : s.arch.Cat}

abbrev tint (a : R.Act s A) : Color R s (frame ((s.static false).obj A)) :=
  a.val

lemma test_arrow_iff (a : R.Act s A) (b : R.Act s B)
    (f : Proj.Rep ((s.static false).obj A) ((s.static false).obj B)) :
    R.Test s false a b f.arrow ↔ (dye R s).Equivar ((R.funnel s false).send f.good)
      ((R.funnel s false).repeatEdge R.G (tint a))
      ((R.funnel s false).repeatEdge R.G (tint b)) := by
  exact (R.funnel s false).arrow_iff R.G a b f

lemma slides_test {a : R.Act s A} {b : R.Act s B} {f} (h : R.Test s false a b f) :
    Slides (tint a) (tint b) (view f) := by
  induction f using Proj.Hom.induction with
  | _ f =>
    refine ⟨(sheetRep f.good).arrow, (view_rep _).unique (view_rep f), ?_⟩
    rw [test_arrow_iff]
    exact (test_arrow_iff a b f).mp h

end

/-- At top scope the jet law holds for any representative. -/
lemma Slides.herald {a : Color R ⊤ X} {b : Color R ⊤ Y} {f} (h : Slides a b f)
    {g} (hg : f.Represents g) :
    (dye R ⊤).Equivar ((R.funnel ⊤ false).send hg.good)
      ((R.funnel ⊤ false).repeatEdge R.G a)
      ((R.funnel ⊤ false).repeatEdge R.G b) := by
  obtain ⟨i,rfl,hi⟩ := h
  induction i using Proj.Hom.induction with
  | _ i =>
    let j : Proj.Rep (sheet ⊤ X) (sheet ⊤ Y) := sheetRep hg.good
    have e : i.arrow = j.arrow := (i.arrow_eq_iff j).mpr ((view_rep i).rel hg)
    rw [e] at hi
    exact (test_arrow_iff _ _ j).mp hi

lemma QMat.push_id (X : Deck W) :
    QMat.push (X := X) (Y := X) (fun _ i => i) = 1 := by
  refine (QMat.Represents.push _).eq .one ?_
  funext i x y
  rw [MF.insert_apply,MF.one_apply,Matrix.one_apply]
  simp only [eq_comm]

section
variable (j : s.Joint t u) {A A' : s.arch.Cat} {B B' : t.arch.Cat}
  {E : (u.pm false).Cat}

lemma view_pre_static
    (f : j.k.obj ((s.static false).obj A) ((t.static false).obj B) ⟶ E) :
    view ((PMBase.staticKron j.k j.kArch A B).hom ≫ f) = view f := by
  rw [view_pre]
  exact (congrArg (view f * ·) (QMat.push_id _)).trans (QMat.mul_one _)

lemma view_post_static
    (f : E ⟶ j.k.obj ((s.static false).obj A) ((t.static false).obj B)) :
    view (f ≫ (PMBase.staticKron j.k j.kArch A B).iso.inv) = view f := by
  rw [view_post_inv]
  exact (congrArg (· * view f) (QMat.push_id _)).trans (QMat.one_mul _)

lemma view_staticMap (f : (s.static false).obj A ⟶ (s.static false).obj A')
    (g : (t.static false).obj B ⟶ (t.static false).obj B') :
    view (PMBase.staticMap j.k j.kArch f g) = (view f).tensor (view g) := by
  rw [PMBase.staticMap,view_pre_static j,view_post_static j,view_tensor j]

/-- Juxtaposition of colors. -/
def blend (a : Color R s X) (b : Color R t Y) : Color R u (X*Y) :=
  (R.G.tensorRaw (j.external R.toLens)).edge a b

lemma Slides.tensor {a : Color R s X} {b : Color R s Y} {f : QMat X Y}
    {c : Color R t Z} {d : Color R t U} {g : QMat Z U}
    (hf : Slides a b f) (hg : Slides c d g) :
    Slides (blend j a c) (blend j b d) (f.tensor g) := by
  obtain ⟨i,rfl,h⟩ := hf
  obtain ⟨k,rfl,g⟩ := hg
  rw [← view_staticMap j]
  exact slides_test (h.tensor j g)

end

lemma tint_arrow_iff {A B : s.arch.Cat} (a : R.Act s A) (b : R.Act s B)
    (f : Proj.Rep A B) :
    (R.plain s).Equivar f.arrow a b ↔
    (dye R s).Equivar ((R.funnel s false).reindex.mapRep f).frm (tint a) (tint b) :=
  (R.G.raw (R.row s)).square_arrow_iff (R.G.precise (R.row s)) a b
    ((R.funnel s false).reindex.mapRep f) ((R.funnel s false).reindex.mapRep f)

variable (R s)

/-- Relabeling on swatches, forward matrix. -/
def stamp (f : ∀ i, X.sh i → Y.sh i) : swatch R s X ⟶ swatch R s Y :=
  ⟨_,((R.row s).arch _).ctrl.good_insert (swatch R s X).size (swatch R s Y).size
    (fun p => f (R.sample p))⟩

/-- Relabeling on swatches, backward matrix. -/
def blot (f : ∀ i, Y.sh i → X.sh i) : swatch R s X ⟶ swatch R s Y :=
  ⟨_,((R.row s).arch _).ctrl.good_select (swatch R s Y).size (swatch R s X).size
    (fun p => f (R.sample p))⟩

variable {R s}

namespace Slides

variable {a : Color R s X} {b : Color R s Y}

def foilRep {f : MF (fun _ => End W) Y.sh X.sh} (hf : s.arch.ctrl.Good f) :
    Proj.Rep (foil s X) (foil s Y) where
  mat := _
  good := hf
  left := .of_eq Y.size X.size (MF.one_mul f)
  right := .of_eq Y.size X.size (MF.mul_one f)

lemma via_static {f : QMat X Y} (k : Proj.Rep (foil s X) (foil s Y))
    (hk : (dye R s).Equivar ((R.funnel s false).reindex.mapRep k).frm a b)
    (hf : f.Represents (PMBase.staticMF k.mat)) : Slides a b f := by
  refine ⟨(s.static false).map k.arrow, ?_, (R.embed s false).square
    ((tint_arrow_iff (ink a) (ink b) k).mpr hk)⟩
  exact (view_rep ((s.pm false).static.mapRep k)).unique hf

lemma push {f : ∀ i, X.sh i → Y.sh i}
    (h : (dye R s).Equivar (stamp R s f) a b) : Slides a b (QMat.push f) := by
  refine via_static (foilRep (s.arch.ctrl.good_insert X.size Y.size f)) h
    ((QMat.Represents.push f).congr ?_)
  change MF.insert _ f = PMBase.staticMF (MF.insert _ f)
  funext i x y
  simp only [PMBase.staticMF_apply,MF.insert_apply]
  split <;> simp only [map_one,map_zero]

lemma select {f : ∀ i, Y.sh i → X.sh i}
    (h : (dye R s).Equivar (blot R s f) a b) : Slides a b (QMat.select f) := by
  refine via_static (foilRep (s.arch.ctrl.good_select Y.size X.size f)) h
    ((QMat.Represents.select f).congr ?_)
  change MF.select _ f = PMBase.staticMF (MF.select _ f)
  funext i x y
  simp only [PMBase.staticMF_apply,MF.select_apply]
  split <;> simp only [map_one,map_zero]

end Slides

section
variable (R s) {I : Type} [Fintype I] [DecidableEq I] (S : I → Deck W)

abbrev stir (k : I) : swatch R s (S k) ⟶ swatch R s (.sigma S) :=
  stamp R s (fun _ x => ⟨k,x⟩)

abbrev skim (k : I) : swatch R s (.sigma S) ⟶ swatch R s (S k) :=
  blot R s (fun _ x => ⟨k,x⟩)

omit [CostLinear ℝ C] in
lemma stir_skim (k : I) : stir R s S k ≫ skim R s S k = 𝟙 _ := by
  apply FMat.Hom.ext
  rw [FMat.Hom.comp_mat,FMat.Hom.id_mat]
  dsimp only [skim, stir, stamp, blot]
  funext i x y
  rw [MF.mul_insert_apply,MF.select_apply,MF.one_apply,Matrix.one_apply]
  congr 1
  erw [Sigma.mk.inj_iff]
  simp

omit [CostLinear ℝ C] in
lemma stir_skim_ne {k l : I} (h : k ≠ l) : stir R s S k ≫ skim R s S l = 0 := by
  apply FMat.Hom.ext
  rw [FMat.Hom.comp_mat]
  dsimp only [skim, stir, stamp, blot]
  funext i x y
  rw [MF.select_mul_apply,MF.insert_apply, _root_.ite_eq_right (fun e => h (congrArg Sigma.fst e))]
  rfl

variable {R s} (a : ∀ i, Color R s (S i))

def palette : Color R s (.sigma S) :=
  ∑ i, (dye R s).pre (skim R s S i) ((dye R s).post (a i) (stir R s S i))

lemma Slides.inj (i : I) : Slides (a i) (palette S a) (QMat.inj S i) := by
  refine push (show (dye R s).Equivar (stir R s S i) _ _ from ?_)
  unfold Bimod.Equivar Bimod.Square palette
  rw [Bimod.pre_sum,Finset.sum_eq_single i]
  · rw [← Bimod.comp_pre,stir_skim,Bimod.id_pre]
  · intro k _ h; rw [← Bimod.comp_pre,stir_skim_ne _ _ _ h.symm,Bimod.zero_pre]
  · simp

lemma Slides.proj (i : I) : Slides (palette S a) (a i) (QMat.proj S i) := by
  refine select (show (dye R s).Equivar (skim R s S i) _ _ from ?_)
  unfold Bimod.Equivar Bimod.Square palette
  rw [Bimod.sum_post,Finset.sum_eq_single i]
  · rw [Bimod.pre_post,Bimod.post_post,stir_skim,Bimod.post_id]
  · intro k _ h
    rw [Bimod.pre_post,Bimod.post_post,stir_skim_ne _ _ _ h,Bimod.post_zero,Bimod.pre_zero]
  · simp

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
