module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Support


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames

open _root_.CategoryTheory CategoryTheory Log P4 Lambda

variable {R : P2.Realization} [R.World]

structure Canvas (X : Raw R.A) (ι : Type) [Fintype ι] (s : Set ℝ) where
  frame : Frame X ι
  supp : frame.Support s
  mild : frame.Mild

namespace Canvas

lemma cross {B : Type*} [Ring B] {s t : Set ℝ} (M : Support ℝ B) (h : Disjoint s t) :
    Cross (M s) (M t) ⊤ :=
  ⟨le_top, le_top, M.commute h⟩

variable {s t : Set ℝ} {X Y X' Y' X'' Y'' : Raw R.A}
  {ι κ ι' κ' ι'' κ'' : Type} [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] [Fintype ι''] [Fintype κ'']
  (f : Canvas X ι s) (g : Canvas Y κ t) (h : Disjoint s t)

@[instance_reducible]
def obj : Raw R.A :=
  Joint.obj (cross R.palette.live h) f.supp.obj g.supp.obj

def joint : Joint (R.palette.live s) (R.palette.live t) X Y (f.obj g h) :=
  Joint.taut (cross R.palette.live h) f.supp.obj g.supp.obj

lemma arch_mem (R : P2.Realization) (s) :
    ∀ x ∈ R.palette.live s, R.W.archAQ.comp R.W.aAQ x ∈ R.paletteReal.live s :=
  fun _ hx => R.mem_aqSupport.mp (R.aAQ_mem_aqSupport.mpr hx)

lemma fin_mem (R : P2.Realization) [R.World] (p s) :
    ∀ x ∈ R.palette.live s, (R.af p).comp R.W.aAQ x ∈ (R.paletteFPlus p).live s :=
  fun _ hx => R.le_paletteFPlus_live p s
    ((R.af_mem_paletteF p _).mpr (R.aAQ_mem_aqSupport.mpr hx))

def tensor : Frame (f.obj g h) (ι × κ) where
  arch :=
    ((Joint.unit _ _).push _ (arch_mem R s) (arch_mem R t)).fixture
      ((f.joint g h).push _ (arch_mem R s) (arch_mem R t))
      (cross R.paletteReal.live h) f.frame.arch g.frame.arch
      f.supp.acol g.supp.acol f.supp.arow g.supp.arow
  fin p :=
    ((Joint.unit _ _).push _ (fin_mem R p s) (fin_mem R p t)).fixture
      ((f.joint g h).push _ (fin_mem R p s) (fin_mem R p t))
      (cross (R.paletteFPlus p).live h) (f.frame.fin p) (g.frame.fin p)
      (f.supp.fcol p) (g.supp.fcol p) (f.supp.frow p) (g.supp.frow p)

lemma tensor_arch (i j a b c) :
    ((f.tensor g h).arch.col (i,j)).matrix (a,b) c =
      (f.frame.arch.col i).matrix a c * (g.frame.arch.col j).matrix b c :=
  rfl

lemma tensor_fin (p i j a b c) :
    (((f.tensor g h).fin p).col (i,j)).matrix (a,b) c =
      ((f.frame.fin p).col i).matrix a c * ((g.frame.fin p).col j).matrix b c :=
  rfl

variable (f' : Canvas X' ι' s) (g' : Canvas Y' κ' t)
  (f'' : Canvas X'' ι'' s) (g'' : Canvas Y'' κ'' t)
  (x : X ⟶ X') (y : Y ⟶ Y')
  (hx : x.over (R.palette.live s)) (hy : y.over (R.palette.live t))

def map : f.obj g h ⟶ f'.obj g' h :=
  (f.joint g h).map (f'.joint g' h) (cross R.palette.live h) x y hx hy

lemma map_matrix :
    (f.map g h f' g' x y hx hy).matrix = mkron x.matrix y.matrix :=
  rfl

lemma map_id :
    f.map g h f g (𝟙 X) (𝟙 Y) f.supp.obj.id g.supp.obj.id = 𝟙 _ :=
  rfl

lemma map_comp (x' : X' ⟶ X'') (y' : Y' ⟶ Y'')
    (hx' : x'.over (R.palette.live s)) (hy' : y'.over (R.palette.live t)) :
    f.map g h f'' g'' (x ≫ x') (y ≫ y') (hx.comp hx') (hy.comp hy') =
      f.map g h f' g' x y hx hy ≫ f'.map g' h f'' g'' x' y' hx' hy' :=
  Proj.Hom.ext_matrix <|
    ((f.joint g h).map_comp (f'.joint g' h) (f''.joint g'' h)
      (cross R.palette.live h) x y hx hy x' y' hx' hy').symm

lemma map_section (x' : X' ⟶ X) (y' : Y' ⟶ Y)
    (hx' : x'.over (R.palette.live s)) (hy' : y'.over (R.palette.live t))
    (ex : x ≫ x' = 𝟙 X) (ey : y ≫ y' = 𝟙 Y) :
    f.map g h f' g' x y hx hy ≫ f'.map g' h f g x' y' hx' hy' = 𝟙 _ := by
  rw [← map_comp]
  apply Proj.Hom.ext_matrix
  rw [map_matrix, ex, ey]
  rfl

lemma post_arch (i j a b c) :
    ((f.tensor g h).arch.col (i,j) ≫ (f.map g h f' g' x y hx hy).real).matrix (a,b) c =
      (f.frame.arch.col i ≫ x.real).matrix a c * (g.frame.arch.col j ≫ y.real).matrix b c :=
  (Joint.unit _ _).post (f.joint g h) (f'.joint g' h)
    (cross R.palette.live h) _ (arch_mem R s) (arch_mem R t) (cross R.paletteReal.live h)
    _ _ (f.supp.acol i) (g.supp.acol j) x y hx hy (a,b) c

lemma post_fin (p i j a b c) :
    (((f.tensor g h).fin p).col (i,j) ≫
        (f.map g h f' g' x y hx hy).finite p).matrix (a,b) c =
      ((f.frame.fin p).col i ≫ x.finite p).matrix a c *
        ((g.frame.fin p).col j ≫ y.finite p).matrix b c :=
  (Joint.unit _ _).post (f.joint g h) (f'.joint g' h)
    (cross R.palette.live h) _ (fin_mem R p s) (fin_mem R p t)
    (cross (R.paletteFPlus p).live h)
    _ _ (f.supp.fcol p i) (g.supp.fcol p j) x y hx hy (a,b) c

end Canvas
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
