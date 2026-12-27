module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.TotalDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup

/-! # Betti cup by classes from the base -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory
open scoped Common.Analytic
namespace Dia
open Sing

variable {D E : Dia TopCat.{0}} {X Y : TopCat.{0}} {i : ℤ}
namespace Land

/-- Base cup action, base as left factor. -/
@[instance_reducible] def bAct (a : D.Land X) :
    DG.Pair ((of X).B ℚ) (D.B ℚ) (D.B ℚ) :=
  ((of X).cup D ℚ).post (a.graph.B ℚ)

lemma bAct_apply (a : D.Land X) (x y) :
    a.bAct x y = a.graph.B ℚ ((of X).cup D ℚ x y) := rfl

lemma bAct_one (a : D.Land X) (y) : a.bAct (bOne X ℚ) y = y := by
  have p := congrArg (fun f : D ⟶ᵈ D => f.ev (Sing ℚ) y) a.graph_pr₂
  rw [bAct_apply, bOne_cup]
  rw [Hom.ev_post, Hom.ev_id] at p
  exact p

lemma Over.bAct {a : D.Land X} {b : E.Land X} {f : D.Hom E i} (h : a.Over b f) (x y) :
    f.B ℚ (b.bAct x y) = a.bAct (((of X).B ℚ).par i x) (f.B ℚ y) := by
  have p := congrArg (fun g : D.Hom ((of X).tensor E) i =>
    g.ev (Sing ℚ) ((of X).cup E ℚ x y)) h.graph
  rw [Hom.ev_post, Hom.ev_pre, DG.Hom.composeRight_apply, DG.Hom.composeLeft_apply] at p
  rw [← Hom.B, ← Hom.B, ← Hom.B, ← Hom.B, tensorLeft_cup] at p
  exact p

lemma Over.bAct₀ {a : D.Land X} {b : E.Land X} {f : D ⟶ᵈ E} (h : a.Over b f) (x y) :
    f.B ℚ (b.bAct x y) = a.bAct x (f.B ℚ y) := by
  simpa using h.bAct x y

lemma bAct_post (a : D.Land X) (u : X ⟶ Y) (x y) :
    (a.post u).bAct x y = a.bAct ((ofHom u).B ℚ x) y := by
  rw [bAct_apply, graph_post, Hom.B, Hom.ev_post, DG.Hom.composeRight_apply]
  rw [← Hom.B, ← Hom.B, tensorRight_cup]
  rfl

lemma bAct_self (X : TopCat.{0}) (x y) :
    (self X).bAct x y = bCup X ℚ x y := by
  rw [bAct_apply, self_graph_eq, ←cupAlong_identity]
  exact diag_cupAlong X (𝟭 _) ℚ x y

lemma bAct_of (p : (of X).Land Y) (x y) :
    p.bAct x y = bCup X ℚ (bPull (p.π ()).hom.continuous ℚ x) y := by
  have h : (self X).post (p.π ()) = p := ext fun _ => Category.id_comp _
  exact (congrArg (fun a => a.bAct x y) h.symm).trans
    ((bAct_post _ _ _ _).trans (bAct_self ..))

end Land
end Dia

variable {R : Type} [CommRing R]
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  {i : ℤ}

namespace QP

/-- Projection of total spaces. -/
@[instance_reducible] def paramProj (σ : Param R B) :
    totalFunctor σ ⟶ (Functor.const (QP R)).obj (TopCat.of B) where
  app X := TopCat.ofHom ⟨_, X.space.continuous_projTotal σ⟩

end QP

namespace Dia
open Sing
variable {D E : Dia (QP R)}

/-- Projection of total space. -/
@[instance_reducible] def baseLand (D : Dia (QP R)) (σ : Param R B) :
    (D.total σ).Land (TopCat.of B) :=
  D.land (QP.paramProj σ)

/-- Cup by classes from the base. Via graph to the product diagram,
with the base first. -/
abbrev baseCup (D : Dia (QP R)) (σ : Param R B) :
    DG.Pair (Betti B ℚ) ((D.total σ).B ℚ) ((D.total σ).B ℚ) :=
  (D.baseLand σ).bAct

variable (D) (σ : Param R B)

lemma baseCup_one (y) : D.baseCup σ (bOne B ℚ) y = y :=
  (D.baseLand σ).bAct_one y

variable {D} in
lemma Hom.total_baseCup (f : D.Hom E i) (σ : Param R B) (x y) :
    (f.total σ).B ℚ (E.baseCup σ x y) =
      D.baseCup σ ((Betti B ℚ).par i x) ((f.total σ).B ℚ y) :=
  (land_map (QP.paramProj σ) f).bAct x y

variable {D} in
lemma Hom.total_baseCup₀ (f : D ⟶ᵈ E) (σ : Param R B) (x y) :
    (f.total σ).B ℚ (E.baseCup σ x y) = D.baseCup σ x ((f.total σ).B ℚ y) :=
  (land_map (QP.paramProj σ) f).bAct₀ x y

lemma pullTotal_over (g : C → B) (hg : Continuous g) :
    ((D.baseLand (σ.pull g hg)).post (TopCat.ofHom ⟨g,hg⟩)).Over
      (D.baseLand σ) (D.pullTotal σ g hg) :=
  D.land_nat (QP.pullTotal σ g hg) fun _ => rfl

lemma pullTotal_baseCup (g : C → B) (hg : Continuous g) (x y) :
    (D.pullTotal σ g hg).B ℚ (D.baseCup σ x y) =
      D.baseCup (σ.pull g hg) (bPull hg ℚ x) ((D.pullTotal σ g hg).B ℚ y) := by
  exact ((D.pullTotal_over σ g hg).bAct₀ x y).trans (Land.bAct_post ..)

lemma baseCup_of (X : QP R) (σ : Param R B) (x y) :
    (of X).baseCup σ x y =
      bCup (X.total σ) ℚ (bPull (X.space.continuous_projTotal σ) ℚ x) y :=
  Land.bAct_of (X := X.total σ) _ _ _

end Dia
namespace Dia.Land
open ProdCat

universe u v u' v'
variable {I : Type u} {I' : Type u'} [Category.{v} I] [Category.{v'} I']
variable {D : Dia I} {X : I}

/-- Apply a functor. -/
@[instance_reducible] def map (a : D.Land X) (F : I ⥤ I') :
    (D.map F).Land (F.obj X) where
  π i := F.map (a.π i)
  ok i := (a.ok i).map fun _ h => (F.map_comp ..).symm.trans (congrArg F.map h)

variable [ProdCat I] [ProdCat I']

lemma graph_map (a : D.Land X) (F : I ⥤ I') :
    a.graph.map F ≫ᵈ (of X).tensorCmp D F = (a.map F).graph := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, graph_row, mat_tensorCmp, DMat.cmp, DMat.map_apply]
  erw [cmp_fork, F.map_id]
  rfl

lemma bAct_map (a : D.Land X) (F : I ⥤ TopCat.{0}) (x y) :
    (a.map F).bAct x y = (a.graph.map F).B ℚ ((of X).cupAlong D F ℚ x y) := by
  rw [bAct_apply, ← graph_map, Hom.B, Hom.ev_post, DG.Hom.composeRight_apply,
    cupAlong_cmp]
  rfl

end Dia.Land
/-! The same operation on cochains (needed to detect monodromy). -/

namespace Dia
open Sing
namespace Land
variable {D E : Dia TopCat.{0}} {X Y : TopCat.{0}}

/-- Base cup on cochains. -/
@[instance_reducible] def cAct (a : D.Land X) :
    DG.Pair ((of X).eval (Sing ℚ)) (D.eval (Sing ℚ)) (D.eval (Sing ℚ)) :=
  ((tCup ℚ).eval (of X) D).post (a.graph.eval (Sing ℚ))

lemma cAct_apply (a : D.Land X) (x y) :
    a.cAct x y = a.graph.eval (Sing ℚ) ((tCup ℚ).eval (of X) D x y) := rfl

lemma bAct_cl (a : D.Land X) (x hx y hy) :
    a.bAct (((of X).eval (Sing ℚ)).cl x hx) ((D.eval (Sing ℚ)).cl y hy) =
      (D.eval (Sing ℚ)).cl (a.cAct x y) (a.cAct.cycle hx hy) := by
  rw [bAct_apply,cup, Theory.Pair.ev_cl, Hom.B, Hom.ev_cl]
  rfl

lemma Over.cAct {a : D.Land X} {b : E.Land X} {f : D.Hom E i} (h : a.Over b f) (x y) :
    f.eval (Sing ℚ) (b.cAct x y) =
      a.cAct (((of X).eval (Sing ℚ)).par i x) (f.eval (Sing ℚ) y) := by
  have p := congrArg (fun g : D.Hom ((of X).tensor E) i =>
    g.eval (Sing ℚ) ((tCup ℚ).eval (of X) E x y)) h.graph
  rw [Hom.eval_post, Hom.eval_pre, DG.Hom.composeRight_apply, DG.Hom.composeLeft_apply,
    Theory.Pair.eval_tensorLeft] at p
  exact p

lemma Over.cAct₀ {a : D.Land X} {b : E.Land X} {f : D ⟶ᵈ E} (h : a.Over b f) (x y) :
    f.eval (Sing ℚ) (b.cAct x y) = a.cAct x (f.eval (Sing ℚ) y) := by
  simpa using h.cAct x y

lemma cAct_post (a : D.Land X) (u : X ⟶ Y) (x y) :
    (a.post u).cAct x y = a.cAct ((ofHom u).eval (Sing ℚ) x) y := by
  rw [cAct_apply, graph_post, Hom.eval_post, DG.Hom.composeRight_apply,
    Theory.Pair.eval_tensorRight]
  rfl

lemma cAct_one (a : D.Land X) (y) : a.cAct (one X ℚ) y = y := by
  have h : ∀ (Y : TopCat.{0}) (f : Y ⟶ X) (z),
      Sing.cup Y ℚ (Sing.pull f.hom.continuous ℚ (one X ℚ)) z = z :=
    fun _ _ _ => by rw [pull_one,one_cup]
  rw [cAct_apply, Theory.Pair.eval_unit_left (tCup ℚ) X D (one X ℚ) (deg_one ..) h]
  have p := congrArg (fun f : D ⟶ᵈ D => f.eval (Sing ℚ) y) a.graph_pr₂
  rw [Hom.eval_post, Hom.eval_id] at p
  exact p

lemma cAct_cnst (a : D.Land X) (r : ℚ) (y) : a.cAct (cnst X ℚ r) y = r • y := by
  have h : cnst X ℚ r = r • one X ℚ := by simpa [one] using cnst_smul X r (1:ℚ)
  rw [h]
  let f : Co X ℚ →+ D.eval (Sing ℚ) := a.cAct.toAddMonoidHom.flip y
  exact (map_rat_smul f r (one X ℚ)).trans (congrArg _ (a.cAct_one y))

/-- Trivial land at the point. -/
@[instance_reducible] def dot (D : Dia TopCat.{0}) : D.Land (TopCat.of Unit) where
  π _ := TopCat.ofHom ⟨fun _ => (), continuous_const⟩
  ok i := (D.δ i).all_support.mono fun _ _ => rfl

end Land

variable (D : Dia (QP R)) (σ : Param R B)

/-- Base cup on cochains. -/
abbrev basePairCo :
    DG.Pair (Co B ℚ) ((D.total σ).eval (Sing ℚ)) ((D.total σ).eval (Sing ℚ)) :=
  (D.baseLand σ).cAct

lemma baseCup_cl (x hx y hy) :
    D.baseCup σ ((Co B ℚ).cl x hx) (((D.total σ).eval (Sing ℚ)).cl y hy) =
      ((D.total σ).eval (Sing ℚ)).cl (D.basePairCo σ x y)
        ((D.basePairCo σ).cycle hx hy) :=
  (D.baseLand σ).bAct_cl x hx y hy

lemma pullTotal_basePairCo (g : C → B) (hg : Continuous g) (x y) :
    (D.pullTotal σ g hg).eval (Sing ℚ) (D.basePairCo σ x y) =
      D.basePairCo (σ.pull g hg) (Sing.pull hg ℚ x) ((D.pullTotal σ g hg).eval (Sing ℚ) y) :=
  ((D.pullTotal_over σ g hg).cAct₀ x y).trans (Land.cAct_post ..)

private abbrev single (b : B) : TopCat.of Unit ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun _ => b, continuous_const⟩

private lemma overPt (b : B) :
    ((Land.dot _).post (single b)).Over (D.baseLand σ) (D.ptIncl σ b) :=
  D.land_nat (QP.ptIncl σ b) fun _ => rfl

lemma ptIncl_basePairCo (b : B) (x y) :
    (D.ptIncl σ b).eval (Sing ℚ) (D.basePairCo σ x y) =
      atPt b x • (D.ptIncl σ b).eval (Sing ℚ) y := by
  have h : (ofHom (single b)).eval (Sing ℚ) x = cnst Unit ℚ (atPt b x) :=
    pull_const Unit b x
  refine ((D.overPt σ b).cAct₀ x y).trans ((Land.cAct_post ..).trans ?_)
  rw [h]
  exact Land.cAct_cnst ..

lemma ptIncl'_basePairCo (b : B) {r : R →+* ℂ} (e : r = σ b) (x y) :
    (D.ptIncl' σ b e).eval (Sing ℚ) (D.basePairCo σ x y) =
      atPt b x • (D.ptIncl' σ b e).eval (Sing ℚ) y := by
  subst r
  rw [ptIncl'_rfl, ptIncl_basePairCo]


lemma ptIncl_baseCup (b : B) (x y) :
    (D.ptIncl σ b).B ℚ (D.baseCup σ x y) =
      bAtPt b x • (D.ptIncl σ b).B ℚ y := by
  obtain ⟨x,hx,rfl⟩ := (Co B ℚ).exists_cl x
  obtain ⟨y,hy,rfl⟩ := ((D.total σ).eval (Sing ℚ)).exists_cl y
  rw [baseCup_cl, Hom.B, Hom.ev_cl, Hom.ev_cl, bAtPt_cl, ← DG.cl_smul]
  congr 1
  exact D.ptIncl_basePairCo σ b x y


lemma ptIncl_baseCup_zero (b : B) {x} (hx : (Betti B ℚ).Deg 1 x) (y) :
    (D.ptIncl σ b).B ℚ (D.baseCup σ x y) = 0 := by
  have h : bAtPt b x = 0 := by simpa only [hx.part, ↓reduceIte, Int.reduceEq] using bAtPt_part b 1 x
  rw [ptIncl_baseCup, h, zero_smul]

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
