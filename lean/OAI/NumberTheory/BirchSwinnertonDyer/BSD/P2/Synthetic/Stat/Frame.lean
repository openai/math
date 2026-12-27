module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Section comparison law of a frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Exterior

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type} [Fintype I] {C : Type*} [Category* C] [Abelian C] [Length C]

namespace Stat

variable {R : ChDiagram (Divisor I) (Ind C)} {c : ℝ} (s : Stat R c)

include s

/-- Cohomology back in the length category. -/
def H (k : ℤ) : Divisor I ⥤ C :=
  Functor.essImage.liftFunctor (cohom R k) Ind.yoneda fun d => s.representable d k

def iso (k) : s.H k ⋙ Ind.yoneda ≅ cohom R k :=
  Functor.essImage.liftFunctorCompIso ..

lemma len_H (k) (d) : len ((s.H k).obj d) = hLength R d k :=
  (hLength_eq ((s.iso k).app d)).symm

lemma mono {d e} (l : d ≤ e) : Mono ((s.H 0).go l) := by
  have : Mono ((s.H 0 ⋙ Ind.yoneda).go l ≫ (s.iso 0).hom.app e) := by
    rw [(s.iso 0).hom.go_naturality]
    have : Mono ((cohom R 0).go l) := s.frame.mono_H0 _
    infer_instance
  exact Ind.yoneda.mono_of_mono_map
    (mono_of_mono ((s.H 0 ⋙ Ind.yoneda).go l) ((s.iso 0).hom.app e))

def atIso (k) (d) : Ind.yoneda.obj ((s.H k).obj d) ≅ (cohom R k).obj d :=
  (s.iso k).app d

lemma cart {p q} (k : ℤ) (h : CartSq (cohom R k) p q) : CartSq (s.H k) p q :=
  fun d => .of_map Ind.yoneda (by rw [← (s.H k).map_comp,← (s.H k).map_comp];rfl)
    (h.of_iso (s.iso k).symm d)

open Subobject

private lemma drop_H (k) (d) (p) :
    push ((s.atIso k d).hom) (fmap Ind.yoneda (drop (s.H k) d p)) =
      incImage (cohom R k) d p := by
  rw [drop,fmap_image]
  have h := incImage_push_eq ((s.iso k).hom) d p
  rw [incImage_eq] at h
  exact h

theorem law : Law (s.H 0) c where
  mono := s.mono
  unary i _ _ h := s.cart 0 (s.frame.cartSq_H0_cr i h)
  seam ij _ _ h := s.cart 0 (s.frame.cartSq_H0 (.separated ij h))
  volume {t} n B :=
    (s.len_H 0 ⟨B,t⟩).trans ((s.null_sections (D := ⟨B,t⟩) n).trans (by
      rw [Rect.vol, finprod_eq_prod_of_fintype];rfl))
  pass {d} n i j ij p x y qual money := by
    obtain ⟨z,le,hc,cov⟩ := PairChart.cover_cut p qual.covers
    let X : Cut Pole := ⟨x.pole,x.nonneg⟩
    let Y : Cut Pole := ⟨y.pole,y.nonneg⟩
    have g : FrameRule (unaryCut i X) (unaryCut j Y) (seamCut i j z) :=
      .covers ij hc ((Seam.covers_pole ..).mpr ⟨X.2,Y.2,cov⟩)
    rw [Pass,← fmap_le_fmap_iff Ind.yoneda,fmap_sup,
      ← push_le_push_iff ((s.atIso 0 d).hom), push_sup,drop_H,drop_H,drop_H]
    have le' : (seamCut i j z : Cut (T I)) ≤ seamCut i j p := Twist.pair_mono _ _ (show z.val ≤ p.val from le)
    refine (incImage_anti _ _ le').trans ((s.frame.guard g).incidence d 0 ?_)
    have nn : (d-(unaryCut i X).val-(unaryCut j Y).val).Null :=
      fun k l => by simpa using n k l
    have := (s.frame.toInertia.inZero (nn.wideWith_iff.mpr money)).2
    exact CochainComplex.isZero_of_isLE _ 0 _

end Stat


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
