module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.PortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBig
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stability


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

open SharedCat

universe v
variable {p : Cfg} [fl : Flooring p] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E]
  (X : Raw p C) (Y : Raw p D) (Z : Raw p E)

variable {X Y Z} (x : Valid X) (y : Valid Y) (z : Valid Z)

namespace Valid

lemma V_pp (i : Finset ℝ) : (Pro.map Ind.yoneda).essImage (x.V.obj i) := by
  exact x.V_pp_impl i

lemma V_const {r : Rate p} (i : Finset ℝ) (h : StableOn X r i)
    (n : ℤ) (hn : max 1 n + 3 ≤ i.card) :
    PIP.const.essImage ((FaceBig.co i x.V).homology n) := by
  exact x.V_const_impl i h n hn

lemma V_quasi {r : Rate p} (i j : Finset ℝ) (h : StableOn X r i)
    (k : (j : Set ℝ) ⊆ i) (n : ℤ) (hn : max 1 n + 3 ≤ j.card) :
    QuasiIsoAt (FaceBig.res x.V k) n := by
  exact x.V_quasi_impl i j h k n hn

lemma vmap_id (i : Finset ℝ) :
    (x.vmap x (Tunnel.id C) (𝟙 X)).app i = 𝟙 (x.V.obj i) := by
  exact x.vmap_id' i

lemma vmap_comp (F : Tunnel C D) (G : Tunnel D E)
    (f : X.post F.base ⟶ Y) (g : Y.post G.base ⟶ Z)
    (a : X.post (F.base ⋙ G.base) ⟶ Z)
    (h : ∀ i, G.base.map (f.app i) ≫ g.app i = a.app i)
    (i : Finset ℝ) :
    G.pip.map ((x.vmap y F f).app i) ≫ (y.vmap z G g).app i =
      (x.vmap z (F.comp G) a).app i := by
  exact x.vmap_comp' y z F G f g a h i

lemma vmap_nat {F G : Tunnel C D} (s : F ⟶ G)
    (f : X.post F.base ⟶ Y) (g : X.post G.base ⟶ Y)
    (h : ∀ i, s.base.app (X.obj i) ≫ g.app i = f.app i)
    (i : Finset ℝ) :
    s.pip.app (x.V.obj i) ≫ (x.vmap y G g).app i =
      (x.vmap y F f).app i := by
  exact x.vmap_nat' y s f g h i

lemma vmap_iso (F : Tunnel C D) (f : X.post F.base ⟶ Y)
    (i : Finset ℝ) (h : ∀ j, j.face ⊆ i → IsIso (f.app j)) :
    IsIso ((x.vmap y F f).app i) := by
  exact (show Between x y from ⟨F,f⟩).VMap_iso i (fun j e ↦ h j e.le)

lemma vhom_ses {Y Z : Raw p C} (y : Valid Y) (z : Valid Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ j, IsSES (f.app j) (g.app j))
    (i : Finset ℝ) :
    IsSES ((x.vhom y f).app i) ((y.vhom z g).app i) := by
  exact (show RawSeq x y z from ⟨f,g,h⟩).VMap.app i

end Valid
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
