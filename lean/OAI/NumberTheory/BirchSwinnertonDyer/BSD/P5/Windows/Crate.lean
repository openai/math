module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Freight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Remit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tower


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {P : Probe} [P.Saturated]
variable {α β : Type} [Fintype α] [Fintype β]

def cargoMat {X : α → Ban ℂ P} {Y : β → Ban ℂ P}
    (f : ∀ b a, X a ⟶ Y b) : Ban.bpi X ⟶ Ban.bpi Y :=
  ∑ b, ∑ a, Ban.bπ X a ≫ f b a ≫ Ban.bι Y b

section

variable {X : α → Ban ℂ P} {Y : β → Ban ℂ P} (f : ∀ b a, X a ⟶ Y b)

omit [P.Saturated] in
lemma cargoMat_get (a b) : Ban.bι X a ≫ cargoMat f ≫ Ban.bπ Y b = f b a := by
  rw [cargoMat, Preadditive.sum_comp, Finset.sum_eq_single b, Preadditive.sum_comp,
    Preadditive.comp_sum, Finset.sum_eq_single a]
  · simp
  · intro a' _ h
    simp [h.symm]
  · simp
  · intro b' _ h
    simp [Preadditive.sum_comp,h]
  · simp

lemma cargoMat_rank {A B : Ban ℂ P} (p : ∀ a, A ⟶ X a) (q : ∀ b, Y b ⟶ B) :
    Ban.rk (∑ b, ∑ a, p a ≫ f b a ≫ q b) ≤ Ban.rk (cargoMat f) := by
  refine le_trans ?_ ((Ban.rk_comp_le_right (∑ a, p a ≫ Ban.bι X a) _).trans
    (Ban.rk_comp_le_left _ (∑ b, Ban.bπ Y b ≫ q b)))
  apply le_of_eq
  apply congrArg
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, reassoc_of% cargoMat_get]

end

variable {h : ℝ} {r : ℝ≥0∞}

lemma loads_iff {X Y : EntCat (Ban ℂ P)} {W : X ⟶ Y} :
    Loads W h r ↔ ∀ {α β : Type} [Fintype α] [Fintype β]
      (x : α → X.seq.ι) (z : α → ℂ) (l : α → ℕ) (y : β → Y.seq.ι),
      (∀ b, (Y.seq.d (y b) : ℝ) ≤ h) →
      Ban.rk (cargoMat fun b a => (specimen (z a) (l a) W).mat (y b) (x a)) ≤ r :=
  ⟨fun w _ _ _ _ x z l y => w.bound x z l (Ban.bπ _) y (Ban.bι _),
    fun w => ⟨fun x z l p y q hy => (cargoMat_rank _ p q).trans (w x z l y hy)⟩⟩

open FlagBan

lemma cargoMat_minor {X : α → FlagBan ℂ P} {Y : β → FlagBan ℂ P}
    (f : ∀ b a, X a ⟶ Y b) :
    Ban.rk (cargoMat fun b a => (f b a).minor) ≤ Ban.rk (cargoMat fun b a => (f b a).hom) := by
  have g :
      Ban.rk ((Q _ _).map (∑ b, ∑ a, bπ X a ≫ f b a ≫ bι Y b)) ≤
      Ban.rk ((U _ _).map (∑ b, ∑ a, bπ X a ≫ f b a ≫ bι Y b)) := rk_minor_le _
  simp only [Functor.map_sum,Functor.map_comp] at g
  exact g

theorem Loads.minor {X Y : EntCat (FlagBan ℂ P)} (W : X ⟶ Y)
    (w : Loads ((entU _ _).map W) h r) : Loads ((entQ _ _).map W) h r := by
  apply loads_iff.mpr
  intro α β _ _ x z l y d
  refine le_trans ?_ (loads_iff.mp w x z l y d)
  conv_lhs => enter [1,1,b,a]; rw [specimen_map (Q_preserves ℂ P)]
  conv_rhs => enter [1,1,b,a]; rw [specimen_map (U_preserves ℂ P)]
  exact cargoMat_minor (fun b a => (specimen (z a) (l a) W).mat (y b) (x a))

theorem Freight.minor {I : Type*} {T N : I → ℝ} {X Y : I → EntCat (FlagBan ℂ P)}
    (W : ∀ i, X i ⟶ Y i)
    (f : Freight T N (fun i => (entU _ _).map (W i))) :
    Freight T N (fun i => (entQ _ _).map (W i)) :=
  let ⟨c,p,w⟩ := f
  ⟨c,p,fun i h hh => Loads.minor _ (w i h hh)⟩

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
