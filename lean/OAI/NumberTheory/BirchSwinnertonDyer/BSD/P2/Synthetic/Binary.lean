module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Net


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

open Rect

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {I : Type}

section
variable [Length C]

lemma binary {W : Wire C} {f : ℝ} (hl : W.HasLengths f) :
    Binary 0 W.toFunctor := by
  have lenW (p) : len (W.obj p) = f * (mass p)⁺ := hl p
  refine ⟨?_,?_,?_⟩
  · intro a h
    rw [add_zero] at h
    rw [← len_eq_zero,lenW,posPart_eq_zero.mpr h,mul_zero]
  · intro a b c d tile ha
    rw [add_zero] at ha
    have lengths : len (W.obj d) = len (W.obj b) + len (W.obj c) := by
      have hd : mass d = mass b + mass c := by
        rw [← zero_add (mass d), ← ha, ← map_add, ← tile.inf_eq, ← tile.sup_eq,
          inf_add_sup,map_add]
      have hb : 0 ≤ mass b := ha.ge.trans (mass.monotone' tile.ab)
      have hc : 0 ≤ mass c := ha.ge.trans (mass.monotone' tile.ac)
      rw [lenW,lenW,lenW,hd,posPart_of_nonneg (add_nonneg hb hc),
        posPart_of_nonneg hb,posPart_of_nonneg hc,mul_add]
    rw [duo_iff]
    let p := biprod.desc (W.incl tile.bd) (W.incl tile.cd)
    have : Epi p := by
      refine (rk_eq_len_target_iff _).mp (le_antisymm (rk_le_len_target _) ?_)
      have h0 : len (W.obj (b ⊓ c)) = 0 := by rw [tile.inf_eq,lenW,ha]; simp
      have e := size_inf_add_size_sup (W.cut tile.bd) (W.cut tile.cd)
      rw [W.meet,W.size_cut,W.size_cut,W.size_cut,h0,zero_add] at e
      rw [lengths, ← e]
      refine size_mono (sup_le ?_ ?_)
      · simpa [p, Sheet.cut_eq_image] using imageSubobject_comp_le biprod.inl p
      · simpa [p, Sheet.cut_eq_image] using imageSubobject_comp_le biprod.inr p
    exact isIso_of_epi_of_len_le p (by rw [len_biprod, lengths])
  · intro a b h h'
    refine isIso_of_mono_of_len_le (W.incl h) ?_
    rw [add_zero, add_zero] at h'
    rw [lenW,lenW,h']

variable [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
variable {U : I → Wire C} {f : I → ℝ}

lemma rect_len [Fintype I] (hl : ∀ i, (U i).HasLengths (f i)) (p) :
    len ((Sheet.tensorAll U).obj p) = ∏ i, (f i * (mass (p i))⁺) := by
  rw [Sheet.tensorAll_obj,len_tensorPi]
  exact Finset.prod_congr rfl fun i _ => hl i _

lemma tensor_box [Finite I] (hl : ∀ i, (U i).HasLengths (f i)) :
    BoxLaw 0 (Sheet.tensorAll U).toFunctor := by
  classical
  let := Fintype.ofFinite I
  intro i p
  let W : Wire C := (Sheet.tensorAll U).reindex (put i p) (by
    intro a b
    funext j; by_cases h : j = i <;> simp [h])
  refine binary (W := W) (f := f i * ∏ j ∈ Finset.univ.erase i, (f j * (mass (p j))⁺)) ?_
  intro x
  change len ((Sheet.tensorAll U).obj (put i p x)) = _ * (mass x)⁺
  rw [rect_len hl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), put_self,
    mul_right_comm (f i) _ (mass x)⁺]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [put_ne _ _ _ (Finset.mem_erase.mp hj).1]

end

variable [Finite I] [MonoidalCategory C] [TensorExact C] [Length C] {W : Wire C}

def toTop (u : I → Label W) : mix u ⟶ (W.rect I).toFunctor where
  app := mixInc u
  naturality p q g := by
    change tensorPi.map (fun i => (u i).wire.map (homOfLE (g.le i))) ≫ _ =
      _ ≫ tensorPi.map (fun i => W.map (homOfLE (g.le i)))
    unfold mixInc
    rw [tensorPi.map_map,tensorPi.map_map]
    exact congrArg tensorPi.map (funext fun i => (u i).inc.naturality _)

def nextLabel {u v : I → Label W} (h : u ≤ v) : mix u ⟶ mix v where
  app := mixTo h
  naturality p q g := by
    change tensorPi.map (fun i => (u i).wire.map (homOfLE (g.le i))) ≫ _ =
      _ ≫ tensorPi.map (fun i => (v i).wire.map (homOfLE (g.le i)))
    unfold mixTo
    rw [tensorPi.map_map,tensorPi.map_map]
    exact congrArg tensorPi.map (funext fun i => (Label.toward (h i)).naturality _)

instance binary_mix [Length.Multiplicative C] (u : I → Label W) :
    Box.Binary (Box.ofNet Pole.H (mix u)) :=
  Box.binary_ofNet (tensor_box (f := fun i => (u i).factor) (fun i => (u i).lengths))

end Synthetic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
