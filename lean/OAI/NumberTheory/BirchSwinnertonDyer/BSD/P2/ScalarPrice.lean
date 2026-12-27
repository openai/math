module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Numerical RR on scalar matrix sheaves

For any local length finite on the represented unit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P2
open SharedCat Log

namespace LocalLen

variable {C : Type*} [Category* C] [Abelian C]
variable (L : LocalLen C) {X Y : C}

lemma ok_split (i : X ⟶ Y) (p : Y ⟶ X) (e : i ≫ p = 𝟙 X) (hY : L.ok Y) : L.ok X := by
  have z : i ≫ (𝟙 Y - p ≫ i) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, e, Category.id_comp, Category.comp_id, sub_self]
  refine L.ok.prop_of_isLimit_kernelFork (k := KernelFork.ofι i z) ?_ hY hY
  refine Fork.IsLimit.mk _ (fun s => s.ι ≫ p) (fun s => ?_) (fun s m hm => ?_)
  · have hs := s.condition
    rw [Preadditive.comp_sub, Category.comp_id, comp_zero, sub_eq_zero] at hs
    exact (Category.assoc ..).trans hs.symm
  · change s.pt ⟶ X at m
    change m ≫ i = s.ι at hm
    change m = s.ι ≫ p
    rw [← hm, Category.assoc, e, Category.comp_id]

lemma ok_generated (g : Generated X Y) (hY : L.ok Y) : L.ok X := by
  obtain ⟨ι, _, s, r, e⟩ := g
  let f : ι → C := fun _ => Y
  exact L.ok_split (Pi.lift (f := f) s) (∑ i, Pi.π f i ≫ r i)
    (by simpa only [Preadditive.comp_sum, ← Category.assoc, Pi.lift_comp_π] using e)
    (L.ok.prop_product (fun _ => hY))

lemma ok_raw {R : Type*} [Ring R] {S : Subring R}
    (F : RawOver S ⥤ C) [F.Additive] (h : L.ok (F.obj (vunit _))) (X) :
    L.ok (F.obj X) :=
  L.ok_generated ((RawOver.generated X).map F) h

end LocalLen

namespace Scalar

variable {A I : Type} {R : Type*} [Ring R]
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
  [ControlsMass P] [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : Scalar (WideLayout A Seam hr) L M) [W.GoodFrame]
variable [Fintype I] [LinearOrder I] (B : AxBlock A I)

omit [RefinesPole P] [LinearOrder I] in
lemma sections_base :
    Nonempty ((Γ (W.mat B)).obj (.base r) ≅ (reps _).obj (vunit _)) := by
  refine ⟨W.wideIso B (Twist.wide_base _ hr) ≪≫ (reps _).mapIso ?_⟩
  rw [ScalarCore.wide_obj]
  have aux {D} (e : D = Twist.base r) (d : (WideLayout A Seam hr).On B.s D) :
      Nonempty (W.here d ≅ vunit _) := by
    subst D
    exact ⟨(asIso (W.hereUnit d le_rfl)).symm⟩
  exact (aux (Twist.inflate_base ..) _).some

theorem priced
    (hr' : 0 < mass r)
    (ℓ : LocalLen (Obj (RawOver (M B.s)))) (d : ℝ)
    (h : ℓ.ok ((reps _).obj (vunit _)))
    (he : ℓ.len ((reps _).obj (vunit _)) = d) :
    Priced (W.mat B) ℓ (d / mass r ^ Fintype.card I) := by
  refine .of_rectangle (W.frame B) ?_ (fun _ => r) (fun _ => hr') ?_
  · intro D hd
    exact ℓ.ok.prop_of_iso (W.wideIso B hd).symm (ℓ.ok_raw _ h _)
  · refine (ℓ.iso (W.sections_base B).some).trans (he.trans ?_)
    rw [Finset.prod_const, Finset.card_univ, div_mul_cancel₀ _ (pow_ne_zero _ hr'.ne')]

theorem priced_weigh
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    (hr' : 0 < mass r)
    (F : Obj (RawOver (M B.s)) ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (d : ℝ) (hd : 0 ≤ d)
    (h : elen (F.obj ((reps _).obj (vunit _))) = ENNReal.ofReal d) :
    Priced (W.mat B) (LocalLen.weigh F) (d / mass r ^ Fintype.card I) := by
  refine W.priced B hr' _ d (show elen _ ≠ ∞ from ?_) (show (elen _).toReal = d from ?_)
  · rw [h]
    exact ENNReal.ofReal_ne_top
  · rw [h, ENNReal.toReal_ofReal hd]

end Scalar
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
