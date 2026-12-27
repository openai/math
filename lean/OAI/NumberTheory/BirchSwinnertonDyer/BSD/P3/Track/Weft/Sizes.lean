module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Volume and splitting in green twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track.Weft

open P2 Refinement SharedCat Log Realization
open scoped RootOrder Cut
attribute [-instance] hasImage_comp_iso

variable {R : Realization} [R.World] {c p : Nat.Primes} {z : ℝ}
variable {M : Refinement R z c p} {σ : SeatMode p} (T : Weft M σ)
variable {I : Type} [Finite I] {D E G : Fine p I} {U : Plain I}

section
variable [LinearOrder I] (n : ℕ) (B : AxBlock (Axis z) I)

theorem len_bill (d : D.Green) :
    len ((bill R c n).obj (T.line B d)) =
      Real.log (c.val ^ n : ℕ) * ∏ᶠ i, (D.width i / R.b) := by
  let h := Tight.of_cap R.ref D
  let u := h.green d
  rw [← rk_of_mono (T.J n B d u h.le),← size_imageSubobject,T.J_image]
  refine ((panel M n B σ).K_size (fits_gap _ _ d)).trans ?_
  rw [shapeZ_hang, shape_gap,vol]
  let := Fintype.ofFinite I
  rw [finprod_eq_prod_of_fintype,Finset.prod_div_distrib,Finset.prod_const,
    show axes I = Finset.univ by ext; simp,Finset.card_univ,← Nat.card_eq_fintype_card]
  exact div_mul_eq_mul_div _ _ _ |>.trans (mul_div_assoc ..)

end

theorem volume (k : I ↪ Axis z) (n : ℕ+) :
    (T.X.sensedGreen (golds R c) k n).Volume (mass (inkRef R p)) := by
  let := LinearOrder.lift' k k.injective
  let B := AxBlock.of k
  intro D d
  rw [test_len]
  change len ((bill R c n).obj (T.line B d)) / _ = _
  rw [len_bill,← testLog_eq (one_lt_pow₀ c.prop.one_lt n.pos.ne'),
    mul_div_cancel_left₀ _ (testLog_pos _).ne']
  simp [inkRef,tintpole]

section
variable [LinearOrder I] (n : ℕ) (B : AxBlock (Axis z) I)

theorem J_gap (d : D.Green) (e : E.Green) (u : U.Green)
    (h : E ≤ D) (l : D ≤ zoom p U) (a : Cut (Fine p I)) (eq : D - a.val = E) :
    (imageSubobject ((bill R c n).map (T.push B e d h))).push (T.J n B d u l) =
      (panel M n B σ).K (hang R.ref U) (gap l + a) := by
  rw [← Subobject.image_comp,push_J,J_image]
  congr 1
  apply Subtype.ext; subst E; simp; abel

theorem binary_bill (d : D.Green) (e : E.Green) (g : G.Green) (a : E ≤ D) (b : G ≤ D)
    (i : I) (x y : Cut (RefinedPole p))
    (ae : D - (unaryCut i x).val = E) (be : D - (unaryCut i y).val = G)
    (ha : apart x.val y.val) (m : mass x.val + mass y.val = D.width i) :
    Duo ((bill R c n).map (T.push B e d a)) ((bill R c n).map (T.push B g d b)) := by
  let h := Tight.of_cap R.ref D
  let u := h.green d
  refine Duo.of_image ⟨?_,?_⟩
  · rw [disjoint_iff_inf_le, ← Subobject.push_le_push_iff (T.J n B d u h.le),
      Subobject.push_inf,Subobject.push_bot,
      J_gap _ _ _ _ _ _ _ _ _ ae,J_gap _ _ _ _ _ _ _ _ _ be]
    exact ((panel M n B σ).K_binary_disjoint (fits_gap _ _ d)
      i x y ha (by rw [shapeZ_hang,shape_gap]; exact m)).le_bot
  · rw [codisjoint_iff_le_sup,← Subobject.push_le_push_iff (T.J n B d u h.le),
      Subobject.push_sup,Subobject.push_top,J_image,
      J_gap _ _ _ _ _ _ _ _ _ ae,J_gap _ _ _ _ _ _ _ _ _ be]
    exact ((panel M n B σ).K_binary_span i x y ha (fits_gap _ _ d)
      (by rw [shapeZ_hang,shape_gap]; exact m)).ge

end

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

section

variable {C D : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [Category* D] [Abelian D] {X Y Z : C}

private theorem duo_image (F : C ⥤ D) [F.Additive] (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : Duo (F.map f) (F.map g)) : IsIso (F.map (biprod.desc f g)) := by
  have e : (F.mapBiprod X Y).inv ≫ F.map (biprod.desc f g) =
      biprod.desc (F.map f) (F.map g) := by
    ext
    · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_desc, biprod.inl_desc]
    · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_desc, biprod.inr_desc]
  rw [← isIso_comp_left_iff (F.mapBiprod X Y).inv, e]
  exact h

private theorem rect_duo (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsIso (biprod.desc f g)) : Rect.Duo f g := by
  have l : f ≫ inv (biprod.desc f g) = biprod.inl := by simp [IsIso.comp_inv_eq]
  have r : g ≫ inv (biprod.desc f g) = biprod.inr := by simp [IsIso.comp_inv_eq]
  refine ⟨inv (biprod.desc f g) ≫ biprod.fst,inv (biprod.desc f g) ≫ biprod.snd,?_⟩
  constructor <;> try rw [← Category.assoc,l]; simp
  · rw [← Category.assoc,r]; simp
  · rw [← Category.assoc,r]; simp
  · apply (cancel_epi (biprod.desc f g)).mp
    simp only [Preadditive.comp_add,Category.assoc,IsIso.hom_inv_id_assoc,Category.comp_id]
    ext <;> simp

end

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem binary {ι : Type} (b : Budget ι) (k : ι → I ↪ Axis z) :
    (T.X.vpGreen b k).Binary := by
  intro D d i x y ha e dx dy
  apply rect_duo
  apply bill_iso_family M
  intro j n
  let := LinearOrder.lift' (k j) (k j).injective
  apply duo_image (VP.eval j ⋙ bill R c n) _ _
  exact T.binary_bill n (AxBlock.of (k j)) (d.eval j) (dx.eval j) (dy.eval j)
    (Twist.le_iff_eval.mp (sub_le_self _ (unaryCut i x).property) j)
    (Twist.le_iff_eval.mp (sub_le_self _ (unaryCut i y).property) j)
    i ⟨x.val j,x.property j⟩ ⟨y.val j,y.property j⟩
    (by simp) (by simp) (ha j)
    (by simpa using congrArg (fun v => v.val j) e)

end BSD.P3.Track.Weft

end OAI.NumberTheory.BirchSwinnertonDyer
