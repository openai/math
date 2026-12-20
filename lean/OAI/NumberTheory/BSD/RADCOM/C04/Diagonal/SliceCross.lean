module
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Take
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec

/-!
# Tensoring a family that forces

Forcing by a family of moving blocks in the horizontal bundle
propagates to the tensor with a vertical bundle. The vertical component
of each block there must force vertically on its own.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
open Sheet

variable {W : Coh} [W.Zonal] (Z : Slice W) {A B : W.C.Ob}
variable {X Y X' Y' : W.G.Cut} {U V : W.C.Cut}

lemma red_mul (A B) : Z.red (A * B) = Z.red A * Z.red B :=
  (Z.v.red_mul_red Z.d A B).symm

lemma cross_power (A B) (U V) (t) :
    (Z.red A).cross (Z.red B) U (Z.power B t ⊔ V) =
      Z.power (A * B) t ⊔ (Z.red A).cross (Z.red B) U V := by
  unfold Ob.cross power
  rw [Z.red_mul, Z.v.mul_power, Cut.mul_sup_cut, sup_left_comm]

variable (hd : 0 ≤ Z.d)
include hd

lemma part_le_iff : Z.part A U ≤ V ↔ Z.part A U ≤ Z.part A V :=
  W.part_le_iff _ (Z.red_local hd A)

lemma take_le_iff : Z.take A X ≤ Z.spec A Y ↔ Z.take A X ≤ Z.take A Y :=
  Z.part_le_iff hd

lemma part_cross (u : U ≤ (Z.red A).full) (v : V ≤ (Z.red B).full) :
    Z.part (A * B) ((Z.red A).cross (Z.red B) U V) =
      (Z.red A).cross (Z.red B) (Z.part A U) (Z.part B V) := by
  unfold Ob.cross part
  rw [Z.red_mul, W.part_sup, W.part_mul_left _ (Z.red_local hd A) u le_rfl,
    W.part_mul_right _ (Z.red_local hd B) le_rfl v]

lemma spec_le (x : W.Reg A X) : Z.spec A X ≤ (Z.red A).full :=
  (x.dom Z.v).spec_le hd

lemma spec_cross (x : W.Reg A X) (y : W.Reg B Y) :
    Z.spec (A * B) (W.cyl A B X Y) =
      (Z.red A).cross (Z.red B) (Z.spec A X) (Z.spec B Y) :=
  (x.dom Z.v).spec_cross hd (y.dom _)

lemma take_cross (x : W.Reg A X) (y : W.Reg B Y) :
    Z.take (A * B) (W.cyl A B X Y) =
      (Z.red A).cross (Z.red B) (Z.take A X) (Z.take B Y) := by
  rw [take, Z.spec_cross hd x y]
  exact Z.part_cross hd (Z.spec_le hd x) (Z.spec_le hd y)

lemma cross_le (x : W.Reg A X) (y : W.Reg B Y) (x' : W.Reg A X') (y' : W.Reg B Y')
    (a : Z.take A X ≤ Z.take A X') (b : Z.take B Y ≤ Z.take B Y') :
    Z.take (A * B) (W.cyl A B X Y) ≤ Z.take (A * B) (W.cyl A B X' Y') := by
  rw [Z.take_cross hd x y, Z.take_cross hd x' y']
  exact Ob.cross_mono _ _ a b

variable {ι : Type}

private lemma merge (x : W.Reg A X) (b : W.Bundle B)
    (u : U ≤ (Z.red (A * B)).full)
    {V : ι → W.C.Cut} (v : ∀ i, V i ≤ (Z.red B).full)
    (h : ∀ i, U ≤ (Z.red A).cross (Z.red B) (Z.spec A X) (V i)) (s : Finset ι) :
    ∃ V₀ ≤ (Z.red B).full, (∀ i ∈ s, V₀ ≤ V i) ∧
      U ≤ (Z.red A).cross (Z.red B) (Z.spec A X) V₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_,le_rfl,by simp, ?_⟩
    rw [Ob.cross_full_right (Z.spec_le hd x), ← Z.red_mul]
    exact u
  | @insert i s _ ih =>
    obtain ⟨V₀,v₀,l,c⟩ := ih
    refine ⟨V₀ ⊓ V i,inf_le_left.trans v₀,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (l _ hj)
    · exact le_trans (le_inf c (h i)) ((x.dom Z.v).cross_inf hd b v₀ (v i)).ge

lemma force_cross [Fintype ι] (x : W.Reg A X) (y : W.Reg B Y)
    {L M : ι → W.G.Cut} (l : ∀ i, W.Reg A (L i)) (m : ∀ i, W.Reg B (M i))
    (a : ∀ i, Z.take A (L i) ≤ Z.take A X) {t} (f : Z.Force B t M Y) :
    Z.Force (A * B) t (fun i => W.cyl A B (L i) (M i)) (W.cyl A B X Y) := by
  intro U _ h
  have u : Z.part (A * B) U ≤ (Z.red (A * B)).full := W.part_le_full _ _ _
  have each (i) : Z.part (A * B) U ≤
      (Z.red A).cross (Z.red B) (Z.spec A X) (Z.spec B (M i)) := by
    rw [← Z.spec_cross hd x (m i)]
    refine le_trans ?_ (Z.take_le_spec hd _ _)
    refine le_trans ?_ (Z.cross_le hd (l i) (m i) x (m i) (a i) le_rfl)
    exact W.part_mono _ _ (h i)
  obtain ⟨V,v,w,c⟩ := Z.merge hd x y.bundle u (fun i => Z.spec_le hd (m i)) each Finset.univ
  have fy := f V v (fun i => w i (Finset.mem_univ _))
  have c' := (Z.part_le_iff hd).mp c
  rw [Z.part_cross hd (Z.spec_le hd x) v] at c'
  rw [Z.spec_cross hd x y, ← Z.cross_power]
  exact c'.trans (Ob.cross_mono _ _ (Z.take_le_spec hd _ _) fy)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
