module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Variance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-! Free supported objects. Amplification on actual operators and total ranks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Delta Log P4 P4.Invariant P3 P3.Vol

attribute [-simp] End.one_def End.mul_def

section

open Finset
variable {A : Type*} [Ring A]

/-! ## Amplifying idempotents -/

variable {κ : Type} [DecidableEq κ] [Fintype κ]

section

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

structure Tag (κ : Type) [DecidableEq κ] (X Y : C) where
  i : κ → (X ⟶ Y)
  p : κ → (Y ⟶ X)
  law h k : i h ≫ p k = if k = h then 𝟙 _ else 0

attribute [reassoc] Tag.law

namespace Tag

variable {X Y : C} (t : Tag κ X Y)

def map (F : C ⥤ D) [F.Additive] : Tag κ (F.obj X) (F.obj Y) where
  i h := F.map (t.i h)
  p h := F.map (t.p h)
  law h k := by rw [← F.map_comp,t.law]; split <;> simp

def spread (x : End X) : End Y :=
  End.coeEnd (∑ h, t.p h ≫ x.coeHom ≫ t.i h)

lemma spread_coe (x : End X) : (t.spread x).coeHom = ∑ h, t.p h ≫ x.coeHom ≫ t.i h := rfl

lemma spread_add (x y) : t.spread (x+y) = t.spread x + t.spread y := by
  apply End.coeHom_injective
  simp [spread_coe,sum_add_distrib]

lemma spread_zero : t.spread 0 = 0 := by
  simpa using t.spread_add 0 0

lemma spread_smul {K : Type*} [Semiring K] [Linear K C] (a : K) (x) :
    t.spread (a • x) = a • t.spread x := by
  apply End.coeHom_injective
  simp [spread_coe,smul_sum]

@[reassoc] lemma i_spread (h) (x : End X) :
    t.i h ≫ (t.spread x).coeHom = x.coeHom ≫ t.i h := by
  rw [spread_coe,Preadditive.comp_sum,sum_eq_single_of_mem h (mem_univ _)]
  · rw [law_assoc,ite_eq_left rfl,Category.id_comp]
  · intro k _ hk; rw [law_assoc,ite_eq_right hk,Limits.zero_comp]

lemma spread_mul (x y) : t.spread (x*y) = t.spread x * t.spread y := by
  apply End.coeHom_injective
  rw [spread_coe,End.coeHom_mul,End.coeHom_mul,t.spread_coe y,Preadditive.sum_comp]
  simp_rw [Category.assoc,i_spread]

lemma map_spread (F : C ⥤ D) [F.Additive] (x) :
    F.mapEndRingHom Y (t.spread x) = (t.map F).spread (F.mapEndRingHom X x) := by
  apply End.coeHom_injective
  simp [spread_coe,map]

end Tag
end

open Ban
variable {P : Probe} [P.Saturated] {K : Type} [RCLike K]

section
variable {X Y : Ban K P}

lemma Tag.spread_rk (t : Tag κ X Y) (x : End X) :
    rk (t.spread x).coeHom = Fintype.card κ * rk x.coeHom := by
  have e : descPi t.i ≫ (t.spread x).coeHom ≫ liftPi t.p = mapPi (fun _ => x.coeHom) := by
    refine pi_ext' fun h => pi_ext fun k => ?_
    rw [ι_descPi_assoc,t.i_spread_assoc,ι_mapPi]
    simp_rw [Category.assoc,liftPi_π,t.law,ι_π]
    simp [eq_comm]
  rw [show (Fintype.card κ : ENNReal) * _ = ∑ _ : κ, rk x.coeHom by simp]
  apply le_antisymm
  · rw [Tag.spread_coe]
    exact (rk_sum_le ..).trans (sum_le_sum fun _ _ =>
      (rk_comp_le_right ..).trans (rk_comp_le_left ..))
  · rw [← rk_mapPi (fun _ : κ => x.coeHom), ← e]
    exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

lemma rk_add {x y : X ⟶ X} (hx : x ≫ x = x) (hy : y ≫ y = y)
    (h : x ≫ y = 0) (h' : y ≫ x = 0) : rk (x+y) = rk x + rk y := by
  have e : desc x y ≫ (x+y) ≫ Ban.lift x y = prodMap x y := by
    apply prod_ext' <;> apply prod_ext <;> simp [hx,hy,h,h']
  refine le_antisymm (rk_add_le ..) ?_
  rw [← rk_prodMap,← e]
  exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

lemma weight_map (f : A →+* End X) (hf : X.Finite) :
    Weight (fun a => (rk (f a).coeHom).toReal) where
  nonneg _ _ := ENNReal.toReal_nonneg
  ortho {x y} hx hy h h' := by
    rw [map_add,End.coeHom_add,rk_add,
      ENNReal.toReal_add (rk_ne_top hf _) (rk_ne_top hf _)]
    · exact (hx.map f).eq
    · exact (hy.map f).eq
    · rw [← End.coeHom_mul, ← map_mul,h',map_zero]; rfl
    · rw [← End.coeHom_mul, ← map_mul,h,map_zero]; rfl

end

open FlagBan

variable {X Y : FlagBan K P}

def glaze (x : End X) : ℝ := (rk x.coeHom.hom).toReal

def shade (x : End X) : ℝ := (rk x.coeHom.minor).toReal

lemma shade_le (hf : X.obj.Finite) (x : End X) : shade x ≤ glaze x :=
  ENNReal.toReal_mono (rk_ne_top hf _) (rk_minor_le _)

lemma weight_glaze (hf : X.obj.Finite) : Weight (glaze (X := X)) :=
  weight_map ((U _ _).mapEndRingHom X) hf

lemma weight_shade (hf : X.obj.Finite) : Weight (shade (X := X)) :=
  weight_map ((Q _ _).mapEndRingHom X) (Y_finite hf)

lemma Tag.glaze_spread (t : Tag κ X Y) (x : End X) :
    glaze (t.spread x) = Fintype.card κ * glaze x := by
  change (rk ((U _ _).mapEndRingHom _ _).coeHom).toReal = _
  rw [map_spread,spread_rk,ENNReal.toReal_mul,ENNReal.toReal_natCast]; rfl

lemma Tag.shade_spread (t : Tag κ X Y) (x : End X) :
    shade (t.spread x) = Fintype.card κ * shade x := by
  change (rk ((Q _ _).mapEndRingHom _ _).coeHom).toReal = _
  rw [map_spread,spread_rk,ENNReal.toReal_mul,ENNReal.toReal_natCast]; rfl

end

variable {B : Basin} {p : Nat.Primes}
variable {X Y : SWallet B}
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev forget (X : SWallet B) := (SWallet.free B).obj X

abbrev shape (X : SWallet B) : Type := (forget X).back.shape

def cash (X : SWallet B) : Mat (shape X) B.R.AQ :=
  ((SWallet.bill B).obj X).raw.proj

def bid (f : X ⟶ Y) : Matrix (shape Y) (shape X) B.R.AQ := f.hom.raw.matrix

lemma bid_inj : Function.Injective (bid (X := X) (Y := Y)) := fun _ _ h =>
  InducedCategory.hom_ext (Proj.Hom.raw_ext (Proj.Hom.ext_matrix h))

lemma bid_comp {Z : SWallet B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    bid (f ≫ g) = bid g * bid f := rfl

lemma bid_id : bid (𝟙 X) = cash X := rfl
lemma bid_zero : bid (0 : X ⟶ Y) = 0 := rfl
lemma bid_add (f g : X ⟶ Y) : bid (f+g) = bid f + bid g := rfl

lemma cash_mem (i j) : cash X i j ∈ B.R.aqSupport (footprint B) :=
  ((SWallet.bill B).obj X).raw_over i j

lemma mul_cash (f : X ⟶ Y) : bid f * cash X = bid f := f.hom.raw.right_matrix
lemma cash_mul (f : X ⟶ Y) : cash Y * bid f = bid f := f.hom.raw.left_matrix
lemma cash_sq (X : SWallet B) : cash X * cash X = cash X := mul_cash (𝟙 X)

def make (m : Matrix (shape Y) (shape X) B.R.AQ)
    (r : m * cash X = m) (l : cash Y * m = m)
    (h : ∀ i j, m i j ∈ B.R.aqSupport (footprint B)) : X ⟶ Y :=
  ⟨RawOver.liftHom (Raw.hom m r l) h⟩

lemma bid_make (m : Matrix (shape Y) (shape X) B.R.AQ) (r l h) :
    bid (make m r l h) = m := rfl

def scalar (X : SWallet B) : ℚ →+* End X where
  toFun q := End.coeEnd (make (q • cash X)
    (by rw [smul_mul_assoc,cash_sq]) (by rw [mul_smul_comm,cash_sq])
    (fun _ _ => Subalgebra.smul_mem _ (cash_mem ..) q))
  map_one' := End.coeHom_injective <| bid_inj (by simp [bid_make,bid_id])
  map_zero' := End.coeHom_injective <| bid_inj (by simp [bid_make,bid_zero])
  map_add' _ _ := End.coeHom_injective <| bid_inj (by simp [bid_make,bid_add,add_smul])
  map_mul' _ _ := End.coeHom_injective <| bid_inj (by
    simp only [End.coeHom_mul,End.coeHom_coeEnd,bid_comp,bid_make]
    rw [mul_smul,smul_mul_assoc,mul_smul_comm,cash_sq])

lemma scalar_apply (q : ℚ) : bid ((scalar X) q).coeHom = q • cash X := rfl

@[instance_reducible] def purse (X : SWallet B) : Algebra ℚ (End X) :=
  (scalar X).toAlgebra' fun q x => End.coeHom_injective <| bid_inj (by
    simp only [End.coeHom_mul,bid_comp,scalar_apply]
    rw [smul_mul_assoc,cash_mul,mul_smul_comm,mul_cash])

/-- The free object of the indicated shape. -/
@[instance_reducible]
def ticket (B : Basin) (I : Type) [Fintype I] [DecidableEq I] : SWallet B :=
  SWallet.make B (Raw.mk (Log.Shape.of I) 1 (one_mul _)) (by
    intro i j
    change (1 : Mat I _) i j ∈ _
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _)

lemma cash_ticket : cash (ticket B I) = 1 :=
  Matrix.map_one B.R.W.aAQ (map_zero _) (map_one _)

section

variable [DecidableEq κ] (s : shape X × κ ↪ J)

def punch : Tag κ X (ticket B J) where
  i h := make (inc s h * cash X)
    (by rw [Matrix.mul_assoc,cash_sq]) (by rw [cash_ticket,Matrix.one_mul]) (by
      intro i j; rw [Matrix.mul_apply]
      refine Subalgebra.sum_mem _ (fun k _ => mul_mem ?_ (cash_mem ..))
      rw [inc,Matrix.of_apply]
      split
      · exact one_mem _
      · exact zero_mem _)
  p h := make (cash X * proj s h)
    (by rw [cash_ticket,Matrix.mul_one]) (by rw [← Matrix.mul_assoc,cash_sq]) (by
      intro i j; rw [Matrix.mul_apply]
      refine Subalgebra.sum_mem _ (fun k _ => mul_mem (cash_mem ..) ?_)
      rw [proj,Matrix.transpose_apply,inc,Matrix.of_apply]
      split
      · exact one_mem _
      · exact zero_mem _)
  law h k := bid_inj (by
    rw [bid_comp,bid_make,bid_make,Matrix.mul_assoc,
      ← Matrix.mul_assoc (proj s k),proj_inc]
    split
    · rw [Matrix.one_mul,cash_sq,bid_id]
    · rw [Matrix.zero_mul,Matrix.mul_zero,bid_zero])

lemma punch_i (h) : bid ((punch s).i h) = inc s h * cash X := rfl
lemma punch_p (h) : bid ((punch s).p h) = cash X * proj s h := rfl

lemma punch_bid [Fintype κ] (x : End X) :
    bid ((punch s).spread x).coeHom = gift s (bid x.coeHom) := by
  have b {Y : SWallet B} (f : κ → (Y ⟶ Y)) : bid (∑ h, f h) = ∑ h, bid (f h) :=
    map_sum (AddMonoidHom.mk' bid bid_add) f _
  rw [Tag.spread_coe,b,gift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bid_comp,bid_comp,punch_i,punch_p,Matrix.mul_assoc (inc s k),cash_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (bid _),mul_cash,Matrix.mul_assoc]

end

variable (d : Datum B)

/-- Archimedean complex flag endomorphisms for our object. -/
abbrev Pane (d : Datum B) (X : SWallet B) := End ((turns d).obj X)

private def unitTurn : (turn d).obj (ticket B Unit) ≅ d.main := d.unitIso

lemma ticket_mass :
    glaze (1 : Pane d (ticket B I)) = 2 * (Fintype.card I : ℝ) ∧
    shade (1 : Pane d (ticket B I)) = 2 * (Fintype.card I : ℝ) * d.degree := by
  let s := (Equiv.punitProd I).toEmbedding
  let t : Tag I (ticket B Unit) (ticket B I) := punch s
  have e : t.spread 1 = 1 := End.coeHom_injective <| bid_inj (by
    rw [punch_bid,End.coeHom_one,End.coeHom_one,bid_id,bid_id,cash_ticket,cash_ticket]
    exact gift_one _ (Equiv.punitProd I).surjective)
  have e' := t.map_spread (turns d) 1
  rw [e,map_one,map_one] at e'
  rw [e',Tag.glaze_spread,Tag.shade_spread,glaze,shade]
  constructor
  · change _ * (Ban.rk (𝟙 (((turn d).obj _).obj.complex))).toReal = _
    have i := Ban.dim_iso ((FlagBan.U _ _).mapIso (unitTurn d))
    change ((turn d).obj _).obj.dim = B.R.W.dim at i
    rw [Ban.rk_id,Ban.toReal_rank,Ban.dim_complex,i,B.R.W_dim,mul_one,mul_comm]
  · change _ * (Ban.rk (𝟙 (((turn d).obj _).Y.complex))).toReal = _
    have i := Ban.dim_iso ((FlagBan.Q _ _).mapIso (unitTurn d))
    change ((turn d).obj _).Y.dim = d.degree at i
    rw [Ban.rk_id,Ban.toReal_rank,Ban.dim_complex,i]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
