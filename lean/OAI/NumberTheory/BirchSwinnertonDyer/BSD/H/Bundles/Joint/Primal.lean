module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Refs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade

/-!
# Homogeneous predicates in the primal orientation

We start from H2 indicators and references. Turning the arrays
and predicates around gives:

* `K`: cuts, with cylinder operations and rectangle tensor.
* `M`: marks, with their tensor.
* `primalWeight`: the degrees, given by generic expense
  with local charges and volume, in primal orientation.
  This is a weight in particular: invariant under transport,
  additive under predicate direct sums.

On an individual indicator lattice we get a `Degree`, valued
in total units.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 Opposite

section Opposite

variable {C : Type} [SmallCategory C] [Preadditive C] {A B T : Cᵒᵖ}

def unframe (s : SumFrame A B T) : SumFrame A.unop B.unop T.unop where
  inl := s.fst.unop
  inr := s.snd.unop
  fst := s.inl.unop
  snd := s.inr.unop
  inl_fst := congrArg Quiver.Hom.unop s.inl_fst
  inl_snd := congrArg Quiver.Hom.unop s.inr_fst
  inr_fst := congrArg Quiver.Hom.unop s.inl_snd
  inr_snd := congrArg Quiver.Hom.unop s.inr_snd
  total := congrArg Quiver.Hom.unop s.total

variable {V : C → Type} [∀ A, PartialOrder (V A)] (P : Pred V)

abbrev OV (V : C → Type) (A : Cᵒᵖ) := (V A.unop)ᵒᵈ

def primal : Pred (OV V) where
  carry x f y := P.carry y f.unop x
  carry_id := P.carry_id
  comp h k := P.comp k h
  zero _ _ := P.zero ..
  add := P.add
  neg := P.neg

lemma split_dual {x : OV V A} {y : OV V B} {z} {s : SumFrame A B T} :
    (primal P).Split s x y z ↔ P.Split (unframe s) x y z :=
  ⟨fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩, fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩⟩

lemma trans_dual {x : OV V A} {i : A ≅ B} {y} :
    (primal P).Trans x i y ↔ P.Trans x i.unop.symm y :=
  ⟨fun h => ⟨h.inv,h.hom⟩, fun h => ⟨h.inv,h.hom⟩⟩

lemma flexible_dual (p : P.Flexible) : (primal P).Flexible where
  trans i x := (p.trans i.unop.symm x).imp (fun _ => (trans_dual P).mpr)
  split s x y := (p.split (unframe s) x y).imp (fun _ => (split_dual P).mpr)

lemma ranked_dual [∀ A, BoundedOrder (V A)] {l : ∀ {A}, V A → ℝ} (p : P.Ranked l) :
    (primal P).Ranked (fun {A} x => l (⊤ : V A.unop) - l x) where
  bot _ _ := p.top ..
  top _ _ := p.bot ..
  strictMono h := sub_lt_sub_left (p.strictMono h) _
  len_bot _ := sub_self _
  sorts x f y := by
    obtain ⟨k,i,h,e⟩ := p.sorts y f.unop x
    exact ⟨i,k,⟨h.im,h.ker⟩,by linarith⟩

def tensor_dual [MonoidalCategory C] [BraidedCategory C] (m : P.Tensor) : (primal P).Tensor where
  mul x y := m.mul x y
  carry h k := m.carry h k
  one := m.one
  unit x := (trans_dual _).mpr (m.unit x)
  assoc x y z := (trans_dual _).mpr (m.assoc x y z)
  braid x y := (trans_dual _).mpr (m.braid y x).symm

end Opposite

variable {P : Places} {R : Rig} (S : HSystem P R)

def primalHue (R : Rig) : Hue Rᵒᵖ (Grade R) where
  atObj A := deg A.unop
  nz A h := rig_id_ne_zero _ (congrArg Quiver.Hom.unop h)
  same h := deg_eq.mpr (gd_of_ne_zero (mt (congrArg Quiver.Hom.op) h)).symm
  frame {A B} e := by
    obtain ⟨T,⟨s⟩⟩ := (deg_eq.mp e).sum
    exact ⟨op T,⟨⟨s.inl.op,s.inr.op,s.fst.op,s.snd.op,
      congrArg Quiver.Hom.op s.inl_fst,congrArg Quiver.Hom.op s.inr_fst,
      congrArg Quiver.Hom.op s.inl_snd,congrArg Quiver.Hom.op s.inr_snd,
      congrArg Quiver.Hom.op s.total⟩⟩⟩

abbrev M := OV (Refs S)
abbrev Mpred := primal (Refs.pred S)

lemma Mflex : (Mpred S).Flexible :=
  flexible_dual _ ⟨fun i x => ⟨_,Refs.trans i x⟩, fun s x y => ⟨_,Refs.split s x y⟩⟩

def Mtensor : (Mpred S).Tensor := tensor_dual _
  { mul := Refs.ten
    carry := Refs.carry_ten
    one := 0
    unit x := by convert Refs.trans (ρ_ _) (x.ten 0); ext; simp
    assoc x y z := by convert Refs.trans (α_ _ _ _) ((x.ten y).ten z); ext; simp
    braid x y := by convert Refs.trans (β_ _ _) (x.ten y); ext; simp }

abbrev Ind (A : R) := Inds (S.gen.pt A)
abbrev K := OV (Ind S)
abbrev Kpred := primal S.gen.indPred

lemma Kflex : (Kpred S).Flexible :=
  flexible_dual _ ⟨fun i x => ⟨_,Raw.ind_trans i x⟩, fun s x y => ⟨_,Raw.ind_split s x y⟩⟩

scoped instance : MonoidalPreadditive Rᵒᵖ := by
  constructor <;> unfold autoParam <;> intros <;> apply Quiver.Hom.unop_inj <;> simp

scoped instance : SymmetricCategory Rᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)

variable {S} {A B : R} {X Y : Rᵒᵖ}

open Raw SharedCat

def cup (x : Ind S A) (y : Ind S B) : Ind S (A ⊗ B) :=
  indTenZero B x ⊔ indZeroTen A y

lemma cup_val (x : Ind S A) (y : Ind S B) :
    (cup x y).val = x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val := rfl

lemma cup_bot (x : Ind S A) (B : R) :
    cup x (⊥ : Ind S B) = indTenZero B x := by
  have e : indZeroTen A (⊥ : Ind S B) = ⊥ := by ext; simp
  rw [cup,e,sup_bot_eq]

lemma bot_cup (A : R) (y : Ind S B) :
    cup (⊥ : Ind S A) y = indZeroTen A y := by
  have e : indTenZero B (⊥ : Ind S A) = ⊥ := by ext; simp
  rw [cup,e,bot_sup_eq]

variable (S) in
def Ktensor : (Kpred S).Tensor := tensor_dual _
  { mul := cup
    carry := by
      simp only [indPred_carry,cup_val]
      exact fun h k => (h.tensor (S.gen.carry_origin _)).sup ((S.gen.carry_origin _).tensor k)
    one := ⊥
    unit x := by
      rw [cup_bot]
      convert ind_trans _ _
      ext; simp
    assoc {A B C} x y z := by
      convert ind_trans (α_ _ _ _) (cup (cup x y) z)
      ext
      rw [cup_val,cup_val,val_indAct,cup_val,cup_val,sup_ten,ten_sup,act_sup,act_sup,
        Device.act_assoc,Device.act_assoc,ten_zero_zero,
        ← S.gen.ten_zero_zero A B, Device.act_assoc,sup_assoc]
    braid x y := by
      convert ind_trans (β_ _ _) (cup x y)
      ext; simp [cup_val,act_sup,sup_comm] }

def core (x : K S X) : Ind S X.unop := x

def mass (x : K S X) : ℝ := wt X.unop * size x

@[simp] lemma core_top : core (⊤ : K S X) = ⊥ := rfl
@[simp] lemma core_bot : core (⊥ : K S X) = ⊤ := rfl
@[simp] lemma core_inf (x y : K S X) : core (x ⊓ y) = core x ⊔ core y := rfl
@[simp] lemma core_sup (x y : K S X) : core (x ⊔ y) = core x ⊓ core y := rfl

lemma size_K (x : K S X) : size x = 1 - size (core x) := by
  rw [size_dual]
  simp; rfl

lemma size_K_top : size (⊤ : K S X) = 1 := by simp [size_K]
lemma size_K_le (x : K S X) : size x ≤ 1 :=
  (size_mono le_top).trans_eq size_K_top

@[simp] lemma mass_top : mass (⊤ : K S X) = wt X.unop := by simp [mass,size_K]

variable (S) in
lemma Kranked : (Kpred S).Ranked mass := by
  convert ranked_dual _ S.gen.ind_ranked
  rw [mass,size_dual,mul_sub]; rfl

/-! ### Cylinders -/

def L (Y : Rᵒᵖ) (x : K S X) : K S (X ⊗ Y) := (Ktensor S).mul x ⊤
def Rgt (X : Rᵒᵖ) (y : K S Y) : K S (X ⊗ Y) := (Ktensor S).mul ⊤ y

lemma core_L (x : K S X) :
    core (L Y x) = indTenZero Y.unop (core x) := cup_bot ..
lemma core_R (y : K S Y) :
    core (Rgt X y) = indZeroTen X.unop (core y) := bot_cup ..

lemma core_injective : Function.Injective (core (X := X) (S := S)) := fun _ _ h => h

lemma L_bot : L Y (⊥ : K S X) = ⊥ := by
  apply core_injective
  rw [core_L,core_bot,core_bot]
  ext
  rw [val_indTenZero,Inds.val_top,Inds.val_top,shift_ten,ten_zero_zero]

lemma L_top : L Y (⊤ : K S X) = ⊤ := by
  apply core_injective
  rw [core_L,core_top,core_top]
  ext
  rw [val_indTenZero,Inds.val_bot,Inds.val_bot,ten_zero_zero]

lemma L_inf (x y : K S X) : L Y (x ⊓ y) = L Y x ⊓ L Y y := by
  apply core_injective
  rw [core_L,core_inf,core_inf,core_L,core_L]
  exact Inds.val_injective (S.gen.sup_ten ..)

lemma L_sup (x y : K S X) : L Y (x ⊔ y) = L Y x ⊔ L Y y := by
  apply core_injective
  rw [core_L,core_sup,core_sup,core_L,core_L]
  exact Inds.val_injective (S.gen.inf_ten ..)

lemma size_L (x : K S X) : size (L Y x) = size x := by
  rw [size_K,size_K,core_L,size_indTenZero]

lemma size_R (y : K S Y) : size (Rgt X y) = size y := by
  rw [size_K,size_K,core_R,size_indZeroTen]

lemma size_rect (x : K S X) (y : K S Y) :
    size (L Y x ⊓ Rgt X y) = size x * size y := by
  have m := size_inf_add_size_sup (L Y x) (Rgt X y)
  rw [size_L,size_R,size_K (_ ⊔ _),core_sup,core_L,core_R,← indRect,size_indRect] at m
  rw [size_K x,size_K y] at m ⊢
  linarith

lemma mass_rect (x : K S X) (y : K S Y) :
    mass (L Y x ⊓ Rgt X y) = mass x * mass y := by
  rw [mass,size_rect,mass,mass]
  erw [wt_tensor]; ring

/-! ## Degree -/

open scoped NNReal
open _root_.Filter Filter

def flip : WithTop ℝ → WithBot ℝ := WithTop.recTopCoe ⊥ (fun r => ↑(-r))

@[simp] lemma flip_top : flip ⊤ = ⊥ := rfl
lemma flip_coe (r : ℝ) : flip ↑r = ↑(-r) := rfl
@[simp] lemma flip_bot {a} : flip a = ⊥ ↔ a = ⊤ := by cases a <;> simp [flip_coe]
lemma flip_add (a b) : flip (a+b) = flip a + flip b := by
  cases a <;> cases b <;> simp [flip_coe,← WithTop.coe_add]
  exact add_comm ..

lemma flip_le {a b} : flip a ≤ flip b ↔ b ≤ a := by
  cases a <;> cases b <;> simp [flip_coe]

def bill (z : Refs S A) (x : S.gen.pt A) : WithTop ℝ :=
  S.h x + ↑(-z.charge x)

lemma bill_aug (z : Refs S A) : ∀ᶠ T in atTop,
    bill z = aug P.weight (S.solar A) S.h T z :=
  z.eventually_charge.mono (fun _ h => funext fun x => by rw [bill,h]; rfl)

def pay (z : Refs S A) (x : S.gen.pt A) : WithBot ℝ :=
  flip ((cnt A : ℝ≥0) • (bill z x + ↑z.volume))

lemma c_smul (A : R) (r : ℝ) :
    (cnt A : ℝ≥0) • (r : WithTop ℝ) = ↑(wt A * r) := by simp [Cost.smul_coe,wt]

lemma c_ne (A : R) : (cnt A : ℝ≥0) ≠ 0 := by exact_mod_cast (cnt_pos A).ne'

lemma pay_eq_bot {z : Refs S A} {x} : pay z x = ⊥ ↔ S.h x = ⊤ := by
  simp only [pay,bill,flip_bot,Cost.smul_eq_top,and_iff_right (c_ne _)]
  simp

lemma pay_real (z : Refs S A) {x : S.gen.pt A} {r : ℝ} (h : S.h x = ↑r) :
    pay z x = ↑(wt A * (-r + z.charge x - z.volume)) := by
  rw [pay,bill,h,← WithTop.coe_add,← WithTop.coe_add,c_smul,flip_coe]
  congr 1
  ring

lemma pay_bound (z : Refs S A) (x : S.gen.pt A) :
    pay z x ≤ ↑(wt A * (z.charge x - z.volume)) := by
  cases e : S.h x with
  | top => rw [pay_eq_bot.mpr e]; exact bot_le
  | coe r =>
    have hr : 0 ≤ r := WithTop.coe_le_coe.mp (e ▸ S.h_nonneg x)
    rw [pay_real _ e,WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_left (by linarith) (wt_pos _).le

lemma pay_act (i : A ≅ B) (z : Refs S A) (x : S.gen.pt A) :
    pay (z.act i) (i ◃ x) = pay z x := by
  classical
  obtain ⟨_,h,k⟩ := ((bill_aug (z.act i)).and (bill_aug z)).exists
  rw [pay,pay,h,k,Refs.volume_act,← cnt_iso i]
  erw [S.aug_act]

lemma pay_blk {C : R} (s : SumFrame A B C) (z : Refs S A) (w : Refs S B)
    (x : S.gen.pt A) (y : S.gen.pt B) :
    pay (z.blk s w) s⟬x,y⟭ = pay z x + pay w y := by
  classical
  obtain ⟨_,h,k,l⟩ := ((bill_aug (z.blk s w)).and ((bill_aug z).and (bill_aug w))).exists
  rw [pay,pay,pay,h,k,l,← flip_add,smul_add,smul_add (cnt A : ℝ≥0),
    smul_add (cnt B : ℝ≥0),c_smul,c_smul,c_smul,Refs.volume_blk,WithTop.coe_add]
  erw [S.aug_blk,smul_add,← mul_smul,← mul_smul,s.cnt_shareN,s.swap.cnt_shareN,
    add_add_add_comm]

variable (S) in
def primalWeight : Weight (Mpred S) (Kpred S) (WithBot ℝ) where
  w z x := pay z (core x).val
  trans {X Y z _ x _ e} h k := by
    cases ((trans_dual _).mp h).unique (Refs.trans ..)
    cases ((trans_dual _).mp k).unique (ind_trans ..)
    exact pay_act ..
  split h k := by
    cases ((split_dual _).mp h).unique (Refs.split ..)
    cases ((split_dual _).mp k).unique (ind_split ..)
    exact pay_blk ..

lemma charge_bound (z : Refs S A) (x : Ind S A) :
    z.charge x.val ≤ ∑ v ∈ z.support, P.weight v * dist 0 (z v) := by
  have h : size x ≤ 1 := by simpa using size_mono (show x ≤ ⊤ from le_top)
  rw [Inds.size_eq_vol,← x.isInd.dist_sq] at h
  have t : dist 0 x.val ≤ 1 := by nlinarith
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (((S.solar _ v).abs_J ..).trans ?_)) (P.pos v).le
  exact mul_le_of_le_one_left dist_nonneg t

lemma pay_ge (z : Refs S A) (x : S.gen.pt A) (r : ℝ) :
    ↑r ≤ pay z x ↔ bill z x ≤ ↑(-r / wt A - z.volume) := by
  have e : (r : WithBot ℝ) = flip ((cnt A : ℝ≥0) • ((-r / wt A : ℝ) : WithTop ℝ)) := by
    rw [c_smul,mul_div_cancel₀ _ (wt_pos A).ne',flip_coe,neg_neg]
  rw [pay,e,flip_le,Cost.smul_le_iff (c_ne _)]
  conv_rhs =>
    rw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := z.volume)),
      ← WithTop.coe_add,sub_add_cancel]

lemma pay_super (z : Refs S A) (x y : S.gen.pt A) :
    pay z x + pay z y ≤ pay z (x ⊔ y) + pay z (x ⊓ y) := by
  unfold pay
  rw [← flip_add,← flip_add,flip_le,← smul_add,← smul_add,
    add_add_add_comm,add_add_add_comm (bill z x),add_comm (bill z (x ⊔ y))]
  exact Cost.smul_le (add_le_add ((S.isAR _).aug_submod ..) le_rfl) _

lemma pay_zero (z : Refs S A) :
    pay z 0 = ↑(wt A * -z.volume) := by simpa using pay_real z (r := 0) (x := 0) (by simp)

lemma pay_one (z : Refs S A) : pay z (shift 1 0) = 0 := by
  simpa using pay_real z (r := 0) (x := shift 1 0) (by simp)

def primalDegree (z : M S X) : Degree (K S X) where
  toFun x := pay z (core x).val
  bot := pay_one _
  top := by rw [core_top,Inds.val_bot,pay_zero]; exact WithBot.coe_ne_bot
  bounded :=
    ⟨_,fun x => (pay_bound ..).trans (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (charge_bound z (core x)) _) (wt_pos _).le))⟩
  supermodular _ _ := pay_super ..
  closed r := by
    simp only [pay_ge]
    exact (((S.isAR _).isExpense_aug _ _).lsc.isClosed_preimage _).preimage Inds.continuous_val

end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
