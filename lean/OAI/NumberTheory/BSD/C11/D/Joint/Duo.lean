module

public import OAI.NumberTheory.BSD.C05.Energy.Hypograph
public import OAI.NumberTheory.BSD.C05.Energy.Price

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.Paints

namespace DuoInstances

/-- Enable instance search on both colors when the selector is an unknown boolean.
`Paint.fa` falls through since `Paint.duo` is an abbreviation. -/
scoped instance {ι ι' : Type} [Fintype ι] [Fintype ι'] {i} :
    Fintype (Bool.rec (motive := fun _ => Type) ι ι' i) :=
  (Paint.duo ι ι' ⟨1, zero_lt_one, le_rfl⟩ ⟨1, zero_lt_one, le_rfl⟩).fa i

end DuoInstances

open scoped DuoInstances

namespace Paint

variable (P : Paint) (i : P.I)

/-- Single color extracted from a paint. -/
abbrev well : Paint := mono (P.axis i) ⟨P.k i, P.k_pos i, P.k_le i⟩

/-- Select the swatch on a single color. -/
def tap : P.Swatch →L[ℝ] (P.well i).Swatch where
  toFun X _ := X i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ => continuous_apply i

theorem tap_apply (X : P.Swatch) (u) : P.tap i X u = X i := rfl

/-- Include a swatch on a single color, with others zero. -/
def pour : (P.well i).Swatch →L[ℝ] P.Swatch :=
  ((P.ink i).comp (LinearMap.proj ())).toContinuousLinearMap

theorem pour_eq (X : (P.well i).Swatch) : P.pour i X = P.ink i (X ()) := rfl

@[simp] theorem pour_self (X : (P.well i).Swatch) : P.pour i X i = X () :=
  P.ink_self _

theorem pour_of_ne (X : (P.well i).Swatch) {j} (h : j ≠ i) : P.pour i X j = 0 :=
  P.ink_of_ne _ h

theorem tap_mono : Monotone (P.tap i) := fun _ _ h _ => h i

theorem tap_nonneg {X : P.Swatch} (h : 0 ≤ X) : 0 ≤ P.tap i X :=
  fun _ => h i

theorem pour_nonneg {X : (P.well i).Swatch} (h : 0 ≤ X) : 0 ≤ P.pour i X :=
  P.ink_nonneg (h ())

@[simp] theorem tap_pour (X : (P.well i).Swatch) : P.tap i (P.pour i X) = X :=
  funext fun _ => P.pour_self i X

theorem tap_pour_of_ne (X : (P.well i).Swatch) {j} (h : j ≠ i) :
    P.tap j (P.pour i X) = 0 :=
  funext fun _ => P.pour_of_ne i X h

theorem sum_pour_tap (X : P.Swatch) : ∑ i, P.pour i (P.tap i X) = X :=
  P.sum_ink X

theorem eq_of_tap {X Y : P.Swatch} (h : ∀ i, P.tap i X = P.tap i Y) : X = Y :=
  funext fun i => congrFun (h i) ()

theorem le_iff_tap {X Y : P.Swatch} :
    X ≤ Y ↔ ∀ i, P.tap i X ≤ P.tap i Y :=
  ⟨fun h i => P.tap_mono i h, fun h i => h i ()⟩

theorem pour_dot (X : (P.well i).Swatch) (Y : P.Swatch) :
    P.pour i X ⬝ₘ Y = X ⬝ₘ P.tap i Y := by
  rw [pour_eq, ink_dot, dot, Fintype.sum_unique]
  rfl

theorem dot_pour (X : P.Swatch) (Y : (P.well i).Swatch) :
    X ⬝ₘ P.pour i Y = P.tap i X ⬝ₘ Y := by
  rw [dot_comm, pour_dot, dot_comm]

theorem dot_eq_sum (X Y : P.Swatch) :
    X ⬝ₘ Y = ∑ i, P.tap i X ⬝ₘ P.tap i Y := by
  conv => lhs; rw [← P.sum_pour_tap X, dot_sum_left]
  simp only [pour_dot]

theorem pour_probe (x : P.axis i → ℝ) :
    P.pour i ((P.well i).probe () x) = P.probe i x := by
  rw [pour_eq, probe_self]; rfl

theorem pour_mix (x y : P.axis i → ℝ) :
    P.pour i ((P.well i).mix () x y) = P.mix i x y := by
  simp only [mix, map_smul, map_sub, pour_probe]

theorem tap_probe (x : P.axis i → ℝ) :
    P.tap i (P.probe i x) = (P.well i).probe () x := by
  rw [← P.pour_probe, tap_pour]

theorem tap_mix (x y : P.axis i → ℝ) :
    P.tap i (P.mix i x y) = (P.well i).mix () x y := by
  rw [← P.pour_mix, tap_pour]

section duo
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {k l : Set.Ioc (0:ℝ) 1}
local notation "M₀" => Paint.mono ι k
local notation "M₁" => Paint.mono ι' l
local notation "Q" => Paint.duo ι ι' k l

/-- Pairing of swatches, false (left) and true (right). -/
def zip (X : (M₀).Swatch) (Y : (M₁).Swatch) : (Q).Swatch :=
  fun i => Bool.rec (motive := fun i => Herm ((Q).axis i) ℝ) (X ()) (Y ()) i

theorem zip_false (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    zip X Y false = X () := rfl

theorem zip_true (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    zip X Y true = Y () := rfl

theorem tap_zip_false (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    (Q).tap false (zip X Y) = X := rfl

theorem tap_zip_true (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    (Q).tap true (zip X Y) = Y := rfl

theorem zip_tap (m : (Q).Swatch) :
    zip ((Q).tap false m) ((Q).tap true m) = m := by
  funext i
  cases i <;> rfl

theorem zip_eq (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    zip X Y = (Q).pour false X + (Q).pour true Y := by
  simpa only [Fintype.sum_bool, tap_zip_true, tap_zip_false, add_comm ((Q).pour true Y)]
    using ((Q).sum_pour_tap (zip X Y)).symm

theorem zip_zero : zip (0 : (M₀).Swatch) (0 : (M₁).Swatch) = 0 := by
  funext i; cases i <;> rfl

theorem zip_add (X X' : (M₀).Swatch) (Y Y' : (M₁).Swatch) :
    zip (X + X') (Y + Y') = zip X Y + zip X' Y' := by
  funext i; cases i <;> rfl

theorem zip_sub (X X' : (M₀).Swatch) (Y Y' : (M₁).Swatch) :
    zip (X - X') (Y - Y') = zip X Y - zip X' Y' := by
  funext i; cases i <;> rfl

theorem zip_smul (X : (M₀).Swatch) (Y : (M₁).Swatch) (c : ℝ) :
    zip (c • X) (c • Y) = c • zip X Y := by
  funext i; cases i <;> rfl

theorem zip_le_zip {X X' : (M₀).Swatch} {Y Y' : (M₁).Swatch} :
    zip X Y ≤ zip X' Y' ↔ X ≤ X' ∧ Y ≤ Y' := by
  refine ⟨fun h => ⟨fun _ => h false, fun _ => h true⟩, fun h i => ?_⟩
  cases i
  · exact h.1 ()
  · exact h.2 ()

theorem zip_dot (X : (M₀).Swatch) (Y : (M₁).Swatch) (m : (Q).Swatch) :
    zip X Y ⬝ₘ m = X ⬝ₘ (Q).tap false m + Y ⬝ₘ (Q).tap true m := by
  rw [zip_eq, dot_add_left, pour_dot, pour_dot]

theorem dot_zip (m : (Q).Swatch) (X : (M₀).Swatch) (Y : (M₁).Swatch) :
    m ⬝ₘ zip X Y = (Q).tap false m ⬝ₘ X + (Q).tap true m ⬝ₘ Y := by
  rw [zip_eq, dot_add_right, dot_pour, dot_pour]

end duo
end Paint

namespace Paint

/-! ## Euler operations -/

variable (P : Paint) (i : P.I)

/-- Restrict an Euler form to a single color. -/
def tapEuler : P.Euler →ₗ[ℝ] (P.well i).Euler where
  toFun e := (P.well i).euler (fun X Y => e (P.pour i X) (P.pour i Y))
    (by simp) (by simp) (by simp) (by simp)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Extend an Euler form from a single color by zero. -/
def pourEuler : (P.well i).Euler →ₗ[ℝ] P.Euler where
  toFun e := P.euler (fun X Y => e (P.tap i X) (P.tap i Y))
    (by simp) (by simp) (by simp) (by simp)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem tapEuler_apply (e : P.Euler) (X Y) :
    P.tapEuler i e X Y = e (P.pour i X) (P.pour i Y) := rfl

theorem pourEuler_apply (e : (P.well i).Euler) (X Y) :
    P.pourEuler i e X Y = e (P.tap i X) (P.tap i Y) := rfl

@[simp] theorem tapEuler_pourEuler (e : (P.well i).Euler) :
    P.tapEuler i (P.pourEuler i e) = e := by
  ext X Y
  rw [tapEuler_apply, pourEuler_apply, tap_pour, tap_pour]

theorem tapEuler_pourEuler_of_ne (e : (P.well i).Euler) {j} (h : j ≠ i) :
    P.tapEuler j (P.pourEuler i e) = 0 := by
  ext X Y
  rw [tapEuler_apply, pourEuler_apply, tap_pour_of_ne _ _ _ h.symm, Biform.zero_left,
    Biform.zero_apply]

/-! ### Behavior of price -/

theorem spark_pour (m n : P.Swatch) (X : (P.well i).Swatch) (Y : P.Swatch) :
    P.spark m n (P.pour i X) Y =
      (P.well i).spark (P.tap i m) (P.tap i n) X (P.tap i Y) := by
  rw [spark_apply, spark_apply, Finset.sum_eq_single i, Fintype.sum_unique, pour_self]
  · rfl
  · intro j _ h
    simp [pour_of_ne _ _ _ h]
  · simp

theorem tapEuler_twin (m n : P.Swatch) :
    P.tapEuler i (P.twin m n) = (P.well i).twin (P.tap i m) (P.tap i n) := by
  ext X Y
  rw [tapEuler_apply, twin_apply, twin_apply, pour_dot, pour_dot, spark_pour, tap_pour]

theorem tapEuler_price (m : P.Swatch) :
    P.tapEuler i (P.price m) = (P.well i).price (P.tap i m) :=
  P.tapEuler_twin i m m

theorem twin_pour_of_ne (m n : P.Swatch) {i j} (h : i ≠ j)
    (X : (P.well i).Swatch) (Y : (P.well j).Swatch) :
    P.twin m n (P.pour i X) (P.pour j Y) =
      (X ⬝ₘ P.tap i m) * (Y ⬝ₘ P.tap j n) := by
  rw [twin_apply, pour_dot, pour_dot, spark_pour, tap_pour_of_ne _ _ _ h,
    Biform.zero_right, sub_zero]

theorem price_pour_of_ne (m : P.Swatch) {i j} (h : i ≠ j)
    (X : (P.well i).Swatch) (Y : (P.well j).Swatch) :
    P.price m (P.pour i X) (P.pour j Y) =
      (X ⬝ₘ P.tap i m) * (Y ⬝ₘ P.tap j m) :=
  P.twin_pour_of_ne m m h X Y

variable {S : Type*} [Fintype S]

/-- Total price of an array. -/
def bill (w : S → ℝ) (r : S → P.Swatch) : P.Euler :=
  ∑ s, w s • P.price (r s)

theorem bill_apply (w : S → ℝ) (r : S → P.Swatch) (X Y) :
    P.bill w r X Y = ∑ s, w s * P.price (r s) X Y :=
  Biform.sum_apply ..

theorem bill_symm (w : S → ℝ) (r : S → P.Swatch) (X Y) :
    P.bill w r X Y = P.bill w r Y X := by
  rw [bill_apply, bill_apply]
  simp_rw [price_symm _ _ X Y]

theorem tapEuler_bill (w : S → ℝ) (r : S → P.Swatch) :
    P.tapEuler i (P.bill w r) = (P.well i).bill w (fun s => P.tap i (r s)) := by
  simp only [bill, map_sum, map_smul, tapEuler_price]

theorem bill_shift (w : S → ℝ) (r : S → P.Swatch) (m : P.Swatch) :
    P.bill w (fun s => r s + m) =
      P.bill w r + P.twin (∑ s, w s • r s) m + P.twin m (∑ s, w s • r s) +
      (∑ s, w s) • P.price m := by
  simp only [bill, price_add, smul_add, Finset.sum_add_distrib, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]

theorem bill_center (w : S → ℝ) (r : S → P.Swatch) (m : P.Swatch)
    (h : ∑ s, w s • r s = (∑ s, w s) • m) :
    P.bill w (fun s => r s - m) =
      P.bill w r - (∑ s, w s) • P.price m := by
  simp only [sub_eq_add_neg, bill_shift, h, map_smul, map_neg, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_neg, price]
  abel

section Duo
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {k k' : Set.Ioc (0:ℝ) 1}
variable (e : (mono ι k).Euler) (w : S → ℝ)
  (r : S → (mono ι k).Swatch) (l : S → (mono ι' k').Swatch)

local notation "Q" => duo ι ι' k k'

def jointEuler : (Q).Euler :=
  (Q).pourEuler false (e - (mono ι k).bill w r) +
  (Q).bill w (fun s => zip (r s) (l s))

theorem jointEuler_symm (he : ∀ X Y, e X Y = e Y X) (X Y) :
    jointEuler e w r l X Y = jointEuler e w r l Y X := by
  simp only [jointEuler, Biform.add_apply, pourEuler_apply, Biform.sub_apply]
  rw [he, bill_symm, bill_symm _ _ _ X Y]

theorem jointEuler_left : (Q).tapEuler false (jointEuler e w r l) = e := by
  rw [jointEuler, map_add, tapEuler_pourEuler, tapEuler_bill]
  exact sub_add_cancel ..

theorem jointEuler_right :
    (Q).tapEuler true (jointEuler e w r l) = (mono ι' k').bill w l := by
  rw [jointEuler, map_add, tapEuler_pourEuler_of_ne _ _ _ (by intro h; cases h), zero_add, tapEuler_bill]
  rfl

theorem jointEuler_cross (X Y) :
    jointEuler e w r l ((Q).pour false X) ((Q).pour true Y) =
      ∑ s, w s * ((X ⬝ₘ r s) * (Y ⬝ₘ l s)) := by
  have h : (false : (Q).I) ≠ true := by intro h; cases h
  rw [jointEuler, Biform.add_apply, pourEuler_apply, (Q).tap_pour_of_ne true Y h,
    Biform.zero_right, zero_add, bill_apply]
  simp only [(Q).price_pour_of_ne _ h, tap_zip_false, tap_zip_true]

theorem jointEuler_center_right (m : (mono ι' k').Swatch)
    (h : ∑ s, w s • zip (r s) (l s) = (∑ s, w s) • zip 0 m) :
    jointEuler e w r (fun s => l s - m) =
      jointEuler e w r l - (∑ s, w s) • (Q).price (zip 0 m) := by
  have he (s) : zip (r s) (l s - m) = zip (r s) (l s) - zip 0 m := by
    rw [← zip_sub, sub_zero]
  simp only [jointEuler, he]
  rw [bill_center _ _ _ _ h, add_sub_assoc]

end Duo

end Paint

namespace MatrixDegree

variable {L : Type*} [RankLat L]

/-- A degree on one color, with possibly larger domain but agreeing there
where the multi-color degree is defined. -/
structure Fragment {P : Paint} (D : MatrixDegree P L) (i : P.I)
    (E : MatrixDegree (P.well i) L) : Prop where
  reg {x} : D.reg x → E.reg x
  tap_d {x} : D.reg x → P.tap i (D.d x) = E.d x

theorem Fragment.view_eq {P : Paint} {D : MatrixDegree P L} {i : P.I}
    {E : MatrixDegree (P.well i) L} (h : D.Fragment i E)
    {X : (P.well i).Swatch} (hX : 0 ≤ X) {x} (hx : D.reg x) :
    (D.view (P.pour i X)).d x = (E.view X).d x := by
  rw [D.d_view (P.pour_nonneg i hX), E.d_view hX, P.pour_dot, h.tap_d hx]

open Filter MeasureTheory

namespace Fragment
variable {P : Paint} {D : MatrixDegree P L} {i : P.I}
    {E : MatrixDegree (P.well i) L} {F : ShaFiniteness.F L} (h : D.Fragment i E)
include h

theorem tap_layer {t} (ht : D.reg (cut F t)) :
    P.tap i (D.layer F t) = E.layer F t := by
  rw [layer, layer, map_sub, h.tap_d ht]
  split
  · rw [h.tap_d D.reg_top]
  · rw [map_zero]

theorem simple (hF : D.Simple F) : E.Simple F :=
  ⟨hF.simple, fun t => h.reg (hF.reg t)⟩

private theorem layer_eq (hF : D.Regular F) (X : (P.well i).Swatch) :
    (fun t => P.pour i X ⬝ₘ D.layer F t) =ᵐ[volume] fun t => X ⬝ₘ E.layer F t :=
  hF.reg.mono fun t ht => by
    change P.pour i X ⬝ₘ D.layer F t = _
    rw [P.pour_dot, h.tap_layer ht]

theorem regular (hF : D.Regular F) : E.Regular F :=
  ⟨hF.reg.mono fun _ => h.reg, (P.well i).integrable_of_dot fun X =>
    (P.integrable_dot _ hF.int).congr (h.layer_eq hF X)⟩

theorem pour_dot_spread (hF : D.Regular F) (X : (P.well i).Swatch) :
    P.pour i X ⬝ₘ D.spread F = X ⬝ₘ E.spread F := by
  rw [spread, spread, P.dot_integral _ hF.int, (P.well i).dot_integral _ (h.regular hF).int]
  exact integral_congr_ae (h.layer_eq hF X)

theorem tap_spread (hF : D.Regular F) : P.tap i (D.spread F) = E.spread F :=
  (P.well i).eq_of_dot_left fun X => (P.pour_dot _ _ _).symm.trans (h.pour_dot_spread hF X)

end Fragment

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {k l : Set.Ioc (0:ℝ) 1}
local notation "Q" => Paint.duo ι ι' k l

variable (H : MatrixDegree (Paint.mono ι k) L) (D : MatrixDegree (Paint.mono ι' l) L)

/-- Combine two single-color degrees, on the intersection of their domains. -/
def duo : MatrixDegree Q L :=
  of (fun x => H.reg x ∧ D.reg x)
    (fun x => Paint.zip (H.d x) (D.d x))
    ⟨H.reg_bot, D.reg_bot⟩ ⟨H.reg_top, D.reg_top⟩
    (fun hx hy => ⟨H.reg_inf hx.1 hy.1, D.reg_inf hx.2 hy.2⟩)
    (fun hx hy => ⟨H.reg_sup hx.1 hy.1, D.reg_sup hx.2 hy.2⟩)
    (by rw [H.d_bot, D.d_bot, Paint.zip_zero])
    (fun hx hy => by
      rw [← Paint.zip_add, ← Paint.zip_add]
      exact Paint.zip_le_zip.mpr ⟨H.supermod hx.1 hy.1, D.supermod hx.2 hy.2⟩)
    (by
      obtain ⟨U, hU⟩ := H.bdd
      obtain ⟨V, hV⟩ := D.bdd
      exact ⟨Paint.zip U V, fun _ hx => Paint.zip_le_zip.mpr ⟨hU _ hx.1, hV _ hx.2⟩⟩)

theorem reg_duo (x) : (H.duo D).reg x ↔ H.reg x ∧ D.reg x := Iff.rfl

theorem d_duo {x} (hx : (H.duo D).reg x) : (H.duo D).d x = Paint.zip (H.d x) (D.d x) :=
  ite_eq_left (show H.reg x ∧ D.reg x from hx)

theorem duo_left : (H.duo D).Fragment false H where
  reg hx := hx.1
  tap_d hx := by rw [H.d_duo D hx]; rfl

theorem duo_right : (H.duo D).Fragment true D where
  reg hx := hx.2
  tap_d hx := by rw [H.d_duo D hx]; rfl

theorem simple_duo (F) : (H.duo D).Simple F ↔ H.Simple F ∧ D.Simple F :=
  ⟨fun h => ⟨(H.duo_left D).simple h, (H.duo_right D).simple h⟩,
   fun ⟨h,d⟩ => ⟨h.simple, fun t => ⟨h.reg t, d.reg t⟩⟩⟩

theorem regular_duo (F) : (H.duo D).Regular F ↔ H.Regular F ∧ D.Regular F := by
  refine ⟨fun h => ⟨(H.duo_left D).regular h, (H.duo_right D).regular h⟩, ?_⟩
  rintro ⟨h,d⟩
  have hr : ∀ᵐ t, (H.duo D).reg (cut F t) := h.reg.and d.reg
  refine ⟨hr, (Q).integrable_of_dot fun X => ?_⟩
  refine ((Paint.integrable_dot _ ((Q).tap false X) h.int).add
    (Paint.integrable_dot _ ((Q).tap true X) d.int)).congr (hr.mono fun t ht => ?_)
  change (Q).tap false X ⬝ₘ H.layer F t + (Q).tap true X ⬝ₘ D.layer F t = _
  rw [← Paint.dot_zip, ← (H.duo_left D).tap_layer ht, ← (H.duo_right D).tap_layer ht,
    Paint.zip_tap]

theorem spread_duo {F} (h : (H.duo D).Regular F) :
    (H.duo D).spread F = Paint.zip (H.spread F) (D.spread F) := by
  rw [← (H.duo_left D).tap_spread h, ← (H.duo_right D).tap_spread h, Paint.zip_tap]

theorem hypograph_duo :
    (H.duo D).hypograph =
      (fun z => (z.1, (Q).tap false z.2)) ⁻¹' H.hypograph ∩
      (fun z => (z.1, (Q).tap true z.2)) ⁻¹' D.hypograph := by
  ext ⟨x,m⟩
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
    · exact ((Q).tap_mono false k).trans_eq ((H.duo_left D).tap_d h)
    · exact ((Q).tap_mono true k).trans_eq ((H.duo_right D).tap_d h)
  · rintro ⟨⟨hl,kl⟩,⟨hr,kr⟩⟩
    have h : (H.duo D).reg x := ⟨hl,hr⟩
    refine ⟨h, ?_⟩
    change m ≤ (H.duo D).d x
    rw [H.d_duo D h, ← Paint.zip_tap m]
    exact Paint.zip_le_zip.mpr ⟨kl,kr⟩

theorem Closed.duo {H : MatrixDegree (Paint.mono ι k) L} {D : MatrixDegree (Paint.mono ι' l) L}
    (hl : H.Closed) (hr : D.Closed) : (H.duo D).Closed := by
  rw [Closed, hypograph_duo]
  exact (hl.isClosed.preimage (by fun_prop)).inter (hr.isClosed.preimage (by fun_prop))

end MatrixDegree

end OAI.NumberTheory.BSD.Paints
