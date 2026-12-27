module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
open OrderDual

variable {I K : Type} {P : K → Pencil} {z : Ribbon}

abbrev Bar (K : Type) := Rectangle K × (K → ℚ)ᵒᵈ

namespace Bar
variable (x y : Bar K)

def left := ofDual x.2

def Early : Prop := 0 ≤ x.left

@[simp] lemma left_zero : (0 : Bar K).left = 0 := rfl
@[simp] lemma left_add : (x+y).left = x.left + y.left := rfl
@[simp] lemma left_sub : (x-y).left = x.left - y.left := rfl
@[simp] lemma left_inf : (x⊓y).left = x.left ⊔ y.left := rfl
@[simp] lemma left_sup : (x⊔y).left = x.left ⊓ y.left := rfl

lemma ext {x y : Bar K} (h : x.1 = y.1) (e : x.left = y.left) :
    x = y := Prod.ext h (ofDual.injective e)

@[simp] lemma early_zero : (0 : Bar K).Early := le_rfl


variable {x y} in
lemma Early.add (h : x.Early) (k : y.Early) : (x+y).Early := add_nonneg h k

variable {x y} in
lemma Early.inf (h : x.Early) : (x⊓y).Early := le_sup_of_le_left h

variable {x y} in
lemma Early.sup (h : x.Early) (k : y.Early) : (x⊔y).Early := le_inf h k

def wide : Rectangle K := (x.1.1,x.1.2 - x.left)

@[simp] lemma fst_wide : x.wide.1 = x.1.1 := rfl
@[simp] lemma snd_wide : x.wide.2 = x.1.2 - x.left := rfl

lemma wide_add : (x+y).wide = x.wide + y.wide :=
  Prod.ext rfl (add_sub_add_comm ..)

def vol [Fintype K] := x.wide.vol

def rent (p : Pole) (w : K → ℚ) : Bar K := ((p,w),0)

@[simp] lemma left_rent (p) (w : K → ℚ) : (rent p w).left = 0 := rfl

@[simp] lemma wide_rent (p) (w : K → ℚ) : (rent p w).wide = (p,w) :=
  Prod.ext rfl (sub_zero _)

@[simp] lemma early_rent (p) (w : K → ℚ) : (rent p w).Early := le_rfl

end Bar


namespace Ctx

variable (x y : I → Bar K)

/-- Inclusion of signed rational contexts. -/
def bars : Ctx z I K
  | (i, none) => Extent.ordinary (x i).1.1
  | (i, some k) => Extent.bar ((x i).left k) ((x i).1.2 k)

@[simp] lemma bars_none (i) :
    bars (z:=z) x (i,none) = Extent.ordinary (x i).1.1 := rfl


@[simp] lemma bars_some (i k) :
    bars (z:=z) x (i,some k) = Extent.bar ((x i).left k) ((x i).1.2 k) := rfl

@[simp] lemma bars_zero : bars 0 = (0 : Ctx z I K) := by
  funext ⟨i,k⟩; cases k <;> simp

lemma bars_add : bars (z:=z) (x+y) = bars x + bars y := by
  funext ⟨i,k⟩; cases k
  · rfl
  · simp [Extent.bar_add_bar]

lemma bars_inf : bars (z:=z) (x⊓y) = bars x ⊓ bars y := by
  funext ⟨i,k⟩; cases k
  · rfl
  · simp [Extent.bar_inf_bar]

@[simp] lemma bars_le_bars : bars (z:=z) x ≤ bars y ↔ x ≤ y := by
  constructor
  · intro h i
    have hh (k) := h (i,some k)
    simp at hh
    exact ⟨⟨h (i,none),fun k => (hh k).2⟩,
      show (y i).left ≤ (x i).left from fun k => (hh k).1⟩
  · rintro h ⟨i,_|k⟩
    · exact (h i).1.1
    · simpa using And.intro
        ((show (y i).left ≤ (x i).left from (h i).2) k) ((h i).1.2 k)

@[simp] lemma vol_bars [Fintype I] [Fintype K] :
    (bars (z:=z) x).vol = ∏ i, (x i).vol := by
  simp [vol,volOn,Fintype.prod_prod_type,Fintype.prod_option,Bar.vol,
    Rectangle.vol,Rectangle.factor,mul_comm]
  rfl

end Ctx

section Solo
variable {G : Type*} [AddMonoid G]
open Classical

/-- Single-axis entry. -/
def solo (i : I) (g : G) (j : I) : G := if j = i then g else 0

@[simp] lemma solo_same (i : I) (g : G) : solo i g i = g := _root_.ite_eq_left rfl

@[simp] lemma solo_other {i j : I} (h : j ≠ i) (g : G) : solo i g j = 0 := _root_.ite_eq_right h

@[simp] lemma solo_zero (i : I) : solo i (0:G) = 0 := by funext; simp [solo]

lemma solo_add (i : I) (g h : G) : solo i (g+h) = solo i g + solo i h := by
  funext j; simp [solo]; split <;> simp

lemma sum_solo {M : Type*} [AddCommMonoid M] [Fintype I] (f : I → M) :
    ∑ i, solo i (f i) = f := by funext; simp [solo]

end Solo


namespace Twist
variable [Fintype K]

def cost (t : Twist P) : Bar K := Bar.rent (t.height • Pole.H) t.width

@[simp] lemma early_cost (t : Twist P) : t.cost.Early := le_rfl

lemma bars_cost (t : I → Twist P) :
    Ctx.bars (z:=z) (fun i => (t i).cost) = .box fun j => (t j.1).box j.2 := by
  funext ⟨i,k⟩
  cases k
  · simp [box,cost,Bar.rent,Extent.ordinary_H,Extent.interval_seg _ _ (t i).height_nonneg]
  · simp [box,cost,Extent.interval_seg _ _ (Rat.cast_nonneg.mpr ((t i).width_nonneg _))]
    rfl

@[simp] lemma cost_zero : cost (0 : Twist P) = 0 := by
  simp [cost]; rfl

lemma cost_add (s t : Twist P) : (s+t).cost = s.cost + t.cost := by
  simp [cost,Bar.rent,add_smul]

end Twist


def Bar.scalar (a : Qbar) (r : ℚ≥0) : Bar K :=
  .rent ((r:ℝ) • Pole.growth a) 0

def travel (P : K → Pencil) (x : K → ℕ) (r : ℚ≥0) (k : K) : ℚ :=
  (r:ℚ) * (P k).deg * x k

def Bar.monomial (P : K → Pencil) (x : K → ℕ) (r : ℚ≥0) : Bar K :=
  ((0,travel P x r),toDual (travel P x r))

namespace Bend
variable (J : Bend)

def side (u v : TSec P) (r : ℚ≥0) : Twist P :=
  twist u (r * J.l) + twist v (r * J.r)

variable [Fintype K] (u v : TSec P) (r : ℚ≥0)

def debit : Bar K :=
  .rent (J.fee u v r (Real.log 2) • Pole.H)
    (fun k => (r*J.gap : ℚ) * (u.width k : ℚ))

lemma bars_debit (i : I) :
    Ctx.bars (z:=z) (solo i (J.debit u v r)) = .box (onAxis i (J.flat u v r)) := by
  funext ⟨j,k⟩
  rcases eq_or_ne j i with rfl|ne
  swap; · cases k <;> simp [ne]
  cases k
  · simp [debit,Bar.rent,flat,Extent.ordinary_H]
    rw [Extent.interval_seg _ _ (J.fee_nonneg u v (by positivity) (Real.log_nonneg (by norm_num)))]
  · simp [debit,flat]
    have := J.gap_pos
    rw [Extent.interval_seg _ _]
    swap; · exact u.widths_nonneg (by positivity) _
    simp [Bar.rent,TSec.widths]

end Bend


variable [Fintype K]

inductive Cue : Twist P → {m : ℕ} → (Fin m → Bar K × Twist P) → Prop where
  | cost (t) : Cue t fun _ : Fin 1 => (t.cost,0)
  | clears {s t : Twist P} (e : s.Clears t) : Cue s fun _ : Fin 1 => (0,t)
  | scalar {a : Qbar} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) (r) :
      Cue (twist (.scalar P ha h0) r) fun _ : Fin 1 => (.scalar a r,0)
  | monomial (x y r) :
      Cue (twist (.monomial P x y) r) fun _ : Fin 1 => (.monomial P x r,0)
  | split {x u v : TSec P} (he : x.s = u.s + v.s) {r} (hr : 0 < r)
      {m : ℕ} {S : Fin m → Bend} (hc : ClosedCover S) :
      Cue (twist x r) fun j => ((S j).debit u v r,(S j).side u v r)

lemma Cue.early {t : Twist P} {m} {f : Fin m → Bar K × Twist P} (h : Cue t f) (j) :
    (f j).1.Early := by
  cases h with
  | monomial x y r =>
    intro k
    change (0:ℚ) ≤ travel P x r k
    unfold travel; positivity
  | _ => exact le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
