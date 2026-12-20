module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Theorem

/-!
# Integer array code on a finite affine plane
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Decode

open scoped Fin.CommRing

abbrev Digit (n : ℕ) := Fin n → Fin 2

variable {n : ℕ}

/-- The corresponding integer (0 up to 2^n-1). -/
def val (j : Digit n) : ℤ := (finFunctionFinEquiv j).val

lemma val_inj : Injective (val (n := n)) := by
  intro x y h
  exact finFunctionFinEquiv.injective (Fin.ext (Int.ofNat_inj.mp h))

lemma val_diff (x y : Digit n) : |val x - val y| < 2^n := by
  have bd (z : Digit n) : 0 ≤ val z ∧ val z < 2^n :=
    ⟨Int.natCast_nonneg _, by unfold val; exact_mod_cast (finFunctionFinEquiv z).isLt⟩
  exact abs_sub_lt_iff.mpr ⟨by linarith [bd x,bd y], by linarith [bd x,bd y]⟩


lemma digit_add (x : Digit n) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> rfl

variable {F R : Type}

/-- One cell per nonvertical line, two per point. -/
abbrev Book (F : Type) := (F × F) ⊕ ((F × F) × Fin 2)

private lemma bits [Fintype F] [Nontrivial (Fin n)] (e : F ≃ Fin n × Fin n)
    (x : F) (j : Digit n) :
    ∃ b : F → Fin 2, b x = 0 ∧ (∑ y, (b y).val * (2:ℤ)^(e y).2.val) = val j := by
  obtain ⟨a,ha⟩ := exists_ne (e x).1
  refine ⟨fun y => if a = (e y).1 then j (e y).2 else 0, ite_eq_right ha, ?_⟩
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, val, finFunctionFinEquiv_apply]
  simp [apply_ite, ite_mul]

variable [Field F] [Fintype F]

def line (l : F × F) (x : F) : F × F := (x,l.1*x+l.2)

def record (e : F ≃ Fin n × Fin n) (g : F × F → Digit n) : Book F → ℤ
  | .inl l => ∑ x, val (g (line l x))
  | .inr (p,b) => -(val (g p)) - b.val * 2^(e p.1).2.val

lemma probe [Nontrivial (Fin n)] (e : F ≃ Fin n × Fin n) (p : F × F) (j : Digit n) :
    ∃ f : F × F ↪ Book F, ∀ g m,
      (∑ x, record e g (f (m,x))) = val (g p) - val j := by
  classical
  obtain ⟨b,hb,hv⟩ := bits e p.1 j
  let l (m : F) := (m, p.2 - m*p.1)
  have center (m : F) : line (l m) p.1 = p := by ext <;> simp [line,l]
  let f (z : F × F) : Book F :=
    if z.2 = p.1 then .inl (l z.1) else .inr (line (l z.1) z.2, b z.2)
  have inj : Injective f := by
    rintro ⟨m,x⟩ ⟨m',x'⟩
    unfold f
    dsimp only
    split_ifs with hx hx' hx' <;> simp [line,l]
    · exact fun e _ => ⟨e,hx.trans hx'.symm⟩
    · rintro rfl eq -
      refine ⟨mul_left_inj' (sub_ne_zero.mpr hx) |>.mp ?_,rfl⟩
      linear_combination eq
  refine ⟨⟨f,inj⟩, fun g m => ?_⟩
  let h (x : F) := val (g (line (l m) x))
  have form (x : F) : record e g (f (m,x)) =
      (if x = p.1 then (∑ y, h y) + val (g p) else 0) - h x - (b x).val * 2^(e x).2.val := by
    by_cases hx : x = p.1
    · subst x; simp [f,record,h,hb,center]
    · simp [f,hx,record,h,line]
  simp [form, Finset.sum_sub_distrib, hv]

abbrev Pins (R : Type) (n : ℕ) := R × Len n

/-- Book code and *disjoint* probing for all slopes. -/
lemma grid (size : Fintype.card F = n^2) (hn : 1 < n) (s : R → ℤ) :
    ∃ enc : (F × F → Digit n) → (R × Book F) → ℤ,
      ∀ p (j : Digit n), ∃ i : F × Pins R n ↪ R × Book F,
        ∀ g m r, (∑ x, enc g (i (m,r,x))) = s r * (val (g p) - val j) := by
  let e : F ≃ Fin n × Fin n := Fintype.equivOfCardEq (by simp [size,pow_two])
  let d : Len n ≃ F := Fintype.equivOfCardEq (by simp [size])
  refine ⟨fun g c => s c.1 * record e g c.2, fun p j => ?_⟩
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨f,hf⟩ := probe e p j
  refine ⟨⟨fun z => (z.2.1, f (z.1,d z.2.2)),?_⟩, fun g m r => ?_⟩
  · rintro ⟨m,r,x⟩ ⟨m',r',x'⟩
    simp [f.injective.eq_iff]
    grind
  · change ∑ x, s r * record e g (f (m,d x)) = _
    rw [← Finset.mul_sum,d.sum_comp (fun y => record e g (f (m,y))),hf]

end Decode
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
