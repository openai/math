module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame

/-!
# Unary shifts
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid

open scoped Classical

/-- A single chart as a frame. -/
@[expose] def line {A : Type*} [Ring A] (G : Grid A) (i : G.Chart) : G.Frame Unit :=
  ⟨⟨fun _ => i.1, Function.injective_of_subsingleton _⟩, fun _ => i.2⟩

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM BSD.P3.Radial

section
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

lemma total_unit : (total : Form Unit) = ax () := by simp [total]

lemma highLine_eq (i : G.Chart) (t) :
    G.highLine i t = (G.line i).geo.cut (high total t) := by
  rw [Geometry.cut_eq, total_unit]
  simp only [Frame.proj_ax]
  rfl

variable {i : G.Chart} {M : LM Unit (End X)} {b : ℝ}

lemma shift_iff_raises :
    G.Shift i M b ↔ (G.line i).geo.Raises M total b := by
  simp only [Shift, highLine_eq, Geometry.Raises]

lemma shift_iff :
    G.Shift i M b ↔ ∀ x t, (G.line i).geo.Depth x t →
      (G.line i).geo.Depth (M.act x) (t + b) := by
  rw [shift_iff_raises, Geometry.raises_iff, forall_comm]
  rfl

end

/-! Algebraic and entrywise properties, without needing the full frame geometry. -/

variable {A : Type*} [Ring A] {G : Grid A} {i : G.Chart}
  {M N : LM Unit A} {a b : ℝ}

lemma highLine_mul (i : G.Chart) (s t) :
    G.highLine i s * G.highLine i t = G.highLine i (max s t) := by
  simp only [highLine, ← map_mul]
  congr
  funext
  apply Rail.high_mul

lemma highLine_idem (i : G.Chart) (s) :
    G.highLine i s * G.highLine i s = G.highLine i s := by
  rw [highLine_mul, max_self]

lemma Shift.mono (h : G.Shift i M b) (hle : a ≤ b) : G.Shift i M a := by
  intro t
  rw [← h t, ← mul_assoc, highLine_mul, max_eq_right (by gcongr)]

lemma Shift.zero : G.Shift i 0 b := by
  intro t; rw [zero_mul, mul_zero]

lemma Shift.one : G.Shift i 1 0 := by
  intro t; rw [one_mul, add_zero, highLine_idem]

lemma Shift.sub (h : G.Shift i M b) (k : G.Shift i N b) : G.Shift i (M - N) b := by
  intro t; rw [sub_mul, mul_sub, h, k]

lemma Shift.mul (h : G.Shift i M a) (k : G.Shift i N b) : G.Shift i (M * N) (a + b) := by
  intro t
  rw [add_comm a b, ← add_assoc, mul_assoc, ← k, ← mul_assoc M, ← mul_assoc, h]

lemma shift_iff_entry :
    G.Shift i M b ↔ ∀ x y t,
      (G.rail i.1 i.2).high (x ()) (t + b) * (M.entry x y * (G.rail i.1 i.2).high (y ()) t) =
      M.entry x y * (G.rail i.1 i.2).high (y ()) t := by
  constructor
  · intro h x y t
    simpa only [highLine, LM.entry_diagonal_mul, LM.entry_mul_diagonal] using
      congrArg (fun z => z.entry x y) (h t)
  · intro h t
    ext x y
    simp only [highLine, LM.entry_diagonal_mul, LM.entry_mul_diagonal]
    exact h x y t

lemma Shift.zero_entry (h : G.Shift i M b) {x y : Cell Unit}
    (he : ((x () : ℝ) + 1) * G.size i.2 ≤ y () * G.size i.2 + b) :
    M.entry x y = 0 := by
  let r := G.rail i.1 i.2
  let t := y () * r.scale
  have h₀ : r.high (x ()) (t + b) = 0 := by
    rw [← max_eq_right (a := ((x () : ℝ) + 1) * r.scale) (b := t + b) ?_, ← r.high_mul,
      r.high_stop, zero_mul]
    simpa only [t, r, scale_rail] using he
  have h₁ : r.high (y ()) t = 1 := r.high_start _
  have eq := shift_iff_entry.mp h x y t
  rw [h₀, zero_mul, h₁, mul_one] at eq
  exact eq.symm

lemma Shift.corner_zero (h : G.Shift i M b) (he : G.size i.2 ≤ b) : M.entry 0 0 = 0 :=
  h.zero_entry (by simpa using he)

lemma Shift.match_entry (h : G.Shift i (M - N) b) (k : ℤ)
    (he : ((k : ℝ) + 1) * G.size i.2 ≤ b)
    (x y : Cell Unit) (hxy : x () ≤ y () + k) :
    M.entry x y = N.entry x y := by
  have hp : 0 < G.size i.2 := by
    rw [← G.scale_rail i.1]; exact Rail.pos _
  rw [← sub_eq_zero, ← LM.entry_sub]
  apply h.zero_entry
  have hx : (x () : ℝ) ≤ (y () : ℝ) + k := by exact_mod_cast hxy
  linarith [mul_le_mul_of_nonneg_right hx hp.le]

lemma eq_zero_of_shifts (h : ∀ b, G.Shift i M b) : M = 0 := by
  ext x y
  rw [LM.entry_zero]
  exact (h (_ - y () * G.size i.2)).zero_entry (by rw [add_sub_cancel])

lemma shift_constant {P : Finset G.Axis} {c : A}
    (hi : i.1 ∉ P) (hc : c ∈ G.bank P) :
    G.Shift i (diagonal (fun _ => c)) 0 := by
  intro t
  let h := (G.rail i.1 i.2).high
  have comm : Commute (G.highLine i t) (diagonal (fun _ => c)) := by
    suffices Commute (fun n : Cell Unit => h (n ()) t) (fun _ => c) from this.map diagonal
    show _ * _ = _
    funext n
    exact (bank_commute (by simpa using hi) (G.reg_le_bank _ (G.high_mem i.1 i.2 (n ()) t)) hc).eq
  rw [add_zero, ← mul_assoc, comm.eq, mul_assoc, highLine_idem]

variable {p : Nat.Primes} {E : Enamel p}

lemma Shift.unturn {T : Twist E G} {g : E.W} (h : G.Shift (T.turn i g) M b) :
    G.Shift i M ((p : ℝ) ^ (-E.k g) * b) := by
  rw [shift_iff_entry]
  intro x y t
  have e : (p : ℝ) ^ E.k g * (t + (p : ℝ) ^ (-E.k g) * b) = (p : ℝ) ^ E.k g * t + b := by
    have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    rw [mul_add, zpow_neg, mul_inv_cancel_left₀ (by positivity)]
  rw [← T.cells _ g, ← T.cells i.2 g i.1 (y ()) t, e]
  exact shift_iff_entry.mp h _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid
