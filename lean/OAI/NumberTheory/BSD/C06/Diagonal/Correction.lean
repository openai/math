module

public import OAI.NumberTheory.BSD.C04.WallExp
public import OAI.NumberTheory.BSD.C04.ColRat
public import OAI.NumberTheory.BSD.C04.Herm.Block
public import Mathlib.Data.Rat.Star
import OAI.NumberTheory.BSD.C04.Herm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal transfer: correction increments

Polarize a difference H_L − H_X as a difference of wall increments,
additive on positive semidefinite widths. All columns used restrict nontrivially
along X=L; weighted cost there tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal

namespace Pulse

variable {α : Type}

def ix : α ⊕ α → α := Sum.elim id id
def slope : α ⊕ α → ℚ := Sum.elim (fun _ => -1) (fun _ => 1)

open Classical in
def unit (i j : α) : ℚ := if i = j then 1 else 0

def sign (s : Bool) : ℚ := if s then 1 else -1

/-- Polarization column v(s) = ε(L_i+X_i) ± ε⁻¹(L_j−X_j). -/
def vec (ε : ℚ) (i j : α) (s : Bool) (k : α ⊕ α) : ℚ :=
  ε * unit i (ix k) + sign s * ε⁻¹ * slope k * unit j (ix k)

/-- After restricting to the diagonal. -/
theorem vec_fold (ε : ℚ) (i j : α) (s : Bool) (k : α) :
    vec ε i j s (.inl k) + vec ε i j s (.inr k) = (2*ε) * unit i k := by
  dsimp [vec, ix, slope]
  ring

theorem vec_ne {ε : ℚ} (he : ε ≠ 0) (i j : α) (s : Bool) :
    vec ε i j s ≠ 0 := by
  intro h
  simpa [h, unit, he, eq_comm] using (vec_fold ε i j s i)

/-- Nonnegative linear coefficient, from (e_i ± e_j)^T H (e_i ± e_j) / 16. -/
def coeff (H : Herm α ℚ) (i j : α) (s : Bool) : ℚ :=
  (H i i + H j j + sign s * 2 * H i j) / 16

theorem coeff_add (H K : Herm α ℚ) (i j : α) (s : Bool) :
    coeff (H + K) i j s = coeff H i j s + coeff K i j s := by
  simp only [coeff, Herm.add_apply]
  ring

theorem coeff_zero (i j : α) (s : Bool) : coeff 0 i j s = 0 := by
  simp [coeff]

theorem coeff_nonneg {H : Herm α ℚ} (h : 0 ≤ H) (i j : α) (s : Bool) :
    0 ≤ coeff H i j s := by
  let f : Bool → α | true => i | false => j
  let v : Bool → ℚ | true => 1 | false => sign s
  have hq := Herm.quad_nonneg (Herm.res_nonneg h f) v
  unfold coeff
  refine div_nonneg (le_trans hq (le_of_eq ?_)) (by decide)
  simp [Herm.quad_eq, Matrix.mulVec, dotProduct, f, v, H.symm j i]
  cases s <;> norm_num [sign] <;> ring

def term (ε : ℚ) (H : Herm α ℚ) (b : Bool) (i j : α) (s : Bool) : Herm (α ⊕ α) ℚ :=
  coeff H i j s • Herm.outer (vec ε i j (b == s))

def total [Fintype α] (ε : ℚ) (H : Herm α ℚ) (b : Bool) : Herm (α ⊕ α) ℚ :=
  ∑ i, ∑ j, ∑ s, term ε H b i j s

variable {ε : ℚ}

theorem outer_sub (he : ε ≠ 0) (i j : α) (k l : α ⊕ α) :
    Herm.outer (vec ε i j true) k l - Herm.outer (vec ε i j false) k l =
      2 * (slope l * unit i (ix k) * unit j (ix l) +
        slope k * unit i (ix l) * unit j (ix k)) := by
  simp only [Herm.outer_apply, star_trivial, vec]
  rw [show sign true = 1 from rfl, show sign false = -1 from rfl]
  field_simp
  ring

theorem term_sub (he : ε ≠ 0) (H : Herm α ℚ) (i j : α) (k l : α ⊕ α) :
    ((∑ s, term ε H true i j s) - ∑ s, term ε H false i j s) k l =
      (H i j * slope l / 2) * unit i (ix k) * unit j (ix l) +
        (H i j * slope k / 2) * unit i (ix l) * unit j (ix k) := by
  simp only [term, Fintype.sum_bool, Herm.sub_apply, Herm.add_apply, Herm.smul_apply,
    smul_eq_mul, coeff]
  rw [show sign true = 1 from rfl, show sign false = -1 from rfl]
  linear_combination (norm := ring1!) H i j / 4 * outer_sub he i j k l

private theorem total_sub_apply [Fintype α] (he : ε ≠ 0) (H : Herm α ℚ) (k l : α ⊕ α) :
    (total ε H true - total ε H false) k l =
      H (ix k) (ix l) * ((slope l + slope k) / 2) := by
  classical
  unfold total
  rw [← Finset.sum_sub_distrib, Herm.mat_sum, Matrix.sum_apply]
  simp_rw [← Finset.sum_sub_distrib (f := fun j => ∑ s, term ε H true _ j s),
    Herm.mat_sum, Matrix.sum_apply, term_sub he]
  simp [Finset.sum_add_distrib, unit, H.symm (ix l) (ix k)]
  ring

/-- Identity of costs. -/
theorem total_sub [Fintype α] (he : ε ≠ 0) (H : Herm α ℚ) :
    total ε H true - total ε H false = Herm.block 0 H - H.block 0 := by
  ext k l
  rw [total_sub_apply he]
  cases k <;> cases l <;> norm_num [ix, slope]

end Pulse

structure Scale where
  eps : ℚ
  pos : 0 < eps
  small : eps < 1

theorem Scale.ne (d : Scale) : d.eps ≠ 0 := d.pos.ne'

open Pulse
open scoped Matrix

variable {α β γ : Type}

def fold (e : α ↪ β) : Matrix β (α ⊕ β) ℚ :=
  Matrix.of fun k t => unit k (t.elim e id)

def both (e : α ↪ β) : α ⊕ α ↪ α ⊕ β :=
  (Function.Embedding.refl α).sumMap e

theorem fold_vec [Fintype α] [Fintype β] (e : α ↪ β) (ε : ℚ)
    (i j : α) (s : Bool) :
    fold e *ᵥ vecPad (both e) (vec ε i j s) = (2*ε) • unit (e i) := by
  classical
  funext k
  rw [Matrix.mulVec, dotProduct_vecPad, dotProduct, Fintype.sum_sum_type]
  change (∑ x, unit k (e x) * vec _ _ _ _ _) + (∑ x, unit k (e x) * vec _ _ _ _ _) =
    2*ε * unit (e i) k
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, vec_fold]
  simp [unit, eq_comm]

namespace Pulse

abbrev Cone (α : Type) := {H : Herm α ℚ // 0 ≤ H}

variable [Fintype α] (d : Scale)

def dose (i j : α) (s : Bool) (cost : ℚ) :
    Cone α →+ {q : ℚ // 0 ≤ q} where
  toFun H := ⟨coeff H.val i j s * cost^2, mul_nonneg (coeff_nonneg H.property ..) (sq_nonneg _)⟩
  map_zero' := Subtype.ext (by change coeff 0 _ _ _ * _ = 0; rw [coeff_zero, zero_mul])
  map_add' H K := Subtype.ext (by
    change coeff (_ + _) _ _ _ * _ = coeff H.val _ _ _ * _ + coeff K.val _ _ _ * _
    rw [coeff_add, add_mul])

def rise (b : Bool) : Cone α →+ WallPos (α ⊕ α) ℚ :=
  ∑ i, ∑ j, ∑ s,
    (WallPos.single ((Col.ofRat _ (vec_ne d.ne i j (b == s))).wall 0)).comp
      (dose i j s (Col.content (vec d.eps i j (b == s))))

private theorem sq_identity {ι : Type} [Finite ι] (v : ι → ℚ) (hv : v ≠ 0) :
    Col.content v ^ 2 • (Col.ofRat v hv).sq ℚ = Herm.outer v := by
  rw [Col.sq_eq, ← Herm.outer_smul, Col.smul_ofRat]

theorem weight_rise (b : Bool) (H : Cone α) :
    WallPos.weight (rise d b H) = total d.eps H.val b := by
  simp [rise, dose, mul_smul, sq_identity, total, term]

def shadow (e : α ↪ β) (H : Herm α ℚ) : Herm β ℚ :=
  ∑ i, ∑ j, ∑ s, coeff H i j s • ((2:ℚ)^2 • Herm.outer (unit (e i)))

variable [Fintype β] (e : α ↪ β)

theorem fold_total (H : Herm α ℚ) (b : Bool) :
    ((total d.eps H b).pad (both e)).push (fold e) = d.eps^2 • shadow e H := by
  simp only [total, shadow, Herm.pad_sum, Herm.push_sum, Finset.smul_sum, term,
    Herm.pad_smul, Herm.push_smul, ← Herm.outer_vecPad, Herm.push_outer, fold_vec, Herm.outer_smul]
  simp only [← mul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => congrArg (· • _) ?_
  ring

private theorem push_ne (i j : α) (s : Bool) :
    let c := Col.ofRat _ (vec_ne d.ne i j s)
    ((((c.wall 0).pad (both e)).sq ℚ).push (fold e)) ≠ 0 := by
  dsimp only
  rw [Wall.sq_pad, Wall.sq_wall]
  intro h
  have hz : Herm.outer ((2*d.eps) • unit (e i)) = 0 := by
    rw [← fold_vec e d.eps i j s, ← Herm.push_outer, Herm.outer_vecPad,
      ← sq_identity _ (vec_ne d.ne i j s), Herm.pad_smul, Herm.push_smul, h, smul_zero]
  simpa [Matrix.vecMulVec_apply, unit, d.ne] using congrArg (fun A => A.mat (e i) (e i)) hz

theorem coeff_rise (b : Bool) (H : Cone α) (w : Wall (α ⊕ β))
    (h : (w.sq ℚ).push (fold e) = 0) :
    WallPos.coeff w (WallPos.pad (both e) (rise d b H)) = 0 := by
  simp only [rise, AddMonoidHom.finsetSum_apply, map_sum, AddMonoidHom.comp_apply, WallPos.pad_single]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  apply Subtype.ext
  rw [WallPos.coeff_val, WallPos.single_val, Finsupp.single_eq_of_ne]
  · rfl
  · rintro rfl; exact push_ne d e i j _ h

end Pulse

namespace Scale

variable [Finite α] (d : Scale) (e : α ↪ β)

/-- Additive correction increments (true: numerator u, false: denominator v). -/
def advance (b : Bool) : Cone α →+ WallPos (α ⊕ β) ℚ :=
  letI := Fintype.ofFinite α
  (WallPos.pad (both e)).comp (rise d b + rise d false)

theorem balance (H : Cone α) :
    H.val.pad .inl + WallPos.weight (d.advance e true H) =
    (H.val.pad e).pad .inr + WallPos.weight (d.advance e false H) := by
  let := Fintype.ofFinite α
  have h := congrArg (fun A => A.pad (both e)) (total_sub d.ne H.val)
  simp only [advance, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, WallPos.weight_pad,
    map_add, weight_rise]
  rw [Herm.pad_sub, Herm.pad_sub, ← Herm.pad_inr, ← Herm.pad_inl, Herm.pad_pad,
    Herm.pad_pad] at h
  have eb : Function.Embedding.inr.trans (both e) = e.trans .inr := rfl
  have el : Function.Embedding.inl.trans (both e) = .inl := rfl
  rw [eb, el, ← Herm.pad_pad] at h
  rw [sub_eq_iff_eq_add.mp h]; abel

theorem pad_advance (f : α ⊕ β ↪ α ⊕ γ) (g : α ↪ γ)
    (h : (both e).trans f = both g) (b : Bool) (H : Cone α) :
    WallPos.pad f (d.advance e b H) = d.advance g b H := by
  unfold advance
  rw [AddMonoidHom.comp_apply, WallPos.pad_pad, h]; rfl

variable [Finite β]

theorem advance_bound (H : Cone α) :
    0 ≤ WallPos.weight (d.advance e true H) + WallPos.weight (d.advance e true H) -
      WallPos.weight (d.advance e false H) := by
  let := Fintype.ofFinite α
  simp only [advance, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add]
  rw [add_add_add_comm, add_sub_cancel_right]
  exact add_nonneg (WallPos.weight_nonneg _) (WallPos.weight_nonneg _)

def remainder (e : α ↪ β) (H : Herm α ℚ) : Herm β ℚ :=
  letI := Fintype.ofFinite α
  shadow e H + shadow e H

theorem fold_advance (b : Bool) (H : Cone α) :
    (WallPos.weight (d.advance e b H)).push (fold e) = d.eps^2 • remainder e H.val := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simp only [advance, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add, WallPos.weight_pad,
    weight_rise, Herm.push_add, fold_total]
  exact (smul_add ..).symm

theorem fold_support (b : Bool) (H : Cone α) :
    ∀ w ∈ (d.advance e b H).val.support, (w.sq ℚ).push (fold e) ≠ 0 := by
  intro w hw h
  apply Finsupp.mem_support_iff.mp hw
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  change (WallPos.coeff w (d.advance e b H)).val = 0
  simp only [advance, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add,
    coeff_rise d e _ H w h, add_zero]
  rfl

end Scale

end OAI.NumberTheory.BSD.C06.Diagonal
