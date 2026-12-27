module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.Bus

/-!
# Radial estimates for surgery

Cusp surgery needs a squared-distance bound high in each collar. Construct a ray
using cusp exponents; express the discrepancy with two base points by a CAT
"cross term", and bound it by telescoping across Cartesian scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
open Set _root_.Filter Filter
open RS RS.Modular CAT
open scoped UpperHalfPlane MatrixGroups

variable {Y : Type*} [MetricSpace Y]

/-- Twice the CAT cross term with sign chosen as excess across the angle at o.
On orthogonal products with sum-of-squared distance, adds across factors. -/
def cross (p o x : Y) : ℝ := dist p x ^ 2 - dist o x ^ 2 - dist p o ^ 2

@[simp] lemma cross_same (p x : Y) : cross p p x = 0 := by simp [cross]

@[simp] lemma cross_origin (p o : Y) : cross p o o = 0 := by simp [cross]

variable [CAT0 Y]

lemma cross_le (p o x y : Y) :
    cross p o x ≤ cross p o y + 2 * dist p o * dist x y := by
  unfold cross
  linarith only [quad p o x y]

lemma cross_rotate (p o q x : Y) (r : Y → Y) (hr : Isometry r)
    (ho : r o = o) (hx : r q = x) :
    cross p o q ≤ cross p o x + 2 * dist (r p) p * dist o x := by
  unfold cross
  rw [← hr.dist_eq p q, ← hr.dist_eq o q, hx, ho]
  have h := quad (r p) p x o
  rw [show dist (r p) o = dist p o by simpa [ho] using hr.dist_eq p o,
    dist_comm x o] at h
  linarith only [h]

namespace Bundle

variable {ι : Type} [Fintype ι]
variable [CompleteSpace Y] [WSpace Y]

variable (B : Bundle ι Y)

/-- Cusp radial approximations uniformly on all lifts. The point `q` at
height `t` will be the rate ray through `o`, transformed by a unitary
depending on cusp but not on `t`. -/
structure Radial (p o : Y) (a : ℝ) : Prop where
  hp : p ∈ B.locus
  ho : o ∈ B.locus
  pos : 0 < a
  along (γ : SL(2,ℤ)) (t : ℝ) (ht : 2 ≤ t) : ∃ q,
    dist o q ≤ a*t ∧ cross p o q ≤ a*t ∧
      ∀ z : ℍ, z.im ∈ Icc t (t+1) → dist (B.act (B.M (γ • z)) q) o ≤ a

variable {B} {p o : Y} {a : ℝ}

lemma Radial.bounds (h : B.Radial p o a) (ha : a ≤ 1/40) :
    ∀ᶠ L in atTop, B.Bounds p o (4*a) L := by
  have hpos := h.pos
  have lift (i : arena.Cusp) (g : group) (t : ℝ) (ht : 2 ≤ t) :
      ∃ q, dist o q ≤ a*t ∧ cross p o q ≤ a*t ∧
      ∀ z : ℂ, z.im ∈ Icc t (t+1) → dist (B.act (B.M (g • arena.tube i z)) q) o ≤ a := by
    obtain ⟨q,hq,hc,hb⟩ := h.along ((g : SL(2,ℤ))*frame i) t ht
    refine ⟨q,hq,hc,fun z hz => ?_⟩
    let w : ℍ := ⟨z,by linarith only [ht,hz.1]⟩
    specialize hb w hz
    rw [mul_smul, ← law.tube] at hb
    exact hb
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (dist p o / a),
    eventually_ge_atTop (dist p o ^ 2 / a)] with L hL hd hs
  refine ⟨h.hp,h.ho,by positivity, by linarith only [ha], hL, ?_, ?_⟩
  · intro i g z hz
    obtain ⟨q,hq,-,hb⟩ := lift i g 2 le_rfl
    apply (dist_triangle _ (B.act (B.M (g • arena.tube i z)) q) _).trans
    rw [(B.iso _).dist_eq]
    linarith only [hb z (by rw [hz]; norm_num), hq, hpos]
  · intro i g
    obtain ⟨q,hq,hc,hb⟩ := lift i g (L+2) (by linarith only [hL])
    rw [div_le_iff₀ hpos] at hd hs
    have hd' := le_mul_of_one_le_right hpos.le hL
    refine ⟨q, ?_, ?_, ?_, fun z hz => (hb z ?_).trans (by linarith only [hpos])⟩
    · linarith only [hd,hd',hq,dist_triangle p o q]
    · linarith only [hpos,hd',hq]
    · unfold cross at hc
      linarith only [hs,hd',hc]
    · rwa [show L+2+1 = L+3 by ring]

end Bundle

open scoped Real

private abbrev XS (n : ℕ) := Sq (2^n)

private lemma depth_weight (n : ℕ) :
    √(Real.log (Nat.card (XS (n+1)))) ≤ 2*(n+1:ℝ) := by
  rw [nat_card_sq, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  push_cast
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  have h : ((n:ℝ)+1) * Real.log 2 ≤ (n+1:ℝ) :=
    mul_le_of_le_one_right (by positivity) ((Real.log_le_sub_one_of_pos (by norm_num)).trans
      (by norm_num))
  nlinarith

private lemma drop_low {n : ℕ} {b : V} (hb : Small b)
    (h : 2^(n+1)=2*2^n) (x : Sq 2) (y : XS n) :
    dist (tile b (join h (x,y))) (tile 0 y) ≤ (2^n:ℝ)⁻¹ := by
  rw [tile_join, tile_def, tile_def (0:V), dist_eq_norm, ← smul_sub,
    add_zero, add_sub_cancel_left, norm_smul]
  push_cast
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hb.tile x).norm_le

/-- The scale-independent bound. For the rate-ray cross term:
`base` is immediate since the two bases coincide for a trivial
classical label; `lip` uses CAT and matched drift; `aux` uses
classical spectator compatibility. The induction drops one digit
at a time; the cost of doing so decays exponentially in depth. -/
lemma telescope (U : ∀ n : ℕ, (Sq (2^n) → V) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (base : ∀ f, U 0 f = 0)
    (lip : ∀ n f g (d : ℝ), 0 ≤ d → (∀ x, dist (f x) (g x) ≤ d) →
      U n f ≤ U n g + C * (√(Real.log (Nat.card (Sq (2^n)))) * d))
    (aux : ∀ n (e : Sq (2^(n+1)) ≃ Sq (2^n) × Sq 2) (f : Sq (2^n) → V),
      U (n+1) (fun x => f (e x).1) = U n f)
    (n : ℕ) {b : V} (hb : Small b) (σ : Equiv.Perm (Sq (2^n))) :
    U n (fun x => tile b (σ x)) ≤ 8*C := by
  suffices U n (fun x => tile b (σ x)) ≤ C * (8 - 4*(n+2)*(2^n:ℝ)⁻¹) from
    this.trans (by rw [mul_sub, mul_comm C 8]; exact sub_le_self _ (by positivity))
  induction n generalizing b with
  | zero =>
    rw [base]
    norm_num
  | succ n ih =>
    have hn := pow_succ' 2 n
    let e := (σ.trans (join hn).symm).trans (Equiv.prodComm _ _)
    refine (lip _ _ (fun x => tile 0 (e x).1) (2^n)⁻¹ (by positivity) ?_).trans ?_
    · intro x
      have hx : join hn ((e x).2,(e x).1) = σ x := (join hn).apply_symm_apply _
      rw [← hx]
      exact drop_low hb hn _ _
    · rw [aux]
      calc
        _ ≤ C * (8 - 4*(n+2)*(2^n:ℝ)⁻¹) + C * ((2*((n:ℝ)+1)) * (2^n)⁻¹) := by
          refine add_le_add (ih zero_small (Equiv.refl _)) ?_
          gcongr
          exact depth_weight n
        _ = _ := by rw [Nat.cast_succ, pow_succ, mul_inv]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
