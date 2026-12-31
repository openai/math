module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
public import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest

/-! # Rate and plate laws for positive-band ribbons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} {w : Widths}
variable {s d : Cost P} {I : Band} {S : Finset Axis}
variable {ι : Type} [Fintype ι] {f : ι ↪ ℕ}

namespace Chart

variable (A w)

/-- Spectator factor on a ribbon. -/
def rate (I : Band) (S : Finset Axis) (s d : Cost P) : ℝ :=
  I.integral fun r => A.rest w S (s + r⁻¹ • d) * (r ^ (S.card + 1))⁻¹

theorem rate_nonneg (h : I.Pos) (S : Finset Axis) (s d : Cost P) :
    0 ≤ A.rate w I S s d :=
  Band.integral_nonneg fun _ hr => mul_nonneg (A.rest_nonneg ..)
    (inv_nonneg.mpr (pow_nonneg (h.pos hr).le _))

theorem rate_empty (I : Band) (s d : Cost P) :
    A.rate w I ∅ s d = I.integral (A.density w s d) := by
  apply Band.integral_congr
  intro; simp [density]

theorem rate_add {c : Cost P} (hc : On S c) (I : Band) (s d : Cost P) :
    A.rate w I S s (d + c) = A.rate w I S s d := by
  apply Band.integral_congr
  intro _ _
  rw [smul_add, ← add_assoc, A.rest_add w (hc.smul _)]

theorem rate_of_on (hd : On S d) (I : Band) (s : Cost P) :
    A.rate w I S s d = A.rest w S s * I.mass S.card := by
  rw [Band.mass, ← Band.integral_const_mul]
  apply Band.integral_congr
  intro _ _
  rw [A.rest_add w (hd.smul _)]

theorem rate_scale (I : Band) (S : Finset Axis) (s d : Cost P) (a : ℝ) (ha : 0 < a) :
    A.rate w (I.scale a ha) S s (a • d) = (a ^ S.card)⁻¹ * A.rate w I S s d := by
  rw [rate, rate, Band.integral_scale, ← Band.integral_const_mul, ← Band.integral_const_mul]
  apply Band.integral_congr
  intro r _
  have had : (a * r)⁻¹ • (a • d) = r⁻¹ • d := by
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']
  rw [had, mul_left_comm, mul_pow, mul_inv, ← mul_assoc a, pow_succ a,
    mul_inv_rev, mul_inv_cancel_left₀ ha.ne', mul_left_comm]

theorem rate_insert (h : I.Pos) {i : Axis} (hi : i ∉ S) (hz : A.wide w i s = 0)
    (d : Cost P) :
    A.rate w I (insert i S) s d * max (A.gw i d) 0 = A.rate w I S s d := by
  rw [rate, mul_comm, ← Band.integral_const_mul]
  apply Band.integral_congr
  intro r hr
  rw [← A.rest_mul_insert w hi, wide_add, hz, zero_add, map_smul, smul_eq_mul,
    Finset.card_insert_of_notMem hi, pow_succ, mul_inv]
  have hmax := mul_max_of_nonneg (A.gw i d) 0 (inv_nonneg.mpr (h.pos hr).le)
  rw [mul_zero] at hmax
  rw [← hmax]
  ring

variable {A w}

theorem Flat.rate_mul (hf : A.Flat w S s) (h : I.Pos) (d : Cost P) :
    A.rate w I S s d * ∏ i ∈ S, max (A.gw i d) 0 = I.integral (A.density w s d) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one, rate_empty]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc,
      A.rate_insert w h hi (hf i (Finset.mem_insert_self ..))]
    exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Chart

namespace Excellent

variable {R : Type} [CommRing R] {B : Budget R (Cost P)} {E : Point} [Module E.R R]

theorem dime_ray (hx : Excellent A w B E) (h : I.Pos) (c : Cost P) :
    E.dime (B.ray I c) = A.vol w c * I.mass 0 := by
  rw [← B.ribbon_zero I c, hx.mass h, ← Chart.rate_empty]
  simpa using A.rate_of_on w (on_zero (S := ∅)) I c

theorem dime_ribbon (hx : Excellent A w B E) (h : I.Pos) (hf : A.Flat w S s)
    (d : Cost P) :
    E.dime (B.ribbon I s d) = A.rate w I S s d * ∏ i ∈ S, max (A.gw i d) 0 :=
  (hx.mass h ..).trans (hf.rate_mul h d).symm

theorem dime_flat (hx : Excellent A w B E) (h : I.Pos) (hf : A.Flat w S s)
    (hd : On S d) :
    E.dime (B.ribbon I s d) = A.vol w (s + d) * I.mass S.card := by
  rw [hx.dime_ribbon h hf, hf.vol hd, A.rate_of_on w hd]
  rw [mul_right_comm]

theorem dime_sample (hx : Excellent A w B E) (h : I.Pos) (hf : A.Flat w S s)
    (hd : On S d) (a : ℝ) (ha : 0 ≤ a) :
    E.dime (B.ribbon I s (a • d)) = A.vol w (s + d) * (a ^ S.card * I.mass S.card) := by
  rw [hx.dime_flat h hf (hd.smul _), hf.vol_smul hd ha, mul_assoc]

theorem dime_row (hx : Excellent A w B E) (h : I.Pos) (hf : A.Flat w (row f) s)
    (hd : ∀ j, A.gw (.inl (f j)) d = 0) (p : ι → P) :
    E.dime (B.ribbon I s (d + seat f p)) =
      A.rate w I (row f) s d * ∏ j, max (A.width (p j)) 0 := by
  rw [hx.dime_ribbon h hf, A.rate_add w (on_seat f p)]
  congr 1
  rw [row, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j _
  change max (A.gw (.inl (f j)) _) _ = _
  rw [map_add, hd, zero_add, gw_seat]

end Excellent
end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
