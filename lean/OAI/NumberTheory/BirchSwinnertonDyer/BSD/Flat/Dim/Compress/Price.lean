module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Defs

/-!
# The regular placement price calculation

Expose supply columns on one of two masks, picking the cheaper mask.
The sum of squares paid on these columns is therefore controlled by each
column's exposure fraction. The energy-price coefficient is
`a' / a * price.mult m`. All additional loss terms are explicit in
template granularity and correction sizes.

We also give the routing inequality with a threshold ("tail").

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Moment

variable {I : Type} [Fintype I]

def excess (t x : ℝ) := max (x-t) 0

theorem nn (t x) : 0 ≤ excess t x := le_max_right ..

theorem cap (t x) : x ≤ t + excess t x := by
  rw [add_comm, ← sub_le_iff_le_add]; exact le_max_left ..

theorem subadd (s t x y) : excess (s+t) (x+y) ≤ excess s x + excess t y :=
  max_le (by linarith [cap s x, cap t y]) (add_nonneg (nn ..) (nn ..))

theorem zero (x : ℕ) : excess 0 x = x := by simp [excess]

def raw (w : I → ℕ) (t : ℝ) : ℝ := ∑ i, excess t (w i)^2

theorem raw_nn (w : I → ℕ) (t : ℝ) : 0 ≤ raw w t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem raw_zero (w : I → ℕ) : raw w 0 = ∑ i, (w i : ℝ)^2 := by simp [raw,zero]

theorem cs (x : I → ℝ) :
    (∑ i, x i)^2 ≤ Fintype.card I * ∑ i, (x i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) x

theorem raw_add (w u : I → ℕ) (s t : ℝ) :
    raw (fun i => w i + u i) (s+t) ≤ 2 * (raw w s + raw u t) := by
  unfold raw
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Nat.cast_add]
  calc
    _ ≤ (excess s (w i) + excess t (u i))^2 :=
      pow_le_pow_left₀ (nn ..) (subadd ..) _
    _ ≤ _ := by nlinarith [sq_nonneg (excess s (w i) - excess t (u i))]

theorem received (x : I → ℝ) {d t : ℝ} (hd : Fintype.card I ≤ d) (ht : 0 ≤ t) :
    excess (d*t) (∑ i, x i)^2 ≤ d * ∑ i, excess t (x i)^2 := by
  calc
    _ ≤ (∑ i, excess t (x i))^2 := by
      refine pow_le_pow_left₀ (nn ..)
        (max_le ?_ (Finset.sum_nonneg fun _ _ => nn ..)) _
      have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap t (x i))
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [mul_le_mul_of_nonneg_right hd ht]
    _ ≤ _ := (cs _).trans
      (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun _ _ => sq_nonneg _))

variable {A V : Type} [Fintype A]

theorem routed (toBank : I → V ⊕ A)
    [∀ a, Fintype {i // toBank i = .inr a}]
    (w : I → ℕ) {d : ℕ} {t : ℝ}
    (hd : ∀ a, Nat.card {i // toBank i = .inr a} ≤ d) (ht : 0 ≤ t)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∀ i a, toBank i = .inr a → excess t (w i)^2 ≤ p i) :
    raw (fun a => ∑ i : {i // toBank i = .inr a}, w i.1) (d*t) ≤ d * ∑ i, p i := by
  let U a := {i // toBank i = .inr a}
  calc
    _ ≤ ∑ a, (d:ℝ) * ∑ i : U a, p i.val := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [Nat.cast_sum]
      apply le_trans (received _ _ ht)
      · gcongr with i
        exact hm _ _ i.prop
      · rw [← Nat.card_eq_fintype_card]; exact_mod_cast hd a
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      let g (u : Sigma U) : I := u.2.val
      have hi : Function.Injective g := by
        rintro ⟨a,i,hi⟩ ⟨b,j,hj⟩ (h : i = j)
        subst j; obtain rfl := Sum.inr.inj (hi.symm.trans hj); rfl
      refine mul_le_mul_of_nonneg_left ?_ d.cast_nonneg
      calc
        _ = ∑ u : Sigma U, p (g u) := (Fintype.sum_sigma _).symm
        _ = ∑ i ∈ Finset.univ.image g, p i := (Finset.sum_image hi.injOn).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => hp _)

end Moment
open Moment

variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}
variable {f : Frame m S} {a : ISA S.Slot Z} {k : Book m}

/-- The price's possibly-two factor. -/
def Price.split (p : Price) : ℝ := if p.D = 0 then 1 else 2

theorem Price.split_nn (p : Price) : 0 ≤ p.split := by unfold split; split <;> norm_num
theorem Price.split_le (p : Price) : p.split ≤ 2 := by unfold split; split <;> norm_num

namespace Bid
variable {p : Price} (b : Bid f P a k) (h : b.l.Pays p)
include h

theorem raw_route {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (cost : f.Sup → ℝ) (hn : ∀ i, 0 ≤ cost i)
    (hc : ∀ i, f.keep b.pick i.1 = true → excess t (b.supply i)^2 ≤ cost i) :
    raw b.outWidth (p.D*s+t) ≤
      p.split * (p.D * raw b.n.w s + ∑ i, cost i) := by
  let u := b.r.direct b.n.w
  let v (a : f.dst.Arc) := ∑ i : {i // b.r.bank i = .inr a}, b.supply i.1
  have hu : raw u (p.D*s) ≤ p.D * raw b.n.w s :=
    routed b.r.bypass b.n.w (h.multiplicity b.pick) hs _ (fun _ => sq_nonneg _) (by intros; exact le_rfl)
  have hv : raw v t ≤ ∑ i, cost i := by
    have hm := routed b.r.bank b.supply (d:=1) ?_ ht cost hn ?_
    · simpa only [Nat.cast_one, one_mul] using hm
    · intro a
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
      exact fun i j => Subtype.ext (h.bank_inj b.pick a _ _ i.prop j.prop)
    · intro i a hi
      apply hc
      rw [← b.l.exposed b.pick i.1 i.2]
      exact congrArg Sum.isRight hi
  change raw (fun e => u e + v e) _ ≤ _
  unfold Price.split
  split
  · rename_i hd
    have uz (e) : u e = 0 := by
      have hz := h.multiplicity b.pick e
      rw [hd,Nat.card_eq_fintype_card,Nat.le_zero,Fintype.card_eq_zero_iff] at hz
      exact Finset.sum_eq_zero fun i _ => (hz.false i).elim
    simpa only [hd,uz,Nat.cast_zero,zero_mul,zero_add,one_mul] using hv
  · exact (raw_add _ _ _ _).trans (by gcongr)

omit h in
private theorem loss_cast (b' : Bid f P a k) (c : Bool) :
    (b'.loss c : ℝ) =
      ∑ i, ((f.keep c i.1).toNat : ℝ) * (b'.supply i : ℝ)^2 := by
  rw [loss,Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases f.keep c i.1 <;> simp

theorem loss_le : b.loss b.pick ≤ p.P * raw b.supply 0 := by
  have hp : 2*b.loss b.pick ≤ b.loss false + b.loss true := by
    unfold pick
    by_cases e : b.loss true < b.loss false <;> simp only [e,decide_true,decide_false] <;> omega
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  calc
    _ ≤ (b.loss false:ℝ) + b.loss true := by exact_mod_cast hp
    _ ≤ _ := by
      rw [b.loss_cast, b.loss_cast, ←Finset.sum_add_distrib, ←mul_assoc,raw_zero,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (h.fraction _) (sq_nonneg _)

theorem raw_width :
    raw b.outWidth 0 ≤ p.split * (p.D * raw b.n.w 0 + p.P * raw b.supply 0) := by
  have hs : raw b.outWidth 0 ≤ p.split * (p.D * raw b.n.w 0 + b.loss b.pick) := by
    rw [loss_cast]
    convert b.raw_route h le_rfl le_rfl
      (fun i => ((f.keep b.pick i.1).toNat : ℝ) * (b.supply i : ℝ)^2)
      (fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_ using 2
    · simp
    · intro i hi; simp [hi,Moment.zero]
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (b.loss_le h)) p.split_nn)

theorem dem_moment :
    ∑ o, ∑ d, (b.dem o d : ℝ)^2 / m.p d ≤ p.W * raw b.n.w 0 := by
  let t (i : S.Inc) := (b.n.w i.2 : ℝ)^2 / m.p (b.l.which.symm i).1
  calc
    _ = ∑ x, t (b.l.which x) := by
      rw [Fintype.sum_prod_type_right (fun x => t (b.l.which x))]
      simp only [t, Equiv.symm_apply_apply]; rfl
    _ = ∑ i, t i := b.l.which.sum_comp t
    _ ≤ _ := by
      rw [Fintype.sum_prod_type_right, raw_zero, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.sum_bool]
      apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_right (h.allowed i) (sq_nonneg _))
      dsimp [t]
      ring

/-- Joint total squared correction sizes. -/
def toll (b : Bid f P a k) :=
  ∑ c : Bool, ∑ o, ((b.piece o).charge c : ℝ)^2

variable {D M R : ℕ}

theorem supply_moment (ok : k.Ok D R M) :
    raw b.supply 0 ≤ m.J' * (p.W * raw b.n.w 0) +
      D * (Fintype.card f.Occ * (M:ℝ)^2 + b.toll) := by
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (b.dem_moment h) (m.J_pos.trans m.slack).le) le_rfl)
  rw [raw_zero,Fintype.sum_prod_type_right, Finset.mul_sum, toll, Finset.sum_comm (γ := Bool)]

  rw [show Fintype.card f.Occ * (M:ℝ)^2 = ∑ _ : f.Occ, (M:ℝ)^2 by simp,
      ← Finset.sum_add_distrib, Finset.mul_sum _ _ (D:ℝ), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  refine ((ok (b.dem o)).energy (b.answer o)).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) D.cast_nonneg)
  simp only [piece, Book.Piece.charge, Expansion.charge, Fintype.sum_bool]

  rcases (k.page (b.dem o)).corr (b.answer o) with _|(_|_) <;> simp

theorem price (ok : k.Ok D R M) {ρ : ℝ}
    (factor : f.dst.a * p.mult m ≤ ρ * S.a) :
    Energy f.dst b.outWidth ≤ ρ * Energy S b.n.w +
      f.dst.a * p.split * p.P * D * (Fintype.card f.Occ * (M:ℝ)^2 + b.toll) := by
  simp_rw [Energy, ← raw_zero]
  let err := Fintype.card f.Occ * (M:ℝ)^2 + b.toll
  calc
    _ ≤ f.dst.a * (p.split * (p.D * raw b.n.w 0 +
        p.P * (m.J' * (p.W * raw b.n.w 0) + D * err))) := by
          refine mul_le_mul_of_nonneg_left ((b.raw_width h).trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (b.supply_moment h ok) p.P_nn)) p.split_nn
    _ = (f.dst.a * p.mult m) * raw b.n.w 0 + f.dst.a * p.split * p.P * D * err := by
      unfold Price.mult Price.split; ring
    _ ≤ _ := by
      rw [← mul_assoc ρ]
      exact add_le_add (mul_le_mul_of_nonneg_right factor (raw_nn ..)) le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Bid
