module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Paint.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy.Box

/-!
# Saturating the rank inequality

One can compute the window rank equally well with coefficient readouts or with
readouts on the branches. This file works in coefficient coordinates to compute and
exploit the index bound.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
open BSD.P3.Radial Filter

variable {p : Nat.Primes} {B r : ℝ}

private def gain (B r : ℝ) (i : Fin (p : ℕ)) : ℝ :=
  (i.val : ℝ) * (B * (r / (p : ℝ)))

private lemma gain_le (i : Fin (p : ℕ)) (hb : 0 ≤ B) (hr : 0 ≤ r) :
    gain B r i ≤ B * r := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  calc
    _ ≤ (p : ℝ) * (B * (r / (p : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
    _ = _ := by field_simp

private lemma sum_val (n : ℕ) : ∑ i : Fin n, (i.val : ℝ) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ]
    simpa [ih] using add_comm ((n.choose 2 : ℕ) : ℝ) (n : ℝ)

private lemma gain_sum (d s t : ℝ) :
    (∑ i : Fin (p : ℕ), d * ((s + r / (p : ℝ)) - s) *
        ((t + B * r) - (t + gain B r i))) =
      d * r * (B * r) - d * B * (r / (p : ℝ)) ^ 2 * ((p : ℕ).choose 2) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  simp only [gain, add_sub_cancel_left, add_sub_add_left_eq_sub]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_mul,
    sum_val, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)} {P : G.Pair} {U : Slot P r}

private def target (P : G.Pair) (p : Nat.Primes) (B r : ℝ) (leaf : Bool) (s t : ℝ) :
    (Fin (p : ℕ) → Series Bool X) →ₗ[R C] (Fin (p : ℕ) → Series Bool X) :=
  LinearMap.piMap fun i =>
    (tile P leaf s (s + r / (p : ℝ)) (t + gain B r i) (t + B * r)).act

private lemma rank_target (hb : 0 ≤ B) (hr : 0 ≤ r) (leaf : Bool) (s t : ℝ) :
    RankEq (target P p B r leaf s t)
      (density len P * r * (B * r) - energy len p P r B) := by
  rw [energy, ← gain_sum _ s t]
  have h (i : Fin (p : ℕ)) := rank_tile (P := P) (i := leaf)
    (show s ≤ s + r / (p : ℝ) from le_add_of_nonneg_right (by positivity))
    (show t + gain B r i ≤ t + B * r from by gcongr; exact gain_le i hb hr)
  exact RankEq.piMap h

private lemma rep_trim_zero_iff (V : Slot P r) (x) (b : ℝ) (leaf : Bool) (s : ℝ) :
    trim P b (V.rep.act x) = 0 ↔ trim P b ((V.write leaf s).act x) = 0 := by
  rw [trim_zero, trim_zero, Slot.rep]
  have h (i j : Bool) (s t : ℝ) (h : P.geo.Depth ((V.write i s).act x) b) :
      P.geo.Depth ((V.write j t).act x) b := by
    rw [← V.common j t i s, LM.act_mul]
    exact filtered_depth (V.filtered _ _) h
  exact ⟨h _ _ _ _, h _ _ _ _⟩

variable (D : Paint p U)

private def receipts (leaf : Bool) (s a b : ℝ) :
    Series Bool X →ₗ[R C] (Fin (p : ℕ) → Series Bool X) :=
  LinearMap.pi fun i => trim P b ∘ₗ (D.coeff leaf s i).act ∘ₗ (P.high a).act

variable (hk : ((p : ℕ) : End X) = 0)
include hk

private lemma ker_receipts (leaf : Bool) (s a b : ℝ) :
    LinearMap.ker (imageWindow D.slot a b) = LinearMap.ker (receipts D leaf s a b) := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, image_eq,
    receipts, LinearMap.pi_apply, LinearMap.comp_apply,
    fun j z => rep_trim_zero_iff (D.slot j) z b leaf s]
  constructor
  · intro h i
    simp only [Paint.coeff, LM.act_sum, LM.act_nsmul, map_sum, map_nsmul, h, smul_zero,
      Finset.sum_const_zero]
  · intro h j
    rw [← D.eval_coeff leaf s hk j]
    simp only [LM.act_sum, LM.act_nsmul, map_sum, map_nsmul, h, smul_zero, Finset.sum_const_zero]

omit hk in
private lemma target_info {leaf : Bool} {s t : ℝ} {y : Fin (p : ℕ) → Series Bool X}
    (hy : y ∈ LinearMap.range (target P p B r leaf s t)) (i : Fin (p : ℕ)) :
    P.geo.Depth (y i) (t + gain B r i) ∧
      (P.strip leaf s (s + r / (p : ℝ))).act (y i) = y i ∧ trim P (t + B * r) (y i) = y i := by
  obtain ⟨z, rfl⟩ := hy
  exact mem_tile.mp ⟨z i, rfl⟩

variable (hm : Loss P D.mask (B * (r / (p : ℝ))))
include hm

omit hk in
private lemma term_depth (leaf : Bool) (s : ℝ) (i : Fin (p : ℕ)) {x t}
    (hx : P.geo.Depth x (t + gain B r i)) :
    P.geo.Depth ((D.term leaf s i).act x) t := by
  have hl : Loss P (D.term leaf s i) (gain B r i) :=
    ((hm.pow _).mul_zero (U.filtered _ _)).mul_zero (loss_strip _ _ _ _)
  simpa using hl.depth hx

private lemma covers_target (leaf : Bool) (s t : ℝ) :
    LinearMap.range (target P p B r leaf s t) ≤
      LinearMap.range (receipts D leaf s t (t + B * r)) := by
  intro y hy
  let x := ∑ i, (D.term leaf s i).act (y i)
  have hx : (P.high t).act x = x := by
    unfold x
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (high_fix ..).mpr (term_depth D hm _ _ i (target_info hy i).1)
  refine ⟨x, ?_⟩
  funext i
  change trim P _ ((D.coeff _ _ _).act ((P.high t).act x)) = _
  rw [hx]
  unfold x
  rw [map_sum, Finset.sum_eq_single i]
  · rw [← LM.act_mul, D.coeff_term leaf s hk, _root_.ite_eq_left rfl, (target_info hy i).2.1,
      (target_info hy i).2.2]
  · intro j _ hij
    rw [← LM.act_mul, D.coeff_term leaf s hk, _root_.ite_eq_right (Ne.symm hij), LM.act_zero]
  · simp

variable (hr : 0 ≤ r) (hb : 0 ≤ B) (hs : D.Strong len B)
include hr hb hs

private lemma saturation (leaf : Bool) (s t : ℝ) :
    D.index len B t = energy len p P r B ∧
    LinearMap.range (target P p B r leaf s t) =
      LinearMap.range (receipts D leaf s t (t + B * r)) := by
  have ht := rank_target (P := P) (p := p) hb hr leaf s t
  have hw := (D.rank_imageWindow (mul_nonneg hb hr) t).of_ker_eq
    (ker_receipts D hk leaf s ..)
  have eq := ht.range_eq hw (covers_target D hk hm leaf s t)
    (sub_le_sub_left (hs t) _)
  exact ⟨sub_right_inj.mp (hw.unique (ht.of_range_eq eq)), eq⟩

private lemma coeff_loss (leaf : Bool) (s : ℝ) (i : Fin (p : ℕ)) :
    Loss P (D.coeff leaf s i) (-gain B r i) := by
  intro t
  rw [sub_neg_eq_add]
  apply LM.act_ext
  intro x
  rw [LM.act_mul, LM.act_mul, high_fix]
  let y := receipts D leaf s t (t + B * r) x
  have hy : y ∈ LinearMap.range (target P p B r leaf s t) := by
    rw [(saturation D hk hm hr hb hs leaf s t).2]
    exact ⟨x, rfl⟩
  let z := (D.coeff leaf s i).act ((P.high t).act x)
  have h : P.geo.Depth (z - y i) (t + B * r) := depth_sub_trim P _ z
  change P.geo.Depth z _
  rw [← sub_add_cancel z (y i)]
  exact (h.mono (by gcongr; exact gain_le i hb hr)).add (target_info hy i).1

omit hs in
public theorem primitive : D.Primitive len B := by
  refine ⟨hm, fun hs => ⟨fun t => (saturation D hk hm hr hb hs false 0 t).1, fun leaf s => ?_⟩⟩
  refine ⟨D.coeff leaf s, D.coeff_supported leaf s, ?_, D.coeff_term leaf s hk,
    D.sum_term_coeff leaf s hk, ?_⟩
  · intro i
    rw [D.strip_coeff, D.coeff_rep]
  · intro i
    simpa only [gain, mul_assoc] using coeff_loss D hk hm hr hb hs leaf s i

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy
