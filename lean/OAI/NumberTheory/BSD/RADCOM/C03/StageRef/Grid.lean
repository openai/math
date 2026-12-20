module
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Typed
import OAI.NumberTheory.HeckeWeil.G.GridMean

/-!
# Grid theorem in stage references

Variant of HeckeWeil.G.GridHeight. Keep arbitrary bounded reference
lattices in the computation by centering the charge. The centered
charge is additive under tensor products; its tensor powers have
Lipschitz constant O(√n), even for non-centered lattice references.
(Compare two lattice copies in different arms of a tensor to avoid
the potentially large common drift.)
Thus the centered expense = height - centered charge inherits
robustness. Same grid concentration argument.
-/

noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR Web Screen
open Dup (Pad)
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C D : S.F}
variable {z : S.Ref A} {w : S.Ref B}

abbrev tenRef (z : S.Ref A) (w : S.Ref B) : S.Ref (A ▣ B) := fun v => z v ⊗ᵍ w v

local infixr:70 " ⋆ " => tenRef

def powRef (z : S.Ref A) (n : ℕ) : S.Ref (powReg A n) := fun v => powPt (z v) n

lemma Valid.powRef (hz : S.Valid z) (n : ℕ) : S.Valid (powRef z n) := by
  induction n with
  | zero => exact S.valid_zero
  | succ n ih => exact hz.ten ih

def adj (z : S.Ref A) (x : S.X A) := S.prize z x - S.vol z * len x

def bill (z : S.Ref A) (x : S.X A) := S.h x + ↑(-adj z x : ℝ)

lemma bill_cost (hz : S.Valid z) : BTCost (bill z) := by
  have : bill z = (fun x => S.expense z x + ↑(-pair x (anchor (-S.vol z)) : ℝ)) := by
    funext x
    rw [bill, expense, add_assoc, ← WithTop.coe_add, pair_anchor, adj]
    congr 2
    ring
  rw [this]
  exact (S.expense_cost hz).add (btCost_neg_pair _)

lemma bill_eq (z : S.Ref A) {x} (hx : S.h x ≠ ⊤) :
    bill z x = ↑(len x * S.vol z - S.val z x : ℝ) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [bill, adj, val, ← ht, ← WithTop.coe_add, WithTop.untopD_coe]
  congr 1
  ring

lemma adj_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    adj (z ⋆ w) (x ⊗ᵍ y) = adj z x + adj w y := by
  unfold adj tenRef
  rw [prize_ten S hz hw, vol_ten S hz hw, len_ten]
  ring

lemma adj_pow (hz : S.Valid z) (x : S.X A) (n : ℕ) :
    adj (powRef z n) (powPt x n) = n * adj z x := by
  induction n with
  | zero => simp [adj]
  | succ n ih =>
    rw [show powRef z (n+1) = z ⋆ powRef z n from rfl, powPt_succ,
      adj_ten hz (hz.powRef n), ih, Nat.cast_succ]
    ring

lemma bill_zero (z : S.Ref A) : bill z 0 = 0 := by
  rw [bill, S.h_zero]
  simp [adj]

lemma bill_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    bill (z ⋆ w) (x ⊗ᵍ y) = bill z x + bill w y := by
  rw [bill, bill, bill, h_ten, adj_ten hz hw, neg_add, WithTop.coe_add, add_add_add_comm]

lemma bill_act (g : A ⟶ᵍ B) (z : S.Ref A) (x : S.X A) :
    bill (fun v => g ▷ᵍ z v) (g ▷ᵍ x) = bill z x := by
  simp only [bill, adj, h_act, prize_act, vol, len_act]

lemma bill_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    bill z (shift x t) = bill z x := by
  unfold bill adj
  rw [h_shift, len_shift, Lat.rate_one, prize_shift S hz]
  congr 3
  ring

/-! ## Offset-limb distance and Lipschitz constant -/

lemma arm {F : Frame} {E : F} {W : Web F} [CompleteCat W] (z : W E) (n : ℕ) :
    dist (powPt z n ⊗ᵍ (0 : W (powReg E n))) (0 ⊗ᵍ powPt z n) =
      √n * dist (z ⊗ᵍ (0 : W E)) (0 ⊗ᵍ z) := by
  have h : drift (z ⊗ᵍ (0 : W E)) (0 ⊗ᵍ z) ^ 2 = 0 := by
    rw [drift_sq_ten, drift_comm 0 z, (short z 0).drift_sq, coupling, coupling,
      dist_comm (0 : W E) z]
    linarith only [(short z 0).box z 0]
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have t := dist_sq_pow (z ⊗ᵍ (0 : W E)) (0 ⊗ᵍ z) n
  rw [powPt_ten, powPt_ten, dist_act, h, mul_zero, add_zero] at t
  simpa using t

lemma centered_bound (v : P) (x y : S.X A) (z : S.Y v A) :
    charge (S.R v) x z - len z * len x - (charge (S.R v) y z - len z * len y) ≤
      dist x y * dist (z ⊗ᵍ (0 : S.Y v A)) (0 ⊗ᵍ z) := by
  have h := (S.solar v).four_point_charge
    (x ⊗ᵍ (0 : S.X A)) (y ⊗ᵍ 0) (z ⊗ᵍ 0) (0 ⊗ᵍ z)
  simp only [dist_ten_r, Bare.charge_ten, (S.solar v).charge_zero_left,
    (S.solar v).charge_zero_right, len_zero] at h
  linarith only [h]

open Finset in
lemma adj_robust (hz : S.Valid z) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x y : S.X (powReg A n),
      adj (powRef z n) x - adj (powRef z n) y ≤ C * √n * dist x y := by
  classical
  obtain ⟨s, hs⟩ := hz.supp.exists
  refine ⟨∑ v ∈ s, ν v * dist (z v ⊗ᵍ (0 : S.Y v A)) (0 ⊗ᵍ z v), fun n x y => ?_⟩
  have hs' : ∀ v ∉ s, powRef z n v = 0 := fun v hv => by simp [powRef, hs v hv]
  simp only [adj, S.prize_eq hs', S.vol_eq hs', sum_mul, ← sum_sub_distrib]

  apply sum_le_sum
  intro v _
  unfold powRef
  have h := mul_le_mul_of_nonneg_left (centered_bound v x y (powPt (z v) n)) (S.pos v).le
  rw [arm] at h
  linarith only [h]

lemma bill_robust (hr : Robust S) (hz : S.Valid z)
    (x : S.X A) (a : ℝ) (ha : ↑a < bill z x) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ y : S.X (powReg A n),
      ↑(n*a - C * √n * dist y (powPt x n) : ℝ) ≤ bill (powRef z n) y := by
  have : ↑(a + adj z x : ℝ) < S.h x := by
    apply (WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := -adj z x))).mp
    rw [← WithTop.coe_add, add_neg_cancel_right]
    exact ha
  obtain ⟨C, hC⟩ := hr x _ this
  obtain ⟨K, hK⟩ := adj_robust hz
  refine ⟨C + K, fun n y => le_trans ?_ (add_le_add (hC n y) le_rfl)⟩
  specialize hK n y (powPt x n)
  rw [adj_pow hz] at hK
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [hK]

/-! ## Keeping track of lattices when padding -/

def PadRef (p : Pad A B) (z : S.Ref A) (w : S.Ref B) : Prop :=
  ∃ r : S.Ref p.rest, S.Valid r ∧ w = (fun v => p.via ▷ᵍ (z v ⊗ᵍ r v))

lemma PadRef.flow {p : Pad A B} (h : PadRef p z w) (hz : S.Valid z) (x : S.X A) :
    bill w (p.flow x) = bill z x := by
  obtain ⟨r, hr, hw⟩ := h
  rw [Pad.flow, hw, bill_act p.via (z ⋆ r), bill_ten hz hr, bill_zero, add_zero]

lemma PadRef.par {p : Pad A C} {q : Pad B D} {r s}
    (hp : PadRef p z r) (hq : PadRef q w s) :
    PadRef (p.par q) (z ⋆ w) (r ⋆ s) := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  refine ⟨r ⋆ s, hr.ten hs, ?_⟩
  funext v
  simp only [Pad.par, tenRef, act_seq, act_shuffle, act_par]

lemma PadRef.trans {p : Pad A B} {q : Pad B C} {r}
    (hp : PadRef p z w) (hq : PadRef q w r) :
    PadRef (p.trans q) z r := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  refine ⟨r ⋆ s, hr.ten hs, ?_⟩
  funext v
  simp only [Pad.trans, tenRef, act_seq, inv_assoc_act, act_par, act_id]

lemma padRef_needle (hz : S.Valid z) {n : ℕ} (i : Fin n) :
    PadRef (needle A i) z (powRef z n) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases <;> rw [needle]
    · exact ⟨_, hz.powRef n, funext fun v => ((S.Y v).act_id _).symm⟩
    · simp only [Fin.cases_succ]
      exact (ih _).trans ⟨_, hz, funext fun v => ((S.Y v).act_swap _ _).symm⟩

/-! ## Comparison at the array average -/

variable {x : S.X A} {y : S.X B}

lemma bill_average (hz : S.Valid z) (hw : S.Valid w) (b : Bool)
    (n : ℕ) [NeZero n] {a : ℝ} (he : ↑a = bill (z ⋆ w) (event b x y)) :
    bill (powRef (z ⋆ w) n) ((powRecode S.F n).zip A B ▷ᵍ average x y b n) ≤
      ↑(n * a : ℝ) := by
  let r := powRef z n ⋆ powRef w n
  have er : powRef (z ⋆ w) n = (fun v => (powRecode S.F n).zip A B ▷ᵍ r v) :=
    funext fun _ => powPt_ten ..
  have cr : BTCost (bill r) := bill_cost ((hz.powRef n).ten (hw.powRef n))
  rw [er, bill_act, average, dil_bar]
  apply le_trans (bar_jensen cr.lsc cr.convex (b := fun _ => n * a) _)
  · simp

  · intro i
    have ph := (padRef_needle hz i.1).par (padRef_needle hw i.2)
    rw [cr.homog (by positivity), pin, pin, event_flow,
      ph.flow (hz.ten hw), ← he, WithTop.coe_mul]

-- cf. HeckeWeil.G.GridHeight height_lower
lemma bill_fit (hr : Robust S) (hz : S.Valid z) (hw : S.Valid w)
    (hx : IsInd x) (hy : IsInd y) (b : Bool) :
    bill (z ⋆ w) (fit b x y) ≤ bill (z ⋆ w) (event b x y) := by
  by_contra! h
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  obtain ⟨u, hau, hu⟩ := exists_between h
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hu)
  rw [← ha, WithTop.coe_lt_coe] at hau
  obtain ⟨C, hC⟩ := bill_robust hr (hz.ten hw) _ _ hu
  let d := Real.sqrt ((len x - (len x) ^ 2) * (len y - (len y) ^ 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (C * d / (c - a)) 0)
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hau)] at hm
  have hm' : 0 < m := by exact_mod_cast hm.2
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  specialize hC (m ^ 2) ((powRecode S.F _).zip A B ▷ᵍ average x y b (m ^ 2))
  rw [avg_error hx hy] at hC

  have hle := WithTop.coe_le_coe.mp (hC.trans (bill_average hz hw _ _ ha))
  rw [Nat.cast_pow, Real.sqrt_sq hm.2.le] at hle
  change _ - C * m * d ≤ _ at hle
  linarith only [hle, mul_lt_mul_of_pos_left hm.1 hm.2]

lemma event_cost (hr : Robust S) (hz : S.Valid z) (hw : S.Valid w)
    (ix : IsInd x) (iy : IsInd y) (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) (b : Bool) :
    S.val (z ⋆ w) (event b x y) ≤
      len (event b x y) * (S.vol z + S.vol w) +
        rateAt b (len y) * (S.val z x - len x * S.vol z) +
        rateAt b (len x) * (S.val w y - len y * S.vol w) := by
  have hf : S.h (event b x y) ≠ ⊤ := by
    obtain ⟨h1, h2⟩ := S.h_grid_finite hx hy
    cases b
    · exact h1
    · exact h2
  have h := bill_fit hr hz hw ix iy b
  rw [fit, bill_shift (hz.ten hw), bill_ten hz hw,
    (bill_cost hz).homog (rate_nonneg iy _), (bill_cost hw).homog (rate_nonneg ix _),
    bill_eq z hx, bill_eq w hy, bill_eq _ hf, S.vol_ten hz hw,
    ← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  linarith only [h]

public theorem gridTheory : GridTheory where
  val_grid := by
    intro P ν S A B hr z w hz hw x y ix iy hx hy d X Y
    have za : S.h (0 : S.X A) ≠ ⊤ := by rw [S.h_zero]; simp
    have zb : S.h (0 : S.X B) ≠ ⊤ := by rw [S.h_zero]; simp
    have lm : len (X ⊓ Y) = len x * len y := len_rect ix iy
    have lj : len (X ⊔ Y) = len x + len y - len x * len y := by
      rw [← lm, eq_sub_iff_add_eq, add_comm, len_val]
      simp [X, Y]
    let r := S.val z x * len y + len x * S.val w y
    have m : d (X ⊓ Y) ≤ r := by
      apply (event_cost hr hz hw ix iy hx hy false).trans
      rw [len_rect ix iy]
      simp only [r, rateAt, Bool.false_eq_true, ↓reduceIte]
      exact le_of_eq (by ring)
    have j : d (X ⊔ Y) ≤ d X + d Y - r := by
      apply (event_cost hr hz hw ix iy hx hy true).trans
      dsimp only [d, X, Y]
      rw [show event true x y = X ⊔ Y from rfl, lj, S.val_ten hz hw hx zb,
        S.val_ten hz hw za hy]
      simp only [r, rateAt, ↓reduceIte, val_at_zero, len_zero]
      exact le_of_eq (by ring)
    have t : d X + d Y ≤ d (X ⊓ Y) + d (X ⊔ Y) := by
      apply S.val_supermod (hz.ten hw) <;> simp [X, Y, h_ten, hx, hy, za, zb]
    constructor
    · change _ = r
      linarith only [m, j, t]
    · linarith only [m, j, t]

end OAI.NumberTheory.HeckeWeil.G.Stage
