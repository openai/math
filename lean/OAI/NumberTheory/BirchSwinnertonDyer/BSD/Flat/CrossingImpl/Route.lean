module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingAPI

/-! Routing estimate at arbitrary hubs for a shifted rank decomposition
of two wires. We use false/true as the two outcomes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace CrossingImpl

open Set Filter Topology
open scoped Classical

variable [Field K]

/-- Select first for false; second for true. -/
def side {α : Sort*} (s : Bool) (x y : α) : α :=
  match s with | false => x | true => y

@[simp] theorem side_false {α : Sort*} (x y : α) : side false x y = x := rfl
@[simp] theorem side_true {α : Sort*} (x y : α) : side true x y = y := rfl

variable {I J : Type} [Finite I] [Finite J]

abbrev Plate (I J K : Type) := ((I × I) × (J × J)) → K

def identity (I J K : Type) [Zero K] [One K] : Plate I J K :=
  fun ((i,i'),(j,j')) => if i = i' ∧ j = j' then 1 else 0

@[instance_reducible] def board (I J : Type) [Finite I] [Finite J]
    (x x' y y' : P) : Box P :=
  ((Box.leg x I).prod (Box.leg x' I)).prod ((Box.leg y J).prod (Box.leg y' J))

abbrev receipt (C : Plate I J K) (x x' y y' : P) : Ten P K :=
  (board I J x x' y y').tensor C

theorem receipt_identity (x x' y y' : P) :
    receipt (identity I J K) x x' y y' = Ten.wire K x x' I * Ten.wire K y y' J := by
  refine congrArg (board I J x x' y y').tensor (funext fun ⟨⟨i,i'⟩,j,j'⟩ => ?_)
  by_cases h : i = i' <;> simp [identity,Ten.wire_val,h]

def logSize (A : Type) [Finite A] := Real.log (Nat.card A)

theorem board_move (F : TF P K) (C : Plate I J K)
    (x x' y y' a b c d : P) :
    F (receipt C x x' y y') ≤ F (receipt C a b c d) +
      ↑(logSize I * (F.dist x a + F.dist x' b) + logSize J * (F.dist y c + F.dist y' d)) := by
  -- teleport four labels
  let A : Bool × Bool → Type := fun s => side s.1 I J
  let : ∀ s, Finite (A s) := by
    rintro ⟨_|_,_⟩; exact ‹Finite I›; exact ‹Finite J›
  let f (x x' y y' : P) (s : Bool × Bool) := side s.1 (side s.2 x x') (side s.2 y y')
  let code (w : (I × I) × (J × J)) : ∀ s, A s
    | (false,t) => side t w.1.1 w.1.2
    | (true,t) => side t w.2.1 w.2.2
  have inj : Function.Injective code := fun _ _ h =>
    Prod.ext (Prod.ext (congrFun h (false,false)) (congrFun h (false,true)))
      (Prod.ext (congrFun h (true,false)) (congrFun h (true,true)))
  have morph (x x' y y') : (board I J x x' y y').fmt.Morph
      (Format.legs (f x x' y y')) code := by
    rintro _ _ _ ⟨⟨h1,h2⟩,h3,h4⟩ ⟨_|_,_|_⟩
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  apply (F.teleport code inj (morph a b c d) (morph x x' y y') C).trans_eq
  refine congrArg (_ + ·) (congrArg _ ?_)
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,f,A,side_false,side_true,logSize]
  rw [F.dist_comm x a,F.dist_comm x' b,F.dist_comm y c,F.dist_comm y' d]
  ring

private theorem integral (v : LogVal K) (n : ℤ) : v n ≤ 0 := by
  have neg : v (-1) ≤ 0 := by
    by_contra! h
    have := lt_of_lt_of_le h (le_add_of_nonneg_right h.le)
    rw [← v.map_mul] at this
    simp at this
  induction n using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [Int.cast_add,Int.cast_one]
    exact (v.map_add_le_max ..).trans (max_le ih (by simp))
  | pred _ ih =>
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg]
    exact (v.map_add_le_max ..).trans (max_le ih neg)

def half (s : Bool) {n : ℕ} (A B : I → J → Fin n → ℤ) : Plate I J K :=
  fun ((i,i'),(j,j')) =>
    ∑ k, (A i (side s j j') k : K) * B i' (side s j' j) k

theorem half_wire (F : TF P K) (s : Bool) {n : ℕ} (A B : I → J → Fin n → ℤ) (a b : P) :
    F (receipt (half s A B) a b (side s a b) (side s b a)) ≤ F (Ten.wire K a b (Fin n)) := by
  apply F.gate_le
  let w := Ten.wire K a b (Fin n)
  let r := board I J a b (side s a b) (side s b a)
  let L (z : w.I × r.I) := (A z.2.1.1 (side s z.2.2.1 z.2.2.2) z.1.1 : K)
  let R (z : w.I × r.I) := (B z.2.1.2 (side s z.2.2.2 z.2.2.1) z.1.2 : K)
  have hl : (w.fmt.prod r.fmt).Local a L := by
    intro z z' h
    dsimp only [L]
    rw [h.1.1 rfl,h.2.1.1 rfl,
      show side s z.2.2.1 z.2.2.2 = side s z'.2.2.1 z'.2.2.2 by
        cases s; exact h.2.2.1 rfl; exact h.2.2.2 rfl]
  have hr : (w.fmt.prod r.fmt).Local b R := by
    intro z z' h
    dsimp only [R]
    rw [h.1.2 rfl,h.2.1.2 rfl,
      show side s z.2.2.2 z.2.2.1 = side s z'.2.2.2 z'.2.2.1 by
        cases s; exact h.2.2.2 rfl; exact h.2.2.1 rfl]
  refine ⟨⟨fun i j => L (i,j) * R (i,j), hl.sep.mul hr.sep⟩,
    fun _ _ => F.logVal.gate.mul (integral ..) (integral ..), ?_⟩
  funext z
  change ∑ᶠ i : Fin n × Fin n, w.val i * (L (i,z) * R (i,z)) = half s A B z
  simp [w,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Ten.wire_val,L,R,half]
  rcases z with ⟨⟨i,i'⟩,j,j'⟩
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem x hx,_root_.ite_eq_left rfl]
  exact fun _ _ h => _root_.ite_eq_right (Ne.symm h)

def Routed (F : TF P K) (s : Bool) (p : ℝ) (C : Plate I J K) : Prop :=
  ∀ x x' y y' a b : P, F (receipt C x x' y y') ≤
    ↑(logSize I * (F.dist x a + F.dist x' b) +
      logSize J * (F.dist (side s y y') a + F.dist (side s y' y) b) +
      p * F.dist a b)

private theorem route_half (F : TF P K) (s : Bool) (p : ℝ)
    (A B : I → J → Fin ⌊Real.exp p⌋₊ → ℤ) :
    Routed F s p (half s A B) := by
  intro x x' y y' a b
  have hw : F (Ten.wire K a b (Fin ⌊Real.exp p⌋₊)) ≤ ↑(p * F.dist a b) := by
    cases isEmpty_or_nonempty (Fin ⌊Real.exp p⌋₊)
    · rw [(F.eq_bot_iff _).mpr (by rw [Ten.wire_nz_iff]; exact not_nonempty_iff.mpr inferInstance)]
      exact bot_le
    · rw [F.wire,mul_comm p]
      apply WithBot.coe_le_coe.mpr
      refine mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr ?_)
        (F.dist_nonneg ..)
      rw [Nat.card_fin]
      exact Nat.floor_le (by positivity)
  apply (board_move F _ _ _ _ _ a b (side s a b) (side s b a)).trans
  apply (add_le_add ((half_wire F s A B a b).trans hw) le_rfl).trans_eq
  rw [← WithBot.coe_add]
  congr 1
  cases s <;> simp only [side_false,side_true] <;> ring

theorem routed (F : TF P K) {p q : ℝ}
    (h : Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊) :
    ∃ C : Bool → Plate I J K,
      C false + C true = identity I J K ∧
      ∀ s, Routed F s (side s p q) (C s) := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨fun s => side s (half false a b) (half true c d),?_,?_⟩
  · funext z
    rcases z with ⟨⟨i,i'⟩,j,j'⟩
    simpa [half,identity] using congrArg (Int.cast : ℤ → K) (h i i' j j').symm
  · rintro (_|_) <;> exact route_half _ _ _ _ _

/-- Alphabet of rate at least r. -/
abbrev Letters (r : ℝ) := Fin ⌈Real.exp r⌉₊

instance (r : ℝ) : Nonempty (Letters r) := ⟨⟨0,Nat.ceil_pos.mpr (by positivity)⟩⟩

theorem letters_lower (r : ℝ) : r ≤ logSize (Letters r) :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)).mpr (by rw [Nat.card_fin]; exact Nat.le_ceil _)

theorem letters_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => logSize (Letters (n*r)) / n) atTop (𝓝 r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h := fun n : ℕ => r + Real.log 2/n)
    (by
      simpa using (tendsto_const_nhds (x := r)).add
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact letters_lower _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr
    rw [Nat.card_fin,Real.exp_add,Real.exp_log (by norm_num),mul_comm r]
    have := Real.one_le_exp (show 0 ≤ (n:ℝ)*r by positivity)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.exp (n*r) by positivity)]

section

variable (F : TF P K) (x x' y y' a b c d : P)

private def lhs (t u : ℝ) := t * F.dist x x' + u * F.dist y y'

private def rhs (t u p q : ℝ) :=
  max
    (t * (F.dist x a + F.dist x' b) + u * (F.dist y a + F.dist y' b) + p * F.dist a b)
    (t * (F.dist x c + F.dist x' d) + u * (F.dist y' c + F.dist y d) + q * F.dist c d)

private theorem estimate [Nonempty I] [Nonempty J] {p q : ℝ}
    (h : Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊) :
    lhs F x x' y y' (logSize I) (logSize J) ≤
      rhs F x x' y y' a b c d (logSize I) (logSize J) p q +
        F.width {x,x',y,y'} * Real.log 2 := by
  obtain ⟨C,sum,cost⟩ := routed F h
  have he : ↑(lhs F x x' y y' (logSize I) (logSize J)) =
      F (receipt (C false + C true) x x' y y') := by
    rw [sum,receipt_identity,F.mul,F.wire,F.wire]
    simp [lhs,logSize,mul_comm]
  rw [← WithBot.coe_le_coe,he,WithBot.coe_add]
  have hs : (board I J x x' y y').On {x,x',y,y'} :=
    Format.On.prod
      (.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _))
      (.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _))
  exact (F.add_le hs ..).trans (add_le_add
    (max_le ((cost false x x' y y' a b).trans (WithBot.coe_le_coe.mpr (le_max_left ..)))
      ((cost true x x' y y' c d).trans (WithBot.coe_le_coe.mpr (le_max_right ..)))) le_rfl)

private theorem limiting {t u p q : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hp : 0 < p) (hq : 0 < q) (h : 2 * (t^2 + u^2) < p^2 + q^2) :
    lhs F x x' y y' t u ≤ rhs F x x' y y' a b c d t u p q := by
  let R (n : ℕ) (t : ℝ) := logSize (Letters (n*t))
  let L := lhs F x x' y y'
  let H := rhs F x x' y y' a b c d
  let E := F.width {x,x',y,y'} * Real.log 2
  have hl : Tendsto (fun n : ℕ => L (R n t / n) (R n u / n)) atTop (𝓝 (L t u)) :=
    ((letters_tendsto ht).mul_const _).add ((letters_tendsto hu).mul_const _)
  have hr : Tendsto (fun n : ℕ => H (R n t / n) (R n u / n) p q) atTop (𝓝 (H t u p q)) := by
    apply Tendsto.max <;>
      exact (((letters_tendsto ht).mul_const _).add ((letters_tendsto hu).mul_const _)).add
        tendsto_const_nhds
  rw [← add_zero (rhs ..)]
  refine le_of_tendsto_of_tendsto hl
    (hr.add ((tendsto_const_nhds (x := E)).div_atTop tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [eventually_crosses ht hu hp hq h, eventually_gt_atTop 0] with n cross hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hn',mul_add,mul_div_cancel₀ _ hn'.ne']
  have he (u v) : n * L (u/n) (v/n) = L u v := by
    simp [L,lhs,mul_add,← mul_assoc,mul_div_cancel₀ _ hn'.ne']
  have he' (u v) : n * H (u/n) (v/n) p q = H u v (n*p) (n*q) := by
    unfold H rhs
    rw [mul_max_of_nonneg _ _ hn'.le]
    simp [mul_add,← mul_assoc,mul_div_cancel₀ _ hn'.ne']
  rw [he,he']
  exact estimate F x x' y y' a b c d (I := Letters _) (J := Letters _) cross

theorem price_crossing {t u p q : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hp : 0 < p) (hq : 0 < q) (h : 2 * (t^2 + u^2) < p^2 + q^2) :
    t * F.dist x x' + u * F.dist y y' ≤ max
      (t * (F.dist x a + F.dist x' b) + u * (F.dist y a + F.dist y' b) + p * F.dist a b)
      (t * (F.dist x c + F.dist x' d) + u * (F.dist y' c + F.dist y d) + q * F.dist c d) :=
  limiting F x x' y y' a b c d ht hu hp hq h

end

end CrossingImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
