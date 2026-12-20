module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Completion
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Defect
public import OAI.NumberTheory.HeckeWeil.AR.Call
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Finite-cost geometries of reachable valuations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP


open OAI.NumberTheory.HeckeWeil.AR Obj Set MeasureTheory Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws] {v : Value E}

namespace Reach

variable (h : Reach v)
include h

/-- The valuation as length structure on the same lattice. -/
abbrev lat (h : Reach v) (A : Rows ι) (L : Layout τ) : ShiftLat (Obj E A L) where
  len P := v P
  rate := 1
  shift := Obj.lift
  len_mono := fun _ _ => h.regular.mono
  len_val P Q := (add_comm ..).trans (h.regular.modular P Q)
  rate_nonneg := zero_le_one
  shift_zero := lift_zero
  shift_shift := lift_lift
  len_zero := h.regular.zero _ _
  len_shift P s := (h.regular.lift_eq P s).trans (by rw [one_mul])
  shift_mono s _ _ := mono_lift s
  monotone_shift := lift_mono

lemma call_eq (P Q : Obj E A L) (t) :
    letI := h.lat A L
    call P Q t = δ v P (Q.lift (-t)) := by
  let := h.lat A L
  erw [call_left, gap_eq_sup, sup_comm]
  rfl

lemma fee_eq (P Q : Obj E A L) (t) :
    letI := h.lat A L
    fee v P Q t = call P Q t + call Q P t := by
  let := h.lat A L
  erw [h.call_eq, h.call_eq, fee]

lemma fee_nonneg (P Q : Obj E A L) (t) : 0 ≤ fee v P Q t :=
  add_nonneg (h.regular.δ_nonneg ..) (h.regular.δ_nonneg ..)

lemma fee_anti (P Q : Obj E A L) : Antitone (fee v P Q) := by
  let := h.lat A L
  intro s t hs
  rw [h.fee_eq, h.fee_eq]
  exact add_le_add (antitone_call _ _ hs) (antitone_call _ _ hs)

lemma fee_triangle (P Q R : Obj E A L) (s t) :
    fee v P R (s+t) ≤ fee v P Q s + fee v Q R t := by
  let := h.lat A L
  rw [h.fee_eq, h.fee_eq, h.fee_eq]
  have a := call_triangle P Q R s t
  have b := call_triangle R Q P t s
  rw [add_comm t s] at b
  exact (add_le_add a b).trans_eq (by ac_rfl)

lemma fee_slope (P Q : Obj E A L) (s t) :
    |fee v P Q s - fee v P Q t| ≤ 2 * |s - t| := by
  let := h.lat A L
  rw [h.fee_eq, h.fee_eq, add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (call_slope ..) (call_slope ..)).trans_eq ?_)
  change 1 * _ + 1 * _ = _
  rw [one_mul, two_mul]

omit h in
lemma fee_symm (v : Value E) (P Q : Obj E A L) : fee v P Q = fee v Q P :=
  funext fun _ => add_comm ..

variable {p : Mat S A} {i : Mat B S}

lemma fee_proj (g : Proj p) (P Q : Obj E S L) (t) :
    mass A * fee v (proj g P) (proj g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← proj_lift, ← proj_lift]
  exact add_le_add (h.regular.δ_proj ..) (h.regular.δ_proj ..)

lemma fee_ker (g : Grade p i) (P Q : Obj E S L) (t) :
    mass B * fee v (Obj.ker g P) (Obj.ker g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← ker_lift, ← ker_lift]
  exact add_le_add (h.regular.δ_ker ..) (h.regular.δ_ker ..)

lemma fee_atom_le {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    fee v (atom hx) (atom hy) t ≤ fee (firstVal E) (atom hx) (atom hy) t := by
  rw [fee, fee, lift_atom, lift_atom]
  exact add_le_add (h.δ_atom ..) (h.δ_atom ..)

omit h in
lemma fee_atom_first {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    fee (firstVal E) (atom hx) (atom hy) t = E.rawCall x y t + E.rawCall y x t := by
  rw [fee, first_δ, first_δ]

/-! ## Fee integrability -/

private lemma integrable_of_le {P Q : Obj E A L} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (k : ∀ t, fee v P Q t ≤ f t) :
    IntegrableOn (fee v P Q) (Ioi 0) := by
  refine hi.mono' (h.fee_anti P Q).measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.fee_nonneg ..)]
    exact k t

lemma integrable_atom {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    IntegrableOn (fee v (atom hx) (atom hy)) (Ioi 0) :=
  h.integrable_of_le ((Env.Laws.tail hx hy).add (Env.Laws.tail hy hx))
    (fun _ => (h.fee_atom_le ..).trans_eq (fee_atom_first ..))

lemma integrable_zero (P : Obj E A L) :
    IntegrableOn (fee v P 0) (Ioi 0) := by
  refine generate (fun _ P => IntegrableOn (fee v P 0) (Ioi 0)) ?_ ?_ P
  · intro _ _ hx
    rw [← origin]
    exact h.integrable_atom ..
  · intro A B b Y hi
    have k := hi.const_mul (mass (A.sum B))
    constructor
    · rw [← proj_zero (.std b)]
      exact h.integrable_of_le (k.div_const (mass A))
        fun _ => (le_div_iff₀' (mass_pos A)).mpr (h.fee_proj ..)
    · rw [← ker_zero (.std b)]
      exact h.integrable_of_le (k.div_const (mass B))
        fun _ => (le_div_iff₀' (mass_pos B)).mpr (h.fee_ker ..)

omit h in
lemma integrable_scale {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => f (k*t)) (Ioi 0) := by
  rwa [integrableOn_Ioi_comp_mul_left_iff _ _ hk, mul_zero]

lemma integrable (P Q : Obj E A L) : IntegrableOn (fee v P Q) (Ioi 0) := by
  have hi := (h.integrable_zero P).add (h.integrable_zero Q)
  rw [fee_symm v Q] at hi
  refine h.integrable_of_le (integrable_scale hi (show (0:ℝ) < 2⁻¹ by norm_num)) fun t => ?_
  have k := h.fee_triangle P 0 Q (2⁻¹*t) (2⁻¹*t)
  rw [show 2⁻¹*t + 2⁻¹*t = t by ring] at k
  exact k

lemma call_integrable (P Q : Obj E A L) :
    letI := h.lat A L
    IntegrableOn (call P Q) (Ioi 0) := by
  let := h.lat A L
  refine (h.integrable P Q).mono' (antitone_call _ _).measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (call_nonneg ..), h.fee_eq]
    exact le_add_of_nonneg_right (call_nonneg ..)

/-! ## Associated BT spaces -/

def cloud (h : Reach v) (A : Rows ι) (L : Layout τ) :
    letI := h.lat A L
    Cloud (Obj E A L) :=
  let := h.lat A L
  (Cloud.exists_cloud h.call_integrable).some

def Space (h : Reach v) (A : Rows ι) (L : Layout τ) : Type 1 :=
  let := h.lat A L
  (h.cloud A L).space

instance : BT (h.Space A L) :=
  let := h.lat A L
  (h.cloud A L).bt

def map (h : Reach v) (P : Obj E A L) : h.Space A L :=
  let := h.lat A L
  (h.cloud A L).f P

lemma denseRange : DenseRange (h.map (A := A) (L := L)) :=
  let := h.lat A L
  (h.cloud A L).dense

lemma map_zero : h.map (0 : Obj E A L) = 0 :=
  let := h.lat A L
  (h.cloud A L).zero

lemma map_sup (P Q : Obj E A L) : h.map (P ⊔ Q) = h.map P ⊔ h.map Q :=
  let := h.lat A L
  (h.cloud A L).sup ..

lemma map_inf (P Q : Obj E A L) : h.map (P ⊓ Q) = h.map P ⊓ h.map Q :=
  let := h.lat A L
  (h.cloud A L).inf ..

lemma map_mono {P Q : Obj E A L} (e : P ≤ Q) : h.map P ≤ h.map Q := by
  rw [← inf_eq_left, ← h.map_inf, inf_eq_left.mpr e]

lemma map_lift (P : Obj E A L) (t) : h.map (P.lift t) = shift (h.map P) t :=
  let := h.lat A L
  (h.cloud A L).lift ..

lemma len_map (P : Obj E A L) : len (h.map P) = v P :=
  let := h.lat A L
  (h.cloud A L).length ..

lemma rate_one : rate (h.Space A L) = 1 := by
  let P : Obj E A L := 0
  have e := len_shift (h.map P) 1
  rw [← h.map_lift, h.len_map, h.len_map, h.regular.lift_eq, mul_one] at e
  exact add_left_cancel e.symm

lemma call_map (P Q : Obj E A L) (t) :
    call (h.map P) (h.map Q) t = δ v P (Q.lift (-t)) := by
  rw [call_left, gap_eq_sup, sup_comm, ← h.map_lift, ← h.map_sup, h.len_map, h.len_map, δ]

lemma map_eq {P Q : Obj E A L} (hle : P ≤ Q) (e : v P = v Q) : h.map P = h.map Q :=
  Tight.eq_of_len (BT.tight _) (BT.tight _) (h.map_mono hle) (by rw [h.len_map, h.len_map, e])

def d (h : Reach v) (P Q : Obj E A L) : ℝ := dist (h.map P) (h.map Q)

lemma d_nonneg (P Q : Obj E A L) : 0 ≤ h.d P Q := dist_nonneg

lemma d_sq (P Q : Obj E A L) :
    h.d P Q ^ 2 = 2 * ∫ t in Ioi 0, fee v P Q t := by
  let := h.lat A L
  simp only [h.fee_eq]
  exact (h.cloud A L).sq ..

lemma d_eq_of_fee {w : Value E} (k : Reach w)
    {P Q : Obj E A L} {S T : Obj E B M}
    (e : ∀ t, fee v P Q t = fee w S T t) :
    h.d P Q = k.d S T := by
  apply (sq_eq_sq₀ (h.d_nonneg ..) (k.d_nonneg ..)).mp
  rw [h.d_sq, k.d_sq, funext e]

lemma d_move (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    h.d (move e r P) (move e r Q) = h.d P Q :=
  h.d_eq_of_fee _ (fun t => by simp only [fee, ← move_lift, h.regular.δ_move])

lemma d_gate (g : A.Gate B) (r : L.Hom M) (P Q : Obj E A L) :
    h.d (Obj.gate g r P) (Obj.gate g r Q) = h.d P Q :=
  h.d_move ..

lemma d_iso (e : Iso A B) (P Q : Obj E A L) :
    h.d (iso e P) (iso e Q) = h.d P Q := by
  rw [← move_refl_right, ← move_refl_right, h.d_move]

lemma d_tail (P Q : Obj E A L) {y : X B M} (hy : E.Gen y) :
    h.d (ten P (atom hy)) (ten Q (atom hy)) = h.d P Q :=
  h.d_eq_of_fee _ (fun t => by rw [fee, ← lift_ten, ← lift_ten,
    h.regular.δ_tail, h.regular.δ_tail, fee])

lemma d_head {x : X A L} (hx : E.Gen x) (P Q : Obj E B M) :
    h.d (ten (atom hx) P) (ten (atom hx) Q) = h.d P Q := by
  rw [← swap_atom, ← swap_atom Q, h.d_gate, h.d_tail]

lemma d_spin (P : Obj E A L) (Q R : Obj E B M) :
    (h.spin_reach P).d Q R = h.d (ten P Q) (ten P R) :=
  d_eq_of_fee _ _ (fun _ => fee_spin ..)

lemma mass_d_sq (P Q : Obj E A L) :
    mass A * h.d P Q ^ 2 = 2 * ∫ t in Ioi 0, mass A * fee v P Q t := by
  rw [h.d_sq, integral_const_mul, mul_left_comm]

lemma mass_d_le {P Q : Obj E A L} {R S : Obj E B M}
    (k : ∀ t, mass A * fee v P Q t ≤ mass B * fee v R S t) :
    mass A * h.d P Q ^ 2 ≤ mass B * h.d R S ^ 2 := by
  rw [h.mass_d_sq, h.mass_d_sq]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((h.integrable ..).const_mul _) ((h.integrable ..).const_mul _) k)
    (by norm_num)

lemma d_proj (g : Proj p) (P Q : Obj E S L) :
    mass A * h.d (proj g P) (proj g Q) ^ 2 ≤ mass S * h.d P Q ^ 2 :=
  h.mass_d_le (h.fee_proj g P Q)

lemma d_ker (g : Grade p i) (P Q : Obj E S L) :
    mass B * h.d (Obj.ker g P) (Obj.ker g Q) ^ 2 ≤ mass S * h.d P Q ^ 2 :=
  h.mass_d_le (h.fee_ker g P Q)

lemma d_sum (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L) :
    mass (A.sum B) * h.d (sum b P Q) (sum b P' Q') ^ 2 =
      mass A * h.d P P' ^ 2 + mass B * h.d Q Q' ^ 2 := by
  rw [h.mass_d_sq, h.mass_d_sq, h.mass_d_sq, ← mul_add, ← integral_add
    ((h.integrable ..).const_mul _) ((h.integrable ..).const_mul _)]
  congr 2
  funext t
  rw [fee, ← sum_lift, ← sum_lift, mul_add, h.regular.δ_sum, h.regular.δ_sum,
    add_add_add_comm, ← mul_add, ← mul_add]
  rfl

lemma d_le_scale (P Q R S : Obj E A L) {k : ℝ} (hk : 0 ≤ k)
    (e : ∀ t, 0 ≤ t → fee v P Q (k*t) ≤ k * fee v R S t) :
    h.d P Q ≤ k * h.d R S := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (h.d_nonneg ..))
  rw [mul_pow, h.d_sq, h.d_sq, mul_left_comm (k ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases hk.eq_or_lt with k0|kpos
  · subst k
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at e ⊢
    exact setIntegral_nonpos measurableSet_Ioi
      fun _ ht => (h.fee_anti P Q (le_of_lt ht)).trans (e 0 le_rfl)
  · have d := setIntegral_mono_on (integrable_scale (h.integrable P Q) kpos)
      ((h.integrable R S).const_mul k) measurableSet_Ioi fun _ ht => e _ (le_of_lt ht)
    rw [integral_comp_mul_left_Ioi _ _ kpos, mul_zero, smul_eq_mul, inv_mul_le_iff₀ kpos,
      integral_const_mul, ← mul_assoc, ← sq] at d
    exact d

lemma d_sim (P : Obj E A L) {y : X B M} (hy : E.Gen y) {z : X Z N} (hz : E.Boost z)
    {f g : (A.prod B).Gate (A.prod B)} {k}
    (w : Simulation Z (fun a => X.push (.gate a) (X.ten y z) = X.ten y z) f g k) :
    let Y := ten P (atom hy)
    h.d Y (Y.gate g (.refl _)) ≤ k * h.d Y (Y.gate f (.refl _)) := by
  intro Y
  rw [Obj.gate, move_refl_right, Obj.gate, move_refl_right]
  exact h.d_le_scale _ _ _ _ (Nat.cast_nonneg k) (fun _ => h.fee_sim P hy hz w)

end Reach

/-! ## Final valuation -/

namespace Target

abbrev Space (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :=
  (reach_final E).Space A L

abbrev put (P : Obj E A L) : Space E A L := (reach_final E).map P

lemma swap (P : Obj E A L) (Q : Obj E B M) :
    put (gate (.swap A B) (.swap L M) (ten P Q)) = put (ten Q P) := by
  obtain ⟨R,h,k,e⟩ := P.swap_bound Q
  exact ((reach_final E).map_eq h
    (by rw [(regular_final E).gate_eq, ← e, final_ten, final_ten, add_comm])).trans
    ((reach_final E).map_eq k e).symm

lemma d_ten (P : Obj E A L) (Q Q' : Obj E B M) :
    (reach_final E).d (ten P Q) (ten P Q') = (reach_final E).d Q Q' :=
  Reach.d_eq_of_fee _ _ fun t => by
    rw [← fee_spin, fixed_final E P]

lemma ten_d (P P' : Obj E A L) (Q : Obj E B M) :
    (reach_final E).d (ten P Q) (ten P' Q) = (reach_final E).d P P' := by
  rw [← (reach_final E).d_gate (.swap A B) (.swap L M)]
  exact (congrArg₂ dist (swap ..) (swap ..)).trans (d_ten Q P P')

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
