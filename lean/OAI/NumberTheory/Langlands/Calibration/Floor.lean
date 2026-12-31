module

public import OAI.NumberTheory.Langlands.Calibration.ProbeOps
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-!
# Floor readings and their Euler characteristics

Recognition needs only a common weight identity on charges, not rank
identification on all arrows.
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open Price

variable {C : TriCat.{0}} {P : Price C}
  {X : C} {p b : ℝ} {w : C → ℝ}

lemma heart_induction (P : Price C) (p : ℝ) {R : C → Prop}
    (heart : ∀ ⦃X⦄, P.Ioc p (p+1) X → R X)
    (shift : ∀ ⦃X Y⦄, C.susp X Y → (R X ↔ R Y))
    (cut : ∀ ⦃a X Y Z⦄, P.IsCut a X Y Z → R X → R Z → R Y)
    (X : C) : R X := by
  apply P.induction (δ := 1) (by norm_num) _ (@cut) X
  intro x y V _ e v
  obtain ⟨n, hn⟩ : ∃ n : ℤ, p ≤ x + n ∧ x + n < p + 1 :=
    ⟨⌈p - x⌉, by linarith [Int.le_ceil (p - x)], by linarith [Int.ceil_lt_add_one (p - x)]⟩
  have s : R V ↔ R (C.shift V n) := by
    refine TriCat.shift_ind (p := fun n => R V ↔ R (C.shift V n)) (by simp) (fun k => ?_) n
    rw [shift (C.susp_shift V k)]
  apply s.mpr

  have hi := P.high_mono ((P.high_shift_int n).mpr v.1) hn.1
  have lo := P.low_mono ((P.low_shift_int n).mpr v.2) (show y + n ≤ p + 1 + 1 by linarith)
  let t := P.cut (p+1) (C.shift V n)
  refine cut t ?_ (heart ⟨t.high_B hi, t.low⟩)
  obtain ⟨U,u⟩ := C.exists_loop (P.upper (p+1) (C.shift V n))
  exact (shift u).mp (heart ⟨(P.high_susp u).mp t.high, (P.low_susp u).mp (t.low_A lo)⟩)

theorem Supported.bounded {a b : ℝ} (h : Supported P w a b) : Bounded w := by
  intro X
  obtain ⟨x,y,_,i⟩ := P.bounded_lt X
  apply (Set.finite_Icc ⌊a-y⌋ ⌈b-x⌉).subset
  intro n hn
  constructor
  · by_contra! lt
    have le : (n : ℝ) ≤ ⌊a-y⌋ := by exact_mod_cast lt.le
    exact hn (h.low (P.low_mono ((P.low_shift_int n).mpr i.2) (by linarith [Int.floor_le (a-y)])))
  · by_contra! lt
    have le : (⌈b-x⌉ : ℝ) ≤ n := by exact_mod_cast lt.le
    exact hn (h.high
      (P.high_mono ((P.high_shift_int n).mpr i.1) (by linarith [Int.le_ceil (b-x)])))

theorem floor_supported (P : Price C) (p : ℝ) : Supported P (P.r p) p (p+1) :=
  ⟨fun _ h => P.r_low h, fun _ h => P.r_ge (P.high_ge h)⟩

theorem Supported.wide (h : Supported P w p b) {a c} (l : a ≤ p) (u : b ≤ c) :
    Supported P w a c :=
  ⟨fun _ x => h.low (P.low_mono x l), fun _ x => h.high (P.high_mono x u)⟩

theorem Supported.chi_pair (h : Supported P w p (p+2)) (i : P.Ioc p (p+1) X) :
    chi w X = w X - w (C.shift X 1) := by
  unfold chi
  rw [finsum_eq_sum_of_support_subset _ (s := {0,1})]
  · simp [sub_eq_add_neg]
  · intro n hn
    rw [Function.mem_support, mul_ne_zero_iff] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (show n ≤ -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with l|l|l|l
    · have lt : (n : ℝ) ≤ -1 := by exact_mod_cast l
      exact (hn.2 (h.low (P.low_mono ((P.low_shift_int _).mpr i.2) (by linarith)))).elim
    · exact .inl l
    · exact .inr l
    · have lt : (2 : ℝ) ≤ n := by exact_mod_cast l
      exact (hn.2 (h.high (P.high_mono ((P.high_shift_int _).mpr i.1) (by linarith)))).elim

theorem Supported.chi (h : Supported P w p (p+1)) (i : P.Ioc p (p+1) X) :
    chi w X = w X := by
  rw [(h.wide le_rfl (by linarith)).chi_pair i,
    h.high ((P.high_susp (C.shift_one X)).mpr i.1), sub_zero]

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Law.Calc]
  {S : ActionA C.ac A}

theorem Probe.chi_floor (h : Probe S (P.r p)) (X : C) :
    chi (P.r p) X = turnIm p (P.Z X) := by
  refine heart_induction P p (R := fun X => chi (P.r p) X = turnIm p (P.Z X)) ?_ ?_ ?_ X
  · intro X i
    rw [(floor_supported P p).chi i]
    exact P.r_of_icc ⟨P.high_ge i.1,i.2⟩
  · intro X Y s
    rw [h.charge.susp s, P.Z_susp s, turnIm_neg, neg_inj]
  · intro _ _ _ _ t a b
    rw [h.charge t.ext, P.add t.ext, turnIm_add, a,b]

theorem Probe.via_piece (h : Probe S w) (s : Supported P w p (p+1)) (X : C) :
    w X = chi w (P.piece p (p+1) X) := by
  have low (X) : w X = w (P.upper p X) := by
    let t := P.cut p X
    apply le_antisymm
    · simpa [s.low t.low] using h.triangle t.ext
    obtain ⟨_,k⟩ := C.exists_loop (P.lower p X)
    simpa [s.low (P.low_shift k t.low (by linarith))] using h.triangle (t.ext.rot' k)
  have high (X) : w X = w (P.lower (p+1) X) := by
    let t := P.cut (p+1) X
    apply le_antisymm
    · simpa [s.high t.high] using h.triangle t.ext
    obtain ⟨_,k⟩ := C.exists_susp (P.upper (p+1) X)

    simpa [s.high (P.high_shift k t.high (by linarith))] using h.triangle (t.ext.rot k)
  rw [low, high, s.chi (P.piece_ioc ..)]
  rfl

theorem Probe.of_charge (h : Probe S w) (s : Supported P w p (p+1)) {c : ℝ}
    (e : ∀ X, turnIm p (P.Z X) = c * chi w X) :
    P.r p = c • w := by
  funext X
  change P.r p X = c * w X
  rw [Price.r, e, h.via_piece s]

end OAI.NumberTheory.Langlands.Calibration
