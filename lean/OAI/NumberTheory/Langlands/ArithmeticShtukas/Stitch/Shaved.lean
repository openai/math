module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Cast
import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.RankBand

/-!
# Narrow tests transfer through a bright display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open LatticeModifications Bill UpperHalfPlane

variable {C : TriCat.{0}} (P : Price C) {r : C → ℝ} {a δ : ℝ}

lemma shaved (hr : IsCharge r) (d : 0 < δ)
    (h : ∃ V, a * P.mass V < |r V|) :
    ∃ φ ∈ Set.Icc (-1/2:ℝ) (1/2), ∃ V,
      P.Icc (φ-δ) (φ+δ) V ∧ a * P.mass V < |r V| := by
  obtain ⟨p,V,x,h⟩ : ∃ p V, P.Ioc (p-δ) (p+δ) V ∧ a * P.mass V < |r V| := by
    by_contra! bad
    obtain ⟨X,h⟩ := h
    refine h.not_ge (P.induction_centered (motive := fun V => |r V| ≤ a * P.mass V)
      d bad ?_ X)
    intro _ A Y B cut ha hb
    rw [P.mass_split cut, mul_add, hr cut.2.2]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have step : ∀ n : ℤ, P.Ioc (p-δ+n) (p+δ+n) (C.shift V n) ∧
      a * P.mass (C.shift V n) < |r (C.shift V n)| := by
    refine TriCat.shift_ind ?_ ?_
    · simpa using And.intro x h
    intro n
    have s := C.susp_shift V n
    rw [P.mass_susp s, hr.susp s, abs_neg, Int.cast_add, Int.cast_one, ← add_assoc,
      ← add_assoc (p+δ)]
    unfold Cuts.Ioc
    rw [P.high_susp s, P.low_susp s]
  obtain ⟨y,l⟩ := step (-round p)
  refine ⟨p-round p, ?_, _, ?_, l⟩
  · rcases abs_le.mp (abs_sub_round p) with ⟨lo,hi⟩
    exact ⟨by linarith,hi⟩
  · rw [Int.cast_neg] at y
    ring_nf at y ⊢
    exact ⟨fun _ z => P.high_mono y.1 z.le, y.2⟩

lemma strong {X : Cast} (h : X.Bright) : Strong (X := X.H) (Y := X.C) X.left := by
  let Q := X.C.P I
  intro f hf cap ε he
  have u : Sensor Q f := ⟨hf,1,by simpa using cap⟩
  refine ⟨ε/3, by positivity, ?_⟩
  intro z
  obtain ⟨φ,hφ,V,x,l⟩ := shaved Q hf (half_pos he) z
  have capV : |f V| ≤ Q.mass V := cap V
  have m : 0 < Q.mass V := (Q.mass_nonneg V).lt_of_ne <| by
    intro e
    rw [← e] at capV l
    linarith
  let c := (3/4) / Q.mass V
  have cm : c * Q.mass V = 3/4 := div_mul_cancel₀ _ m.ne'
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨B,b,mB,fB⟩ := h.scale _ u x cp
  change Q.mass B = c * Q.mass V at mB
  rw [cm] at mB
  have win : (1-ε/3) * (3/4) < |f B| := by
    rw [fB, abs_mul, abs_of_pos cp, ← cm, mul_left_comm]
    exact mul_lt_mul_of_pos_left l cp

  let e := min (ε/4) (1/4)
  have e₁ : e ≤ ε/4 := min_le_left _ _
  have e₂ : e ≤ 1/4 := min_le_right _ _
  obtain ⟨A,a,ma,fa⟩ := h.reflect _ u b (show 0 < e from lt_min (by positivity) (by norm_num))
  change |(X.H.P I).mass A - Q.mass B| ≤ e at ma
  rw [mB, abs_le] at ma
  refine ⟨A,φ,hφ,a.widen (by linarith) (by linarith), ⟨by linarith, by linarith⟩, ?_⟩
  linarith [(abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans fa)).1]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
