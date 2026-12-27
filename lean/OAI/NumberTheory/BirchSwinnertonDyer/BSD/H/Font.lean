module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tilt

/-!
# Basic Fontaine/Witt ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

universe u

variable (p : Nat.Primes) (A : Type u) [NormedCommRing A] [WNice A]

variable [WPrime p A]

structure FontModel where
  R : Type u
  [ring : CommRing R]
  [complete : IsAdicComplete (Ideal.span {(p : R)}) R]
  witt : R ≃+* WittVector p (Tilt p A)

opaque fontModel : FontModel p A := {
  R := WittVector p (Tilt p A)
  witt := RingEquiv.refl _
}

/-- Fontaine ring. As in H, this is the Witt ring on the tilt of
the integral unit ball. `Tilt` and `Font` are kept opaque in order to
avoid the cost of unfolding on defeq checks downstream; we provide
the `witt` isomorphism directly for use when needed.

(This setup on projection algebras and on the enlarged scalar field
`CPlus` for H is separate from any period rings used elsewhere.) -/
def Font : Type u := (fontModel p A).R

namespace Font

open WittVector

instance : CommRing (Font p A) := (fontModel p A).ring
instance : IsAdicComplete (Ideal.span {(p : Font p A)}) (Font p A) :=
  (fontModel p A).complete

variable {p A}

def witt : Font p A ≃+* WittVector p (Tilt p A) := (fontModel p A).witt

/-- `p`-typical digits, `x = ∑ p^i [x.digit i]`. -/
def digit (i : ℕ) (x : Font p A) : Tilt p A :=
  Tilt.phi (-i) ((witt x).coeff i)

def ofDigits (d : ℕ → Tilt p A) : Font p A :=
  witt.symm (WittVector.mk p fun i => Tilt.phi i (d i))

lemma coeff_witt (x : Font p A) (i : ℕ) :
    (witt x).coeff i = Tilt.phi i (x.digit i) := by
  rw [digit, ← Tilt.phi_add]; simp

@[ext] lemma ext {x y : Font p A} (h : ∀ i, x.digit i = y.digit i) : x = y := by
  apply witt.injective
  exact WittVector.ext fun i => by rw [coeff_witt, coeff_witt, h]

@[simp] lemma digit_ofDigits (d : ℕ → Tilt p A) (i : ℕ) :
    (ofDigits d).digit i = d i := by
  rw [digit, ofDigits, witt.apply_symm_apply]
  change Tilt.phi _ (Tilt.phi _ _) = _
  rw [← Tilt.phi_add]; simp

@[simp] lemma digit_zero (i : ℕ) : (0 : Font p A).digit i = 0 := by simp [digit]

def teich : Tilt p A →*₀ Font p A :=
  witt.symm.toRingHom.toMonoidWithZeroHom.comp
    { teichmuller p with map_zero' := teichmuller_zero p }

lemma witt_teich (x : Tilt p A) : witt (teich x) = teichmuller p x :=
  witt.apply_symm_apply _

def lead : Font p A →+* Tilt p A := constantCoeff.comp witt.toRingHom

lemma lead_eq_digit (x : Font p A) : lead x = x.digit 0 := by
  change (witt x).coeff 0 = _
  rw [coeff_witt, Nat.cast_zero, Tilt.phi_zero]

@[simp] lemma lead_teich (x : Tilt p A) : lead (teich x) = x := by
  change (witt _).coeff 0 = _
  rw [witt_teich]
  rfl

@[simp] lemma digit_teich_zero (x : Tilt p A) : (teich x).digit 0 = x := by
  simp [← lead_eq_digit]

@[simp] lemma digit_teich_pos (x : Tilt p A) (i : ℕ) :
    (teich x).digit (i+1) = 0 := by
  rw [digit, witt_teich, teichmuller_coeff_pos, map_zero]
  omega

lemma lead_surjective : Function.Surjective (lead : Font p A →+* _) :=
  fun x => ⟨_, lead_teich x⟩

instance : Nontrivial (Tilt p A) :=
  ⟨0, 1, fun h => by simpa using congrArg norm h⟩

instance : Nontrivial (Font p A) := lead_surjective.nontrivial

lemma pow_dvd_sub (x y : Font p A) (n : ℕ) :
    (p : Font p A)^n ∣ x-y ↔ ∀ i < n, x.digit i = y.digit i := by
  rw [← map_dvd_iff (witt (p := p) (A := A)), map_sub, map_pow, map_natCast, ← Ideal.mem_span_singleton,
    mem_span_p_pow_iff_le_coeff_eq_zero, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simp [coeff_witt]

lemma pow_dvd (x : Font p A) (n : ℕ) :
    (p : Font p A)^n ∣ x ↔ ∀ i < n, x.digit i = 0 := by
  simpa using pow_dvd_sub x 0 n

lemma lead_zero (x : Font p A) : lead x = 0 ↔ (p : Font p A) ∣ x := by
  simpa [lead_eq_digit] using (pow_dvd x 1).symm

@[simp] lemma digit_p_mul_zero (x : Font p A) : ((p : Font p A)*x).digit 0 = 0 := by
  rw [← lead_eq_digit, lead_zero]; exact dvd_mul_right _ _

@[simp] lemma digit_p_mul_succ (x : Font p A) (i : ℕ) :
    ((p : Font p A)*x).digit (i+1) = x.digit i := by
  rw [digit, map_mul, map_natCast, mul_comm, mul_charP_coeff_succ,
    ← Tilt.phi_one, ← Tilt.phi_add, digit, Nat.cast_succ]
  congr 2
  ring

lemma p_regular : IsRegular (p : Font p A) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  exact fun _ _ h => Font.ext fun i => by simpa using congrArg (digit (i+1)) h

lemma digit_add_of_disjoint (x y : Font p A) (h : ∀ i, x.digit i = 0 ∨ y.digit i = 0)
    (i : ℕ) : (x + y).digit i = x.digit i + y.digit i := by
  unfold digit
  rw [map_add, coeff_add_of_disjoint, map_add]
  simpa [coeff_witt] using h

def drop (x : Font p A) : Font p A := ofDigits fun i => x.digit (i+1)

@[simp] lemma digit_drop (x : Font p A) (i : ℕ) : x.drop.digit i = x.digit (i+1) := by
  simp [drop]

@[simp] lemma digit_cons (a : Tilt p A) (x : Font p A) (i : ℕ) :
    (teich a + (p : Font p A)*x).digit (i+1) = x.digit i := by
  rw [digit_add_of_disjoint]
  · simp
  · rintro (_|i) <;> simp

lemma cons_drop (x : Font p A) : teich (lead x) + (p : Font p A)*x.drop = x := by
  apply Font.ext
  rintro (_|i)
  · rw [digit_add_of_disjoint]
    · simp [lead_eq_digit]
    · rintro (_|i) <;> simp
  · simp

@[simp] lemma digit_teich_mul (a : Tilt p A) (x : Font p A) (i : ℕ) :
    (teich a * x).digit i = a * x.digit i := by
  induction i generalizing x with
  | zero => simp [← lead_eq_digit]
  | succ i ih =>
    nth_rw 1 [← cons_drop x]
    rw [mul_add, ← map_mul, mul_left_comm, digit_cons, ih, digit_drop]

def phi (j : ℤ) : Font p A ≃+* Font p A :=
  witt.trans ((RingEquiv.ofRingHom
    (map (Tilt.phi j).toRingHom)
    (map (Tilt.phi j).symm.toRingHom)
    (by ext; simp)
    (by ext; simp)).trans witt.symm)

@[simp] lemma digit_phi (x : Font p A) (j : ℤ) (i : ℕ) :
    (phi j x).digit i = Tilt.phi j (x.digit i) := by
  simp [digit, phi, ← Tilt.phi_add, add_comm]

@[simp] lemma lead_phi (x : Font p A) (j : ℤ) : lead (phi j x) = Tilt.phi j (lead x) := by
  simp [lead_eq_digit]

lemma phi_teich (x : Tilt p A) (j : ℤ) : phi j (teich x) = teich (Tilt.phi j x) := by
  apply Font.ext; rintro (_|i) <;> simp

lemma phi_add (i j : ℤ) (x : Font p A) :
    phi (i+j) x = phi i (phi j x) := by
  apply Font.ext; simp [Tilt.phi_add]

@[simp] lemma phi_zero (x : Font p A) : phi 0 x = x := by
  apply Font.ext; simp

lemma phi_symm (j : ℤ) : ((phi j : Font p A ≃+* _)).symm = phi (-j) := by
  apply RingEquiv.ext
  intro x
  apply (phi j).injective
  rw [RingEquiv.apply_symm_apply, ← phi_add]; simp

def ghostPlus (j : ℤ) : Font p A →+* BallRing A :=
  Tilt.eval.comp (witt.toRingHom.comp (phi j).toRingHom)

/-- Ghost (shifted untilt) `θφ^j`. -/
def ghost (j : ℤ) : Font p A →+* A :=
  (ballRing A).subtype.comp (ghostPlus j)

lemma coe_ghostPlus (x : Font p A) (j : ℤ) : (ghostPlus j x : A) = ghost j x := by rfl

lemma ghost_phi (x : Font p A) (i j : ℤ) :
    ghost i (phi j x) = ghost (i+j) x := by
  simp [ghost, ghostPlus, phi_add]

lemma norm_ghost_le (x : Font p A) (j : ℤ) : ‖ghost j x‖ ≤ 1 :=
  (ghostPlus j x).property

lemma ghost_teich (x : Tilt p A) (j : ℤ) : ghost j (teich x) = Tilt.sharp (Tilt.phi j x) := by
  rw [← coe_ghostPlus, ← Tilt.coe_sharpPlus]
  change (Tilt.eval (witt (phi j (teich x))) : A) = _
  rw [phi_teich, witt_teich, Tilt.eval_teichmuller]

lemma norm_sub_ghost_le (x : Font p A) (j : ℤ) :
    ‖ghost j x - Tilt.sharp (Tilt.phi j (lead x))‖ ≤ (p : ℝ)⁻¹ := by
  nth_rw 1 [← cons_drop x]
  rw [map_add, ghost_teich, add_sub_cancel_left, map_mul, map_natCast, WPrime.norm_mul_p]
  exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)

lemma mk_ghostPlus_neg (x : Font p A) (n : ℕ) :
    Ideal.Quotient.mk _ (ghostPlus (-n) x) = Tilt.stage n (lead x) := by
  change Ideal.Quotient.mk _ (Tilt.eval (witt (phi (-n) x))) = _
  rw [Tilt.mk_eval, coeff_witt, Nat.cast_zero, Tilt.phi_zero, digit_phi, Tilt.stage_phi_neg,
    zero_add, lead_eq_digit]

lemma ext_ghost {x y : Font p A} (h : ∀ j : ℤ, ghost j x = ghost j y) :
    x = y := by
  have hh {x y : Font p A} (h : ∀ j : ℤ, ghost j x = ghost j y) : lead x = lead y := by
    apply Tilt.ext
    intro n
    rw [← mk_ghostPlus_neg, ← mk_ghostPlus_neg,
      (Subtype.ext (h (-n)) : ghostPlus (-n) x = ghostPlus (-n) y)]
  apply Font.ext
  intro i
  induction i generalizing x y with
  | zero => simpa only [← lead_eq_digit] using hh h
  | succ i ih =>
    rw [← digit_drop, ← digit_drop]
    apply ih
    intro j
    have h' := h j
    rw [← cons_drop x, ← cons_drop y, hh h, map_add, map_add,
      add_right_inj, map_mul, map_mul, map_natCast] at h'
    exact WPrime.isUnit_p.mul_right_inj.mp h'

/-- Reduction of Witt coordinates at tilt component `k`. -/
def stage (k : ℕ) : Font p A →+* WittVector p (ModP (BallRing A) p) :=
  (map (Tilt.stage k)).comp witt.toRingHom

lemma coeff_stage_raw (x : Font p A) (k i : ℕ) :
    (stage k x).coeff i = Tilt.stage k ((witt x).coeff i) := by rfl

lemma coeff_stage (x : Font p A) (k i : ℕ) :
    (stage k x).coeff i = Tilt.stage 0 (Tilt.phi (i - (k:ℤ)) (x.digit i)) := by
  rw [coeff_stage_raw, coeff_witt, sub_eq_neg_add, Tilt.phi_add,
    Tilt.stage_phi_neg, zero_add]

lemma stage_compat (x : Font p A) (k : ℕ) :
    WittVector.frobenius (stage (k+1) x) = stage k x := by
  ext i
  rw [coeff_frobenius_charP, coeff_stage_raw, coeff_stage_raw, Tilt.stage_pow]

lemma ext_stage {x y : Font p A} (h : ∀ k, stage k x = stage k y) : x = y := by
  apply witt.injective
  apply WittVector.ext
  intro i
  apply Tilt.ext
  intro k
  rw [← coeff_stage_raw, ← coeff_stage_raw, h]

lemma stageSurj (f : ℕ → WittVector p (ModP (BallRing A) p))
    (hf : ∀ k, WittVector.frobenius (f (k+1)) = f k) :
    ∃ x : Font p A, ∀ k, stage k x = f k := by
  choose a ha using fun i => Tilt.stage_surj (fun k => (f k).coeff i)
    (fun k => by rw [← coeff_frobenius_charP, hf])
  exact ⟨witt.symm (WittVector.mk p a), fun k => WittVector.ext fun i => by
    rw [coeff_stage_raw, witt.apply_symm_apply]; exact ha i k⟩

lemma ghost_approx (x : Font p A) (j : ℤ) (n k : ℕ) (hk : (n:ℤ) = j + k) :
    Ideal.Quotient.mk _ (ghostPlus j x) = ghostComponentModPPow n (stage k x) := by
  change Ideal.Quotient.mk _ (Tilt.eval (witt (phi j x))) = _
  rw [Tilt.eval_approx]
  change ghostComponentModPPow n (stage n (phi j x)) = _
  apply congrArg
  ext i
  rw [coeff_stage, coeff_stage, digit_phi, ← Tilt.phi_add,
    show (i:ℤ) - n + j = i - k by omega]

end Font
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
