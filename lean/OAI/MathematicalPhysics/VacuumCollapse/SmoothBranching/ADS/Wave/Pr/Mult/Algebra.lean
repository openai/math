module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Numerator algebra for the flat tidal multiplier

Electric built from the polarized on-shell Einstein three-wave numerator.
Spin built with a symmetric extension off the static frequency slice; this
way we need just one kernel calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZMove
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

abbrev V := Fin 3 → K
abbrev W := Fin 3 → KC
abbrev Bell := Spectrum × V
def liftV (x : V) : W := fun i => x i
def bar (x : W) : W := fun i => conj (x i)

/-- Insert derivative momentum `k` in the degree-four tensor. -/
def dab (k : V) (D : Spectrum) : Spectrum2 :=
  D.1 - ∑ i, ∑ j, (k i * k j) • D.2 i j

def zipWV (D : Spectrum2) (x y : W) : KC :=
  ∑ i, ∑ j, (D i j : KC) * (x i * y j)

/-! Convention: e and c are the OUTput energy and circular polarization
(the latter conjugated), f and b the INput. Here, e=E*h and f=F*h
for actual energies E,F; unit direction difference Δ=t*h*d, midpoint n,
spatial frequency difference k (actual; only occurs with quartic tests).
We work with the numerator times `h²/t`. -/

def skew (e f : K) (d : V) (c b : W) : W :=
  ((e : KC) * (b ⬝ᵥ liftV d)) • c - ((f : KC) * (c ⬝ᵥ liftV d)) • b

def current (e f : K) (d : V) (c b : W) : W :=
  (- (e : KC) * f * (c ⬝ᵥ b)) • liftV d + ((f : KC) - e) • skew e f d c b

def deck (l : K) (d n : V) (c b : W) : W :=
  (c ⬝ᵥ b) • liftV n + (l : KC) • skew 1 1 d c b

def electric (t e f : K) (d k : V) (c b : W) (D : Spectrum) : KC :=
  let Q := dab k D
  let J := current e f d c b
  (t : KC) * (2 * zipWV Q J J +
    ((e:KC)*f) * (((f : KC) - e)^2 * (d ⬝ᵥ d : K)) * (c ⬝ᵥ b) * (zipWV Q c b + zipWV Q b c))

def pole (l e f : K) (d n : V) (c b : W) (v : V) : KC :=
  (-2 * KC.I / K.pi * (((e : KC) + f) / 2)^3) *
    (c ⬝ᵥ b) * (deck l d n c b ⬝ᵥ liftV (cross3 v d))

def amp (h t e f : K) (d n k : V) (c b : W) (D : Bell) : KC :=
  electric t e f d k c b D.1 + pole (t*h) e f d n c b D.2

/-! Elementary algebra -/
variable (h t e f : K) (d n k : V) (c b : W) (D : Bell)

theorem dab_add (A B : Spectrum) : dab k (A + B) = dab k A + dab k B := by
  simp only [dab, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

theorem zip_add (A B : Spectrum2) :
    zipWV (A+B) c b = zipWV A c b + zipWV B c b := by
  simp only [zipWV, Matrix.add_apply, KC.ofK_add, add_mul, Finset.sum_add_distrib]

theorem liftV_add : liftV (d+n) = liftV d + liftV n := by funext; simp [liftV]

theorem cross3_add (v w : V) : cross3 (v+w) d = cross3 v d + cross3 w d := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem amp_add (F : Bell) :
    amp h t e f d n k c b (D+F) = amp h t e f d n k c b D + amp h t e f d n k c b F := by
  simp only [amp, electric, pole, Prod.fst_add, Prod.snd_add, dab_add, zip_add,
    cross3_add, liftV_add, dotProduct_add]
  simp only [mul_add]
  abel

theorem dab_smul (A : Spectrum) : dab k (t • A) = t • dab k A := by
  simp only [dab, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_sub, Finset.smul_sum]
  simp_rw [smul_comm t]

theorem zip_smul (A : Spectrum2) : zipWV (t • A) c b = (t:KC) * zipWV A c b := by
  simp only [zipWV, Matrix.smul_apply, smul_eq_mul, KC.ofK_mul, mul_assoc, Finset.mul_sum]

theorem liftV_smul : liftV (t • d) = (t:KC) • liftV d := by funext; simp [liftV]

theorem cross3_smul (v : V) : cross3 (t • v) d = t • cross3 v d := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem amp_smul (w : K) :
    amp h t e f d n k c b (w • D) = (w:KC) * amp h t e f d n k c b D := by
  simp only [amp, electric, pole, Prod.smul_fst, Prod.smul_snd, dab_smul, zip_smul,
    cross3_smul, liftV_smul, dotProduct_smul, smul_eq_mul]
  simp only [mul_add]
  simp_rw [mul_left_comm _ (w:KC)]

theorem amp_zero : amp h t e f d n k c b 0 = 0 := by
  simpa using amp_smul h t e f d n k c b 0 0

variable (r s : KC)

theorem zip_both (A : Spectrum2) :
    zipWV A (r • c) (s • b) = r*s * zipWV A c b := by
  simp only [zipWV, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm r _ s, mul_left_comm _ (r * s),
    Finset.mul_sum]

theorem skew_both :
    skew e f d (r • c) (s • b) = (r*s) • skew e f d c b := by
  simp only [skew, smul_dotProduct, smul_eq_mul, smul_smul, smul_sub]
  congr 2 <;> ring

theorem dot_both : (r • c) ⬝ᵥ (s • b) = r*s * (c ⬝ᵥ b) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem current_both :
    current e f d (r • c) (s • b) = (r*s) • current e f d c b := by
  rw [current, current, dot_both, skew_both, mul_left_comm _ (r*s), smul_add, ← smul_smul,
    smul_comm _ (r*s)]

theorem deck_both :
    deck h d n (r • c) (s • b) = (r*s) • deck h d n c b := by
  rw [deck, deck, dot_both, skew_both, smul_add, ← smul_smul, smul_comm _ (r*s)]

theorem amp_both :
    amp h t e f d n k (r • c) (s • b) D = (r*s)^2 * amp h t e f d n k c b D := by
  simp only [amp, electric, current_both, zip_both, dot_both, pole, deck_both]
  rw [smul_dotProduct, smul_eq_mul, mul_comm s r, ← mul_add (r*s)]
  exact aux ..
where
  aux (t r a x g u y p q : KC) :
      t * (a * (r*r * x) + g * (r*u) * (r*y)) + p * (r*u) * (r*q) =
        r^2 * (t * (a*x + g*u*y) + p*u*q) := by ring

theorem dab_neg (A : Spectrum) : dab (-k) A = dab k A := by simp [dab]
theorem liftV_neg : liftV (-d) = -liftV d := by funext; simp [liftV]

theorem skew_swap : skew f e (-d) b c = skew e f d c b := by
  simp only [skew, liftV_neg, dotProduct_neg, mul_neg, neg_smul]
  abel

theorem current_swap : current f e (-d) b c = -current e f d c b := by
  rw [current, current, liftV_neg, dotProduct_comm, skew_swap, neg_add_rev, add_comm]
  simp only [neg_mul, mul_comm (f : KC) (e : KC), smul_neg, neg_smul, neg_neg, add_left_inj]
  rw [← neg_smul, neg_sub]

theorem deck_swap : deck h (-d) n b c = deck h d n c b := by
  rw [deck, deck, dotProduct_comm, skew_swap]

theorem zip_neg_neg (A : Spectrum2) :
    zipWV A (-c) (-b) = zipWV A c b := by simp [zipWV]

theorem cross3_neg (v : V) : cross3 v (-d) = -cross3 v d := by
  funext i; fin_cases i <;> simp [cross3] <;> abel

theorem electric_swap (A : Spectrum) :
    electric t f e (-d) (-k) b c A = electric t e f d k c b A := by
  simp only [electric, dab_neg, current_swap, zip_neg_neg, neg_dotProduct, dotProduct_neg,
    neg_neg, mul_comm (f:KC) (e:KC), sub_sq_comm (e:KC) (f:KC), dotProduct_comm b c]
  rw [add_comm (zipWV ..) (zipWV ..)]

theorem pole_swap (v : V) :
    pole h f e (-d) n b c v = -pole h e f d n c b v := by
  simp only [pole, deck_swap, cross3_neg, liftV_neg, dotProduct_neg,
    mul_neg, add_comm (f:KC) (e:KC), dotProduct_comm b c]

theorem bar_bar : bar (bar c) = c := by funext; simp [bar]
theorem bar_add : bar (c+b) = bar c + bar b := by funext; simp [bar]
theorem bar_sub : bar (c-b) = bar c - bar b := by funext; simp [bar]
theorem bar_smul : bar (r • c) = conj r • bar c := by funext; simp [bar]
theorem bar_liftV : bar (liftV d) = liftV d := by funext; simp [bar, liftV]
theorem conj_dot : conj (c ⬝ᵥ b) = bar c ⬝ᵥ bar b := by simp [dotProduct, bar]
theorem conj_zip (A : Spectrum2) : conj (zipWV A c b) = zipWV A (bar c) (bar b) := by
  simp only [zipWV, map_sum, map_mul, KC.conj_ofK, bar]

theorem bar_skew : bar (skew e f d c b) = skew e f d (bar c) (bar b) := by
  simp only [skew, bar_sub, bar_smul, map_mul, KC.conj_ofK, conj_dot, bar_liftV]

theorem bar_current : bar (current e f d c b) = current e f d (bar c) (bar b) := by
  simp only [current, neg_mul, bar_add, bar_smul, map_neg, map_mul, KC.conj_ofK, conj_dot,
    bar_liftV, map_sub, bar_skew]

theorem bar_deck : bar (deck h d n c b) = deck h d n (bar c) (bar b) := by
  simp only [deck, bar_add, bar_smul, conj_dot, bar_liftV, KC.conj_ofK, bar_skew]

theorem conj_amp : conj (amp h t e f d n k c b D) =
    amp h t f e (-d) n (-k) (bar b) (bar c) D := by
  rw [amp, amp, electric_swap, pole_swap]
  simp only [electric, pole, neg_mul, neg_div, map_add, map_mul, KC.conj_ofK, map_div₀, map_ofNat,
    conj_zip, bar_current, map_pow, map_sub, conj_dot, map_neg, KC.conj_I, mul_neg, bar_deck,
    bar_liftV, neg_neg]

theorem skew_scale :
    skew (h*e) (h*f) (t • d) c b = ((h:KC)*t) • skew e f d c b := by
  simp only [skew, liftV_smul, dotProduct_smul, smul_eq_mul, smul_sub, smul_smul]
  push_cast
  rw [mul_mul_mul_comm (h:KC) (e:KC) (t:KC), mul_mul_mul_comm (h:KC) (f:KC) (t:KC)]

theorem skew_smul :
    skew e f (t • d) c b = (t:KC) • skew e f d c b := by
  simpa using skew_scale 1 t e f d c b

theorem current_scale :
    current (h*e) (h*f) (t • d) c b = ((h:KC)^2*t) • current e f d c b := by
  simp only [current, skew_scale, liftV_smul, smul_add, smul_smul]
  push_cast
  congr 2 <;> ring

theorem deck_scale :
    deck h (t • d) n c b = deck (h*t) d n c b := by simp [deck, skew_smul, smul_smul]
theorem cross3_smul_right (v : V) : cross3 v (t • d) = t • cross3 v d := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem amp_invert : amp h t e f (-d) (-n) (-k) c b D =
    amp h t e f d n k c b D := by
  have hj : current e f (-d) c b = -current e f d c b := by
    simpa using current_scale 1 (-1) e f d c b
  have hs : skew 1 1 (-d) c b = -skew 1 1 d c b := by
    simpa using skew_smul (-1) 1 1 d c b
  have hd : deck (t*h) (-d) (-n) c b = -deck (t*h) d n c b := by
    rw [deck, deck, liftV_neg, hs, smul_neg, smul_neg, neg_add]
  simp only [amp, electric, dab_neg, hj, zip_neg_neg, dotProduct_neg, neg_dotProduct, neg_neg, pole,
    neg_mul, hd, cross3_neg, liftV_neg]

theorem electric_scale (A : Spectrum) :
    (h:KC)^2 * electric 1 e f ((t*h) • d) k c b A =
      (t:KC) * electric t (h*e) (h*f) d k c b A := by
  have hj : current e f ((t*h) • d) c b = ((t:KC)*h) • current e f d c b := by
    simpa using current_scale 1 (t*h) e f d c b
  have hk : current (h*e) (h*f) d c b = (h:KC)^2 • current e f d c b := by
    simpa using current_scale h 1 e f d c b
  simp only [electric, hj, hk, zip_both, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [← mul_sub]
  generalize (f:KC)-(e:KC) = x
  field_simp

theorem pole_scale (v : V) :
    (h:KC)^2 * pole 1 e f ((t*h) • d) n c b v =
      (t:KC) * pole (t*h) (h*e) (h*f) d n c b v := by
  simp only [pole, deck_scale, one_mul, cross3_smul_right, liftV_smul, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [← mul_add, mul_div_assoc (h:KC)]
  generalize ((e:KC) + f) / 2 = x
  ring

theorem amp_scale :
    (h:KC)^2 * amp 1 1 e f ((t*h) • d) n k c b D =
      (t:KC) * amp h t (h*e) (h*f) d n k c b D := by
  rw [amp, amp, one_mul, mul_add, electric_scale, pole_scale, ← mul_add]

/-! Rotations -/

variable (Q A : Spectrum2)

def complexM (Q : Spectrum2) : Matrix (Fin 3) (Fin 3) KC := Q.map KC.ofK

theorem complexM_mul : complexM (Q*A) = complexM Q * complexM A := by
  ext i j : 1
  simp only [complexM, map_apply, mul_apply, KC.ofK_sum, KC.ofK_mul]

theorem complexM_one : complexM 1 = 1 := by
  ext i j : 1
  by_cases h : i = j <;> simp [complexM, one_apply, h]

theorem liftV_mulVec : liftV (Q *ᵥ d) = complexM Q *ᵥ liftV d := by
  funext i
  simp only [liftV, mulVec, dotProduct, KC.ofK_sum, KC.ofK_mul, complexM, map_apply]

theorem bar_mulVec : bar (complexM Q *ᵥ c) = complexM Q *ᵥ bar c := by
  funext i
  simp only [bar, mulVec, dotProduct, complexM, map_apply, map_sum, map_mul, KC.conj_ofK]

theorem dot_mulVec (hQ : Qᵀ * Q = 1) : (Q *ᵥ d) ⬝ᵥ (Q *ᵥ k) = d ⬝ᵥ k := by
  rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]

theorem dot_complexM (hQ : Qᵀ * Q = 1) :
    (complexM Q *ᵥ c) ⬝ᵥ (complexM Q *ᵥ b) = c ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_mulVec, show (complexM Q)ᵀ = complexM Qᵀ from rfl,
    ← complexM_mul, hQ, complexM_one, vecMul_one]

theorem zipWV_dot : zipWV Q c b = c ⬝ᵥ (complexM Q *ᵥ b) := by
  simp only [zipWV, mul_left_comm, dotProduct, mulVec, complexM, map_apply, Finset.mul_sum]

theorem zip_rot (hQ : Qᵀ * Q = 1) :
    zipWV (Q * A * Qᵀ) (complexM Q *ᵥ c) (complexM Q *ᵥ b) = zipWV A c b := by
  rw [zipWV_dot, zipWV_dot, mulVec_mulVec, ← complexM_mul,
    Matrix.mul_assoc _ Qᵀ, hQ, Matrix.mul_one, complexM_mul, ← mulVec_mulVec]
  exact dot_complexM _ _ _ hQ

omit [Zoom] in
theorem sum_22 {G α β γ δ : Type} [AddCommMonoid G]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → G) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (α₁ := γ)]
  simp_rw [← Fintype.sum_prod_type' (α₁ := α), ← Fintype.sum_prod_type' (α₁ := γ)]
  rw [Finset.sum_comm]

theorem dab_observe (B : Spectrum) :
    dab k (Spectrum.observe Q B) = Qᵀ * dab (Q *ᵥ k) B * Q := by
  simp only [dab, Spectrum.observe, Finset.smul_sum, smul_smul,
    mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (Sub.sub _) ?_
  simp only [mulVec, dotProduct, Finset.sum_smul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  rw [sum_22]
  simp only [mul_comm, mul_left_comm, mul_assoc]

def whirl (Q : Spectrum2) (D : Bell) : Bell :=
  (Spectrum.observe Qᵀ D.1, Q *ᵥ D.2)

theorem amp_rot (hQ : Qᵀ * Q = 1)
    (hx : ∀ u v, cross3 (Q *ᵥ u) (Q *ᵥ v) = Q *ᵥ cross3 u v) :
    amp h t e f (Q *ᵥ d) (Q *ᵥ n) (Q *ᵥ k)
      (complexM Q *ᵥ c) (complexM Q *ᵥ b) (whirl Q D) =
    amp h t e f d n k c b D := by
  simp only [amp, electric, pole, current, deck, skew, whirl, dab_observe, mulVec_mulVec,
    transpose_transpose, hQ, one_mulVec, hx, liftV_mulVec, dot_complexM _ _ _ hQ,
    ← mulVec_add, ← mulVec_sub, ← mulVec_smul, dot_mulVec _ _ _ hQ, zip_rot _ _ _ _ hQ]

/-! Size, including gain at parallel incidence and at equal circular polarization. -/

section
variable {d n k c b D t h e f} {p q r' : ℝ}

theorem price_liftV (hd : Price p d) : Price p (liftV d) := fun i => (hd i).ofK
theorem price_bar (hc : Price p c) : Price p (bar c) := fun i => (hc i).conj

theorem price_cross (hd : Price p d) (hk : Price q k) :
    Price (p+q) (cross3 d k) := by
  have g (i j : Fin 3) := ((hd i).mul (hk j)).sub ((hd j).mul (hk i))
  intro i
  fin_cases i
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1

theorem price_zip {A : Spectrum2} (ha : Price p A) (hc : Price q c) (hb : Price r' b) :
    Price (p+(q+r')) (zipWV A c b) :=
  .sum fun i _ => .sum fun j _ => (ha i j).ofK.mul ((hc i).mul (hb j))

theorem price_dab {B : Spectrum} (hp : 0 ≤ p) (hk : Price (-p) k) (hB : Price q B) :
    Price (-p + -p + q) (dab k B) :=
  .sub (hB.1.mono (by zprice [hp])) (.sum fun i _ => .sum fun j _ =>
    ((hk i).mul (hk j)).smul (hB.2 i j))

/-- For null circles, with gain parameter w≥0. Use w=0 for the general estimate. -/
theorem price_amp {w a : ℝ}
    (hp : 0 ≤ p) (hh : Price 0 h) (ht : Price 0 t)
    (he : Price (-p) e) (hf : Price (-p) f)
    (ha : -p ≤ a) (hd : Price a d) (hn : Price 0 n) (hk : Price (-p) k)
    (hc : Price 0 c) (hb : Price 0 b) (nc : c ⬝ᵥ c = 0) (nb : b ⬝ᵥ b = 0)
    (hw : 0 ≤ w) (hb' : Price w (b-c)) (hf' : Price (w/2-p) (f-e)) (hD : Price q D) :
    Price (a + q + 2*w - 14*p) (amp h t e f d n k c b D) := by
  have hd' := price_liftV hd
  have hu : Price (2*w) (c ⬝ᵥ b) := by
    have : -(2*(c ⬝ᵥ b)) = (b-c) ⬝ᵥ (b-c) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, nc, nb, dotProduct_comm b]
      ring
    zprice [this, hb']
  have hfe : Price (w/2-p) ((f:KC) - e) := KC.ofK_sub f e ▸ hf'.ofK
  have hs : Price (w/2-p+a) (skew e f d c b) := by
    let D' := liftV d
    rw [show skew e f d c b =
      ((e:KC) * ((b-c) ⬝ᵥ D')) • c -
      (((f:KC)-e)*(c ⬝ᵥ D')) • c -
      ((f:KC)*(c ⬝ᵥ D')) • (b-c) from by
        unfold D' skew
        rw [sub_dotProduct, mul_sub, sub_mul, sub_smul, sub_smul, smul_sub]
        abel]
    unfold D'
    zprice [he, hf, hfe, hc, hb', hd', hw]
  have hj : Price (a+w-2*p) (current e f d c b) := by
    unfold current
    zprice [he, hf, hu, hd', hfe, hs, hw]
  have hm : Price (-p) (deck (t*h) d n c b) := by
    unfold deck skew
    zprice [hp, hc, hb, price_liftV hn, hh, ht, hd', ha]
  apply Price.add
  · unfold electric
    dsimp only
    have hA := price_dab hp hk hD.1
    zprice [hp, ha, he, hf, hu, hd, ht,
      price_zip hA hj hj, price_zip hA hc hb, price_zip hA hb hc]
  · unfold pole
    zprice [hp, he, hf, hu, hm, price_liftV (price_cross hD.2 hd)]

end

/-! Polynomial calculus -/

section

variable {X R : Type} [Reps X R] {S : Set X}

@[scoped zmove]
theorem move_bar :
    ∀ {c}, LiftsOn c S →
      LiftsOn (fun x => bar (c x)) S := by
  unfold bar
  zmove

@[scoped zmove]
theorem move_liftV :
    ∀ {d}, LiftsOn d S →
      LiftsOn (fun x => liftV (d x)) S := by
  unfold liftV
  zmove

@[scoped zmove]
theorem move_dab :
    ∀ {k D}, LiftsOn k S → LiftsOn D S →
      LiftsOn (fun x => dab (k x) (D x)) S := by
  unfold dab
  zmove

@[scoped zmove]
theorem move_zipWV :
    ∀ {A c b}, LiftsOn A S → LiftsOn c S → LiftsOn b S →
      LiftsOn (fun x => zipWV (A x) (c x) (b x)) S := by
  unfold zipWV
  zmove

@[scoped zmove]
theorem move_cross3 :
    ∀ {v w}, LiftsOn v S → LiftsOn w S →
      LiftsOn (fun x => cross3 (v x : V) (w x)) S := by
  unfold cross3 arr3
  zmove

@[scoped zmove]
theorem move_skew :
    ∀ {e f d c b}, LiftsOn e S → LiftsOn f S → LiftsOn d S → LiftsOn c S → LiftsOn b S →
      LiftsOn (fun x => skew (e x) (f x) (d x) (c x) (b x)) S := by
  unfold skew
  zmove

@[scoped zmove]
theorem move_current :
    ∀ {e f d c b}, LiftsOn e S → LiftsOn f S → LiftsOn d S → LiftsOn c S → LiftsOn b S →
      LiftsOn (fun x => current (e x) (f x) (d x) (c x) (b x)) S := by
  unfold current
  zmove

@[scoped zmove]
theorem move_deck :
    ∀ {l d n c b}, LiftsOn l S → LiftsOn d S → LiftsOn n S → LiftsOn c S → LiftsOn b S →
      LiftsOn (fun x => deck (l x) (d x) (n x) (c x) (b x)) S := by
  unfold deck
  zmove

@[scoped zmove]
theorem move_amp :
    ∀ {h t e f d n k c b D},
      LiftsOn h S → LiftsOn t S → LiftsOn e S → LiftsOn f S → LiftsOn d S →
      LiftsOn n S → LiftsOn k S → LiftsOn c S → LiftsOn b S → LiftsOn D S →
      LiftsOn (fun x => amp (h x) (t x) (e x) (f x) (d x) (n x) (k x) (c x) (b x) (D x)) S := by
  unfold amp electric pole
  dsimp only
  zmove

end

@[scoped zmove]
theorem arc_bar :
    ∀ {c}, Arc c →
      Arc (fun x => bar (c x)) := by
  unfold bar
  zmove

@[scoped zmove]
theorem arc_liftV :
    ∀ {d}, Arc d →
      Arc (fun x => liftV (d x)) := by
  unfold liftV
  zmove

@[scoped zmove]
theorem arc_dab :
    ∀ {k D}, Arc k → Arc D →
      Arc (fun x => dab (k x) (D x)) := by
  unfold dab
  zmove

@[scoped zmove]
theorem arc_zipWV :
    ∀ {A c b}, Arc A → Arc c → Arc b →
      Arc (fun x => zipWV (A x) (c x) (b x)) := by
  unfold zipWV
  zmove

@[scoped zmove]
theorem arc_cross3 :
    ∀ {v w}, Arc v → Arc w →
      Arc (fun x => cross3 (v x : V) (w x)) := by
  unfold cross3 arr3
  zmove

@[scoped zmove]
theorem arc_skew :
    ∀ {e f d c b}, Arc e → Arc f → Arc d → Arc c → Arc b →
      Arc (fun x => skew (e x) (f x) (d x) (c x) (b x)) := by
  unfold skew
  zmove

@[scoped zmove]
theorem arc_current :
    ∀ {e f d c b}, Arc e → Arc f → Arc d → Arc c → Arc b →
      Arc (fun x => current (e x) (f x) (d x) (c x) (b x)) := by
  unfold current
  zmove

@[scoped zmove]
theorem arc_deck :
    ∀ {l d n c b}, Arc l → Arc d → Arc n → Arc c → Arc b →
      Arc (fun x => deck (l x) (d x) (n x) (c x) (b x)) := by
  unfold deck
  zmove

@[scoped zmove]
theorem arc_amp :
    ∀ {h t e f d n k c b D},
      Arc h → Arc t → Arc e → Arc f → Arc d →
      Arc n → Arc k → Arc c → Arc b → Arc D →
      Arc (fun x => amp (h x) (t x) (e x) (f x) (d x) (n x) (k x) (c x) (b x) (D x)) := by
  unfold amp electric pole
  dsimp only
  zmove

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
