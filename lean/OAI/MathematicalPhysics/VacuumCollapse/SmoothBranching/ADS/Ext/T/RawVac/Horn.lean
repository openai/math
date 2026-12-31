module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Solo

/-!
# Instruments: frames and frequencies

Physical derivative system in units of one hard period. Boosted systems
on the pure sectors. For nonlinear estimates it will be convenient to
clip away an expensive derivative in the boosted system, so the derivative
bounds hold unrestrictedly. The clip is invisible on the sector itself.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Horn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Scale Tempo

open ZoomCalc
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci

/-! ## Frequencies -/

lemma two {P : Fin 2 → Prop} (i) (a : P i) (b : P i.rev) (j : Fin 2) : P j := by
  fin_cases i <;> fin_cases j <;> first | exact a | exact b

@[elab_as_elim]
lemma split {P : Ix → Prop} (j) (v : ∀ i, P (vx i)) (m : ∀ a, P (mer a)) : P j := by
  fin_cases j
  · exact v 1
  · exact v 0
  · exact m 0
  · exact m 1

lemma sum_two {A : Type} [AddCommMonoid A] (i : Fin 2) (f : Fin 2 → A) :
    ∑ j, f j = f i + f i.rev := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm ..

variable [Request] [Design] [Block]

/-- Physical unit for D. -/
def period : K := hZ*rZ*τZ^3

abbrev periodVal := hVal + rVal + 3*τVal

@[tune_rule] lemma exact_period : ExactPrice periodVal period := by
  unfold period; tune_exact []; tune_time

@[tune_rule] lemma price_period : Price periodVal period := exact_period.price

/-- Proper detuning scale. -/
structure On (δ : KV 2) : Prop where
  size : Price 0 δ

variable [Radii.Spec] [Ridge]

def carrier (j : Center) (i : Fin 2) := τZ^3 * Round.kAct j i

def rate (j : Center) (δ : KV 2) (i : Fin 2) : KV 2 :=
  fun a => carrier j a * if i=a then (1+hZ^2 * δ a) else -(hZ^2 * δ a)

/-- Imaginary frequency in direction v. -/
def hz (j : Center) (δ : KV 2) (i : Fin 2) (k : Note) :=
  KC.I * KC.ofK (castFreq k ⬝ᵥ rate j δ i)

def z [Arts] (j : Center) (δ : KV 2) (i : Fin 2) (k : Note) := R.c (hz j δ i k)
def ζ [Arts] (j : Center) (δ : KV 2) (i : Fin 2) (k : Note) := R.c (hz j δ i k)⁻¹

def zeroHz (j : Center) (i : Fin 2) (k : Note) :=
  KC.I * KC.ofK (k i * carrier j i)

def count (j : Center) (i : Fin 2) (m : ℕ+) : K := (m : ℕ) * carrier j i

lemma zeroHz_solo (j i m) :
    zeroHz j i (solo i m) = KC.I * KC.ofK (count j i m) := by
  simp [zeroHz,solo,count]

lemma rate_self (j δ i) :
    rate j δ i i = carrier j i * (1+hZ^2 * δ i) := by simp [rate]

lemma rate_opp (j δ i) :
    rate j δ i i.rev = carrier j i.rev * -(hZ^2 * δ i.rev) := by
  simp [rate,show i ≠ i.rev by fin_cases i <;> decide]

@[tune_rule] lemma flag_hz (j δ i k) : Flag true (hz j δ i k) := by
  unfold hz; tune_play []

@[tune_rule] lemma arc_rate [ArcTheory] {δ} (a : Arc δ) (j i) :
    Arc (fun t => rate j (δ t) i) := by unfold rate; tune_play [a]

@[tune_rule] lemma arc_hz [ArcTheory] {δ} (a : Arc δ) (j i k) :
    Arc (fun t => hz j (δ t) i k) := by unfold hz dotProduct; tune_play [a]

section
variable [Ridge.Valid]

@[tune_rule] lemma exact_carrier (j i) : ExactPrice 0 (carrier j i) := by
  unfold carrier; tune_exact []; tune_time

@[tune_rule] lemma price_carrier (j i) : Price 0 (carrier j i) :=
  (exact_carrier j i).price

@[tune_rule] lemma exact_count (j i m) : ExactPrice 0 (count j i m) := by
  unfold count; tune_exact []; tune_time

@[tune_rule] lemma price_count (j i m) : Price 0 (count j i m) :=
  (exact_count j i m).price

@[tune_rule] lemma price_zeroHz (j i k) : Price 0 (zeroHz j i k) := by
  unfold zeroHz; tune_price []; tune_time

namespace On
variable {δ} (g : On δ)
include g

@[tune_rule] lemma rate_size (j i) : Price 0 (rate j δ i) := by
  unfold rate; tune_price [g.size]; tune_time

lemma vary (j i k) :
    Price (2*hVal) (hz j δ i k - zeroHz j i k) := by
  unfold hz zeroHz dotProduct
  rw [← mul_sub, ← KC.ofK_sub, sum_two i, rate_self, rate_opp]
  simp only [show ∀ l, castFreq k l = (k l : K) from fun _ => rfl]
  rw [add_sub_right_comm, ← mul_sub, mul_add (carrier j i), mul_one, add_sub_cancel_left]
  tune_price [g.size]; tune_time

@[tune_rule] lemma hz_size (j i k) : Price 0 (hz j δ i k) := by
  simpa only [sub_add_cancel] using ((g.vary j i k).mono (by tune_time)).add (price_zeroHz j i k)

@[tune_rule] lemma hz_exact (j) {i k} (h : k i ≠ 0) :
    ExactPrice 0 (hz j δ i k) := by
  have hp : ExactPrice 0 (k i : K) := by
    simpa using ExactPrice.real (show (k i : ℝ) ≠ 0 by exact_mod_cast h)

  have s : ExactPrice 0 (zeroHz j i k) := by
    unfold zeroHz; tune_exact [hp]; tune_time
  simpa using s.sub ((g.vary j i k).sub_symm.high (by tune_time))

end On
end

variable [Arts]

@[tune_rule] lemma chord_z (j δ i k) : Chord 0 (z j δ i k) := by unfold z; tune_play []
@[tune_rule] lemma chord_ζ (j δ i k) : Chord 0 (ζ j δ i k) := by unfold ζ; tune_play []
@[tune_rule] lemma echo_z (v j δ i k) : Echo v true (z j δ i k) := by unfold z; tune_play []
@[tune_rule] lemma echo_ζ (v j δ i k) : Echo v true (ζ j δ i k) := by
  unfold ζ
  tune_play []
  have h := flag_hz j δ i k
  simp [Flag] at h ⊢
  rw [← inv_neg, ← h]

@[tune_rule] lemma arc_z [ArcTheory] {δ} (a : Arc δ) (j i k) :
    Arc (fun t => z j (δ t) i k) := by unfold z; tune_play [a]

@[tune_rule] lemma arc_ζ [ArcTheory] [Ridge.Valid] {δ} (a : Arc δ)
    (g : ∀ t ∈ delta, On (δ t)) (j) {i k} (h : k i ≠ 0) :
    Arc (fun t => ζ j (δ t) i k) := by unfold ζ; tune_play [a,g,h]; assumption

namespace On
variable [Ridge.Valid] {δ} (g : On δ)
include g
@[tune_rule] lemma price_z (j i k) : Price 0 (z j δ i k) := by
  unfold z; tune_price [g]; tune_time
@[tune_rule] lemma price_ζ (j) {i k} (h : k i ≠ 0) : Price 0 (ζ j δ i k) := by
  unfold ζ; tune_price [g,h]; tune_time
lemma cancel (j) {i k} (h : k i ≠ 0) : z j δ i k * ζ j δ i k = 1 := by
  rw [z, ζ, ← map_mul, mul_inv_cancel₀ (g.hz_exact j h).ne_zero, map_one]
end On

/-! ## Derivative systems -/

section
omit [Arts]

def lowRate (j : Center) (δ : KV 2) (i : Fin 2) : KV 2 :=
  - (carrier j i * δ i) • tip i

@[tune_rule] lemma On.low_size [Ridge.Valid] {δ} (g : On δ) (j i) :
    Price 0 (lowRate j δ i) := by unfold lowRate; tune_price [g.size]; tune_time

def merDir (t : K) (a : Fin 2) : KV 2 × KV 2 := t • (tip a,0)

def step (j : Center) (δ : KV 2) :=
  frame 0 (beat (rate j δ 1)) (beat (rate j δ 0)) (merDir (hZ*τZ^3))

def deep (j : Center) (δ : KV 2) (i : Fin 2) :=
  frame i (beat (lowRate j δ i)) (beat (rate j δ i)) (merDir (τZ^3))

lemma step_v (j δ i) : step j δ (vx i) = beat (rate j δ i) := by fin_cases i <;> rfl
lemma step_m (j δ a) : step j δ (mer a) = merDir (hZ*τZ^3) a := frame_m ..

lemma deep_v (j δ i) : deep j δ i (vx i) = beat (rate j δ i) := frame_v ..
lemma deep_u (j δ i) : deep j δ i (ux i) = beat (lowRate j δ i) := frame_u ..
lemma deep_m (j δ i a) : deep j δ i (mer a) = merDir (τZ^3) a := frame_m ..

end

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]

section
omit [Ridge]

def kit (L : Ix → KV 2 × KV 2) : Kit where
  der a := (stroke (L a)).restrictScalars ℚ
  commute _ _ _ := stroke_comm ..

lemma kit_eq (L a x) : kit L a x = stroke (L a) x := rfl

private lemma sound_kit {L}
    (p : ∀ {q x}, Price q x → ∀ a, Price q (stroke (L a) x))
    (e : ∀ {v b x}, Echo v b x → ∀ a, Echo v (stripe v a ^^ b) (stroke (L a) x)) :
    Sound (kit L) where
  price i h := p h i
  chord _ h := h.stroke _
  thin _ h := h.stroke _
  const _ _ := stroke_c ..
  echo i h := by rw [Bool.xor_comm]; exact e h i

lemma stroke_mer (t a x) :
    stroke (merDir t a) x = r t * dz a x := stroke_smul ..

private lemma echo_mer {v b x} (h : Echo v b x) (t a) :
    Echo v (stripe v (mer a) ^^ b) (stroke (merDir t a) x) := by
  rw [stroke_mer]; tune_play [h]
end

def main (j : Center) (δ : KV 2) := kit (step j δ)
def peak (j : Center) (δ : KV 2) (i : Fin 2) := kit (deep j δ i)

variable {p : ℝ} {x : R}

lemma main_v {k} (h : Chord k x) (j δ i) :
    main j δ (vx i) x = z j δ i k * x := by rw [main, kit_eq, step_v, h.beat]; rfl

lemma main_v_zero (h : Chord 0 x) (j δ i) : main j δ (vx i) x = 0 := by
  rw [main, kit_eq, step_v, h.calm]

lemma main_m (j δ a x) :
    main j δ (mer a) x = r (hZ*τZ^3) * dz a x := by rw [main, kit_eq, step_m, stroke_mer]

lemma main_m_price (h : Price p x) (j δ a) :
    Price (p+hVal) (main j δ (mer a) x) := by rw [main_m]; tune_price [h]; price []

lemma main_calm (h : Chord 0 x) (g : Price p x) (j δ a) :
    Price (p+hVal+τVal) (main j δ a x) := by
  refine split a (fun i => ?_) fun b => ?_
  · rw [main_v_zero h]; exact .zero
  · rw [main_m]; tune_price [calm_dz h g b]; price []

lemma peak_v (j δ i x) : peak j δ i (vx i) x = main j δ (vx i) x := by
  rw [peak, main, kit_eq, deep_v, kit_eq, step_v]

lemma peak_m (j δ i a x) :
    peak j δ i (mer a) x = r (τZ^3) * dz a x := by rw [peak, kit_eq, deep_m, stroke_mer]

lemma peak_u {i m} (h : Chord (solo i m) x) (j δ) :
    peak j δ i (ux i) x =
      (- Screen.ii * r (count j i m * δ i)) * x := by
  rw [peak, kit_eq, deep_u, h.beat, solo_dot]
  rw [show lowRate j δ i i = -(carrier j i * δ i) by simp [lowRate,tip],
      mul_neg, ← mul_assoc, KC.ofK_neg, mul_neg, map_neg, map_mul, ← neg_mul]
  rfl

@[tune_rule] lemma moving_main {δ} (h : Arc δ) (j) : Moving (fun t => main j (δ t)) where
  arc _ g := by simp only [main,kit_eq,step,beat]; tune_play [h,g]

@[tune_rule] lemma moving_peak {δ} (h : Arc δ) (j i) : Moving (fun t => peak j (δ t) i) where
  arc _ g := by simp only [peak,kit_eq,deep,beat,lowRate]; tune_play [h,g]

namespace On
variable [Ridge.Valid] {δ} (g : On δ)
include g

@[tune_rule] lemma sound (j) : Sound (main j δ) := by
  apply sound_kit
  · intro q x h a
    refine split a (fun i => ?_) fun b => ?_
    · rw [step_v]; simpa using price_beat h (g.rate_size j i)
    · exact (main_m_price h j δ b).mono (le_add_of_nonneg_right (by tune_time))
  · intro v b x h a
    refine split a (fun i => ?_) fun l => ?_
    · rw [step_v,stripe_v]; exact h.beat _
    · rw [step_m]; exact echo_mer h _ _

@[tune_rule] lemma peak_sound (j i) : Sound (peak j δ i) := by
  apply sound_kit
  · intro q x h a
    refine frameCases i a ?_ ?_ fun b => ?_
    · rw [deep_u]; simpa using price_beat h (g.low_size j i)
    · rw [deep_v]; simpa using price_beat h (g.rate_size j i)
    · rw [deep_m, stroke_mer]; tune_price [h]; price []
  · intro v b x h a
    refine frameCases i a ?_ ?_ fun l => ?_
    · rw [deep_u,stripe_u]; exact h.beat _
    · rw [deep_v,stripe_v]; exact h.beat _
    · rw [deep_m]; exact echo_mer h _ _

lemma tone (j) {i k} (h : k i ≠ 0) :
    Tone (main j δ) k (vx i) (z j δ i k) (ζ j δ i k) where
  price := g.price_z _ _ _
  inv_price := g.price_ζ j h
  mul := g.cancel j h
  law w := main_v w ..
  fixed := chord_z _ _ _ _
  inv_fixed := chord_ζ _ _ _ _

lemma high (j) {i k} (h : k i ≠ 0) :
    Tone (peak j δ i) k (vx i) (z j δ i k) (ζ j δ i k) where
  price := g.price_z _ _ _
  inv_price := g.price_ζ j h
  mul := g.cancel j h
  law w := by rw [peak_v, main_v w]
  fixed := chord_z _ _ _ _
  inv_fixed := chord_ζ _ _ _ _

end On

/-! ## Boost -/

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [Ridge]

section
omit [Radii.Spec] [Arts]

def weight (i : Fin 2) := frame i hZ⁻¹ hZ (fun _ => 1)

lemma weight_cancel (i a) : weight i a * weight i.rev a = 1 := by
  have h := Scale.exact_h.ne_zero
  refine frameCases i a ?_ ?_ fun b => ?_
  · simp only [weight, frame_u]; rw [← vx_rev, frame_v, inv_mul_cancel₀ h]
  · simp only [weight, frame_v]; rw [← ux_rev, frame_u, mul_inv_cancel₀ h]
  · simp [weight]

@[tune_rule] lemma weight_size (i) : Price (-hVal) (weight i) := by
  unfold weight; tune_price []; tune_time

end

def wire (i : Fin 2) (a : Ix) := r (weight i a)

lemma wire_cancel (i a) : wire i a * wire i.rev a = 1 := by
  rw [wire,wire,← map_mul,weight_cancel,map_one]

lemma wire_u (i) : wire i (ux i) = r hZ⁻¹ := by simp [wire,weight]
lemma wire_v (i) : wire i (vx i) = r hZ := by simp [wire,weight]
lemma wire_m (i a) : wire i (mer a) = 1 := by simp [wire,weight]

@[tune_rule] lemma wire_size (i a) : Price (-hVal) (wire i a) := by
  unfold wire; tune_price []; tune_time
@[tune_rule] lemma wire_chord (i a) : Chord 0 (wire i a) := by unfold wire; tune_play []
@[tune_rule] lemma wire_echo (v i a) : Echo v false (wire i a) := by unfold wire; tune_play []

def lift (i : Fin 2) : Mat →ₗ[R] Mat where
  toFun := boost (wire i)
  map_add' _ _ := Matrix.ext fun _ _ => mul_add ..
  map_smul' _ _ := Matrix.ext fun _ _ => mul_left_comm ..

/-- For curvature components: boost and additional rescaling due to
choice of derivative unit in the boosted frame. -/
def sharp (i : Fin 2) : Mat →ₗ[R] Mat :=
  (r hZ⁻¹)^2 • lift i

variable {G : Mat} {k : Note} {v : Bool}

lemma lift_apply (i G a b) : lift i G a b = wire i a * wire i b * G a b := rfl

lemma lift_cancel (i G) : lift i (lift i.rev G) = G := by
  ext1 a b
  rw [lift_apply, lift_apply, ← mul_assoc, mul_mul_mul_comm, wire_cancel, wire_cancel,
    one_mul, one_mul]

lemma pane_lift (i G) : pane (lift i G) = pane G :=
  Matrix.ext fun a b => by simp [pane_apply,lift_apply,wire_m]

lemma lift_um (i G a) : lift i G (ux i) (mer a) = r hZ⁻¹ * G (ux i) (mer a) := by
  rw [lift_apply,wire_u,wire_m,mul_one]

lemma lift_vm (i G a) : lift i G (vx i) (mer a) = r hZ * G (vx i) (mer a) := by
  rw [lift_apply,wire_v,wire_m,mul_one]

lemma lift_symm (g : G.IsSymm) (i) : (lift i G).IsSymm :=
  Matrix.ext fun a b => by rw [Matrix.transpose_apply,lift_apply,lift_apply,mul_comm (wire i b),g.apply]

lemma lift_gauge {j} (g : Gauge j G) (i) : Gauge j (lift i G) :=
  ⟨lift_symm g.symm i, fun a => by rw [lift_apply,g.row,mul_zero]⟩

lemma prod_wire (i) : ∏ a, wire i a = 1 := by
  have : r hZ⁻¹ * r hZ = 1 := by rw [← map_mul,inv_mul_cancel₀ Scale.exact_h.ne_zero,map_one]
  rw [Fin.prod_univ_four]
  fin_cases i
  · change r hZ⁻¹ * r hZ * r 1 * r 1 = 1; simpa
  · change r hZ * r hZ⁻¹ * r 1 * r 1 = 1; rw [mul_comm (r hZ)]; simpa

lemma lift_det (i G) : (lift i G).det = G.det := by
  have : lift i G = Matrix.diagonal (wire i) * G * Matrix.diagonal (wire i) :=
    Matrix.ext fun _ _ => by rw [lift_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_wire, one_mul,mul_one]

lemma lift_cj (i G) :
    lift i (G.map conj) = (lift i G).map conj :=
  Matrix.ext fun a b => by simp [lift_apply,(wire_echo false i a).real,(wire_echo false i b).real]

@[tune_rule] lemma price_lift (g : Price p G) (i) :
    Price (p-2*hVal) (lift i G) := by
  intro a b; rw [lift_apply]; tune_price [g]; price []

@[tune_rule] lemma chord_lift (g : ∀ a b, Chord k (G a b)) (i a b) :
    Chord k (lift i G a b) := by rw [lift_apply]; tune_play [g]

@[tune_rule] lemma echo_lift (g : ∀ a b, Echo v (stripe v a ^^ stripe v b) (G a b)) (i a b) :
    Echo v (stripe v a ^^ stripe v b) (lift i G a b) := by rw [lift_apply]; tune_play [g]

lemma slow_lift (g : Slow G) {i} (w : Price 0 (lift i G)) : Slow (lift i G) where
  price := w
  det := by rw [lift_det]; exact g.det
  symm := lift_symm g.symm _
  fixed := chord_lift g.fixed _

lemma price_blocks {i} (g : Gauge i G) (h : Price p (pane G))
    (m : ∀ a, Price p (G (ux i) (mer a))) (u : Price p (G (ux i) (ux i))) :
    Price p G := by
  intro a b
  refine frameCases i a (frameCases i b u ?_ m) ?_ (fun s => frameCases i b ?_ ?_ (h s))
  · rw [g.row]; exact .zero
  · rw [g.col]; exact .zero
  · rw [g.symm.apply]; exact m _
  · rw [g.col]; exact .zero

lemma return_uu (i G) : lift i.rev G (ux i) (ux i) = r hZ * r hZ * G (ux i) (ux i) := by
  rw [← vx_rev,lift_apply,wire_v]

lemma return_um (i G a) : lift i.rev G (ux i) (mer a) = r hZ * G (ux i) (mer a) := by
  rw [← vx_rev,lift_vm]

lemma price_return {i} (g : Gauge i G) (h : Price p G) :
    Price p (lift i.rev G) := by
  refine price_blocks (lift_gauge g _) (by rw [pane_lift]; exact price_pane h) (fun a => ?_) ?_
  · rw [return_um]; tune_price [h]; price []
  · rw [return_uu]; tune_price [h]; price []

lemma sharp_eq (i G) : sharp i G = r hZ⁻¹ ^ 2 • lift i G := rfl

lemma sharp_restore (i G) : r (hZ^2) • lift i.rev (sharp i G) = G := by
  have t : lift i.rev (lift i G) = G := by simpa using lift_cancel i.rev G
  rw [sharp_eq, map_smul, t, smul_smul, ← map_pow, ← map_mul, ← mul_pow,
    mul_inv_cancel₀ Scale.exact_h.ne_zero, one_pow,map_one,one_smul]

@[tune_rule] lemma price_sharp (g : Price p G) (i) :
    Price (p-4*hVal) (sharp i G) := by
  rw [sharp_eq]; tune_price [g]; price []

@[tune_rule] lemma chord_sharp (g : ∀ a b, Chord k (G a b)) (i a b) :
    Chord k (sharp i G a b) := by
  rw [sharp_eq,pow_two,Matrix.smul_apply,smul_eq_mul]; tune_play [g]

@[tune_rule] lemma echo_sharp (g : ∀ a b, Echo v (stripe v a ^^ stripe v b) (G a b)) (i a b) :
    Echo v (stripe v a ^^ stripe v b) (sharp i G a b) := by
  rw [sharp_eq,pow_two,Matrix.smul_apply,smul_eq_mul]; tune_play [g]

inductive Row (i : Fin 2) : Ix → Ix → Prop
  | v (a) : Row i (vx i) a
  | m (s t) : Row i (mer s) (mer t)

lemma Row.cost {i a b} (u : Row i a b) (h : Price p (G a b)) :
    Price (p-2*hVal) (sharp i G a b) := by
  rw [sharp_eq,Matrix.smul_apply,lift_apply]
  cases u with
  | v => rw [wire_v]; tune_price [h]; price []
  | m => rw [wire_m,wire_m]; tune_price [h]; price []

end

section
omit [ElemTheory] [Ridge]
omit [IntegrationTheory] [FourierTheory] in
@[tune_rule] lemma arc_lift {G} (g : Arc G) (i) :
    Arc (fun t => lift i (G t)) := by
  intro a b; simp only [lift_apply]; tune_play [g]

omit [IntegrationTheory] [FourierTheory] in
@[tune_rule] lemma arc_sharp {G} (g : Arc G) (i) :
    Arc (fun t => sharp i (G t)) := by
  simp only [sharp_eq]; tune_play [g]

omit [ArcTheory] in
lemma band_sharp (i k G) :
    band k (sharp i G) = sharp i (band k G) :=
  Matrix.ext fun a b => commute_band (L := fun X => sharp i X a b)
    (fun _ _ => by rw [map_add]; rfl) (-(4*hVal))
    (fun h => price_sharp h i a b) (fun h => chord_sharp h i a b) k G

lemma sharp_bound {D : Kit} {G H : Mat} (s : Sound D) (g : Slow G) {i k a b}
    (pieces : ∀ l m, l+m=k →
      Price p (sharp i (nix D G⁻¹ G (band l H) (band m H)) a b)) :
    Price p (sharp i (band k (nix D G⁻¹ G H H)) a b) := by
  rw [← band_sharp]
  refine convolution (B := fun X Y => sharp i (nix D G⁻¹ G X Y) a b) ?_ ?_ (-(4*hVal)) ?_ ?_ pieces
  · intro X Y Z; rw [nix_add_left,map_add]; rfl
  · intro X Y Z; rw [nix_add_right,map_add]; rfl
  · intro r t X Y hx hy; exact price_sharp (price_nix s g.inv g.price hx hy) i a b
  · exact fun hx hy => chord_sharp (chord_nix s g.fixed_inv g.fixed hx hy) i a b
end

/-! ## Comparing linearized curvature in the two frames -/

private def loud (j : Center) (δ : KV 2) (i : Fin 2) :=
  kit (fun a => (hZ⁻¹ * weight i a) • step j δ a)

private lemma diag (j δ i) :
    Ricci.Diag (main j δ) (loud j δ i) (wire i) (wire i.rev) (r hZ⁻¹) where
  bc := wire_cancel i
  db _ _ := stroke_r ..
  dc _ _ := stroke_r ..
  dr _ := stroke_r ..
  deriv _ _ := by rw [wire, ← map_mul]; exact stroke_smul ..

private lemma lift_inv (j : Center) (δ : KV 2) (i) {G : Mat} (g : Slow G) :
    (lift i G)⁻¹ = boost (wire i.rev) G⁻¹ :=
  Matrix.inv_eq_right_inv (boost_mul (diag j δ i) _ _ g.metric.mul_inv)

omit [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [Arts] in
private lemma clip_id {i : Fin 2} {k : Note} (h : k i.rev = 0) (j δ) :
    castFreq k ⬝ᵥ lowRate j δ i =
      hZ⁻¹ * hZ⁻¹ * (castFreq k ⬝ᵥ rate j δ i.rev) := by
  have p : rate j δ i.rev i = carrier j i * -(hZ^2 * δ i) := by simpa using rate_opp j δ i.rev
  simp only [dotProduct, sum_two i, p, show castFreq k i.rev = 0 by change (k _ : K) = 0; simp [h],
    zero_mul, add_zero, lowRate, Pi.smul_apply, tip, Pi.single_eq_same, smul_eq_mul, mul_one]
  have n := Scale.exact_h.ne_zero
  field_simp

private lemma clip {i : Fin 2} {k : Note} (h : k i.rev = 0) (j δ) :
    Clipped (peak j δ i) (loud j δ i) k := by
  intro x t a
  rw [(diag j δ i).deriv]
  refine frameCases i a ?_ ?_ (fun b => ?_)
  · conv_rhs => rhs; rw [← vx_rev, main_v t]
    rw [peak,kit_eq,deep_u,t.beat,wire_u,z,hz,clip_id h]
    rw [← mul_assoc, KC.ofK_mul, mul_left_comm KC.I, map_mul, ← map_mul r]; rfl
  · rw [peak_v,wire_v,← map_mul,inv_mul_cancel₀ Scale.exact_h.ne_zero,map_one,one_mul]
  · rw [peak_m,main_m,wire_m,mul_one,← mul_assoc,← map_mul,
      ← mul_assoc,inv_mul_cancel₀ Scale.exact_h.ne_zero,one_mul]

namespace On
variable [Ridge.Valid] {δ} (g : On δ)
variable {G H X : Mat} {i : Fin 2} {k l : Note}
include g

lemma key (bg : Slow G) (s : Slow (lift i G))
    (hk : k i.rev = 0) (h : ∀ a b, Chord k (H a b)) (j) :
    sharp i (key (main j δ) G⁻¹ G H) =
      key (peak j δ i) (lift i G)⁻¹ (lift i G) (lift i H) := by
  rw [(clip hk j δ).key_eq (clip rfl _ _) (g.peak_sound ..) s (chord_lift h _),
      lift_inv j δ i bg]
  exact (key_boost (diag j δ i) G⁻¹ G H).symm

lemma nix (bg : Slow G) (s : Slow (lift i G))
    (hk : k i.rev = 0) (hl : l i.rev = 0)
    (h : ∀ a b, Chord k (H a b)) (x : ∀ a b, Chord l (X a b)) (j) :
    sharp i (nix (main j δ) G⁻¹ G H X) =
      nix (peak j δ i) (lift i G)⁻¹ (lift i G) (lift i H) (lift i X) := by
  have e : (k+l) i.rev = 0 := by simp [hk,hl]
  rw [(clip e j δ).nix_eq (clip hk _ _) (clip hl _ _) (clip rfl _ _)
      (g.peak_sound ..) s (chord_lift h _) (chord_lift x _),
      lift_inv j δ i bg]
  exact (nix_boost (diag j δ i) G⁻¹ G H X).symm

end On

/-! ## Plane-wave approximation -/

section
omit [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]

def slur (j : Center) (i : Fin 2) (a : Fin 2) :=
  r hZ * tiltField j i a

def ray (j : Center) (i : Fin 2) := Plane.phase i (slur j i)

def snap (j : Center) (i : Fin 2) := Screen.ii * r (carrier j i)

lemma ray_v (j i) : ray j i (vx i) = 1 := frame_v ..
lemma ray_m (j i a) : ray j i (mer a) = slur j i a := frame_m ..

@[tune_rule] lemma chord_slur (j i a) : Chord 0 (slur j i a) := by unfold slur; tune_play []

@[tune_rule] lemma chord_ray (j i a) : Chord 0 (ray j i a) :=
  Plane.chord_phase i (chord_slur j i) a

@[tune_rule] lemma chord_snap (j i) : Chord 0 (snap j i) := by
  unfold snap Screen.ii; tune_play []

@[tune_rule] lemma echo_slur (v j i a) : Echo v (v ^^ tint v a) (slur j i a) := by
  unfold slur; tune_play []

@[tune_rule] lemma echo_ray (v j i a) : Echo v (v ^^ stripe v a) (ray j i a) :=
  Plane.echo_phase i (echo_slur v j i) a

@[tune_rule] lemma echo_snap (v j i) : Echo v true (snap j i) := by
  unfold snap Screen.ii; tune_play []

variable [Ridge.Valid]

@[tune_rule] lemma price_slur (j i) : Price hVal (slur j i) := by
  unfold slur; tune_price []; tune_time

lemma slur_size (j i) : Price 0 (slur j i) := (price_slur j i).mono (by tune_time)

@[tune_rule] lemma price_ray (j i) : Price 0 (ray j i) :=
  Plane.price_phase i (slur_size j i)

@[tune_rule 1100] lemma ray_u_price (j i) : Price (2*hVal) (ray j i (ux i)) := by
  rw [ray,Plane.phase,frame_u]
  tune_price []; tune_time

@[tune_rule] lemma price_snap (j i) : Price 0 (snap j i) := by
  unfold snap Screen.ii; tune_price []; tune_time

lemma On.z_diff {δ} (g : On δ) (j i m) :
    Price (2*hVal) (z j δ i (solo i m) - Screen.ii * r (count j i m)) := by
  have e := g.vary j i (solo i m)
  rw [zeroHz_solo] at e
  change Price _ (R.c _ - R.c _ * R.c _)
  rw [← map_mul,← map_sub]; exact price_c e

lemma On.snap_diff {δ} (g : On δ) (j i) :
    Price (2*hVal) (z j δ i (solo i 1) - snap j i) := by
  simpa [snap,count] using g.z_diff j i 1

private lemma slur_eq (j i a) :
    snap j i * tiltField j i a =
      r (τZ^3) * (R.c (KC.I * KC.ofK (Round.wind i)) * rim a) := by
  rw [snap,tiltField,← mul_assoc,← mul_assoc]
  rw [mul_assoc Screen.ii, ← map_mul, carrier,mul_assoc (τZ^3),
    mul_div_cancel₀ _ (Round.kAct_exact j i).ne_zero,map_mul r,map_mul R.c]
  rw [mul_left_comm Screen.ii]
  rfl
end

variable [Ridge.Valid]

lemma drift {i} (h : Chord (solo i 1) x) (w : Price p x) (j δ a) :
    Price (p+τVal) (peak j δ i (mer a) x - snap j i * tiltField j i a * x) := by
  rw [peak_m,slur_eq,mul_assoc (r _) _ x,← mul_sub]
  tune_price [fundamental h w a]; price []

lemma On.drift {δ} (g : On δ) {i} (h : Chord (solo i 1) x) (w : Price p x) (j a) :
    Price (p+hVal+τVal) (main j δ a x - snap j i * ray j i a * x) := by
  refine frameCases i a ?_ ?_ fun b => ?_
  · have e := g.vary j i.rev (solo i 1)
    have t : solo i 1 i.rev = 0 := by fin_cases i <;> rfl
    simp [zeroHz,t] at e
    conv in main j δ (ux i) x => rw [← vx_rev, main_v h,z]
    tune_price [w,e]; price []
  · rw [main_v h,ray_v,mul_one,← sub_mul]
    tune_price [g.snap_diff j i,w]; price []
  · have e := Horn.drift h w j δ b
    rw [peak_m] at e
    rw [main_m,map_mul,mul_assoc (r _),ray_m,slur,mul_left_comm (snap _ _),mul_assoc (r _),← mul_sub]
    tune_price [e]; price []

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Horn
