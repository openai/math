module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Amp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Packet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Polarizations and the triangular setter

Tracefree screens, and null-gauge bookkeeping for a single hard mode.
Coordinates of the hard metric: two polarizations and four constraint
variables. The latter are chosen so that the flat linearized constraint
equations are mere multiplication.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band TensorRing.Gen

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

open R
open scoped Jazz

export Soft (mer)
def ux (i : Hand) := Soft.fiber i
def vx (i : Hand) := Soft.fiber i.rev

@[elab_as_elim] lemma both {P : Fin 2 → Prop} (i : Fin 2) (left : P 0) (right : P 1) :
    P i := by fin_cases i; exact left; exact right

/-! ## Frame order (u,v,mer) -/

section Frame

variable (i : Hand) (a b : Fin 2)

lemma mer_eq : mer a = mer b ↔ a = b := by fin_cases a <;> fin_cases b <;> decide
lemma uv : ux i ≠ vx i := by fin_cases i <;> decide
lemma um : ux i ≠ mer a := by fin_cases i <;> fin_cases a <;> decide
lemma vm : vx i ≠ mer a := um i.rev a

lemma vu : vx i ≠ ux i := Ne.symm (uv i)
lemma mu : mer a ≠ ux i := Ne.symm (um i a)
lemma mv : mer a ≠ vx i := Ne.symm (vm i a)

@[simp] lemma ux_rev : ux i.rev = vx i := rfl
@[simp] lemma vx_rev : vx i.rev = ux i := by unfold vx ux; rw [Fin.rev_rev]

attribute [simp] uv um vm vu mu mv

@[simp, tune_norm] lemma stripe_u (v) : stripe v (ux i) = v := stripe_fiber ..
@[simp, tune_norm] lemma stripe_v (v) : stripe v (vx i) = v := stripe_fiber ..
@[tune_norm] lemma stripe_m (v) : stripe v (mer a) = tint v a := rfl

variable {α : Type*} (u v : α) (m : Fin 2 → α)

def frame : Ix → α :=
  @Fin.addCases 2 2 (fun _ => α) (fun j => if i = j then u else v) m

@[simp] lemma frame_u : frame i u v m (ux i) = u := by fin_cases i <;> rfl
@[simp] lemma frame_v : frame i u v m (vx i) = v := by fin_cases i <;> rfl
@[simp] lemma frame_m : frame i u v m (mer a) = m a := by fin_cases a <;> rfl

@[elab_as_elim]
lemma frameCases {P : Ix → Prop} (j : Ix) (u : P (ux i)) (v : P (vx i))
    (m : ∀ a, P (mer a)) : P j := by
  fin_cases i <;> fin_cases j <;> first | exact u | exact v | exact m 0 | exact m 1

lemma sum_ix [AddCommMonoid α] (f : Ix → α) :
    ∑ j, f j = f (ux i) + f (vx i) + ∑ a, f (mer a) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]
  fin_cases i
  · rfl
  · exact congrArg (· + (f 2 + f 3)) (add_comm _ _)

variable {A : Type}

@[tune_rule] lemma price_frame [Prices A] {p q r : ℝ} {u v : A} {m : Fin 2 → A}
    (x : Price p u) (y : Price q v) (z : Price r m) :
    Price (min (min p q) r) (frame i u v m) := by
  intro j; cases j using frameCases i
  · rw [frame_u]; exact x.mono (inf_le_of_left_le inf_le_left)
  · rw [frame_v]; exact y.mono (inf_le_of_left_le inf_le_right)
  · rw [frame_m]; exact (z _).mono inf_le_right

@[tune_rule] lemma arc_frame [Zoom] [Arcs A] {u v : K → A} {m : K → Fin 2 → A}
    (x : Arc u) (y : Arc v) (z : Arc m) :
    Arc (fun t => frame i (u t) (v t) (m t)) := by
  intro j; cases j using frameCases i
  · simp only [frame_u]; exact x
  · simp only [frame_v]; exact y
  · simp only [frame_m]; exact z _

/-- Index duality. -/
def flipIx : Equiv.Perm Ix := Equiv.swap 0 1
@[simp] lemma flip_u : flipIx (ux i) = vx i := by fin_cases i <;> rfl
@[simp] lemma flip_v : flipIx (vx i) = ux i := by fin_cases i <;> rfl
@[simp] lemma flip_m : flipIx (mer a) = mer a := by fin_cases a <;> rfl
@[simp] lemma flip_flip (j) : flipIx (flipIx j) = j := by simp [flipIx]
@[simp, tune_norm] lemma stripe_flip (r j) : stripe r (flipIx j) = stripe r j := by
  cases j using frameCases 0 <;> simp

end Frame

variable [Request] [Design] [Block] [Radii.Spec] [Arts]

section Flat

def eta : Mat := R.r.mapMatrix Soft.eta

set_option backward.isDefEq.respectTransparency.types false in
lemma eta_apply (i j) : eta i j = if flipIx i = j then 1 else 0 := by
  change R.r (Soft.eta i j) = _
  simp [Soft.eta_apply, flipIx]

lemma eta_det : eta.det = -1 := by
  rw [eta, ← RingHom.map_det, Soft.eta_det, map_neg, map_one]

lemma eta_symm : eta.IsSymm := Soft.eta_symm.map _

lemma eta_mul (X : Mat) (i j) : (eta * X) i j = X (flipIx i) j := by
  simp [Matrix.mul_apply, eta_apply]

lemma mul_eta (X : Mat) (i j) : (X * eta) i j = X i (flipIx j) := by
  change (X*eta)ᵀ j i = _
  rw [Matrix.transpose_mul, eta_symm.eq, eta_mul]; rfl

lemma eta_inv : eta⁻¹ = eta := by
  apply Matrix.inv_eq_right_inv
  ext1 i j; rw [eta_mul, eta_apply, flip_flip, Matrix.one_apply]

lemma eta_vol : vol eta = 1 := by simp [vol, eta_det, root]

@[tune_rule] lemma price_eta : Price 0 eta := fun _ _ => by
  rw [eta_apply]; split <;> tune_play []

@[tune_rule] lemma chord_eta (i j) : Chord 0 (eta i j) := by
  rw [eta_apply]; split <;> tune_play []

@[tune_rule] lemma echo_eta (v i j) :
    Echo v (stripe v i ^^ stripe v j) (eta i j) := by
  rw [eta_apply]
  split
  · subst j; tune_play []
  · exact .zero

lemma eta_slow : Ricci.Slow eta where
  price := price_eta
  det := by rw [eta_det, neg_neg]; exact .one
  symm := eta_symm
  fixed := chord_eta

def dual := Ricci.up eta

lemma down_eta : Ricci.down eta = dual := by
  simp [Ricci.down, dual, Ricci.up, eta_vol, eta_inv]

lemma dual_eq (X) : dual X = EE.rev eta eta (EE.raise eta X) := by
  rw [dual, Ricci.up, Ricci.codec_apply, eta_vol, eta_inv, one_smul]
  have g : EE.IsMetric eta := ⟨eta_symm, eta_det.symm ▸ isUnit_one.neg⟩
  simpa only [eta_inv] using (g.rev_raise X).symm

lemma dual_apply (X : Mat) (i j) :
    dual X i j = X (flipIx i) (flipIx j) -
      half * (∑ l, X l (flipIx l)) * eta i j := by
  have g : EE.IsMetric eta := ⟨eta_symm, eta_det.symm ▸ isUnit_one.neg⟩
  have e := g.pair_raise_self X
  rw [eta_inv] at e
  have f : EE.pair eta X = ∑ l, X l (flipIx l) := by simp [EE.pair, eta_apply]
  rw [dual_eq, EE.rev, Matrix.sub_apply, e, f, ee_half, EE.raise, mul_eta, eta_mul]
  rfl

lemma dual_dual [ArcTheory] (X) : dual (dual X) = X := by
  nth_rw 1 [← down_eta]
  exact eta_slow.down_up X

end Flat

namespace Jazz
scoped notation "Scr" => Matrix (Fin 2) (Fin 2) R
scoped notation "Vo" => (Fin 2 → R)
end Jazz
open scoped Jazz

/-! ## Helicity -/

namespace Screen

variable (s : Fin 2)

def ii := R.c KC.I
def turn (s : Fin 2) := if s = 0 then ii else -ii

lemma turn_sq : turn s ^ 2 = -1 := by
  have h : ii^2 = -1 := by rw [pow_two, ii, ← map_mul, KC.I_mul_I, map_neg, map_one]
  unfold turn; split <;> simpa

lemma turn_zero : turn 0 = ii := rfl
lemma turn_one : turn 1 = -ii := rfl
lemma turn_rev : turn s.rev = -turn s := by
  fin_cases s
  · rfl
  · exact (neg_neg ii).symm

lemma turn_cj : conj (turn s) = -turn s := by
  unfold turn ii; split <;> simp

@[tune_rule] lemma price_turn : Price 0 (turn s) := by
  unfold turn ii; split <;> tune_play []

@[tune_rule] lemma chord_turn : Chord 0 (turn s) := by
  unfold turn ii; split <;> tune_play []

@[tune_rule] lemma echo_turn (v) : Echo v true (turn s) := by
  unfold turn ii; split <;> tune_play []

/-- Circular polarization tensor, normalized. -/
def tensor (s : Fin 2) : Scr := !![half, half * turn s; half * turn s, -half]

@[tune_rule] lemma price_tensor : Price 0 (tensor s) := by
  unfold tensor; tune_price (cap := 0) []; simp

lemma t00 : tensor s 0 0 = half := rfl
lemma t01 : tensor s 0 1 = half * turn s := rfl
lemma t10 : tensor s 1 0 = half * turn s := rfl
lemma t11 : tensor s 1 1 = -half := rfl

@[tune_rule] lemma chord_tensor (a b) : Chord 0 (tensor s a b) := by
  cases a using both <;> cases b using both <;>
    simp only [t00, t01, t10, t11] <;> tune_play []

@[tune_rule] lemma echo_tensor (a b) :
    Echo true (tint true a ^^ tint true b) (tensor s a b) := by
  cases a using both <;> cases b using both <;>
    simp only [t00, t01, t10, t11] <;> tune_play []

lemma tensor_symm (a b) : tensor s a b = tensor s b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma tensor_cj (a b) : conj (tensor s a b) = tensor s.rev a b := by
  fin_cases a <;> fin_cases b <;>
    simp [t00, t01, t10, t11, turn_rev, turn_cj, half]

end Screen

open Screen

/-- Two helicity coordinates. -/
def hel : Scr →ₗ[R] Vo where
  toFun X s := ∑ a, ∑ b, tensor s.rev a b * X a b
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by simp [-Fin.sum_univ_two, Finset.mul_sum, mul_left_comm]

/-- Build a tracefree screen. -/
def emb : Vo →ₗ[R] Scr where
  toFun y := Matrix.of fun a b => ∑ s, y s * tensor s a b
  map_add' _ _ := Matrix.ext fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := Matrix.ext fun _ _ => by simp [-Fin.sum_univ_two, Finset.mul_sum, mul_assoc]

variable {D : Kit} {p q : ℝ} {k : Note}

section Hel

lemma hel_apply (X s) : hel X s = ∑ a, ∑ b, tensor s.rev a b * X a b := rfl
lemma emb_apply (y a b) : emb y a b = ∑ s, y s * tensor s a b := rfl

lemma hel_formula (X s) :
    hel X s = half * (X 0 0 - X 1 1 - turn s * (X 0 1 + X 1 0)) := by
  simp only [hel_apply, Fin.sum_univ_two, t00, t01, t10, t11, turn_rev]
  ring

lemma hel_transpose (X) : hel Xᵀ = hel X :=
  funext fun _ => by simp only [hel_formula, Matrix.transpose_apply]; rw [add_comm]

lemma emb_symm (y) : (emb y).IsSymm := Matrix.ext fun a b => by
  rw [Matrix.transpose_apply, emb_apply, emb_apply]
  simp_rw [tensor_symm _ b a]

lemma emb_trace (y) : ∑ a, emb y a a = 0 := by
  simp [emb_apply, Fin.sum_univ_two, t00, t11]
  abel

lemma hel_emb (y) : hel (emb y) = y := by
  have h : ii * ii = -1 := by rw [← pow_two]; exact turn_sq 0
  funext s
  cases s using both <;>
    simp only [hel_formula, emb_apply, Fin.sum_univ_two, t00, t01, t10, t11,
      turn_zero, turn_one] <;>
    (simp only [← ee_half, EE.half]; tensor_ring over ℚ [h])

lemma emb_hel {X : Scr} (h : X.IsSymm) (a b) :
    emb (hel X) a b = X a b - half * (∑ c, X c c) * (if a=b then 1 else 0) := by
  have t : ii * ii = -1 := by rw [← pow_two]; exact turn_sq 0
  cases a using both <;> cases b using both <;>
    simp only [emb_apply, hel_formula, Fin.sum_univ_two, t00, t01, t10, t11,
      turn_zero, turn_one, ← ee_half, EE.half] <;>
    simp (config := {decide := true}) only [↓reduceIte] <;>
    tensor_ring over ℚ [h.apply, t]

lemma emb_pair (y) (X : Scr) :
    ∑ a, ∑ b, conj (emb y a b) * X a b = ∑ s, conj (y s) * hel X s := by
  simp only [emb_apply, hel_apply, map_sum, map_mul, tensor_cj]
  tensor_ring over ℚ

/-- Quarter turn on meridian covectors. -/
def spin : Scr := !![0, 1; -1, 0]

lemma spin_hel (X : Scr) (s) : hel (spin * X) s = turn s * hel X s := by
  have t : turn s * turn s = -1 := by rw [← pow_two, turn_sq]
  simp only [hel_formula, Matrix.mul_apply]
  simp [spin]
  tensor_ring over ℚ [t]

variable {X : Scr} {y : Vo}

@[tune_rule] lemma price_hel (h : Price p X) : Price p (hel X) := by
  intro s; rw [hel_apply]
  tune_price [h]; price []

@[tune_rule] lemma price_emb (h : Price p y) : Price p (emb y) := by
  intro a b; rw [emb_apply]
  tune_price [h]; price []

@[tune_rule +contrast] lemma price_hel_sub {Y : Scr} (h : Price p (X-Y)) :
    Price p (hel X - hel Y) := by rw [← map_sub]; exact price_hel h

@[tune_rule +contrast] lemma price_emb_sub {z : Vo} (h : Price p (y-z)) :
    Price p (emb y - emb z) := by rw [← map_sub]; exact price_emb h

@[tune_rule] lemma chord_hel (h : ∀ a b, Chord k (X a b)) (s) : Chord k (hel X s) := by
  rw [hel_apply]; tune_play [h]

@[tune_rule] lemma chord_emb (h : ∀ s, Chord k (y s)) (a b) : Chord k (emb y a b) := by
  rw [emb_apply]; tune_play [h]

@[tune_rule] lemma echo_hel (h : ∀ a b, Echo true (tint true a ^^ tint true b) (X a b)) (s) :
    Echo true false (hel X s) := by rw [hel_apply]; tune_play [h]

@[tune_rule] lemma echo_emb (h : ∀ s, Echo true false (y s)) (a b) :
    Echo true (tint true a ^^ tint true b) (emb y a b) := by rw [emb_apply]; tune_play [h]

lemma turn_const (s) : turn s ∈ R.c.range := by
  unfold turn
  have h : ii ∈ R.c.range := ⟨_,rfl⟩
  split
  · exact h
  · exact neg_mem h

lemma tensor_const (s a b) : tensor s a b ∈ R.c.range := by
  have h : half ∈ R.c.range := ⟨_,rfl⟩
  cases a using both <;> cases b using both
  · exact h
  · exact mul_mem h (turn_const s)
  · exact mul_mem h (turn_const s)
  · exact neg_mem h

lemma map_hel {f : R → R} (add : ∀ x y, f (x+y) = f x + f y)
    (mul : ∀ z x, f (R.c z * x) = R.c z * f x) (X : Scr) (s) :
    f (hel X s) = hel (X.map f) s := by
  have key : ∀ a b x, f (tensor s.rev a b * x) = tensor s.rev a b * f x := by
    intro a b x
    obtain ⟨z,h⟩ := tensor_const s.rev a b
    rw [← h, mul]
  simp only [hel_apply, Fin.sum_univ_two, add, Matrix.map_apply, key]

variable [ArcTheory]

@[tune_rule] lemma arc_hel {X : K → Scr} (h : Arc X) :
    Arc (fun t => hel (X t)) := by
  intro s; simp only [hel_apply]; tune_play [h]

@[tune_rule] lemma arc_emb {y : K → Vo} (h : Arc y) :
    Arc (fun t => emb (y t)) := by
  intro a b; simp only [emb_apply]; tune_play [h]

end Hel

/-- The screen block. -/
def pane : Mat →ₗ[R] Scr where
  toFun H := Matrix.of fun a b => H (mer a) (mer b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pane_apply (H a b) : pane H a b = H (mer a) (mer b) := rfl

lemma pane_eta : pane eta = 1 := by
  ext1 a b; simp only [pane_apply, eta_apply, flip_m, mer_eq, Matrix.one_apply]

lemma hel_one : hel 1 = 0 := by
  funext s; simp [hel_formula]

lemma hel_dual (H) : hel (pane (dual H)) = hel (pane H) := by
  have h : pane (dual H) = pane H - (half * (∑ l, H l (flipIx l))) • pane eta := by
    ext1 a b; simp [pane_apply, dual_apply]
  rw [h, map_sub, pane_eta, map_smul, hel_one, smul_zero, sub_zero]

@[tune_rule] lemma price_screen_one : Price 0 (1 : Scr) := by
  rw [← pane_eta]; exact fun _ _ => price_eta _ _

@[tune_rule] lemma chord_eye (a b) : Chord 0 ((1 : Scr) a b) := by
  rw [← pane_eta]; exact chord_eta _ _

@[tune_rule] lemma echo_eye (v a b) : Echo v (tint v a ^^ tint v b) ((1 : Scr) a b) := by
  rw [← pane_eta]; exact echo_eta v (mer a) (mer b)

@[tune_rule] lemma price_pane {H} (h : Price p H) : Price p (pane H) := fun _ _ => h _ _

@[tune_rule +contrast] lemma price_pane_sub {H H'} (h : Price p (H-H')) :
    Price p (pane H - pane H') := price_pane h

@[tune_rule] lemma chord_pane {H : Mat} {a b}
    (h : Chord k (H (mer a) (mer b))) : Chord k (pane H a b) := h

@[tune_rule] lemma echo_pane {v d} {H : Mat} {a b}
    (h : Echo v d (H (mer a) (mer b))) : Echo v d (pane H a b) := h

@[tune_rule] lemma arc_pane {H : K → Mat} (h : Arc H) :
    Arc (fun t => pane (H t)) := fun _ _ => h _ _

/-! ## Lower triangular reconstruction -/

structure Gauge (i : Hand) (H : Mat) : Prop where
  symm : H.IsSymm
  row (j) : H (vx i) j = 0

lemma Gauge.col {i H} (g : Gauge i H) (j) : H j (vx i) = 0 := by
  rw [g.symm.apply, g.row]

def stitch (i : Hand) (t : R) (w : Vo) (X : Scr) : Mat :=
  Matrix.of <| frame i (frame i t 0 w) 0 fun a => frame i (w a) 0 (X a)

section Stitch

variable (i : Hand) (t : R) (w : Vo) (X : Scr)

lemma stitch_u (j) : stitch i t w X (ux i) j = frame i t 0 w j := by simp [stitch]
lemma stitch_v (j) : stitch i t w X (vx i) j = 0 := by simp [stitch]
lemma stitch_m (a j) : stitch i t w X (mer a) j = frame i (w a) 0 (X a) j := by simp [stitch]

lemma pane_stitch : pane (stitch i t w X) = X := by
  ext1 a b; rw [pane_apply, stitch_m, frame_m]

variable {t w X}

lemma gauge_stitch (h : X.IsSymm) : Gauge i (stitch i t w X) := by
  refine ⟨?_, stitch_v _ _ _ _⟩
  ext1 j l; rw [Matrix.transpose_apply]
  cases j using frameCases i <;> cases l using frameCases i <;>
    simp only [stitch_u, stitch_v, stitch_m, frame_u, frame_v, frame_m]
  exact h.apply _ _

@[tune_rule] lemma price_stitch {r} (a : Price p t) (b : Price q w) (c : Price r X) :
    Price (min (min p q) r) (stitch i t w X) := by
  unfold stitch; tune_price (cap := min (min p q) r) [a,b,c]; price []

@[tune_rule] lemma chord_stitch
    (a : Chord k t) (b : ∀ s, Chord k (w s)) (c : ∀ r s, Chord k (X r s)) :
    ∀ j l, Chord k (stitch i t w X j l) := by
  intro j l
  cases j using frameCases i <;> cases l using frameCases i <;>
    simp only [stitch_u, stitch_v, stitch_m, frame_u, frame_v, frame_m] <;>
    tune_play [a,b,c]

@[tune_rule] lemma echo_stitch {v : Bool} (a : Echo v false t)
    (b : ∀ s, Echo v (v ^^ tint v s) (w s))
    (c : ∀ r s, Echo v (tint v r ^^ tint v s) (X r s)) (j l) :
    Echo v (stripe v j ^^ stripe v l) (stitch i t w X j l) := by
  cases j using frameCases i <;> cases l using frameCases i <;>
    simp only [stitch_u, stitch_v, stitch_m, frame_u, frame_v, frame_m] <;>
    tune_play [a,b,c]

@[tune_rule] lemma arc_stitch [ArcTheory] {t w X} (a : Arc t) (b : Arc w) (c : Arc X) :
    Arc (fun s => stitch i (t s) (w s) (X s)) := by
  unfold stitch; tune_play [a,b,c]

end Stitch

section Setter

variable (i : Hand)

/-- Four free coordinates complementing the helicities. -/
def cross (D : Kit) (z : R) (H : Mat) (j : Ix) :=
  z * H (ux i) j + (∑ a, D (mer a) (H (mer a) j)) - D j (∑ a, pane H a a)

/-- Solve from helicity and cross data. Here ζ is a reciprocal frequency multiplier. -/
def setter (D : Kit) (ζ : R) (x : Ix → R) (y : Vo) : Mat :=
  let t := -ζ * x (vx i)
  let X := emb y + (half * t) • 1
  let w := fun a => ζ * (x (mer a) + D (mer a) t - ∑ b, D (mer b) (X b a))
  stitch i (ζ * (x (ux i) + D (ux i) t - ∑ a, D (mer a) (w a))) w X

variable (D) (ζ : R) (x : Ix → R) (y : Vo)

lemma gauge_setter : Gauge i (setter i D ζ x y) :=
  gauge_stitch i ((emb_symm _).add (Matrix.isSymm_one.smul _))

lemma pane_setter : pane (setter i D ζ x y) = emb y + (half * (-ζ * x (vx i))) • 1 :=
  pane_stitch ..

lemma hel_setter : hel (pane (setter i D ζ x y)) = y := by
  rw [pane_setter, map_add, map_smul, hel_one, smul_zero, add_zero, hel_emb]

lemma trace_setter :
    ∑ a, pane (setter i D ζ x y) a a = -ζ * x (vx i) := by
  simp only [pane_setter, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Finset.sum_add_distrib, emb_trace]
  rw [Fin.sum_univ_two]
  linear_combination (-ζ * x (vx i)) * two_half

variable {D ζ x y}

@[tune_rule] lemma chord_setter (s : Sound D) (e : Chord 0 ζ)
    (a : ∀ j, Chord k (x j)) (b : ∀ j, Chord k (y j)) :
    ∀ j l, Chord k (setter i D ζ x y j l) := by
  dsimp only [setter]
  refine chord_stitch _ ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    tune_play [s,e,a,b]

@[tune_rule] lemma echo_setter (s : Sound D) (e : Echo true true ζ)
    (a : ∀ j, Echo true (stripe true j) (x j)) (b : ∀ j, Echo true false (y j)) (j l) :
    Echo true (stripe true j ^^ stripe true l) (setter i D ζ x y j l) := by
  dsimp only [setter]
  refine echo_stitch _ ?_ ?_ ?_ j l <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    tune_play [s,e,a,b]

lemma price_setter (s : Sound D) (e : Price 0 ζ) (a : Price p x) (b : Price p y) :
    Price p (setter i D ζ x y) := by
  dsimp only [setter]
  tune_price [s,e,a,b]
  simp

@[tune_rule] lemma arc_setter [ArcTheory] {d ζ x y}
    (s : Moving d) (e : Arc ζ) (a : Arc x) (b : Arc y) :
    Arc (fun t => setter i (d t) (ζ t) (x t) (y t)) := by
  dsimp only [setter]
  tune_play [s,e,a,b]

/-- An invertible frequency multiplier for an axis. -/
structure Tone (D : Kit) (k : Note) (a : Ix) (z ζ : R) : Prop where
  price : Price 0 z
  inv_price : Price 0 ζ
  mul : z * ζ = 1
  law {f} : Chord k f → D a f = z * f
  fixed : Chord 0 z
  inv_fixed : Chord 0 ζ

lemma cross_setter {z}
    (t : Tone D k (vx i) z ζ) (a : ∀ j, Chord k (x j)) :
    cross i D z (setter i D ζ x y) = x := by
  funext j; rw [cross, trace_setter]
  cases j using frameCases i with
  | v =>
    have g := gauge_setter D i ζ x y
    simp only [g.col, map_zero, Finset.sum_const_zero]
    rw [t.law (by tune_play [t.inv_fixed,a])]
    linear_combination x (vx i) * t.mul
  | u =>
    simp only [setter, stitch_u, stitch_m, frame_u]
    rw [← mul_assoc, t.mul, one_mul]
    abel
  | m c =>
    simp only [setter, stitch_u, stitch_m, frame_m]
    rw [← mul_assoc, t.mul, one_mul]
    abel

end Setter

/-! ## Double curl -/

section Curl

variable (i : Hand)

def curl (D : Kit) (ζ : R) : Mat →+ Scr := by
  let f (H : Mat) := Matrix.of fun a b =>
    H (mer a) (mer b) -
    ζ * (D (mer a) (H (vx i) (mer b)) + D (mer b) (H (vx i) (mer a))) +
    ζ * ζ * D (mer a) (D (mer b) (H (vx i) (vx i)))
  refine ⟨⟨f, ?_⟩, ?_⟩
  · ext1 a b; simp [f]
  · intro X Y
    change f (X+Y) = f X + f Y
    ext1 a b
    simp only [f, Matrix.of_apply, Matrix.add_apply, map_add, mul_add]
    abel

variable {ζ : R} {H : Mat}

lemma curl_apply (a b) :
    curl i D ζ H a b =
      H (mer a) (mer b) -
      ζ * (D (mer a) (H (vx i) (mer b)) + D (mer b) (H (vx i) (mer a))) +
      ζ * ζ * D (mer a) (D (mer b) (H (vx i) (vx i))) := rfl

lemma curl_pane
    (v : H (vx i) (vx i) = 0) (m : ∀ a, H (vx i) (mer a) = 0) :
    curl i D ζ H = pane H := by
  ext1 a b; simp [curl_apply, v, m, pane_apply]

lemma price_curl (s : Sound D) (e : Price 0 ζ)
    (v : Price p (H (vx i) (vx i)))
    (m : ∀ a, Price p (H (vx i) (mer a)))
    (h : ∀ a b, Price p (H (mer a) (mer b))) :
    Price p (curl i D ζ H) := by
  intro a b; rw [curl_apply]
  tune_price [s,e,v,m,h]; simp

@[tune_rule] lemma chord_curl (s : Sound D) (e : Chord 0 ζ)
    (h : ∀ j l, Chord k (H j l)) (a b) :
    Chord k (curl i D ζ H a b) := by
  rw [curl_apply]; tune_play [s,e,h]

@[tune_rule] lemma echo_curl {v} (s : Sound D) (e : Echo v v ζ)
    (h : ∀ j l, Echo v (stripe v j ^^ stripe v l) (H j l)) (a b) :
    Echo v (tint v a ^^ tint v b) (curl i D ζ H a b) := by
  rw [curl_apply]; tune_play [s,e,h]

@[tune_rule] lemma arc_curl [ArcTheory] {d ζ H}
    (s : Moving d) (e : Arc ζ) (h : Arc H) :
    Arc (fun t => curl i (d t) (ζ t) (H t)) := by
  intro a b; simp only [curl_apply]; tune_play [s,e,h]

def stretch (D : Kit) (w : Ix → R) : Mat :=
  Matrix.of fun j l => D j (w l) + D l (w j)

lemma curl_stretch {z} {w}
    (s : Sound D) (t : Tone D k (vx i) z ζ) (h : ∀ j, Chord k (w j)) :
    curl i D ζ (stretch D w) = 0 := by
  ext1 a b
  simp only [curl_apply, stretch, Matrix.of_apply, Matrix.zero_apply, map_add]
  simp_rw [D.commute _ (vx i)]
  rw [t.law (s.chord _ (h _)), t.law (s.chord _ (h _)), t.law (s.chord _ (s.chord _ (h _)))]
  tensor_ring over ℚ [D.commute, t.mul]

end Curl

/-! ## Plane-wave realization -/

open Ricci

namespace Plane

variable (i : Hand) (w : Vo)

/-- Null phase gradient with meridian tilt w. -/
def phase : Ix → R :=
  frame i (-half * ∑ a, w a * w a) 1 w

/-- Screen lifted to be transverse to that phase. -/
def lift (y : Vo) : Mat :=
  let r b := -∑ a, w a * emb y a b
  stitch i (-(∑ b, w b * r b)) r (emb y)

lemma gauge (y) : Gauge i (lift i w y) :=
  gauge_stitch i (emb_symm _)

lemma pane_lift (y) : pane (lift i w y) = emb y := pane_stitch ..

lemma lift_um (y a) : lift i w y (ux i) (mer a) = -(∑ b, w b * emb y b a) := by
  simp only [lift, stitch_u, frame_m]

lemma lift_uu (y) :
    lift i w y (ux i) (ux i) = -∑ b, w b * lift i w y (ux i) (mer b) := by
  simp only [lift, stitch_u, frame_u, frame_m]

lemma lower (f : Ix → Ix → R) :
    ∑ j, ∑ l, eta j l * f j l =
    f (ux i) (vx i) + f (vx i) (ux i) + ∑ a, f (mer a) (mer a) := by
  simp only [eta_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [sum_ix i]; simp only [flip_u, flip_v, flip_m]

lemma lift_mer (y a b) : lift i w y (mer a) (mer b) = emb y a b := by
  rw [← pane_apply (lift i w y), pane_lift]

set_option backward.isDefEq.respectTransparency.types false in
lemma tt (y) : TT eta (phase i w) (lift i w y) := by
  have g := gauge i w y
  refine ⟨eta_symm, g.symm, ?_, ?_, ?_⟩
  · simp_rw [mul_assoc]
    rw [lower i]
    simp only [phase, frame_u, frame_v, frame_m, ← ee_half, EE.half]
    tensor_ring over ℚ
  · intro j
    simp_rw [mul_assoc]
    rw [lower i]
    simp only [phase, frame_u, frame_v, frame_m, g.row, mul_zero, zero_add, one_mul]
    cases j using frameCases i with
    | u =>
      rw [lift_uu]
      simp_rw [g.symm.apply _ (ux i)]
      rw [neg_add_cancel]
    | v => simp only [g.col, mul_zero, Finset.sum_const_zero, add_zero]
    | m b =>
      rw [lift_um]; simp_rw [lift_mer, neg_add_cancel]
  · rw [lower i]; simp only [g.col, g.row, lift_mer, emb_trace, add_zero]

lemma cj_eta (a b) : conj (eta a b) = eta a b := (echo_eta false a b).real

lemma cj_tt {p : Ix → R} {H} (g : TT eta p H) (r : ∀ j, conj (p j) = p j) :
    TT eta p (H.map conj) := by
  refine ⟨g.bg, g.symm.map _, g.null, fun j => ?_, ?_⟩
  · simp only [Matrix.map_apply]
    simpa only [map_sum, map_mul, cj_eta, r, map_zero] using congrArg conj (g.transverse j)
  · simp only [Matrix.map_apply]
    simpa only [map_sum, map_mul, cj_eta, map_zero] using congrArg conj g.tr

lemma cj_plane {p : Ix → R} (r : ∀ j, conj (p j) = p j) (H a b c) :
    conj (plane eta p H a b c) = plane eta p (H.map conj) a b c := by
  simp only [plane, EE.christ, map_sum, map_mul, cj_eta, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, map_add, map_sub, r, ee_half, half, conj_r]

lemma pair_gauge {i X Y} (x : Gauge i X) (y : Gauge i Y) :
    EE.pair (EE.raise eta X) Y = ∑ a, ∑ b, pane X a b * pane Y a b := by
  simp only [EE.pair, EE.raise, mul_eta, eta_mul]
  rw [sum_ix i]
  simp only [flip_u, x.row, y.row, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, flip_m, pane_apply]
  apply Finset.sum_congr rfl; intro a _
  rw [sum_ix i]
  simp only [flip_u, x.col, y.col, zero_mul, mul_zero, zero_add, flip_m]

lemma pair_lift (y) :
    EE.pair (EE.raise eta ((lift i w y).map conj)) (lift i w y) =
    ∑ s, conj (y s) * y s := by
  have g := gauge i w y
  have g' : Gauge i ((lift i w y).map conj) :=
    ⟨g.symm.map _, fun j => by rw [Matrix.map_apply, g.row, map_zero]⟩
  rw [pair_gauge g' g]
  simp only [pane_apply, Matrix.map_apply, lift_mer]
  rw [emb_pair, hel_emb]

lemma double_smul (z z' : R) (A B : Link) (a b) :
    double (z • A) (z' • B) a b = z * z' * double A B a b := by
  simp only [double, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring over ℚ

/-- Leading connection of a mode with helicity y. -/
def chordLink (y : Vo) (z : R) : Link := z • plane eta (phase i w) (lift i w y)

lemma stress (r : ∀ j, conj (phase i w j) = phase i w j) (y z a b) :
    double (fun j l m => conj (chordLink i w y z j l m)) (chordLink i w y z) a b =
      conj z * z * (-half * phase i w a * phase i w b * (∑ s, conj (y s) * y s)) := by
  have e : (fun j l m => conj (chordLink i w y z j l m)) =
      conj z • plane eta (phase i w) ((lift i w y).map conj) := by
    funext j l m
    simp only [chordLink, Pi.smul_apply, smul_eq_mul, map_mul, cj_plane r]
  have g := tt i w y
  rw [e, chordLink, double_smul, (cj_tt g r).stress g, pair_lift, ee_half]

lemma transport (y z a b) :
    2 * ∑ j,
      (z * phase i w j * chordLink i w y z j b a -
        z * phase i w b * chordLink i w y z j j a) = 0 := by
  calc
    _ = z * z * (2 * ∑ j,
        (phase i w j * plane eta (phase i w) (lift i w y) j b a -
         phase i w b * plane eta (phase i w) (lift i w y) j j a)) := by
      simp only [chordLink, Pi.smul_apply, smul_eq_mul]
      tensor_ring over ℚ
    _ = 0 := by rw [(tt i w y).transport, mul_zero]

variable {w} {y : Vo} {z : R}

lemma price_phase (h : Price 0 w) : Price 0 (phase i w) := by
  unfold phase; tune_price [h]; simp

lemma price_lift (h : Price 0 w) (g : Price p y) : Price p (lift i w y) := by
  dsimp only [lift]; tune_price [h,g]; simp

@[tune_rule] lemma arc_phase [ArcTheory] {w} (h : Arc w) : Arc (fun t => phase i (w t)) := by
  unfold phase; tune_play [h]

@[tune_rule] lemma echo_phase {v}
    (h : ∀ a, Echo v (v ^^ tint v a) (w a)) (j) :
    Echo v (v ^^ stripe v j) (phase i w j) := by
  cases j using frameCases i <;> simp only [phase, frame_u, frame_v, frame_m] <;>
    tune_play [h]

lemma chord_phase (h : ∀ a, Chord 0 (w a)) (j) : Chord 0 (phase i w j) := by
  cases j using frameCases i <;> simp only [phase, frame_u, frame_v, frame_m] <;>
    tune_play [h]

lemma link_formula (w y z) :
    chordLink i w y z =
    EE.christ eta (fun j => (z * phase i w j) • lift i w y) := by
  funext a b c
  simp only [chordLink, Pi.smul_apply, smul_eq_mul, plane, EE.christ, Matrix.smul_apply]
  tensor_ring over ℚ

lemma price_link (h : Price 0 w) (g : Price p y) (a : Price 0 z) :
    Price p (chordLink i w y z) := by
  rw [link_formula]; unfold EE.christ; rw [ee_half]
  tune_price [a,price_phase i h, price_lift i h g]
  simp

variable {i}

/-- Geometric optics: on a given frequency even arbitrary admissible
amplitudes carry this phase to leading order. -/
theorem wkb {H : Mat}
    (s : Sound D) (hw : Price 0 w) (hz : Price 0 z)
    (h : Price p H) (ch : ∀ j l, Chord k (H j l)) (e : Price q (H - lift i w y))
    (d : ∀ {x}, Price p x → Chord k x → ∀ j,
      Price q (D j x - z * phase i w j * x)) :
    Price q (gamma D eta H - chordLink i w y z) ∧
    Price q (drift D (gamma D eta H)) := by
  have input {x y' : R} (a : Price p x) (b : Chord k x) (g : Price q (x-y')) (j) :
      Price q (D j x - z * phase i w j * y') := by
    rw [← sub_add_sub_cancel _ (z * phase i w j * x)]
    refine (d a b j).add ?_
    tune_price +contrast [hz, price_phase i hw, g]; simp
  have gam : Price q (gamma D eta H - chordLink i w y z) := by
    intro a b c
    simp only [Pi.sub_apply, gamma, link_formula, EE.christ, Matrix.smul_apply,
      smul_eq_mul, EE.CoordD.dm_apply, ee_half]
    tune_price +contrast [fun j l => input (h j l) (ch j l) (e j l)]
    simp
  refine ⟨gam, fun a b => ?_⟩
  rw [← sub_zero (drift _ _ _ _), ← transport i w y z a b, drift, Matrix.of_apply]
  have cg := chord_gamma s chord_eta ch
  have pg : Price p (gamma D eta H) := by simpa using price_gamma s price_eta h
  tune_price +contrast [fun j l m => input (pg j l m) (cg j l m) (gam j l m)]
  simp

end Plane

/-! ## Recovery at leading order -/

lemma pane_symm {X} (h : X.IsSymm) : (pane X).IsSymm :=
  Matrix.ext fun _ _ => h.apply _ _

lemma price_of_hel {X : Scr} (h : X.IsSymm)
    (s : Price p (hel X)) (t : Price p (half * ∑ a, X a a)) : Price p X := by
  have e : emb (hel X) + (half * ∑ a, X a a) • 1 = X := by
    ext1 a b
    rw [Matrix.add_apply, emb_hel h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      sub_add_cancel]
  rw [← e]
  tune_price [s,t]; simp

lemma dual_vu {X : Mat} (symm : X.IsSymm) (i) :
    dual X (vx i) (ux i) = -(half * ∑ a, pane X a a) := by
  rw [dual_apply, sum_ix i]
  simp only [eta_apply, flip_v, flip_u, flip_m, ↓reduceIte, pane_apply]
  rw [symm.apply (vx i) (ux i)]
  linear_combination -(X (vx i) (ux i)) * two_half

lemma Tone.reflect {j z ζ x}
    (t : Tone D k j z ζ)
    (c : Chord k x) (d : Price p (D j x)) : Price p x := by
  have e : ζ * D j x = x := by rw [t.law c, ← mul_assoc, mul_comm ζ, t.mul, one_mul]
  simpa [e] using t.inv_price.mul d

theorem recover_hard {i : Hand} {Y : Mat} {z ζ}
    (s : Sound D) (t : Tone D k (vx i) z ζ)
    (c : ∀ a b, Chord k (Y a b)) (symm : Y.IsSymm)
    (div : ∀ j, Price p (D (vx i) (Y (vx i) j) + D (ux i) (Y (ux i) j)))
    (row : ∀ j, Price p (dual Y (vx i) j))
    (tt : Price p (hel (pane (dual Y)))) : Price p Y := by
  have tr := (row (ux i)).neg
  rw [dual_vu symm, neg_neg] at tr
  rw [hel_dual] at tt
  have m := price_of_hel (pane_symm symm) tt tr
  have v (j) (h : Price p (Y (ux i) j)) : Price p (Y (vx i) j) :=
    t.reflect (c _ _) (by simpa using (div j).sub (s.price (ux i) h))
  have uu : Price p (Y (ux i) (ux i)) := by
    simpa [dual_apply, eta_apply] using row (vx i)
  have u (j) : Price p (Y (ux i) j) := by
    cases j using frameCases i with
    | u => exact uu
    | v => rw [symm.apply]; exact v _ uu
    | m a => simpa [dual_apply, eta_apply] using row (mer a)
  intro j l
  cases j using frameCases i with
  | u => exact u l
  | v => exact v l (u l)
  | m a =>
    rw [symm.apply]
    cases l using frameCases i with
    | u => exact u _
    | v => exact v _ (u _)
    | m b => exact m b a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
