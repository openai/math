module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Tempo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Linearized curvature on one mode

The reference background in this calculation is a variant of a pp wave,
allowing a small affine variation on the screen. This is in boosted
coordinates for pure resonances; one also uses the calculation with a
flat background in unboosted coordinates for the mixed modes.

After double-curl projection (to neutralize the linearized constraints),
the leading part on helicity is a scalar wave operator plus spin.
Crucially, the precision extends beyond the spin scale even in the
presence of the varying transverse scale and the meridian shift.
We exploit the exact calculation in `Ricci`, including cancellations
of first-order terms.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate
open Filter

variable [Request] [Design] [Block] [Radii.Spec] [Arts]

open scoped Jazz
open R Ricci

open scoped Band Tempo TensorRing.Gen

variable (D : Kit) (i : Hand) (G : Mat)

def p := G (ux i) (vx i)
def d := Ring.inverse (p i G)
def q (a : Ix) := d i G * D a (p i G)
def b (a : Fin 2) := G (ux i) (mer a)
def rotation := D (mer 0) (b i G 1) - D (mer 1) (b i G 0)

/-- Trace of the screen block. -/
def tr (H : Mat) := ∑ a, H (mer a) (mer a)

@[tune_rule] lemma price_tr {r H} (h : Price r H) : Price r (tr H) := by
  unfold tr; tune_play [h]

/-- Affine pp deck and estimates. -/
structure Deck : Prop extends Slow G where
  sound : Sound D
  vv : G (vx i) (vx i) = 0
  vm (a) : G (vx i) (mer a) = 0
  flat : Price (hVal + εVal) (p i G - 1)
  anis : Price (2*hVal) (pane G - p i G • 1)
  shift : Price hVal (b i G)
  db (a t) : Price (2*hVal) (D (mer a) (b i G t))
  parallel (a c) : D (vx i) (G a c) = 0
  affine (a c) : D a (D c (p i G)) = 0
  screen (a s t) : D a (G (mer s) (mer t)) = q D i G a * G (mer s) (mer t)

variable {D i G}

lemma p_eta : p i eta = 1 := by simp [p, eta_apply]

lemma b_eta : b i eta = 0 := funext fun _ => by simp [b, eta_apply]

lemma rotation_eta : rotation D i eta = 0 := by simp [rotation, b_eta]

lemma der_eta (a j l) : D a (eta j l) = 0 := by
  rw [eta_apply]; split <;> simp

lemma deck_eta (s : Sound D) (i) : Deck D i eta where
  toSlow := eta_slow
  sound := s
  vv := by simp [eta_apply]
  vm := by simp [eta_apply]
  flat := by simp [p_eta]
  anis := by simp [pane_eta, p_eta]
  shift := by simp [b_eta]
  db := by simp [b_eta]
  parallel := fun _ _ => der_eta ..
  affine := by simp [p_eta]
  screen := by simp [der_eta, q, p_eta]

namespace Deck

variable (g : Deck D i G)

include g

lemma mv_eq (a) : G (mer a) (vx i) = 0 := by rw [g.symm.apply, g.vm]
omit [Arts] g in
lemma uv_eq (G : Mat) : G (ux i) (vx i) = p i G := rfl
lemma vu_eq : G (vx i) (ux i) = p i G := by rw [g.symm.apply, uv_eq G]
omit [Arts] g in
lemma um_eq (G : Mat) (a) : G (ux i) (mer a) = b i G a := rfl
lemma mu_eq (a) : G (mer a) (ux i) = b i G a := by rw [g.symm.apply, um_eq G]

lemma bright : Bright (p i G) := g.flat.high (by tune_time)

lemma qv : q D i G (vx i) = 0 := by simp [q, p, g.parallel]

lemma price_rotation : Price (2*hVal) (rotation D i G) := (g.db _ _).sub (g.db _ _)

variable [ArcTheory]

lemma dp : d i G * p i G = 1 := Ring.inverse_mul_cancel _ g.bright.unit

lemma price_d : Price 0 (d i G) := g.bright.inverse.price

lemma d_flat : Price (hVal + εVal) (d i G - 1) := by
  simpa [d] using g.bright.diff .one g.flat

lemma price_q : Price (hVal + εVal) (q D i G) := by
  intro a; rw [q]
  have h := g.sound.price a g.flat
  simpa using g.price_d.mul h

lemma p_der (a) : D a (p i G) = q D i G a * p i G := by
  rw [q, mul_right_comm, g.dp, one_mul]

lemma dq (a c) : D a (q D i G c) = -(q D i G a * q D i G c) := by
  have h := g.affine a c
  rw [g.p_der c, Derivation.leibniz, smul_eq_mul, smul_eq_mul, g.p_der] at h
  rw [← sub_eq_zero, ← g.bright.unit.mul_right_eq_zero]
  linear_combination h

/-! ## Inverse components -/

lemma inv_eq (a c) :
    G⁻¹ a (ux i) * G (ux i) c + G⁻¹ a (vx i) * G (vx i) c +
      (∑ t, G⁻¹ a (mer t) * G (mer t) c) = if a=c then 1 else 0 := by
  rw [← Matrix.one_apply, ← g.metric.inv_mul, Matrix.mul_apply, sum_ix i]

lemma col_u (a) : G⁻¹ a (ux i) = if a = vx i then d i G else 0 := by
  have h := g.inv_eq a (vx i)
  simp only [g.vv, g.mv_eq, mul_zero, Finset.sum_const_zero, add_zero, uv_eq G] at h
  apply g.bright.unit.mul_right_cancel
  rw [h]
  split
  · exact g.dp.symm
  · rw [zero_mul]

lemma row_u (a) : G⁻¹ (ux i) a = if a = vx i then d i G else 0 := by
  rw [g.symm.inv.apply, g.col_u]

lemma screen_inv : pane G⁻¹ * pane G = 1 := by
  ext1 a t
  have h := g.inv_eq (mer a) (mer t)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [g.col_u, g.vm, mer_eq, pane_apply] using h

lemma inv_anis : Price (2*hVal) (pane G⁻¹ - d i G • 1) := by
  have h : pane G⁻¹ - d i G • 1 =
      -(d i G • (pane G⁻¹ * (pane G - p i G • 1))) := by
    rw [mul_sub, g.screen_inv, Matrix.mul_smul, mul_one, smul_sub, smul_smul, g.dp,
      one_smul, neg_sub]
  rw [h]
  tune_price [g.price_d, g.inv, g.anis]
  simp

lemma inv_mv (a) : Price hVal (G⁻¹ (mer a) (vx i)) := by
  have h : G⁻¹ (mer a) (vx i) =
      -(∑ t, G⁻¹ (mer a) (mer t) * b i G t) * d i G := by
    have t := g.inv_eq (mer a) (ux i)
    simp only [g.col_u, mv, ↓reduceIte, zero_mul, zero_add, g.vu_eq, g.mu_eq, mu] at t
    apply g.bright.unit.mul_right_cancel
    rw [mul_assoc, g.dp, mul_one]; exact eq_neg_of_add_eq_zero_left t
  rw [h]
  tune_price [g.inv, g.price_d, g.shift]; simp

lemma inv_vv : Price hVal (G⁻¹ (vx i) (vx i) + G (ux i) (ux i)) := by
  have h := g.inv_eq (vx i) (ux i)
  simp only [g.col_u, ↓reduceIte, g.vu_eq, g.mu_eq, vu] at h
  have e : G⁻¹ (vx i) (vx i) + G (ux i) (ux i) =
      -((d i G - 1) * G (ux i) (ux i) + G⁻¹ (vx i) (vx i) * (p i G - 1) +
        (∑ t, G⁻¹ (vx i) (mer t) * b i G t)) := by
    linear_combination h
  rw [e]
  tune_price [g.inv, g.price, g.shift, g.flat, g.d_flat]
  tune_time

lemma screen_base : Price hVal (pane G⁻¹ - 1) := by
  rw [← sub_add_sub_cancel _ (d i G • 1)]
  have h : d i G • (1 : Scr) - 1 = (d i G - 1) • 1 := by rw [sub_smul, one_smul]
  rw [h]
  tune_price [g.d_flat, g.inv_anis]
  tune_time

end Deck

def base (i : Hand) (G : Mat) : Mat :=
  Matrix.of fun a c => eta a c - if a = vx i then
    (if c = vx i then G (ux i) (ux i) else 0) else 0

namespace Deck

variable (g : Deck D i G)
include g

lemma inv_base [ArcTheory] : Price hVal (G⁻¹ - base i G) := by
  have d' := g.d_flat.mono (show hVal ≤ _ by tune_time)
  intro a c
  cases a using frameCases i <;> cases c using frameCases i <;>
    simp only [Matrix.sub_apply, base, Matrix.of_apply, eta_apply, flip_u, flip_v, flip_m,
      g.col_u, g.row_u, uv, vu, um, mu, RawVac.vm, mv, mer_eq, ↓reduceIte, sub_zero]
  · exact .zero
  · exact d'
  · exact .zero
  · exact d'
  · simpa only [zero_sub, sub_neg_eq_add] using g.inv_vv
  · rw [g.symm.inv.apply]; exact g.inv_mv _
  · exact .zero
  · exact g.inv_mv _
  · rw [← Matrix.one_apply]; exact g.screen_base _ _

end Deck

/-! ## PP identity on a mode -/

variable (D i G)

def l (i : Hand) (a : Ix) : R := if a = ux i then 1 else 0
def ξ (i : Hand) (G : Mat) (a : Ix) : R := if a = vx i then d i G else 0

def L : Mat := Matrix.of fun a => frame i
    (half * (D a (G (ux i) (ux i)) - q D i G a * G (ux i) (ux i)))
    0
    (fun t => D a (b i G t) - q D i G a * b i G t)

lemma Lv (a) : L D i G a (vx i) = 0 := by simp [L]

lemma Lm (a t) : L D i G a (mer t) = D a (b i G t) - q D i G a * b i G t := by simp [L]

lemma xi_sum (f : Ix → R) :
    ∑ a, ξ i G a * f a = d i G * f (vx i) := by simp [ξ, ite_mul]

structure Stage (k : Note) (z ζ : R) (h : Mat) : Prop extends Deck D i G where
  tone : Tone D k (vx i) z ζ
  gauge : Gauge i h
  chord (a c) : Chord k (h a c)

variable {D i G}

namespace Deck

variable (g : Deck D i G)
include g

lemma vL (a) : L D i G (vx i) a = 0 := by
  cases a using frameCases i <;> simp [L, b, g.qv, g.parallel]

variable [ArcTheory]

lemma price_Lm (s t) : Price (2*hVal) (L D i G (mer s) (mer t)) := by
  rw [Lm]
  tune_price [g.db,g.price_q,g.shift]; tune_time

lemma dg (a j k) :
    D a (G j k) = q D i G a * G j k + l i j * L D i G a k + l i k * L D i G a j := by
  cases j using frameCases i <;> cases k using frameCases i <;>
    simp only [l, L, Matrix.of_apply, frame_u, frame_v, frame_m, uv_eq G, um_eq G, g.vu_eq,
      g.mu_eq, g.vv, g.vm, g.mv_eq, vu, mu, ↓reduceIte, zero_mul, one_mul, add_zero,
      map_zero, mul_zero, g.p_der, add_sub_cancel, g.screen]
  simp only [← ee_half, EE.half]
  tensor_ring over ℚ

end Deck

variable {k : Note} {z ζ : R} {h : Mat}

namespace Stage

variable (s : Stage D i G k z ζ h)

local notation "𝒰" => (G⁻¹)
local notation "𝒬" => (q D i G)
local notation "𝓛" => (L D i G)

include s

omit s in
lemma select {a} (n : a ≠ ux i) (c) : Select D h 𝒬 (l i) 𝓛 a c := by
  constructor <;> simp [l, n]

lemma select_v (a) : Select D h 𝒬 (l i) 𝓛 a (vx i) := by
  constructor <;> simp [l, s.qv, s.gauge.row, Lv, s.vL]

variable [ArcTheory]

lemma pp : PP D 𝒰 G h 𝒬 (l i) (ξ i G) 𝓛 where
  symm := s.symm
  inv := s.metric.inv_mul
  hs := s.gauge.symm
  dg := s.dg
  dq := s.dq
  dual _ := by simp [l, s.col_u, ξ]
  xq := by rw [xi_sum, s.qv, mul_zero]
  xl := by rw [xi_sum]; simp [l]
  xh _ := by rw [xi_sum, s.gauge.row, mul_zero]
  xdh _ _ := by rw [xi_sum, s.gauge.row, map_zero, mul_zero]
  xL _ := by rw [xi_sum, s.vL, mul_zero]
  xR _ := by rw [xi_sum, Lv, mul_zero]

end Stage

def debris (D : Kit) (i : Hand) (G h : Mat) :=
  pairVec G⁻¹ (q D i G) (C D G⁻¹ h) -
    pairVec G⁻¹ (q D i G) (H G⁻¹ h (q D i G))

namespace Stage

variable (s : Stage D i G k z ζ h)

local notation "𝒰" => (G⁻¹)
local notation "𝒬" => (q D i G)
local notation "𝓛" => (L D i G)
local notation "𝒯" => (tau 𝒰 h)
local notation "𝒞" => (C D 𝒰 h)
local notation "𝓗" => (H 𝒰 h 𝒬)
local notation "𝒮" => (Ricci.spin D 𝒰 h (ξ i G) 𝓛)
local notation "𝓔" => (debris D i G h)
local notation "𝒦" => (key D 𝒰 G h)

include s

lemma Cv : 𝒞 (vx i) = -(D (vx i) 𝒯) := by simp [C, s.gauge.row]

variable [ArcTheory]

lemma row_after (a) :
    (𝒦 - stretch D 𝒞) (vx i) a = G (vx i) a * 𝓔 := by
  rw [Matrix.sub_apply, s.pp.key_pp (select (vu i) a) (s.select_v a)]
  simp [stretch, box, Ricci.spin, H, s.gauge.row, s.vL, Lv, s.qv, debris]

lemma chord_tau : Chord k 𝒯 := by
  simp only [tau, EE.pair, ee_half]
  tune_play [s.chord,s.fixed_inv]

lemma chord_C (a) : Chord k (𝒞 a) := by
  unfold C
  tune_play [s.sound,s.chord,s.fixed_inv,s.chord_tau]

lemma row (a) :
    𝒦 (vx i) a = z * (𝒞 a - D a 𝒯) + G (vx i) a * 𝓔 := by
  have e := s.row_after a
  rw [Matrix.sub_apply, stretch, Matrix.of_apply, s.Cv, map_neg,
    D.commute, sub_eq_iff_eq_add] at e
  rw [e, s.tone.law (s.chord_C _), s.tone.law (s.sound.chord _ s.chord_tau)]
  ring

lemma curl_screen :
    curl i D ζ 𝒦 = pane (𝒦 - stretch D 𝒞) := by
  rw [← curl_pane i (D := D) (ζ := ζ)
    (by rw [s.row_after, s.vv, zero_mul])
    (fun _ => by rw [s.row_after, s.vm, zero_mul])]
  rw [map_sub, curl_stretch i s.sound s.tone s.chord_C, sub_zero]

/-! ## Constraint estimates -/

lemma tau_eq :
    2 * 𝒯 = EE.pair (pane 𝒰) (pane h) := by
  rw [tau, ee_half, ← mul_assoc, two_half, one_mul]
  unfold EE.pair
  simp only [sum_ix i, s.row_u, s.col_u, s.gauge.row, s.gauge.col, pane_apply, uv, mv,
    ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]

variable {r : ℝ} (w : Price r h)

include w

lemma price_tau : Price r 𝒯 := by
  simp only [tau, EE.pair, ee_half]
  tune_price [s.inv,w]; simp

lemma price_C : Price r 𝒞 := by
  unfold C; tune_price [s.inv,w,s.sound,s.price_tau w]; simp

lemma price_H : Price (r + hVal + εVal) 𝓗 := by
  unfold H; tune_price [s.inv,s.price_q,w]; price []

lemma price_debris : Price (r + hVal + εVal) 𝓔 := by
  unfold debris pairVec
  tune_price [s.inv,s.price_q,s.price_C w,s.price_H w]
  price []

lemma tau_anis : Price (r + 2*hVal) (2 * 𝒯 - d i G * tr h) := by
  have e : 2 * 𝒯 - d i G * tr h = EE.pair (pane 𝒰 - d i G • 1) (pane h) := by
    rw [s.tau_eq]
    simp only [EE.pair, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pane_apply,
      Matrix.one_apply, tr]
    tensor_ring over ℚ
  rw [e]; unfold EE.pair
  tune_price [s.inv_anis,w]; price []

lemma tau_flat : Price (r + hVal) (2 * 𝒯 - tr h) := by
  have e : 2 * 𝒯 - tr h = (2 * 𝒯 - d i G * tr h) + (d i G - 1) * tr h := by ring
  rw [e]; tune_price [s.tau_anis w,s.d_flat,price_tr w]; price []

omit w [ArcTheory] in
lemma cross_eq (j) :
    cross i D z h j = (∑ a, ∑ c, base i G a c * D a (h j c)) - D j (tr h) := by
  have e (a c) : base i G a c * D a (h j c) = eta a c * D a (h j c) := by
    rw [base, Matrix.of_apply]
    by_cases hc : c = vx i
    · subst c; rw [s.gauge.col, map_zero, mul_zero, mul_zero]
    · simp [hc]
  simp only [e, eta_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, cross, tr, pane_apply]
  rw [sum_ix i]
  simp only [flip_u, flip_v, flip_m, s.gauge.col, map_zero, zero_add,
    s.tone.law (s.chord _ _)]
  simp_rw [s.gauge.symm.apply j]

lemma row_error (j) : Price (r + hVal) (𝒦 (vx i) j - z * cross i D z h j) := by
  rw [s.row, add_sub_right_comm, ← mul_sub, s.cross_eq]
  have e : 𝒞 j - D j 𝒯 = (∑ a, ∑ c, 𝒰 a c * D a (h j c)) - D j (2 * 𝒯) := by
    rw [C, two_mul, map_add]; abel
  rw [e]
  tune_price +contrast [s.tone.price,s.inv_base,s.sound,w,s.tau_flat w,s.price,s.price_debris w]
  price []

section SmallTrace

variable (t : Price (r + hVal) (tr h))
include t

lemma tau_flat_sharp : Price (r + 2*hVal) (2 * 𝒯 - tr h) := by
  have e : 2 * 𝒯 - tr h = (2 * 𝒯 - d i G * tr h) + (d i G - 1) * tr h := by ring
  rw [e]; tune_price [s.tau_anis w,s.d_flat,t]; price []

lemma tau_small : Price (r + hVal) 𝒯 := by
  have e : 𝒯 = ((2 * 𝒯 - tr h) + tr h) * half := by
    linear_combination -𝒯 * two_half
  rw [e]; tune_price [s.tau_flat w,t]; simp

lemma vv_error :
    Price (r + 2*hVal) (𝒦 (vx i) (vx i) - z * cross i D z h (vx i)) := by
  rw [s.row, s.Cv, s.vv, zero_mul, add_zero, ← mul_sub, s.cross_eq]
  simp only [s.gauge.row, map_zero, mul_zero, Finset.sum_const_zero]
  have e : -D (vx i) 𝒯 - D (vx i) 𝒯 - (0 - D (vx i) (tr h)) =
      -D (vx i) (2 * 𝒯 - tr h) := by rw [map_sub, two_mul, map_add]; abel
  rw [e]; tune_price [s.tone.price,s.sound,s.tau_flat_sharp w t]; simp

end SmallTrace

/-! ## Helicity splitting -/

omit w

local notation "Aₘ" => (pane 𝓛 - (pane 𝓛)ᵀ)
local notation "ω" => (rotation D i G)

lemma spin_screen (a c) :
    𝒮 (mer a) (mer c) =
      d i G * z * (Aₘ * pane 𝒰 * pane h) a c := by
  simp only [Ricci.spin, mul_assoc, ← Finset.mul_sum, xi_sum, s.tone.law (s.chord _ _)]
  simp only [sum_ix i, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, pane_apply,
    s.row_u, s.col_u, s.gauge.col, Lv, s.vL, sub_self, zero_mul, mul_zero, uv, mv,
    ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
  tensor_ring over ℚ [s.gauge.symm.apply]

omit s [ArcTheory] in
@[tune_rule] lemma price_spin : Price 0 RawVac.spin := by
  unfold RawVac.spin; tune_price (cap := 0) []; simp

lemma price_A : Price (2*hVal) Aₘ := by
  have hx : Price (2*hVal) (pane 𝓛) := s.price_Lm
  tune_price [hx]; simp

lemma diff_A : Price (2*hVal + εVal) (Aₘ - ω • RawVac.spin) := by
  intro a c
  have e : (Aₘ - ω • RawVac.spin) a c =
      𝒬 (mer c) * b i G a - 𝒬 (mer a) * b i G c := by
    cases a using both <;> cases c using both <;>
      simp [rotation, pane_apply, RawVac.spin, Lm, -Soft.mer_0, -Soft.mer_1] <;> ring
  rw [e]
  tune_price [s.price_q,s.shift]; tune_time

include w

lemma diff_spin (a c) :
    Price (r + 2*hVal + εVal)
      (𝒮 (mer a) (mer c) - ω * z * (RawVac.spin * pane h) a c) := by
  have e : ω * z * (RawVac.spin * pane h) a c =
      1 * z * (((ω • RawVac.spin) * (1 : Scr)) * pane h) a c := by
    rw [one_mul, mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [s.spin_screen, e]
  tune_price +contrast [s.d_flat,s.tone.price,s.price_A,s.diff_A,s.price_rotation,s.inv,
    s.screen_base,w]
  price []

omit [Request] [Design] [Block] [Radii.Spec] [Arts] [ArcTheory] w s in
private lemma reprice {α : Type} [Prices α] {r : ℝ} {x : α} (y : α)
    (e : x = y) (h : Price r y) : Price r x := e ▸ h

lemma projected (t : Price (r + hVal) (tr h)) :
    Price (r + 2*hVal + εVal)
      (curl i D ζ 𝒦 + (pane h).map (box D 𝒰) -
       (ω * z) • (RawVac.spin * pane h + (RawVac.spin * pane h)ᵀ) -
       (p i G * 𝓔) • 1) := by
  intro a c
  rw [s.curl_screen]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, pane_apply, Matrix.map_apply, Matrix.transpose_apply, stretch, Matrix.of_apply]
  rw [s.pp.key_pp (select (mu _ _) _) (select (mu _ _) _), xi_sum]
  refine reprice (
    (𝒮 (mer a) (mer c) - ω * z * (RawVac.spin * pane h) a c) +
    (𝒮 (mer c) (mer a) - ω * z * (RawVac.spin * pane h) c a) +
    𝒬 (mer a) * 𝓗 (mer c) + 𝒬 (mer c) * 𝓗 (mer a) -
    pairVec 𝒰 𝒬 𝒬 * h (mer a) (mer c) +
    (𝓛 (mer a) (mer c) + 𝓛 (mer c) (mer a)) * (d i G * D (vx i) 𝒯) +
    (pane G - p i G • 1) a c * 𝓔) ?_ ?_
  · simp only [debris, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pane_apply]
    tensor_ring over ℚ
  · unfold pairVec
    tune_price [s.diff_spin w,s.price_q,s.price_H w,s.inv,w,s.price_Lm,s.price_d,
      s.sound,s.tau_small w t,s.anis,s.price_debris w]
    price []

end Stage

/-! ## The scalar operator -/

variable {U : Mat} {r : ℝ} {x : R}

lemma box_add (x y) : box D U (x+y) = box D U x + box D U y := by
  simp only [box, map_add, mul_add, Finset.sum_add_distrib]

lemma box_scalar (s : Sound D) (w x) :
    box D U (R.c w * x) = R.c w * box D U x := by
  have e (j x) : D j (R.c w * x) = R.c w * D j x := by
    rw [Derivation.leibniz, s.const, smul_zero, add_zero, smul_eq_mul]
  simp only [box, e, mul_left_comm (U _ _) (R.c w), Finset.mul_sum]

lemma price_box (s : Sound D) (g : Price 0 U) (w : Price r x) :
    Price r (box D U x) := by unfold box; tune_price [s,g,w]; simp

lemma chord_box (s : Sound D) (g : ∀ j l, Chord 0 (U j l)) (w : Chord k x) :
    Chord k (box D U x) := by unfold box; tune_play [s,g,w]

def lap (D : Kit) (x : R) := ∑ a, D (mer a) (D (mer a) x)

lemma box_eta (i) (x : R) :
    box D eta x = 2 * D (vx i) (D (ux i) x) + lap D x := by
  simp only [box, ← map_sum, eta_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [sum_ix i]
  simp only [flip_u, flip_v, flip_m, D.commute (ux i) (vx i), two_mul, lap]

lemma Deck.box_base (s : Deck D i G) (x : R) :
    box D (base i G) x = box D eta x - G (ux i) (ux i) * D (vx i) (D (vx i) x) := by
  simp only [box, base, Matrix.of_apply, sub_mul, map_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul, apply_ite (D _), map_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Derivation.leibniz, s.parallel, smul_zero, add_zero, smul_eq_mul]

section

variable [ArcTheory]

lemma Deck.box_leading (s : Deck D i G)
    (t : Tone D k (vx i) z ζ) {u}
    (c : Chord k x) (w : Price r x) (e : D (ux i) x = u * x) :
    Price (r + hVal)
      (box D G⁻¹ x - (lap D x + (2*z*u - G (ux i) (ux i) * z^2) * x)) := by
  have f : box D (base i G) x =
      lap D x + (2*z*u - G (ux i) (ux i) * z^2) * x := by
    rw [s.box_base, box_eta i, t.law (s.sound.chord _ c),
      t.law (s.sound.chord _ c), t.law c, e]
    ring
  rw [← f]; unfold box
  tune_price +contrast [s.sound,s.inv_base,w]; price []

/-- Scalar equation through spin order. -/
theorem Stage.helicity (s : Stage D i G k z ζ h) (w : Price r h)
    (t : Price (r + hVal) (tr h)) (a) :
    Price (r + 2*hVal + εVal)
      (hel (curl i D ζ (key D G⁻¹ G h)) a -
        (-box D G⁻¹ (hel (pane h) a) +
         2 * rotation D i G * z * Screen.turn a * hel (pane h) a)) := by
  have e := price_hel (s.projected w t) a
  rw [map_sub, map_sub, map_add, map_smul, map_smul, hel_one, smul_zero, sub_zero,
    map_add, hel_transpose, Pi.sub_apply, Pi.add_apply,
    ← map_hel box_add (box_scalar s.sound), Pi.smul_apply, Pi.add_apply, spin_hel,
    smul_eq_mul] at e
  convert e using 1
  ring

/-- For mixed modes (both null frequencies are good and meridian
derivatives are smaller) the equation is noncharacteristic. -/
theorem Stage.mixed (s : Stage D i eta k z ζ h)
    (w : Price r h) {u}
    (e : ∀ x, Chord k x → D (ux i) x = u * x)
    (mer_small : ∀ x, Price r x → ∀ a, Price (r + hVal) (D (mer a) x)) (a) :
    Price (r + hVal)
      (hel (curl i D ζ (key D eta eta h)) a + 2 * z * u * hel (pane h) a) := by
  have h₁ := s.helicity (r := r - hVal) (w.mono (by price []))
    (by simpa using price_tr w) a
  have c : Chord k (hel (pane h) a) := by tune_play [s.chord]
  rw [eta_inv, rotation_eta, box_eta i, s.tone.law (s.sound.chord _ c), e _ c] at h₁
  have h₂ : Price (r + hVal) (lap D (hel (pane h) a)) :=
    Price.sum fun _ _ => mer_small _ (by tune_play [s.sound,w]) _
  have h₃ := (h₁.mono (show r + hVal ≤ _ by price [])).sub h₂
  convert h₃ using 1
  ring

end

/-! ## Making the pp background -/

def prepare (i : Hand) (G : Mat) (u : R) (E : Scr) : Mat :=
  Matrix.of <| frame i
    (frame i (G (ux i) (ux i)) u (b i G))
    (frame i u 0 0)
    (fun a => frame i (b i G a) 0 ((u • (1+E)) a))

variable {u : R} {E : Scr}

lemma prep_u (a) : prepare i G u E (ux i) a =
    frame i (G (ux i) (ux i)) u (b i G) a := by simp [prepare]
lemma prep_v (a) : prepare i G u E (vx i) a = frame i u 0 0 a := by simp [prepare]
lemma prep_m (t a) : prepare i G u E (mer t) a =
    frame i (b i G t) 0 ((u • (1+E)) t) a := by simp [prepare]

lemma prep_p : p i (prepare i G u E) = u := by simp [p, prep_u]
lemma prep_pane : pane (prepare i G u E) = u • (1+E) :=
  Matrix.ext fun _ _ => by rw [pane_apply, prep_m, frame_m]
lemma prep_b : b i (prepare i G u E) = b i G := by funext t; rw [b, prep_u, frame_m]

lemma prep_symm (e : E.IsSymm) : (prepare i G u E).IsSymm := by
  ext1 a c
  cases a using frameCases i <;> cases c using frameCases i <;>
    simp only [Matrix.transpose_apply, prep_u, prep_v, prep_m, frame_u, frame_v, frame_m,
      Pi.zero_apply]
  exact ((Matrix.isSymm_one.add e).smul u).apply _ _

lemma prep_chord (g : Slow G) (v : Chord 0 u) (e : ∀ a c, Chord 0 (E a c)) (a c) :
    Chord 0 (prepare i G u E a c) := by
  cases a using frameCases i <;> cases c using frameCases i <;>
    simp only [prep_u, prep_v, prep_m, frame_u, frame_v, frame_m, Pi.zero_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, b] <;>
    tune_play [g.fixed,v,e]

lemma prep_paired (g : Paired false G) (v : Echo false false u)
    (e : ∀ a c, Echo false false (E a c)) :
    Paired false (prepare i G u E) := by
  unfold Paired at g
  intro a c
  cases a using frameCases i <;> cases c using frameCases i <;>
    simp only [prep_u, prep_v, prep_m, frame_u, frame_v, frame_m, Pi.zero_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, b] <;>
    tune_play [g,v,e]

lemma prep_match
    (g : Slow G) (flat : Price (hVal+εVal) (u-1)) (small : Price (2*hVal) E)
    (uv' : Price (2*hVal + εVal) (p i G - u))
    (vv' : Price (2*hVal + εVal) (G (vx i) (vx i)))
    (vm' : ∀ a, Price (2*hVal + εVal) (G (vx i) (mer a)))
    (mm : Price (2*hVal + εVal) (pane G - u • 1 - E)) :
    Price (2*hVal + εVal) (G - prepare i G u E) := by
  have h : Price (2*hVal + εVal) (pane G - u • (1+E)) := by
    have e : pane G - u • (1+E) = (pane G - u • 1 - E) - (u - 1) • E := by
      rw [smul_add, sub_smul, one_smul]; abel
    rw [e]
    tune_price [mm,flat,small]
    tune_time
  intro a c
  cases a using frameCases i <;> cases c using frameCases i <;>
    simp only [Matrix.sub_apply, prep_u, prep_v, prep_m, frame_u, frame_v, frame_m,
      Pi.zero_apply, b, sub_zero, sub_self]
  · exact .zero
  · exact uv'
  · exact .zero
  · rw [g.symm.apply]; exact uv'
  · exact vv'
  · exact vm' _
  · rw [g.symm.apply, sub_self]; exact .zero
  · rw [g.symm.apply]; exact vm' _
  · exact h _ _

variable [ArcTheory]

lemma prep_deck (g : Slow G) (s : Sound D)
    (fixed : ∀ x, Chord 0 x → D (vx i) x = 0)
    (flat : Price (hVal+εVal) (u-1)) (small : Price (2*hVal) E)
    (shift : Price hVal (b i G))
    (db : ∀ a t, Price (2*hVal) (D (mer a) (b i G t)))
    (v : Chord 0 u) (aff : ∀ a c, D a (D c u) = 0)
    (symm : E.IsSymm) (const : ∀ a c, E a c ∈ R.c.range)
    (fit : Price (2*hVal + εVal) (G - prepare i G u E)) :
    Deck D i (prepare i G u E) := by
  have bright : Bright u := flat.high (by tune_time)
  have ch : ∀ a c, Chord 0 (prepare i G u E a c) :=
    prep_chord g v fun a c => by obtain ⟨_,e⟩ := const a c; rw [← e]; tune_play []
  refine
    { toPoise := g.perturb (by simpa using (fit.high (by tune_time)).neg)
      symm := prep_symm symm
      fixed := ch
      sound := s
      vv := by rw [prep_v, frame_v]
      vm := fun _ => by rw [prep_v, frame_m]; rfl
      flat := by simpa only [prep_p]
      anis := ?_
      shift := by simpa only [prep_b]
      db := by simpa only [prep_b]
      parallel := fun a c => fixed _ (ch a c)
      affine := by simpa only [prep_p]
      screen := ?_ }
  · rw [prep_pane, prep_p, smul_add, add_sub_cancel_left]
    simpa using bright.price.smul small
  · intro a c t
    rw [prep_m, frame_m, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz]
    have n : D a ((1+E) c t) = 0 := by
      obtain ⟨_,e⟩ := const c t
      rw [Matrix.add_apply, Matrix.one_apply, map_add, ← e, s.const, add_zero]
      split <;> simp
    rw [n, smul_zero, zero_add, smul_eq_mul, q, d, prep_p]
    tensor_ring over ℚ [Ring.inverse_mul_cancel u bright.unit]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Solo
