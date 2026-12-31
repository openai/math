module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Wind

/-!
# Two-power Euler coefficients (PRS I.C.3, I.C.5; SB Rb5.3)

Coordinate x = −q, approaching the primary horizon from x>0.
Set s = x^.01, t = x^(b−.99), P = x^b. Use weighted
`PacketState`:

    u, s^30 w, s^50 d, tr, s^10 ta.

Express the Euler coefficients in a form manifestly holomorphic
in independent (s, t) on a bidisk. This permits complex amplitudes
through vacuum, even with Re b slightly less than 1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Function Wing Polaris Sphere
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

variable {m : ℕ}

public abbrev Field (m : ℕ) := PacketState m →L[ℂ] PacketState m

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

public theorem link {a : X → F →L[ℂ] G} {b : X → E →L[ℂ] F}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x) :
    DifferentiableAt ℂ (fun t => via (a t) (b t)) x :=
  ha.clm_comp hb

public theorem joint {a : X → E →L[ℂ] F} {b : X → E →L[ℂ] G}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x) :
    DifferentiableAt ℂ (fun t => joinL (a t) (b t)) x :=
  (ContinuousLinearMap.prodL (𝕜 := ℂ) (E := E) (F := F) (G := G) ℂ).differentiableAt.comp x (ha.prodMk hb)

public theorem feed {a : F → G} (ha : ContDiff ℂ ω a) {b : X → F}
    (hb : DifferentiableAt ℂ b x) : DifferentiableAt ℂ (fun t => a (b t)) x :=
  (ha.differentiable (by decide) _).comp x hb

end

@[expose] public section

/-- Scaling the five slots. -/
def stripe (a b c d : ℂ) : Field m := (wheel m).scale a b c d

theorem stripe_apply (a b c d : ℂ) (v : PacketState m) :
    stripe a b c d v =
    ((a • v.1.1, b • v.1.2.1, c • v.1.2.2), a • v.2.1, d • v.2.2) := rfl

def weight (s : ℂ) : Field m := stripe 1 (s^30) (s^50) (s^10)

theorem weight_apply (s : ℂ) (v : PacketState m) :
    weight s v = ((v.1.1, s^30 • v.1.2.1, s^50 • v.1.2.2), v.2.1, s^10 • v.2.2) := by
  rw [weight, stripe_apply, one_smul, one_smul]

def inertia : Field m := stripe 0 0.3 0.5 0.1

def diagonal (b lam : ℂ) : Field m :=
  stripe 0 0.3 (b*(1+lam)-0.5) (b*(1+lam)+0.1)

def first : PacketState m →L[ℂ] Polar m := via fstL fstL
def second : PacketState m →L[ℂ] Data m := via fstL (via sndL fstL)
def third : PacketState m →L[ℂ] TF m := via sndL (via sndL fstL)
def clear : PacketState m →L[ℂ] BandData m := via fstL sndL
def deep : PacketState m →L[ℂ] BandData m := via sndL sndL

/-- s^50 times metric state. -/
def mild (s : ℂ) : PacketState m →L[ℂ] State m :=
  joinL (s^50 • first) (joinL (s^20 • second) third)

theorem mild_apply (s : ℂ) (v : PacketState m) :
    mild s v = (s^50 • v.1.1, s^20 • v.1.2.1, v.1.2.2) := rfl

theorem mild_weight (s : ℂ) (v : PacketState m) :
    mild s (weight s v) = s^50 • v.1 := by
  rw [mild_apply, weight_apply, smul_smul, ← pow_add]
  rfl

theorem diff_mild : Differentiable ℂ (mild (m := m)) :=
  fun _ => joint ((differentiableAt_id.fun_pow _).fun_smul (differentiableAt_const _))
    (joint ((differentiableAt_id.fun_pow _).fun_smul (differentiableAt_const _))
      (differentiableAt_const _))

end

private def trLoad (T : Instrument m) :=
  via T.load (joinL first clear)

private def taLoad (s t : ℂ) (B : Instrument m) :=
  via B.load (joinL ((s^109*t) • first) deep)

/-- s^120 times pressure. -/
private def totalLoad (s t : ℂ) (T B : Instrument m) :=
  s^120 • trLoad T + via (zoom (s^9*t) (s^109*t) (s^209*t)) (taLoad s t B)

/-- Just the third slot, without any scaling. -/
private def lastLoad (s t : ℂ) (T B : Instrument m) :=
  via (via sndL sndL) (trLoad T + (s^89*t) • taLoad s t B)

/-- For p already squeezed by s²: corresponding s²-scaled
w evolution operator. -/
private def ew (s lam : ℂ) (p : Params) :=
  evolveW (m := m) lam p + (s^2-1) • evolveW lam (p.squeeze 0)

private def impulse (s : ℂ) (p : Params) :=
  drive (m := m) p + (s^2-1) • drive (p.squeeze 0)

/-- Rows before dividing by k. -/
private def uRow (s : ℂ) (p : Params) :=
  s^50 • via (du (m := m) p.l) (mild s)

private def wRow (s t lam : ℂ) (p : Params) (T B : Instrument m) :=
  s^8 • via (ew s lam p) (joinL (s^70 • mild s) (totalLoad s t T B))

private def dRow (s t lam : ℂ) (p : Params) (T B : Instrument m) :=
  (-alpha lam p) • third +
    s^18 • via (impulse s p)
      (joinL (s^30 • first) (joinL second (s^30 • lastLoad s t T B)))

private def trRow (s lam : ℂ) (T : Instrument m) :=
  s^100 • via (T.wheel lam) clear + s^50 • via T.spray (mild s)

private def taRow (s t lam : ℂ) (B : Instrument m) :=
  via (B.wheel lam) deep +
    (s^9*t) • via B.spray (joinL first (s^50 • via sndL (mild s)))

private def rows (s t lam : ℂ) (p : Params) (T B : Instrument m) :=
  joinL (joinL (uRow s p) (joinL (wRow s t lam p T B) (dRow s t lam p T B)))
    (joinL (trRow s lam T) (taRow s t lam B))

/-- Euler operator at power arguments s, t, given the s²-squeezed
metric parameters and the two normalized instruments. -/
public def coefficient (s t lam : ℂ) (p : Params) (T B : Instrument m) : Field m :=
  inertia + p.k⁻¹ • rows s t lam p T B
section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

variable {s t l : X → ℂ} {p : X → Params} {T B : X → Instrument m}

variable (hs : DifferentiableAt ℂ s x) (ht : DifferentiableAt ℂ t x)
    (hl : DifferentiableAt ℂ l x) (hp : DifferentiableAt ℂ p x)
    (hT : DifferentiableAt ℂ T x) (hB : DifferentiableAt ℂ B x)

include hp in
private theorem diff_squeeze :
    DifferentiableAt ℂ (fun y => (p y).squeeze 0) x :=
  hp.fst.prodMk (hp.snd.fst.prodMk (hp.snd.snd.fst.prodMk
    (((differentiableAt_const _).fun_mul hp.snd.snd.snd.fst).prodMk
      ((differentiableAt_const _).fun_mul hp.snd.snd.snd.snd))))

include hl hT in
private theorem diff_wheel :
    DifferentiableAt ℂ (fun y => (T y).wheel (l y)) x :=
  (((differentiableAt_const _).fun_add hl).fun_smul hT.snd.snd.fst).fun_sub hT.snd.snd.snd

include hs ht hB
private theorem diff_taLoad :
    DifferentiableAt ℂ (fun y => taLoad (s y) (t y) (B y)) x :=
  link hB.fst (joint (((hs.fun_pow _).fun_mul ht).fun_smul (differentiableAt_const _))
    (differentiableAt_const _))

include hT

private theorem diff_totalLoad :
    DifferentiableAt ℂ (fun y => totalLoad (s y) (t y) (T y) (B y)) x := by
  have d n := (hs.fun_pow n).fun_mul ht
  exact ((hs.fun_pow _).fun_smul (link hT.fst (differentiableAt_const _))).fun_add
    (link (feed cd_zoom ((d _).prodMk ((d _).prodMk (d _)))) (diff_taLoad hs ht hB))

private theorem diff_lastLoad :
    DifferentiableAt ℂ (fun y => lastLoad (s y) (t y) (T y) (B y)) x :=
  link (differentiableAt_const _)
    ((link hT.fst (differentiableAt_const _)).fun_add
      (((hs.fun_pow _).fun_mul ht).fun_smul (diff_taLoad hs ht hB)))

include hp hl

private theorem diff_w :
    DifferentiableAt ℂ (fun y => wRow (s y) (t y) (l y) (p y) (T y) (B y)) x :=
  (hs.fun_pow _).fun_smul
    (link ((feed contDiff_evolveW (hl.prodMk hp)).fun_add
      (((hs.fun_pow _).fun_sub (differentiableAt_const _)).fun_smul
        (feed contDiff_evolveW (hl.prodMk (diff_squeeze hp)))))
          (joint ((hs.fun_pow _).fun_smul ((diff_mild _).comp x hs))
            (diff_totalLoad hs ht hT hB)))

private theorem diff_d :
    DifferentiableAt ℂ (fun y => dRow (s y) (t y) (l y) (p y) (T y) (B y)) x := by
  have a : DifferentiableAt ℂ (fun y => alpha (l y) (p y)) x :=
    ((hl.fun_add hp.snd.fst).fun_add (differentiableAt_const _)).fun_sub
      (hp.fst.fun_mul hp.snd.snd.fst)
  have d := (feed (contDiff_drive (m := m)) hp).fun_add
    (((hs.fun_pow 2).fun_sub (differentiableAt_const 1)).fun_smul
      (feed contDiff_drive (diff_squeeze hp)))
  exact (a.fun_neg.fun_smul (differentiableAt_const _)).fun_add
    ((hs.fun_pow _).fun_smul (link d
      (joint ((hs.fun_pow _).fun_smul (differentiableAt_const _)) (joint (differentiableAt_const _)
        ((hs.fun_pow _).fun_smul (diff_lastLoad hs ht hT hB))))))

public theorem diff_coefficient (ne : (p x).k ≠ 0) :
    DifferentiableAt ℂ (fun y => coefficient (s y) (t y) (l y) (p y) (T y) (B y)) x := by
  have d := (diff_mild (m := m) _).comp x hs
  refine (differentiableAt_const _).fun_add ((hp.snd.fst.fun_inv ne).fun_smul
    (joint (joint ?_ (joint (diff_w hs ht hl hp hT hB) (diff_d hs ht hl hp hT hB))) (joint ?_ ?_)))
  · exact (hs.fun_pow _).fun_smul (link (feed contDiff_du hp.snd.snd.fst) d)
  · exact ((hs.fun_pow _).fun_smul (link (diff_wheel hl hT) (differentiableAt_const _))).fun_add
      ((hs.fun_pow _).fun_smul (link hT.snd.fst d))
  · exact (link (diff_wheel hl hB) (differentiableAt_const _)).fun_add
      (((hs.fun_pow _).fun_mul ht).fun_smul (link hB.snd.fst (joint (differentiableAt_const _)
        ((hs.fun_pow _).fun_smul (link (differentiableAt_const _) d)))))

end

section

variable (s t lam : ℂ) (p : Params) (T B : Instrument m)

public theorem transverse (v : PacketState m) :
    (coefficient s t lam p T B v).2.1 =
      p.k⁻¹ • (s^100 • T.wheel lam v.2.1 + s^50 • T.spray (mild s v)) := by
  change (0 : ℂ) • v.2.1 + _ = _
  rw [zero_smul, zero_add]
  rfl

private theorem rows_apply (v : PacketState m) :
    rows s t lam p T B v =
    ((uRow s p v, wRow s t lam p T B v, dRow s t lam p T B v),
      trRow s lam T v, taRow s t lam B v) := rfl

private theorem via_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (b : F →L[ℂ] G) (a : E →L[ℂ] F) (v : E) : via b a v = b (a v) := rfl

private theorem join_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (a : E →L[ℂ] F) (b : E →L[ℂ] G) (v : E) : joinL a b v = (a v, b v) := rfl

private theorem third_eq (v : PacketState m) : third v = v.1.2.2 := rfl
private theorem deep_eq (v : PacketState m) : deep v = v.2.2 := rfl

public theorem at_zero {b : ℂ} (ne : b ≠ 0) (hq : p.q = 0) (hk : p.k = -b⁻¹)
    (hw : ∀ v, B.wheel lam v = (-(1+lam)) • v) :
    coefficient 0 0 lam p T B = diagonal b lam := by
  apply ContinuousLinearMap.ext
  intro v
  rw [coefficient, add_apply, inertia, smul_apply, stripe_apply, rows_apply, diagonal, stripe_apply]
  have d : 0.5 + p.k⁻¹ * (-alpha lam p) = b*(1+lam)-0.5 := by
    rw [alpha, hq, hk, inv_neg, inv_inv]
    linear_combination -mul_inv_cancel₀ ne
  have ta : 0.1 + p.k⁻¹ * (-(1+lam)) = b*(1+lam)+0.1 := by rw [hk, inv_neg, inv_inv]; ring
  simp only [uRow, wRow, dRow, trRow, taRow, zero_pow (by decide : 50 ≠ 0),
    zero_pow (by decide : 8 ≠ 0), zero_pow (by decide : 18 ≠ 0),
    zero_pow (by decide : 100 ≠ 0), mul_zero, zero_smul, add_zero, zero_apply,
    smul_apply, via_apply, hw, deep_eq, third_eq, Prod.smul_mk, Prod.mk_add_mk,
    smul_zero, smul_smul, ← add_smul, d, ta]

private theorem tr_weight (v : PacketState m) :
    trLoad T (weight s v) = T.load (v.1.1, v.2.1) := by rw [weight_apply]; rfl

private theorem ta_weight (v : PacketState m) :
    taLoad s t B (weight s v) = s^10 • B.load ((s^99*t) • v.1.1, v.2.2) := by
  rw [← map_smul, Prod.smul_mk, smul_smul, ← mul_assoc, ← pow_add, weight_apply]
  rfl

private theorem total_weight (ne : s ≠ 0) (v : PacketState m) :
    totalLoad s t T B (weight s v) = s^120 • load (s^100) (s^99*t) T B v := by
  rw [totalLoad, add_apply, smul_apply, tr_weight, via_apply, ta_weight, map_smul,
    load, smul_add, zoom_apply, zoom_apply]
  have a : s^120 * (s^99*t/(s^100)^2) = s^10 * (s^9*t) := by field_simp
  have b : s^120 * (s^99*t/s^100) = s^10 * (s^109*t) := by field_simp
  have c : s^120 * (s^99*t) = s^10 * (s^209*t) := by ring
  simp only [Prod.smul_mk, smul_smul, a, b, c]

private theorem last_aux (a b : Source m) (x y z : ℂ) :
    via sndL sndL (a + z • b) = (a + zoom x y z b).2.2 := rfl

private theorem last_weight (v : PacketState m) :
    lastLoad s t T B (weight s v) = (load (s^100) (s^99*t) T B v).2.2 := by
  rw [lastLoad, via_apply, add_apply, smul_apply, tr_weight, ta_weight, smul_smul,
    show s^89*t*s^10=s^99*t by ring]
  rw [load]
  exact last_aux ..

private theorem ew_eq :
    ew (m := m) s lam (p.squeeze (s^2)) = s^2 • evolveW lam p := by
  rw [evolveW_squeeze, ew]
  simp only [Params.squeeze, Params.q, Params.k, Params.l, Params.dl, Params.dk, zero_mul]

private theorem impulse_eq :
    impulse (m := m) s (p.squeeze (s^2)) = s^2 • drive p := by
  rw [drive_squeeze, impulse]
  simp only [Params.squeeze, Params.q, Params.k, Params.l, Params.dl, Params.dk, zero_mul]

local notation "sq" => p.squeeze (s^2)
local notation "load₀" => load (s^100) (s^99*t) T B

private theorem w_eq (ne : s ≠ 0) (v : PacketState m) :
    wRow s t lam sq T B (weight s v) =
      s^130 • evolveW lam p (v.1, load₀ v) := by
  rw [wRow, smul_apply, via_apply, ew_eq, smul_apply, join_apply, smul_apply,
    mild_weight, total_weight _ _ _ _ ne, smul_smul (s^70), ← pow_add]
  change s^8 • s^2 • evolveW lam p (s^120 • (v.1, load₀ v)) = _
  rw [map_smul, smul_smul, smul_smul, ← pow_add, ← pow_add]

private theorem d_eq (v : PacketState m) :
    dRow s t lam sq T B (weight s v) =
      s^50 • (-alpha lam p • v.1.2.2 + drive p (v.1.1, v.1.2.1, (load₀ v).2.2)) := by
  rw [dRow, add_apply, smul_apply, smul_apply, via_apply, impulse_eq, smul_apply,
    join_apply, join_apply, smul_apply, smul_apply, last_weight, weight_apply]
  change -alpha lam p • s^50 • v.1.2.2 +
    s^18 • s^2 • drive p (s^30 • (v.1.1, v.1.2.1, (load₀ v).2.2)) = _
  rw [smul_add, smul_comm (-alpha lam p), map_smul,
    smul_smul (s^2), smul_smul (s^18), ← pow_add, ← pow_add]

private theorem tr_eq (v : PacketState m) :
    trRow s lam T (weight s v) =
      s^100 • (T.wheel lam v.2.1 + T.spray v.1) := by
  rw [trRow, add_apply, smul_apply, smul_apply, via_apply, via_apply, mild_weight, map_smul,
    smul_smul, ← pow_add, smul_add, weight_apply]
  rfl

private theorem ta_eq (ne : s ≠ 0) (v : PacketState m) :
    taRow s t lam B (weight s v) =
      s^10 • (B.wheel lam v.2.2 +
        (s^99*t/s^100) • B.spray (v.1.1, s^100 • v.1.2)) := by
  rw [smul_add, smul_smul, show s^10*(s^99*t/s^100)=s^9*t by field_simp,
    taRow, add_apply, smul_apply, via_apply, via_apply, join_apply, smul_apply,
    via_apply, mild_weight, map_smul, smul_smul, ← pow_add,
    ← map_smul (B.wheel lam), weight_apply]
  rfl

/-- Algebraic check of conversion from the homogeneous packet ODE. -/
public theorem coefficient_weight (ne : s ≠ 0) {v d : PacketState m}
    (h : Flight (s^100) (s^99*t) lam p T B v d 0) :
    coefficient s t lam sq T B (weight s v) =
      inertia (weight s v) + p.k⁻¹ • s^100 • weight s d := by
  have hu : uRow s sq (weight s v) = s^100 • d.1.1 := by
    rw [uRow, smul_apply, via_apply, mild_weight, map_smul, smul_smul, ← pow_add, h.du]
    rfl
  obtain ⟨-, w, g, c, b⟩ := h
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero] at w g c b
  rw [coefficient, add_apply, smul_apply, rows_apply, hu, w_eq _ _ _ _ _ _ ne, d_eq, tr_eq,
    ta_eq _ _ _ _ ne, ← w, ← g, ← c, ← b, smul_comm (s^50) (s^100), smul_comm (s^10) (s^100),
    show s^130=s^100*s^30 from pow_add _ 100 30, mul_smul, weight_apply s d]
  rfl

end

/-! ## Actual equation -/

@[expose] public section

def small (x : ℝ) : ℂ := (x : ℂ)^(0.01 : ℂ)
def thick (b : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(b-0.99)
def fade (b : ℂ) (x : ℝ) : ℂ := (x : ℂ)^b

variable {x : ℝ}

theorem cast_ne (hx : 0 < x) : (x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hx.ne'

theorem small_ne (hx : 0 < x) : small x ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne hx))

theorem fade_ne (hx : 0 < x) (b : ℂ) : fade b x ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne hx))

theorem small_pow (x : ℝ) : small x ^ 100 = (x : ℂ) := by
  rw [small, ← Complex.cpow_mul_nat]
  norm_num

theorem fade_eq (hx : 0 < x) (b : ℂ) :
    (small x)^99 * thick b x = fade b x := by
  rw [small, thick, ← Complex.cpow_mul_nat, ← Complex.cpow_add _ _ (cast_ne hx)]
  rw [show (0.01 : ℂ) * ((99 : ℕ) : ℂ) + (b - 0.99) = b by push_cast; ring]
  rfl

private theorem scale_der {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] {f : ℝ → E} {d : E} (h : HasDerivAt f d x) (hx : 0 < x)
    {a : ℂ} {n : ℕ} (ha : a = 0.01 * n) :
    HasDerivAt (fun x => small x ^ n • f x)
      ((x : ℂ)⁻¹ • a • small x ^ n • f x + small x ^ n • d) x := by
  simp_rw [small, ← Complex.cpow_mul_nat, ← ha]
  refine ((((hasDerivAt_id' _).cpow_const (c := a)
    (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal).smul h).congr_deriv ?_
  rw [Complex.cpow_sub _ _ (cast_ne hx), Complex.cpow_one]
  module

private theorem weight_der {f : ℝ → PacketState m} {d} (h : HasDerivAt f d x) (hx : 0 < x) :
    HasDerivAt (fun x => weight (small x) (f x))
      ((x : ℂ)⁻¹ • inertia (weight (small x) (f x)) + weight (small x) d) x := by
  simp only [weight_apply, inertia, stripe_apply, zero_smul, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, zero_add]
  have u := deriv_fst h
  have w := deriv_snd u
  have g := deriv_snd h
  exact ((deriv_fst u).prodMk
    ((scale_der (deriv_fst w) hx (by norm_num)).prodMk
      (scale_der (deriv_snd w) hx (by norm_num)))).prodMk
        ((deriv_fst g).prodMk (scale_der (deriv_snd g) hx (by norm_num)))

variable (p : Pair) (i : Bool)

def radial (x : ℝ) : Params := (params (p.rad i) (p.yOf i x)).squeeze (small x ^ 2)

def flute (x : ℝ) : Instrument m :=
  music (treble (p.rad i) (p.yOf i x))

def drum (x : ℝ) : Instrument m :=
  music (bass (p.rad i) (p.yOf i x) (fade (p.b i) x))

def actual (lam : ℂ) (x : ℝ) : Field m :=
  coefficient (small x) (thick (p.b i) x) lam (radial p i x) (flute p i x) (drum p i x)

/-- Weighted snapshot. -/
def view (P : Profile m) (x : ℝ) :=
  weight (small x) (packets (p.rad i) P (p.yOf i x))

variable {p i}

theorem q_base (hp : p.Valid) (i : Bool) : (p.rad i).q (-4) = -4 := by
  rw [(hp.core i (-4) (by norm_num)).q]; norm_num

theorem left_lt (hp : p.Valid) (i : Bool) : -4 < p.c i :=
  lt_trans (by norm_num) (hp.c_lower i)

theorem primary (hp : p.Valid) (i : Bool) (hx : x ∈ Ioo 0 4) :
    p.yOf i x ∈ Ioo (-4) (p.c i) := by
  refine ⟨?_, hp.yOf_lt i hx.1⟩
  rw [← (hp.strictMonoOn_q i).lt_iff_lt
    (hp.mem_flank (left_lt hp i).le) (hp.mem_flank (hp.yOf_le i hx.1.le)),
    q_base hp, hp.q_yOf i hx.1.le]
  exact neg_lt_neg hx.2

theorem center_x (hp : p.Valid) (i : Bool) : p.yOf i 4 = -4 := by
  simpa only [q_base hp, neg_neg] using hp.yOf_neg_q (hp.mem_flank (left_lt hp i).le)

theorem deck (hp : p.Valid) (i : Bool) (hx : x ∈ Ioo 0 1) : Deck p i (p.yOf i x) :=
  ⟨⟨hp, (hp.yOf_lt i hx.1).trans (hp.c_lt i), by rw [hp.q_yOf i hx.1.le]; exact neg_lt_neg hx.2⟩,
    (hp.q_neg i _ (hp.yOf_lt i hx.1)).ne⟩

theorem xc_eq (hp : p.Valid) (i : Bool) (hx : 0 ≤ x) :
    xc (p.rad i) (p.yOf i x) = x := by rw [xc, hp.q_yOf i hx, Complex.ofReal_neg, neg_neg]

theorem packets_zero (g : Radial) (y : ℝ) : packets g (0 : Force m) y = 0 := by
  have h : (Packet.mk (fun _ => 0) : BandData m) = 0 :=
    Packet.ext_band (fun e he =>
      (Packet.mk_on continuousOn_const rfl rfl he).trans (Packet.zero_apply e).symm)
  exact Prod.ext rfl (Prod.ext h h)

theorem inner_flight (hp : p.Valid) {lam : ℂ} {P : Profile m}
    (h : ∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam 1 0 P y)
    (hx : x ∈ Ioo 0 1) :
    let y := p.yOf i x
    let f := packets (p.rad i) P
    DifferentiableAt ℝ f y ∧
      ActualFlight (p.rad i) lam y (fade (p.b i) x) (f y) (deriv f y) 0 := by
  have d := deck hp i hx
  have a := primary hp i ⟨hx.1, hx.2.trans (by norm_num)⟩
  refine ⟨(d.cd_packets (h _ a).reg).differentiableAt (by simp), ?_⟩
  rw [← packets_zero (p.rad i) (p.yOf i x)]
  exact (d.flight_iff (fade_ne hx.1 _) ((isOpen_Ioo.eventually_mem a).mono fun y hy => (h y hy).reg)
    (Fields.regAt_zero ..) le_rfl).mp (h _ a)

theorem view_der (hp : p.Valid) {lam : ℂ} {P : Profile m}
    (h : ∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam 1 0 P y)
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (view p i P) ((x : ℂ)⁻¹ • actual p i lam x (view p i P x)) x := by
  obtain ⟨df, eq⟩ := inner_flight hp h hx
  refine (weight_der (df.hasDerivAt.scomp x (hp.deriv_yOf i hx.1.le)) hx.1).congr_deriv ?_
  rw [← Complex.coe_smul, Complex.ofReal_inv, map_smul, actual, radial, view,
    coefficient_weight _ _ _ _ _ _ (small_ne hx.1)
      (d := deriv (packets (p.rad i) P) (p.yOf i x))]
  · rw [small_pow, params_k, smul_add, smul_comm _ (x : ℂ), inv_smul_smul₀ (cast_ne hx.1)]
    rfl
  · rw [small_pow, fade_eq hx.1]
    rw [ActualFlight, xc_eq hp i hx.1.le] at eq
    exact eq

end

/-! ## Extension to independent powers -/

open Pair.Arc

public theorem energy_mem {e : ℝ} (he : e ∈ K) : e ∈ Ioo 1.5 2 :=
  ⟨wide he, he.2.trans_lt (by norm_num)⟩

private abbrev Strings := Chord × Chord

private def gapC (X e : ℂ) := (e^2 - 2*X) ^ (2⁻¹ : ℂ)

private def zC (X e : ℂ) := e + gapC X e

private abbrev Layout := (ℂ × ℂ) × (ℂ × ℂ) × Particle × Particle

private def tune (w : Layout) : Strings :=
  let X := w.1.1
  let e := w.1.2
  let g := gapC X e
  let z := zC X e
  let l := w.2.1.1
  let v := w.2.1.2^2 * g⁻¹
  let r := (z*g)⁻¹
  ((((1, l), r, v), (z, z⁻¹, e), w.2.2.1),
   (((X, l), -1-X*r, v), (X*(2/z), z/2, e), w.2.2.2))

private theorem gap_real {x e : ℝ} (hx : x < 1) (he : e ∈ K) :
    gapC x e = gap (-x) e := by
  rw [gapC, gap, Real.sqrt_eq_rpow, Complex.ofReal_cpow (rad_pos (neg_lt_neg hx) (wide he)).le]
  push_cast
  rw [mul_neg, ← sub_eq_add_neg, one_div]

private theorem z_real {x e : ℝ} (hx : x < 1) (he : e ∈ K) :
    zC x e = Pair.zTr (-x) e := by
  rw [zC, gap_real hx he, ← Complex.ofReal_add]
  rfl

private theorem diff_tune {X : ℂ} (hx : ‖X‖ < 1) {e : ℝ} (he : e ∈ K) {j} :
    DifferentiableAt ℂ tune ((X, e), j) := by
  have slit : (e : ℂ)^2 - 2*X ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, two_mul, Complex.add_re]
    nlinarith only [wide he, hx, Complex.re_le_norm X]
  have g := Complex.cpow_ne_zero_iff (y := 2⁻¹) |>.mpr (.inl (Complex.slitPlane_ne_zero slit))
  have z : zC X e ≠ 0 := by
    intro hz
    have sq : gapC X e ^ 2 = (e : ℂ)^2 - 2*X := by
      rw [gapC, ← Complex.cpow_mul_nat]
      norm_num
    rw [show gapC X e = -(e : ℂ) from eq_neg_of_add_eq_zero_right hz, neg_sq] at sq
    have xx : X = ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero]; linear_combination sq / 2
    rw [xx, z_real zero_lt_one he] at hz
    exact (Complex.ofReal_ne_zero.mpr (tr_pos (by norm_num) (wide he)).ne') hz
  have i := differentiableAt_id (𝕜 := ℂ) (x := (((X, (e : ℂ)), j) : Layout))
  have t := i.fst.fst
  have b := i.fst.snd
  have c := ((b.fun_pow 2).fun_sub ((differentiableAt_const _).fun_mul t)).cpow_const
    (c := (2 : ℂ)⁻¹) slit
  have d := b.fun_add c
  have r := (d.fun_mul c).fun_inv (mul_ne_zero z g)
  have l := i.snd.fst.fst
  have v := (i.snd.fst.snd.fun_pow 2).fun_mul (c.fun_inv g)
  unfold tune
  simp only [div_eq_mul_inv]
  exact ((((differentiableAt_const _).prodMk l).prodMk (r.prodMk v)).prodMk
    ((d.prodMk ((d.fun_inv z).prodMk b)).prodMk i.snd.snd.fst)).prodMk
      (((t.prodMk l).prodMk (((differentiableAt_const _).fun_sub (t.fun_mul r)).prodMk v)).prodMk
        (((t.fun_mul ((differentiableAt_const _).fun_mul (d.fun_inv z))).prodMk
          ((d.fun_mul (differentiableAt_const _)).prodMk b)).prodMk i.snd.snd.snd))

section

variable (E : Ext)

private def powX (z : Coord) := z.2.1 ^ 100

private def layout (z : Coord) (e : ℝ) : Layout :=
  ((powX z, e), (E.collar.l z, E.collar.R z),
   (E.collar.tr z e, E.collar.trY z e, E.collar.trZ z e),
   E.collar.tail z e, E.collar.tailY z e, E.collar.tailZ z e)

private def strings (z : Coord) (e : ℝ) := tune (layout E z e)

public def ezFlute (z : Coord) : Instrument m :=
  music (fun e => (strings E z e).1)

public def ezDrum (z : Coord) : Instrument m :=
  music (fun e => (strings E z e).2)

public def ezPar (z : Coord) : Params :=
  (-powX z,
   -(E.b z.1)⁻¹ + powX z * E.collar.kReg z,
   E.collar.l z,
   z.2.1^2 * E.collar.dl z + z.2.2^2 * E.collar.dlTail z,
   z.2.1^2 * E.collar.dk z)

/-- Euler coefficient on (amplitude, frequency, s, t). -/
@[expose] public def ez (z : (ℂ × ℂ) × (ℂ × ℂ)) : Field m :=
  coefficient z.2.1 z.2.2 z.1.2 (ezPar E (z.1.1, z.2))
    (ezFlute E (z.1.1, z.2)) (ezDrum E (z.1.1, z.2))

end

variable {E : Ext} {A : Set ℂ} {ρ ε : ℝ}

theorem b_ne (h : E.Good A ρ ε) {a} (ha : a ∈ A) : E.b a ≠ 0 :=
  fun e => by have := h.b_lo a ha; rw [e] at this; norm_num at this

public theorem diff_par (h : E.Good A ρ ε) {z} (hz : z ∈ polydisk A ρ) :
    DifferentiableAt ℂ (ezPar E) z := by
  have i := differentiableAt_id (𝕜 := ℂ) (x := z)
  have t := i.snd.fst
  have x := t.fun_pow 100
  have t2 := t.fun_pow 2
  exact x.fun_neg.prodMk
    (((((h.b _ hz.1).comp z i.fst).fun_inv (b_ne h hz.1)).fun_neg.fun_add
      (x.fun_mul (h.collar.kReg _ hz))).prodMk ((h.collar.l _ hz).prodMk
        (((t2.fun_mul (h.collar.dl _ hz)).fun_add
          ((i.snd.snd.fun_pow _).fun_mul (h.collar.dlTail _ hz))).prodMk
            (t2.fun_mul (h.collar.dk _ hz)))))

/-- Natural domain not requiring `k` nonzero. -/
@[expose] public def chart (A : Set ℂ) (ρ : ℝ) :=
  polydisk A ρ ∩ {z | ‖z.2.1‖ < 1}

public theorem open_chart (ha : IsOpen A) : IsOpen (chart A ρ) :=
  (ha.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).inter
    (isOpen_lt continuous_snd.fst.norm continuous_const)

private theorem normX {z} (hz : z ∈ chart A ρ) : ‖powX z‖ < 1 := by
  rw [powX, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz.2 (by decide)

private theorem diff_strings (h : E.Good A ρ ε) {z} (hz : z ∈ chart A ρ) {e} (he : e ∈ K) :
    DifferentiableAt ℂ (fun z => strings E z e) z := by
  have i := differentiableAt_id (𝕜 := ℂ) (x := z)
  have t := i.snd.fst.fun_pow 100
  have c := h.collar
  have l := (c.l _ hz.1).prodMk (c.R _ hz.1)
  have b := energy_mem he
  have p := (c.tr.diff _ b _ hz.1).prodMk ((c.trY.diff _ b _ hz.1).prodMk (c.trZ.diff _ b _ hz.1))
  have q := (c.tail.diff _ b _ hz.1).prodMk ((c.tailY.diff _ b _ hz.1).prodMk (c.tailZ.diff _ b _ hz.1))
  have d : DifferentiableAt ℂ (fun z => layout E z e) z :=
    (t.prodMk (differentiableAt_const _)).prodMk (l.prodMk (p.prodMk q))
  exact (diff_tune (normX hz) he).comp z d

private theorem cont_strings (h : E.Good A ρ ε) {z} (hz : z ∈ chart A ρ) {e} (he : e ∈ K) :
    ContinuousAt (uncurry (strings E)) (z, e) := by
  have i := continuous_fst.continuousAt (x := (z, e))
  have t := i.snd.fst.pow 100
  have c := h.collar
  have l := ((c.l _ hz.1).prodMk (c.R _ hz.1)).continuousAt.comp i
  have b := energy_mem he
  have p := (c.tr.cont _ b _ hz.1).prodMk ((c.trY.cont _ b _ hz.1).prodMk (c.trZ.cont _ b _ hz.1))
  have q := (c.tail.cont _ b _ hz.1).prodMk ((c.tailY.cont _ b _ hz.1).prodMk (c.tailZ.cont _ b _ hz.1))
  have d : ContinuousAt (uncurry (layout E)) (z, e) :=
    (t.prodMk (Complex.continuous_ofReal.comp continuous_snd).continuousAt).prodMk (l.prodMk (p.prodMk q))
  have tc : ContinuousAt tune (uncurry (layout E) (z, e)) :=
    (diff_tune (normX hz) he).continuousAt
  have a := tc.comp d
  exact a

public theorem diff_flute (h : E.Good A ρ ε) (ha : IsOpen A) {z} (hz : z ∈ chart A ρ) :
    DifferentiableAt ℂ (ezFlute (m := m) E) z :=
  ((diff_music (f := fun z e => (strings E z e).1) (open_chart ha)
    (fun _ ht => (cont_strings h ht.1 ht.2).fst.continuousWithinAt)
    (fun _ he _ ht => (diff_strings h ht he).fst.differentiableWithinAt)) _ hz).differentiableAt
      ((open_chart ha).mem_nhds hz)

public theorem diff_drum (h : E.Good A ρ ε) (ha : IsOpen A) {z} (hz : z ∈ chart A ρ) :
    DifferentiableAt ℂ (ezDrum (m := m) E) z :=
  ((diff_music (f := fun z e => (strings E z e).2) (open_chart ha)
    (fun _ ht => (cont_strings h ht.1 ht.2).snd.continuousWithinAt)
    (fun _ he _ ht => (diff_strings h ht he).snd.differentiableWithinAt)) _ hz).differentiableAt
      ((open_chart ha).mem_nhds hz)

@[expose] public def lane (E : Ext) (A : Set ℂ) (ρ : ℝ) :=
  chart A ρ ∩ {z | (ezPar E z).k ≠ 0}

public theorem open_lane (h : E.Good A ρ ε) (ha : IsOpen A) : IsOpen (lane E A ρ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem ((open_chart ha).mem_nhds hz.1)
    ((diff_par h hz.1.1).snd.fst.continuousAt.eventually (eventually_ne_nhds hz.2))

public theorem diff_ez (h : E.Good A ρ ε) (ha : IsOpen A) {z : (ℂ × ℂ) × ℂ × ℂ}
    (hz : (z.1.1, z.2) ∈ lane E A ρ) :
    DifferentiableAt ℂ (ez (m := m) E) z := by
  have i := differentiableAt_id (𝕜 := ℂ) (x := z)
  have pr := i.fst.fst.prodMk i.snd
  have p := (diff_par h hz.1.1).comp z pr
  have t := (diff_flute (m := m) h ha hz.1).comp z pr
  have b := (diff_drum (m := m) h ha hz.1).comp z pr
  exact diff_coefficient i.snd.fst i.snd.snd i.fst.snd p t b hz.2

private theorem ez_origin (E : Ext) (a : ℂ) :
    (ezPar E (a, 0)).q = 0 ∧ (ezPar E (a, 0)).k = -(E.b a)⁻¹ := by
  simp [ezPar, powX, Params.q, Params.k]

public theorem origin (h : E.Good A ρ ε) (pos : 0 < ρ) {a} (ha : a ∈ A) :
    (a, 0) ∈ lane E A ρ := by
  simp [lane, chart, polydisk, ha, pos, (ez_origin E a).2, b_ne h ha]

public theorem ez_diag (h : E.Good A ρ ε) (pos : 0 < ρ) {a} (ha : a ∈ A) (lam : ℂ) :
    ez (m := m) E ((a, lam), 0) = diagonal (E.b a) lam := by
  simp only [ez, Prod.fst_zero, Prod.snd_zero]
  refine at_zero lam _ _ _ (b_ne h ha) (ez_origin E a).1 (ez_origin E a).2 (fun v => ?_)
  apply Packet.ext_band
  intro e he
  have c : ContinuousOn (fun e => (strings E (a, 0) e).2) K :=
    fun e he => (((cont_strings h (origin h pos ha).1 he).comp (f := fun e => ((a, 0), e))
      (continuousAt_const.prodMk continuousAt_id)).snd).continuousWithinAt
  change (ezDrum E (a, 0)).wheel lam v e = _
  have r : (strings E (a, 0) e).2.rate = -1 := by
    change -1 - powX (a, 0) * _ = _
    simp [powX]
  have z : (strings E (a, 0) e).2.ray.1 = 0 := by
    change powX (a, 0) * _ = 0
    simp [powX]
  rw [ezDrum, wheel_eq c, r, z, zero_smul, sub_zero, neg_one_smul, Packet.smul_apply, neg_smul]

/-! ## Agreement -/

section

variable {a x : ℝ} {p : Pair} {i : Bool} (hp : p.Valid)
    (r : E.Realizes i p a) (hx : x ∈ Ioo 0 1) (h : E.Expansion a x)

local notation "z₀" => coord E.b a x
local notation "g₀" => p.rad i
local notation "y₀" => p.yOf i x
local notation "b₀" => ((p.b i : ℝ) : ℂ)

private theorem x_eq (E : Ext) (a x : ℝ) : powX (coord E.b a x) = x :=
  small_pow x

private theorem squeeze_factor (hx : 0 < x) (b : ℂ) :
    small x ^ 2 * ((x : ℂ) ^ (2*b-2)) = thick b x ^ 2 := by
  rw [small, thick, ← Complex.cpow_mul_nat, ← Complex.cpow_add _ _ (cast_ne hx),
    ← Complex.cpow_mul_nat]
  congr 1
  push_cast
  ring

include hp r hx h

private theorem par_real : ezPar E z₀ = radial p i x := by
  rw [ezPar, x_eq, radial]
  change (- (x : ℂ), -(E.b a)⁻¹ + x * E.collar.kReg z₀, _,
    small x ^ 2 * _ + thick (E.b a) x ^ 2 * _, small x ^ 2 * _) = _
  rw [← h.k, ← h.l, ← h.dk, ← squeeze_factor hx.1, mul_assoc, ← mul_add, ← h.dl,
    r.k x hx.1, r.l x hx.1, r.dk x hx.1, r.dl x hx.1]
  rw [Params.squeeze, params_q, hp.q_yOf i hx.1.le, Complex.ofReal_neg]
  rfl

private theorem treble_real {e} (he : e ∈ K) :
    (strings E z₀ e).1 = treble g₀ y₀ e := by
  have b := energy_mem he
  simp only [strings, tune, layout]
  rw [x_eq, z_real hx.2 he, gap_real hx.2 he,
    ← h.tr _ b, ← h.trY _ b, ← h.trZ _ b, ← h.l, ← h.R,
    r.f x hx.1, r.fy x hx.1, r.zfz x hx.1, r.l x hx.1, r.R x hx.1]
  simp only [treble, pace, z, vol, hp.q_yOf i hx.1.le, Complex.ofReal_inv, Complex.ofReal_mul, particle]

private theorem tail_particle {e} (he : e ∈ K) :
    (E.collar.tail z₀ e, E.collar.tailY z₀ e, E.collar.tailZ z₀ e) =
      attenuate (xc g₀ y₀) (fade b₀ x) (particle g₀ y₀ (ta.z ((g₀).q y₀) e)) := by
  have b := energy_mem he
  rw [xc_eq hp i hx.1.le, hp.q_yOf i hx.1.le, particle, z,
    ← r.f x hx.1, ← r.fy x hx.1, ← r.zfz x hx.1, h.tail e b, h.tailY e b, h.tailZ e b, r.b,
    Complex.cpow_sub _ _ (cast_ne hx.1), Complex.cpow_one]
  have nx := cast_ne hx.1
  have nf : (x : ℂ) ^ b₀ ≠ 0 := fade_ne hx.1 _
  dsimp only [attenuate, fade]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp

private theorem bass_real {e} (he : e ∈ K) :
    (strings E z₀ e).2 = bass g₀ y₀ (fade b₀ x) e := by
  simp only [strings, tune, layout, bass]
  rw [← tail_particle hp r hx h he, x_eq, z_real hx.2 he, gap_real hx.2 he,
    ← h.l, ← h.R, r.l x hx.1, r.R x hx.1, echo]
  simp only [vol, xc_eq hp i hx.1.le, hp.q_yOf i hx.1.le, pace_ta (neg_lt_neg hx.2) (wide he),
    way, ite_eq_left (neg_neg_of_pos hx.1)]
  simp only [pace, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_one, one_mul, mul_one,
    Complex.ofReal_sub, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]

public theorem flute_real : ezFlute (m := m) E z₀ = flute p i x :=
  music_congr (fun _ => treble_real hp r hx h)

public theorem drum_real : ezDrum (m := m) E z₀ = drum p i x :=
  music_congr (fun _ => bass_real hp r hx h)

public theorem ez_real (lam : ℂ) :
    ez (m := m) E ((a, lam), powers (E.b a) x) = actual p i lam x := by
  rw [ez, actual]
  change coefficient (small x) (thick (E.b a) x) lam
    (ezPar E z₀) (ezFlute E z₀) (ezDrum E z₀) = _
  rw [par_real hp r hx h, flute_real hp r hx h, drum_real hp r hx h, r.b]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Lens
