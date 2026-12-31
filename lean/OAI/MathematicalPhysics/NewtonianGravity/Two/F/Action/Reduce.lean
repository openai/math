module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action.Units
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit

/-!
# The reduced half-action

Here we eliminate the entrance variables and compute the leading jets.
As in the preceding `Units`, we work at the level of action gradients.
This includes the refined mixed-coefficient calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action

open Ul
open scoped Gauge Pair Close

section
variable [World]

scoped notation:50 x " ≼ₙ " y:50 => Gauge.LE ⊥ x y
scoped notation:50 x " ≺ₙ " y:50 => Gauge.LT ⊥ x y
scoped notation:50 x " ≍ₙ " y:50 => Gauge.Eqv ⊥ x y
scoped notation:50 x " ≈ₙ " y:50 => Gauge.LT ⊥ (x - y) 1

/-- Reference in normalized units: offset 2, short binding 4, rest zero. -/
def q0 : Ul Window := pair 2 (pair (pair 0 4) 0)

/-- On the natural monad of the reference point. -/
def Near (q : Ul Window) : Prop := q ≈⟦⊥⟧ q0

theorem near_ref : Near q0 := Gauge.LT.nrefl

theorem Near.shift {q q' : Ul Window} (hq : Near q) (h : q' ≈⟦⊥⟧ q) : Near q' :=
  h.ntrans hq

theorem Near.bound {q : Ul Window} (hq : Near q) : un q ≼ₙ 1 := by
  pgrade [hq] unfolding [Near, q0]

theorem Near.linR {q : Ul Window} (hq : Near q) : linR q ≈ₙ 4 := by
  pgrade [hq] unfolding [Near, q0, Action.linR]

private def b0 : Ul Pair := pair 1 0
private def total0 : Ul Total := pair q0 b0

private theorem total_bound : un total0 ≼ₙ 1 := by
  pgrade [] unfolding [total0, q0, b0]

variable [Context]

@[elab_without_expected_type] theorem tol_val
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ul E → Ul ℝ} {x : Ul E} (h : Good ⊥ ⊤ f x tol) :
    f x ≺ₙ 1 :=
  (value h).trans_lt tol_small

private def system (x : Ul Total) : Ul Pair :=
  pair ((1/4) * Ey x) (Ei x)

private theorem system_good : Good ⊥ ⊤ system total0 1 := by
  unfold system
  ujet [(Ey_leading total_bound).1, (Ei_leading total_bound).1]
  trop

private theorem system_zero : un (system total0) ≺ₙ 1 := by
  pgrade [tol_val (Ey_leading total_bound).2, tol_val (Ei_leading total_bound).2]
    unfolding [system, linR, linD, total0, q0, b0]

private theorem system_vertical (v : Ul Pair) (hv : un v ≼ₙ 1) :
    ud system total0 (pair 0 v) ≈⟦⊥⟧ v := by
  have hy := Ey_leading total_bound
  have hi := Ei_leading total_bound
  have hv' : un (pair (0 : Ul Window) v) ≼ₙ 1 := by trop [hv]
  have hyd := tol_val (du hy.2 hv')
  have hid := tol_val (du hi.2 hv')
  unfold linR linD at hyd
  udiff [hy.1] at hyd
  udiff [hi.1] at hid
  unfold system
  udiff [hy.1, hi.1]
  pgrade [hyd, hid] unfolding [total0, q0, b0]

private theorem interior_exists :
    ∃ s, Good ⊥ ⊤ s q0 1 ∧
      ∀ q, Near q → s q ≈⟦⊥⟧ b0 ∧ Ey (pair q (s q)) = 0 ∧ Ei (pair q (s q)) = 0 := by
  obtain ⟨s, h⟩ := system_good.implicit_id nat_small le_top (x := q0) (y := b0)
    (by pgrade [] unfolding [b0]) system_zero system_vertical
  refine ⟨s, h.good, fun q hq => ?_⟩
  have hb := h.near hq
  have he := h.eqn hq
  unfold system at he
  rw [upair_eq, fst_pair, snd_pair, ufst_zero, usnd_zero]
    at he
  exact ⟨hb, (mul_eq_zero.mp he.1).resolve_left (by trop), he.2⟩

@[no_expose] def interior : Ul Window → Ul Pair := interior_exists.choose

private theorem interior_spec :
    Good ⊥ ⊤ interior q0 1 ∧
      ∀ q, Near q → interior q ≈⟦⊥⟧ b0 ∧
        Ey (pair q (interior q)) = 0 ∧ Ei (pair q (interior q)) = 0 :=
  interior_exists.choose_spec

def Y (q : Ul Window) := (interior q).fst
def R (q : Ul Window) := (interior q).snd
def full (q : Ul Window) : Ul Total := pair q (pair (Y q) (R q))

variable {q : Ul Window}

theorem Y_close (hq : Near q) : Y q ≈ₙ 1 := by
  pgrade [(interior_spec.2 q hq).1] unfolding [Y, b0]

theorem Y_good (hq : Near q) : Good ⊥ ⊤ Y q 1 := (interior_spec.1.shift hq).fst
theorem R_good (hq : Near q) : Good ⊥ ⊤ R q 1 := (interior_spec.1.shift hq).snd

theorem full_good (hq : Near q) : Good ⊥ ⊤ full q 1 :=
  (Good.id hq.bound).pair ((Y_good hq).pair (R_good hq))

theorem full_bound (hq : Near q) : un (full q) ≼ₙ 1 := (full_good hq).val

theorem critical (hq : Near q) : Ey (full q) = 0 ∧ Ei (full q) = 0 := by
  rw [full, Y, R, pair_fst_snd]
  exact (interior_spec.2 q hq).2

theorem R_precise (hq : Near q) : Good c.g ⊤ R q (δ 0.5) := by
  have h := ((full_good hq).gauge bot_le).post
    (Ei_precise ((full_bound hq).mono bot_le)) le_top
  refine h.neg.congr gsmall (R_good hq).internal ?_
  intro z hz
  rw [(critical (hq.shift (hz.mono bot_le))).2, zero_sub, neg_neg,
    full, snd_pair, snd_pair]

/-! ## Reduced gradients and notation for selected derivatives

These are still functions of **all** the exterior coordinates including
the spin. Additive constants (at each spin) need not yet match
those of the gradients in `Half`.
-/

def Gs (q : Ul Window) := Ps (full q)
def Gl (q : Ul Window) := Pl (full q)
def Gu (q : Ul Window) := Pu (full q)
def Gm (q : Ul Window) := Pm (full q)

theorem Gs_good (hq : Near q) : Good ⊥ ⊤ Gs q 1 :=
  (full_good hq).post (Ps_leading (full_bound hq)).1 le_top

theorem Gl_good (hq : Near q) : Good ⊥ ⊤ Gl q 1 :=
  (full_good hq).post (Pl_leading (full_bound hq)).1 le_top

theorem Gu_good (hq : Near q) : Good ⊥ ⊤ Gu q 1 :=
  (full_good hq).post (Pu_leading (full_bound hq)).1 le_top

theorem Gm_good (hq : Near q) : Good ⊥ ⊤ Gm q 1 :=
  (full_good hq).post (Pm_leading (full_bound hq)).1 le_top

def es : Ul Window := pair 0 Patch.es
def el : Ul Window := pair 0 Patch.el
def eu : Ul Window := pair 0 Patch.eu
def em : Ul Window := pair 0 Patch.em

section
omit [Context]
variable {g : Gauge (Ul ℝ)}

theorem es_bound : un es ≼⟦g⟧ 1 := by pgrade [] unfolding [es, Patch.es]
theorem el_bound : un el ≼⟦g⟧ 1 := by pgrade [] unfolding [el, Patch.el]
theorem eu_bound : un eu ≼⟦g⟧ 1 := by pgrade [] unfolding [eu, Patch.eu]
theorem em_bound : un em ≼⟦g⟧ 1 := by pgrade [] unfolding [em, Patch.em]

end

def Gss (q : Ul Window) := ud Gs q es
def Gsu (q : Ul Window) := ud Gs q eu
def Gsm (q : Ul Window) := ud Gs q em
def Glu (q : Ul Window) := ud Gl q eu
def Guu (q : Ul Window) := ud Gu q eu
def Gmm (q : Ul Window) := ud Gm q em
def Gsss (q : Ul Window) := ud Gss q es
def Gssu (q : Ul Window) := ud Gss q eu
def Gssss (q : Ul Window) := ud Gsss q es

section
variable (hq : Near q)
include hq

theorem Gss_good : Good ⊥ ⊤ Gss q 1 := du (Gs_good hq) es_bound
theorem Gsu_good : Good ⊥ ⊤ Gsu q 1 := du (Gs_good hq) eu_bound
theorem Gsm_good : Good ⊥ ⊤ Gsm q 1 := du (Gs_good hq) em_bound
theorem Glu_good : Good ⊥ ⊤ Glu q 1 := du (Gl_good hq) eu_bound
theorem Guu_good : Good ⊥ ⊤ Guu q 1 := du (Gu_good hq) eu_bound
theorem Gmm_good : Good ⊥ ⊤ Gmm q 1 := du (Gm_good hq) em_bound
theorem Gsss_good : Good ⊥ ⊤ Gsss q 1 := du (Gss_good hq) es_bound
theorem Gssu_good : Good ⊥ ⊤ Gssu q 1 := du (Gss_good hq) eu_bound
theorem Gssss_good : Good ⊥ ⊤ Gssss q 1 := du (Gsss_good hq) es_bound

end

/-! ## Leading jets

We know
\[
  R_{lin}\,Y \approx D_{lin}, \qquad G_s \approx s-Y-Y^2/2
\]
with infinitesimal errors in all natural jets. Thus to obtain any fixed
number of leading derivatives it's enough to differentiate these equations.
-/

private theorem as_err {f p : Ul Window → Ul ℝ} (hq : Near q)
    (hf : Good ⊥ ⊤ f q tol) (hp : UCont 1 p q)
    (he : ∀ z, Near z → p z = f z) : Good ⊥ ⊤ p q tol :=
  hf.congr nat_small hp.internal (fun z hz => he z (hq.shift hz))

section
variable (hq : Near q) {v w : Ul Window}
include hq

private theorem rY_err :
    Good ⊥ ⊤ (fun z => linR z * Y z - linD z) q tol := by
  refine as_err hq ((full_good hq).post (Ey_leading (full_bound hq)).2 le_top).neg ?_ ?_
  · unfold linR linD
    ujet [Y_good hq]
  · intro z hz
    rw [(critical hz).1, zero_sub, neg_neg]
    simp only [full, fst_pair, snd_pair]

private theorem rY_err1 (hv : un v ≼ₙ 1) :
    Good ⊥ ⊤ (fun z => linR z * ud Y z v - (linD v - linR v * Y z)) q tol := by
  refine as_err hq (du (rY_err hq) hv) ?_ ?_
  · unfold linR
    ujet [Y_good hq]
  · intro z hz
    unfold linR linD
    udiff [Y_good hz]
    grade []

private theorem rY_err2 (hv : un v ≼ₙ 1) (hw : un w ≼ₙ 1) :
    Good ⊥ ⊤ (fun z => linR z * ud2 Y z v w
      - (-(linR w * ud Y z v + linR v * ud Y z w)))
      q tol := by
  refine as_err hq (du (rY_err1 hq hv) hw) ?_ ?_
  · unfold linR ud2
    ujet [Y_good hq, du (Y_good hq) hv, du (Y_good hq) hw]
  · intro z hz
    unfold linR
    udiff [Y_good hz, du (Y_good hz) hv]
    grade [] unfolding [ud2]

-- First and second model derivatives at reference.
private def Y1 (v : Ul Window) := (linD v - linR v) / 4
private def Y2 (v w : Ul Window) := -(linR w * Y1 v + linR v * Y1 w) / 4

omit hq [Context] in
private theorem lin_bound (hv : un v ≼ₙ 1) :
    linR v ≼ₙ 1 ∧ linD v ≼ₙ 1 ∧ Y1 v ≼ₙ 1 := by
  pgrade [hv] unfolding [linR, linD, Y1]

omit [Context] in
private theorem cancel_r {x y : Ul ℝ}
    (h : linR q * x ≈ₙ linR q * y) : x ≈ₙ y := by
  rw [← mul_sub] at h
  trop [h, hq.linR]

private theorem Y_lead1 (hv : un v ≼ₙ 1) :
    ud Y q v ≈ₙ Y1 v :=
  cancel_r hq (by
    unfold Y1
    grade [tol_val (rY_err1 hq hv), lin_bound hv, hq.linR, Y_close hq])

private theorem Y_lead2 (hv : un v ≼ₙ 1) (hw : un w ≼ₙ 1) :
    ud2 Y q v w ≈ₙ Y2 v w :=
  cancel_r hq (by
    grade [tol_val (rY_err2 hq hv hw), lin_bound hv, lin_bound hw, hq.linR,
      Y_lead1 hq hv, Y_lead1 hq hw] unfolding [Y2])

theorem Ys : ud Y q es ≈ₙ 1/2 := by
  pgrade [Y_lead1 hq es_bound] unfolding [Y1, linR, linD, es, Patch.es]

private theorem Yss : ud2 Y q es es ≈ₙ 1/4 := by
  pgrade [Y_lead2 hq es_bound es_bound] unfolding [Y2, Y1, linR, linD, es, Patch.es]

omit hq in
private theorem tol_val' {f : Ul Window → Ul ℝ} {x : Ul ℝ} (h : Good ⊥ ⊤ f q tol)
    (he : f q = x) : x ≺ₙ 1 := he ▸ tol_val h

private theorem Ysss : ud3 Y q es es es ≈ₙ 3/16 := by
  have hs : un es ≼ₙ 1 := es_bound
  have h : linR q * ud3 Y q es es es ≈ₙ -(3 * linR es * ud2 Y q es es) := by
    refine tol_val' (du (rY_err2 hq hs hs) hs) ?_
    unfold linR ud2
    udiff [du (Y_good hq) hs, du (du (Y_good hq) hs) hs]
    pgrade [] unfolding [ud3, ud2]
  have hr : linR es = -1 := by pgrade [] unfolding [linR, es, Patch.es]
  exact cancel_r hq (by grade [h, hq.linR, hr, Yss hq])

private theorem Gs_err :
    Good ⊥ ⊤ (fun z => Gs z - (s⟦z⟧ - Y z - 1/2 * (Y z * Y z))) q tol := by
  have h := (full_good hq).post (Ps_leading (full_bound hq)).2 le_top
  simpa only [Gs, full, fst_pair, snd_pair, sq, one_div, inv_mul_eq_div] using h

private theorem Gs_err1 (hv : un v ≼ₙ 1) :
    Good ⊥ ⊤ (fun z => ud Gs z v - (s⟦v⟧ - (1 + Y z) * ud Y z v)) q tol := by
  refine as_err hq (du (Gs_err hq) hv) ?_ ?_
  · ujet [du (Gs_good hq) hv, du (Y_good hq) hv, Y_good hq]
  · intro z hz
    udiff [Gs_good hz, Y_good hz]
    grade []

private theorem Gs_err2 (hv : un v ≼ₙ 1) (hw : un w ≼ₙ 1) :
    Good ⊥ ⊤ (fun z => ud2 Gs z v w -
      (-(1 + Y z) * ud2 Y z v w - ud Y z v * ud Y z w)) q tol := by
  refine as_err hq (du (Gs_err1 hq hv) hw) ?_ ?_
  · unfold ud2
    ujet [du (du (Gs_good hq) hv) hw, Y_good hq, du (Y_good hq) hv,
      du (Y_good hq) hw, du (du (Y_good hq) hv) hw]
  · intro z hz
    udiff [Y_good hz, du (Gs_good hz) hv, du (Y_good hz) hv]
    grade [] unfolding [ud2]

private theorem Gs_lead1 (hv : un v ≼ₙ 1) :
    ud Gs q v ≈ₙ s⟦v⟧ - 2 * Y1 v := by
  grade [tol_val (Gs_err1 hq hv), lin_bound hv, Y_close hq, Y_lead1 hq hv]

private theorem Gs_lead2 (hv : un v ≼ₙ 1) (hw : un w ≼ₙ 1) :
    ud2 Gs q v w ≈ₙ -2 * Y2 v w - Y1 v * Y1 w := by
  have hb : Y2 v w ≼ₙ 1 := by grade [lin_bound hv, lin_bound hw] unfolding [Y2]
  grade [tol_val (Gs_err2 hq hv hw), Y_close hq, lin_bound hv, lin_bound hw, hb,
    Y_lead1 hq hv, Y_lead1 hq hw, Y_lead2 hq hv hw]

theorem Gssss_close : Gssss q ≈ₙ -(3/4) := by
  have hs : un es ≼ₙ 1 := es_bound
  have h : ud3 Gs q es es es ≈ₙ -(1 + Y q) * ud3 Y q es es es -
      3 * ud2 Y q es es * ud Y q es := by
    refine tol_val' (du (Gs_err2 hq hs hs) hs) ?_
    unfold ud2
    udiff [du (du (Gs_good hq) hs) hs, Y_good hq, du (Y_good hq) hs,
      du (du (Y_good hq) hs) hs]
    pgrade [] unfolding [ud3, ud2]
  change ud3 Gs q es es es ≈ₙ _
  grade [h, Y_close hq, Ys hq, Yss hq, Ysss hq]

theorem Gss_small : Gss q ≺ₙ 1 := by
  pgrade [Gs_lead1 hq es_bound] unfolding [Gss, Y1, linR, linD, es, Patch.es]

theorem Gsu_small : Gsu q ≺ₙ 1 := by
  pgrade [Gs_lead1 hq eu_bound] unfolding [Gsu, Y1, linR, linD, eu, Patch.eu]

theorem Gsm_close : Gsm q ≈ₙ 1/2 := by
  pgrade [Gs_lead1 hq em_bound] unfolding [Gsm, Y1, linR, linD, em, Patch.em]

theorem Gss_slope (hv : un v ≼ₙ 1) : ud Gss q v ≈ₙ (2 * linR v - linD v) / 4 := by
  change ud2 Gs q es v ≈ₙ _
  pgrade [Gs_lead2 hq es_bound hv] unfolding [Y2, Y1, linR, linD, es, Patch.es]

theorem Gsu_slope (hv : un v ≼ₙ 1) : ud Gsu q v ≈ₙ (linD v - linR v) / 8 := by
  change ud2 Gs q eu v ≈ₙ _
  pgrade [Gs_lead2 hq eu_bound hv] unfolding [Y2, Y1, linR, linD, eu, Patch.eu]

theorem Gssu_close : Gssu q ≈ₙ 1/4 := by
  pgrade [Gss_slope hq eu_bound] unfolding [Gssu, linR, linD, eu, Patch.eu]

theorem Guu_close : Guu q ≈ₙ 1 := by
  have h : Good ⊥ ⊤ (fun z => Gu z - (u⟦z⟧ - Y z + 1/2 * (Y z * Y z))) q tol := by
    have hh := (full_good hq).post (Pu_leading (full_bound hq)).2 le_top
    simpa only [Gu, full, fst_pair, snd_pair, sq, one_div, inv_mul_eq_div] using hh
  have herr := tol_val (du h eu_bound)
  udiff [Gu_good hq, Y_good hq] at herr
  pgrade [herr, Y_close hq, value (du (Y_good hq) eu_bound)] unfolding [Guu, eu, Patch.eu]

end

end

/-!
# Mixed coefficients of the reduced half-action

* Exact Hessian symmetry, needed since tuning involves very precise cancellations.
* When the mixed `su` coefficient is small, the `lu` coefficient has order
  `δ 1`, not smaller. Also an upper bound of that order for `suu`.
  Here we use that the entrance rank includes a second variable (the binding)
  and keep the small factors coming from this variable.
-/

variable [World] [Context]

/-! ## Unreduced symmetry

The variation form is symmetric at fixed spin. Expand both passage Hessians.
The extra term from the entrance wind has rank at most one.
-/

variable {x : Ul Total}

private def hess (x v w : Ul Total) :=
  ud Ey x v * y⟦w⟧ + ud Ei x v * r⟦w⟧ +
    (ud Ps x v * s⟦w.fst⟧ + ud Pl x v * l⟦w.fst⟧ +
     ud Pu x v * u⟦w.fst⟧ + ud Pm x v * m⟦w.fst⟧)

private def passDir (y i z j : Ul ℝ) : Ul Window :=
  y • Window.ey + i • Window.ei + z • Window.ez + j • Window.ej

private def db (v : Ul Total) :=
  passDir (-Ly * y⟦v⟧) (Li * r⟦v⟧) (-Lz * s⟦v.fst⟧) (Lj * l⟦v.fst⟧)

private def df (v : Ul Total) :=
  passDir (Ly * y⟦v⟧) (Li * r⟦v⟧) (Lz * u⟦v.fst⟧) (Lj * m⟦v.fst⟧)

private theorem ud2_pass {p : Ul Window} (hp : un (p - c.base) ≺' 1)
    (y i z j : Ul ℝ) (v : Ul Window) :
    ud2 c.W p (passDir y i z j) v =
      y * ud c.Wy p v + i * ud c.Wi p v + z * ud c.Wz p v + j * ud c.Wj p v := by
  have h := (valid.W.shift hp).ucont.of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  rw [ud2_eq h]
  simp only [passDir, uclm_add_input, uclm_smul_input, smul_eq_mul]
  simp only [← ud2_eq h]
  rfl

section
variable {v w : Ul Total}

private theorem ud_back (hv : H⟦v.fst⟧ = 0) :
    ud back x v = db v := by
  unfold back mark spin
  udiff
  pgrade [hv] unfolding [db, passDir, Window.ey, Window.ei, Window.ez, Window.ej]

private theorem ud_fwd (hv : H⟦v.fst⟧ = 0) :
    ud fwd x v = df v := by
  unfold fwd mark spin
  udiff
  pgrade [hv] unfolding [df, passDir, Window.ey, Window.ei, Window.ez, Window.ej]

variable (hx : un x ≼' 1)
include hx

private theorem blocks (hv : H⟦v.fst⟧ = 0) :
    ud Ey x v = Ly / Lf * (-ud c.Wy (back x) (db v) + ud c.Wy (fwd x) (df v)) ∧
    ud Ei x v = Li / Lf * (ud c.Wi (back x) (db v) + ud c.Wi (fwd x) (df v) +
      ud inWind r⟦x⟧ r⟦v⟧) ∧
    ud Ps x v = -Lz / Lf * ud c.Wz (back x) (db v) ∧
    ud Pl x v = Lj / Lf * ud c.Wj (back x) (db v) ∧
    ud Pu x v = Lz / Lf * ud c.Wz (fwd x) (df v) ∧
    ud Pm x v = Lj / Lf * ud c.Wj (fwd x) (df v) := by
  have hb := back_close hx
  have hf := fwd_close hx
  have hr : r⟦x⟧ ≼' 1 := hx.vsnd.vsnd.nreal
  unfold Ey Ei Ps Pl Pu Pm zOff
  udiff [back_good hx, fwd_good hx, Wy_good.shift hb, Wy_good.shift hf,
    Wi_good.shift hb, Wi_good.shift hf, inWind_good hr,
    Wz_good.shift hb, Wj_good.shift hb, Wz_good.shift hf, Wj_good.shift hf]
  simp only [ud_back hv, ud_fwd hv, hv, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, and_self]

private theorem hess_eq (hv : H⟦v.fst⟧ = 0) :
    hess x v w =
      (ud2 c.W (back x) (db w) (db v) + ud2 c.W (fwd x) (df w) (df v)) / Lf +
        (Li / Lf * ud inWind r⟦x⟧ 1) * (r⟦v⟧ * r⟦w⟧) := by
  rw [db, ud2_pass (back_close hx),
    df, ud2_pass (fwd_close hx)]
  grade tiny [blocks hx hv, ud_real inWind r⟦x⟧ r⟦v⟧, Lf_unit] unfolding [hess]

private theorem hess_symm (hv : H⟦v.fst⟧ = 0) (hw : H⟦w.fst⟧ = 0) :
    hess x v w = hess x w v := by
  rw [hess_eq hx hv, hess_eq hx hw, mul_comm r⟦v⟧,
    ud2_symm ((valid.W.shift (back_close hx)).ucont.of_le le_top),
    ud2_symm ((valid.W.shift (fwd_close hx)).ucont.of_le le_top)]

end

/-! ## Symmetry descends to the reduced Hessian -/

variable {q : Ul Window}

private def dl (q v : Ul Window) : Ul Total :=
  pair v (pair (ud Y q v) (ud R q v))

private theorem dl_fst (q v : Ul Window) : (dl q v).fst = v := fst_pair ..

private def outer (q v w : Ul Window) :=
  ud Gs q v * s⟦w⟧ + ud Gl q v * l⟦w⟧ + ud Gu q v * u⟦w⟧ + ud Gm q v * m⟦w⟧

section
variable (hq : Near q)
include hq

private theorem full_ud (v : Ul Window) : ud full q v = dl q v := by
  unfold full
  udiff [Y_good hq, R_good hq]
  rfl

private theorem dl_chain (v : Ul Window) {p : Ul Total → Ul ℝ}
    (hp : Good ⊥ ⊤ p (full q) 1) :
    ud p (full q) (dl q v) = ud (fun z => p (full z)) q v := by
  rw [ud_post ((full_good hq).ucont.of_le le_top) (hp.ucont.of_le le_top), full_ud hq]

private theorem dl_critical (v : Ul Window) {p : Ul Total → Ul ℝ}
    (hp : Good ⊥ ⊤ p (full q) 1)
    (he : ∀ z, Near z → p (full z) = 0) :
    ud p (full q) (dl q v) = 0 :=
  (dl_chain hq v hp).trans ((ud_eq_of_monad nat_small ((full_good hq).post hp le_top).internal
    (UCont.const (k := 1) (x := q) 0).internal (fun z hz => he z (hq.shift hz)) v).trans
      (ud_const ..))

private theorem dl_eqs (v : Ul Window) :
    ud Ey (full q) (dl q v) = 0 ∧ ud Ei (full q) (dl q v) = 0 ∧
    ud Ps (full q) (dl q v) = ud Gs q v ∧ ud Pl (full q) (dl q v) = ud Gl q v ∧
    ud Pu (full q) (dl q v) = ud Gu q v ∧ ud Pm (full q) (dl q v) = ud Gm q v :=
  have hb := full_bound hq
  ⟨dl_critical hq v (Ey_leading hb).1 (fun _ h => (critical h).1),
   dl_critical hq v (Ei_leading hb).1 (fun _ h => (critical h).2),
   dl_chain hq v (Ps_leading hb).1, dl_chain hq v (Pl_leading hb).1,
   dl_chain hq v (Pu_leading hb).1, dl_chain hq v (Pm_leading hb).1⟩

private theorem hess_dl (v w : Ul Window) :
    hess (full q) (dl q v) (dl q w) = outer q v w := by
  simp only [hess, dl_eqs hq v, dl_fst, zero_mul, zero_add, outer]

private theorem outer_symm (v w : Ul Window) (hv : H⟦v⟧ = 0) (hw : H⟦w⟧ = 0) :
    outer q v w = outer q w v := by
  rw [← hess_dl hq, ← hess_dl hq]
  exact hess_symm ((full_bound hq).mono bot_le) (by rw [dl_fst, hv]) (by rw [dl_fst, hw])

omit hq in
private theorem outer_basis (v : Ul Window) :
    outer q v es = ud Gs q v ∧ outer q v el = ud Gl q v ∧
    outer q v eu = ud Gu q v ∧ outer q v em = ud Gm q v := by
  pgrade [] unfolding [outer, es, el, eu, em, Patch.es, Patch.el, Patch.eu, Patch.em]

theorem Gus_eq : ud Gu q es = Gsu q := by
  have h := outer_symm hq es eu (fst_pair ..) (fst_pair ..)
  simpa only [outer_basis, Gsu] using h

theorem Gms_eq : ud Gm q es = Gsm q := by
  have h := outer_symm hq es em (fst_pair ..) (fst_pair ..)
  simpa only [outer_basis, Gsm] using h

theorem Gul_eq : ud Gu q el = Glu q := by
  have h := outer_symm hq el eu (fst_pair ..) (fst_pair ..)
  simpa only [outer_basis, Glu] using h

theorem Gls_eq : ud Gl q es = ud Gs q el := by
  have h := outer_symm hq es el (fst_pair ..) (fst_pair ..)
  simpa only [outer_basis] using h

theorem Guss_eq : ud2 Gu q es es = Gssu q :=
  (ud_eq_of_monad nat_small (du (Gu_good hq) es_bound).internal (Gsu_good hq).internal
      (fun _ hz => Gus_eq (hq.shift hz)) es).trans
    (ud2_symm ((Gs_good hq).ucont.of_le le_top) eu es)

end

/-! ## The two columns from entrance coupling -/

private def νy : Ul Total := pair 0 (pair 1 0)
private def νr : Ul Total := pair 0 (pair 0 1)
private def dry (v : Ul Window) : Ul Total := pair v 0

private theorem via (p : Ul Total → Ul ℝ) (v : Ul Window) :
    ud p (full q) (dl q v) =
      ud p (full q) (dry v) +
      ud p (full q) νy * ud Y q v + ud p (full q) νr * ud R q v := by
  have h : dl q v = dry v + ud Y q v • νy + ud R q v • νr := by
    pgrade [] unfolding [dl, dry, νy, νr]
  rw [h, ud_add_input, ud_add_input, ud_smul_input, ud_smul_input, smul_eq_mul,
    smul_eq_mul, mul_comm (ud Y ..), mul_comm (ud R ..)]

omit [Context] in
private theorem vertical_bound : un νy ≼ₙ 1 ∧ un νr ≼ₙ 1 := by
  pgrade [] unfolding [νy, νr]

section
variable (hx : un x ≼' 1)
include hx

private theorem dry_eqs :
    ud Ps x (dry eu) = 0 ∧
    ud Pl x (dry eu) = 0 ∧
    ud Pu x (dry es) = 0 ∧
    ud Ei x (dry eu) = ud Pu x νr := by
  have hs : H⟦(dry es).fst⟧ = 0 := by pgrade [] unfolding [dry, es]
  have hu : H⟦(dry eu).fst⟧ = 0 := by pgrade [] unfolding [dry, eu]
  have hr : H⟦νr.fst⟧ = 0 := by pgrade [] unfolding [νr]
  have hb : db (dry eu) = 0 := by
    pgrade [] unfolding [db, passDir, dry, eu, Patch.eu]
  have hf : df (dry es) = 0 := by
    pgrade [] unfolding [df, passDir, dry, es, Patch.es]
  rw [(blocks hx hu).2.2.1, (blocks hx hu).2.2.2.1, (blocks hx hs).2.2.2.2.1, hb, hf]
  have h : ud Ei x (dry eu) = ud Pu x νr := by
    have h := hess_symm hx hu hr
    simpa only [hess, dry, νr, eu, Patch.eu, fst_pair, snd_pair, ufst_zero,
      usnd_zero, mul_zero, mul_one, add_zero, zero_add] using h
  simp only [ud_zero_input, mul_zero, h, and_self]

private theorem explicit :
    ud Ps x νr = (-Lz * Li / Lf) * c.Wzi (back x) ∧
    ud Pl x νr = (Lj * Li / Lf) * ud c.Wj (back x) Window.ei ∧
    ud Pu x νy = (Lz * Ly / Lf) * ud c.Wz (fwd x) Window.ey ∧
    ud Pu x νr = (Lz * Li / Lf) * c.Wzi (fwd x) := by
  have hy := blocks hx (v := νy) (by pgrade [] unfolding [νy])
  have hr := blocks hx (v := νr) (by pgrade [] unfolding [νr])
  have h : db νr = Li • Window.ei ∧ df νr = Li • Window.ei ∧ df νy = Ly • Window.ey := by
    pgrade [] unfolding [db, df, passDir, νr, νy]
  simp only [hy, hr, h, ud_smul_input, smul_eq_mul]
  grade tiny [Lf_unit] unfolding [Cal.Wzi]

private theorem μ_sizes :
    ud Ps x νr ≍' δ 0.5 ∧ ud Pl x νr ≼' δ 0.8 ∧ ud Pu x νr ≍' δ 0.5 := by
  have hz : Good c.g ⊤ c.Wzi c.base 1 := du Wz_good basis_bound.2.2.1
  have hb := back_close hx
  have hf := fwd_close hx
  grade tiny [explicit hx, units, valid.zi, (hz.vcont hb).nreal, (hz.vcont hf).nreal,
    value ((du Wj_good basis_bound.2.2.1).shift hb)]

end

private theorem col_y {x : Ul Total} (hx : un x ≼ₙ 1) :
    ud Ps x νy ≈ₙ -1 - y⟦x⟧ ∧
    ud Pl x νy ≈ₙ -1 ∧
    ud Ei x νy ≈ₙ 0 ∧
    ud Ei x νr ≈ₙ 1 := by
  have hs := Ps_leading hx
  have hl := Pl_leading hx
  have hi := Ei_leading hx
  obtain ⟨hy, hr⟩ := vertical_bound
  have h := And.intro (tol_val (du hs.2 hy)) (And.intro (tol_val (du hl.2 hy))
    (And.intro (tol_val (du hi.2 hy)) (tol_val (du hi.2 hr))))
  udiff [hs.1, hl.1, hi.1] at h
  · simp only [Nat.cast_ofNat, Nat.reduceSub] at h
    pgrade [h] unfolding [νy, νr]
  · trop

section
variable (hq : Near q)
include hq

private theorem su_rel :
    Gsu q = ud Ps (full q) νy * ud Y q eu + ud Ps (full q) νr * ud R q eu ∧
    Glu q = ud Pl (full q) νy * ud Y q eu + ud Pl (full q) νr * ud R q eu ∧
    ud Pu (full q) νr + ud Ei (full q) νy * ud Y q eu + ud Ei (full q) νr * ud R q eu = 0 := by
  have hd := dry_eqs ((full_bound hq).mono bot_le)
  obtain ⟨_, hi, hs, hl, _⟩ := dl_eqs hq eu
  rw [via, hd.1, zero_add] at hs
  rw [via, hd.2.1, zero_add] at hl
  rw [via, hd.2.2.2] at hi
  exact ⟨hs.symm, hl.symm, hi⟩

private theorem us_rel :
    Gsu q = ud Pu (full q) νy * ud Y q es + ud Pu (full q) νr * ud R q es := by
  rw [← Gus_eq hq, ← (dl_eqs hq es).2.2.2.2.1, via,
    (dry_eqs ((full_bound hq).mono bot_le)).2.2.1, zero_add]

private theorem col_bound :
    ud Ps (full q) νy ≍ₙ 1 ∧ ud Pl (full q) νy ≍ₙ 1 ∧
    ud Ei (full q) νy ≼ₙ 1 ∧ ud Ei (full q) νr ≍ₙ 1 := by
  have hy : y⟦full q⟧ ≈ₙ 1 := by rw [full, snd_pair, fst_pair]; exact Y_close hq
  grade [col_y (full_bound hq), hy]

variable (hg : Gsu q ≺' δ 1)
include hg

private theorem yu_bound : ud Y q eu ≼' δ 1 := by
  -- Since R_u is ≼ δ 0.5, isolate Y_u from G_su.
  trop [tiny, hg, (su_rel hq).1, (col_bound hq).1,
    (μ_sizes ((full_bound hq).mono bot_le)).1, value (du (R_precise hq) eu_bound)]

theorem Glu_size : Glu q ≍' δ 1 := by
  -- Nonsingularity from the second column: R_u has size δ 0.5,
  -- so Y_u has size δ 1 to cancel its contribution in G_su.
  trop [tiny, hg, su_rel hq, col_bound hq, μ_sizes ((full_bound hq).mono bot_le),
    yu_bound hq hg]

private theorem pu_bound : ud Pu (full q) νy ≼' δ 1 := by
  trop [tiny, hg, us_rel hq, Ys hq, (μ_sizes ((full_bound hq).mono bot_le)).2.2,
    value (du (R_precise hq) es_bound)]

end

/-! ## A second u derivative

Differentiate the us expression. In this direction the actual passage
arguments vary by at most order `δ 2`. Thus even the normalized zy
coefficient varies by at most order `δ 1`.
-/

private def longPoint (q : Ul Window) := fwd (full q)
private def wzy (p : Ul Window) := ud c.Wz p Window.ey

private def expression (q : Ul Window) :=
  (Lz * Ly / Lf) * wzy (longPoint q) * ud Y q es +
  (Lz * Li / Lf) * c.Wzi (longPoint q) * ud R q es

section
variable (hq : Near q)
include hq

private theorem longPoint_good : Good c.g ⊤ longPoint q 1 :=
  ((full_good hq).gauge bot_le).post (fwd_good ((full_bound hq).mono bot_le)) le_top

private theorem longPoint_slow (hg : Gsu q ≺' δ 1) :
    un (ud longPoint q eu) ≼' δ 2 := by
  have hh := fwd_good ((full_bound hq).mono bot_le)
  have hv : H⟦(dl q eu).fst⟧ = 0 := by rw [dl_fst]; exact fst_pair ..
  unfold longPoint
  rw [ud_post ((full_good hq).ucont.of_le le_top) (hh.ucont.of_le le_top),
    full_ud hq, ud_fwd hv]
  pgrade tiny [units, yu_bound hq hg, value (du (R_precise hq) eu_bound)]
    unfolding [df, passDir, dl, eu, Patch.eu, Window.ey, Window.ei, Window.ez, Window.ej]

private theorem expr_eq : Gsu q = expression q := by
  have he := explicit ((full_bound hq).mono bot_le)
  rw [us_rel hq, he.2.2.1, he.2.2.2]
  rfl

theorem Gsuu_size (hg : Gsu q ≺' δ 1) : ud Gsu q eu ≼' δ 1 := by
  have hb := (full_bound hq).mono (show ⊥ ≤ c.g from bot_le)
  have hl : un (longPoint q - c.base) ≺' 1 := fwd_close hb
  have hy : Good c.g ⊤ wzy (longPoint q) 1 := (du Wz_good basis_bound.2.1).shift hl
  have hi : Good c.g ⊤ c.Wzi (longPoint q) 1 := (du Wz_good basis_bound.2.2.1).shift hl
  have hc : UCont 1 expression q := by
    unfold expression
    ujet [longPoint_good hq, hy, hi, du (Y_good hq) es_bound, du (R_good hq) es_bound]
  have hK : Lz * Ly / Lf * wzy (longPoint q) ≼' δ 1 := by
    unfold wzy longPoint
    rw [← (explicit hb).2.2.1]
    exact pu_bound hq hg
  have hs := longPoint_slow hq hg
  have hyd : ud wzy (longPoint q) (ud longPoint q eu) ≼' δ 2 := by
    trop [hs, hy.ud_le le_top (ud longPoint q eu)]
  rw [ud_eq_of_monad nat_small (Gsu_good hq).internal hc.internal
    (fun _ hz => expr_eq (hq.shift hz))]
  unfold expression
  udiff [longPoint_good hq, hy, hi, du (Y_good hq) es_bound, du (R_good hq) es_bound]
  have hY := du ((Y_good hq).gauge (show ⊥ ≤ c.g from bot_le)) es_bound
  have hR := du (R_precise hq) es_bound
  trop [tiny, units, hK, hyd, hs, hi.ud_le le_top (ud longPoint q eu), value hi,
    value hY, value hR, value (du hY eu_bound), value (du hR eu_bound)]

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
