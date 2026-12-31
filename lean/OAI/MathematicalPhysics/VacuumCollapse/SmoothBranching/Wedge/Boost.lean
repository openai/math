module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Recovering high regularity through the tail

Cf. V, H–J. Need very high regularity of a wave minus play (modulo
a tiny residual). First obtain low-order agreement through the leading
data. Then use the PDE to bootstrap. Here we work in boxes, in comoving
coordinates through the tail, for fields supported away from the
spatial boundary.

* `gain`: Boost the decay of an already rapidly decaying field, given
  estimates on its wave residual.
* `Model.boost`: The version with two precisions, high decay plus a
  small multiple (tiny) of low decay, on a box at infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Boost

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Set Filter Function Real WJ
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "Z" => V 4
local notation "Y" => V 3

variable {B : Budget}

section Longitudinal
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem segment {a : Hy ℝ} {f g : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → Ev (HasDerivAt f (g t) t) ∧ ‖g t‖ ≲[B] a) :
    ‖f 1 - f 0‖ ≲[B] a := by
  have e : Ev (∀ t ∈ Icc 0 1, HasDerivAt f (g t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun h' => (h t h').1
  obtain ⟨C, hc, _, hb⟩ := B.uniform (fun t => t ∈ Icc 0 1) (fun t => ‖g t‖)
    (fun _ => a) (fun t ht => (h t ht).2)
  refine Budget.Bound.trans (y := C * |a|) (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
  · filter_upwards [e, hb] with i e hb
    exact norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (e t ht).hasDerivWithinAt)
      (fun t ht => (le_abs_self _).trans (hb t (Ico_subset_Icc_self ht)))
  ugrow [B.bound_one.mpr hc]

def jog (x : Z) (v t : ℝ) : Z := x + t • v • Pi.single 1 1

variable {D : Hy (Set Z)} {a : Hy (ℝ → ℝ)} {u : Hy (Z → E)} {x : Hy Z}

/-- At a bounded longitudinal distance we encounter open zeros of `u`. -/
def Rest (D : Hy (Set Z)) (u : Hy (Z → E)) (x : Hy Z) : Prop :=
  ∃ v : Hy ℝ, v ≲ 1 ∧ Ev (MapsTo (jog x v) (Icc 0 1) D) ∧
    Ev (u =ᶠ[𝓝 (jog x v 1)] fun _ => 0)

theorem longitudinal (hx : Ev (x ∈ D))
    (hr : Rest D u x)
    (hu : ∀ y : Hy Z, Ev (y ∈ D) → ∀ n : ℕ, Ev (ContDiffAt ℝ n u y))
    (hv : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (a (y 0)) (pd 1 u) y) :
    AllJetAt B (a (x 0)) u x := by
  obtain ⟨v, h, m, e⟩ := hr
  intro n
  refine .of_pds (hu x hx n) (fun l hl => ?_) (.const n)
  let f : Hy (ℝ → E) := fun t => pds l u (jog x v t)
  let g : Hy (ℝ → E) := fun t => v • pds l (pd 1 u) (jog x v t)
  suffices hh : ‖f 1 - f 0‖ ≲[B] a (x 0) by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hh
    filter_upwards [e] with i e
    unfold f
    change u =ᶠ[𝓝 _] 0 at e
    rw [e.pds_eq, pds_zero]
    simp [jog]
  refine segment (g := g) ?_
  · intro t ht
    have hy : Ev (jog x v t ∈ D) := by
      filter_upwards [m, ht] with i m ht using m ht
    constructor
    · filter_upwards [hu _ hy (n+1), hl] with i hd hl
      have d : ContDiffAt ℝ (l.length + (1:ℕ∞ω)) u (jog x v t) :=
        hd.of_le (by exact_mod_cast Nat.add_le_add_right hl 1)
      have p : HasDerivAt (jog x v) (v • Pi.single 1 1) t := by
        simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (v • Pi.single 1 1)).const_add x
      unfold g
      rw [pds_pd_comm d, pd, ← map_smul]
      exact ((d.pds l (add_comm ..).le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t p
    have b := (JetAt.pds (k := 0) l ((hv _ hy n).of_le (by simpa using hl))).val
    have eq [UIdx] : jog x v t 0 = x 0 := by simp [jog]
    simp only [eq] at b
    simp only [g, norm_smul, Real.norm_eq_abs]
    ugrow [h, b]

end Longitudinal

variable {I : Type} [Fintype I] [DecidableEq I]

lemma leading_resid (r : Frame.Rates) (l : LC I ℝ)
    {u : Z → I → ℝ} {x : Z} (hu : ContDiffAt ℝ 2 u x) (hw : l.w ≠ 0) :
    (l.leading r).resid (j2 u x) =
      (-2 * l.w) • (pd 0 (pd 1 u) x - l.redR r *ᵥ pd 1 u x) := by
  have e (i : Fin 4) (b : Matrix I I ℝ) y :
      (if i = 1 then b else 0) *ᵥ y = if i = 1 then b *ᵥ y else 0 := by split <;> simp
  simp [LC.leading, LC.resid, boxJet, LC.lower, LC.a, LC.b, LC.c,
    Matrix.single, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib,
    j2, j1, grad, hess, e, ite_and, -mul_inv_rev, LC.redR, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [pd_comm hu 1 0]
  conv_rhs => rw [smul_sub, smul_sub, smul_inv_smul₀ (mul_ne_zero (by norm_num) hw)]
  module

variable {r : Frame.Rates} {μ : ℝ} {l z : Hy (Z → LC I ℝ)} {u : Hy (Z → I → ℝ)}

lemma jet_j2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy Z} {a : Hy ℝ} {f : Hy (Z → E)}
    (h : AllJetAt B a f x) : AllJetAt B a (j2 f) x :=
  (h.prodMk (.pi fun i : Fin 4 => h.pd i)).prodMk
    (.pi fun i : Fin 4 => .pi fun j : Fin 4 => (h.pd j).pd i)

omit [DecidableEq I] in
lemma jet_applyLC {x : Hy Z} {a b : Hy ℝ}
    (h : AllJetAt B a l x) (g : AllJetAt B b u x) :
    AllJetAt B (a * b) (applyLC l u) x :=
  h.bilinear (LC.residL I ℝ) (jet_j2 g)

/-- Hatted weight estimates improve if the leading operator has a better bound. -/
theorem gain [RetAPI]
    {a b : Hy (ℝ → ℝ)} {D : Hy (Set Z)} {x : Hy Z}
    (p : Ev (PastOpen D)) (hx : Ev (x ∈ D))
    (g : Grows μ D (fun y => indR r l (y 0)))
    (j : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B 1 (fun y => indR r l (y 0)) y)
    (c : ∀ y : Hy Z, Ev (y ∈ D) → Ev (indC l (y 0) ≠ 0) ∧
      AllJetAt B 1 (fun y => (indC l (y 0))⁻¹) y)
    (ha : Falls B μ a) (hb : Falls B μ b)
    (hu : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (b (y 0)) u y)
    (hf : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (a (y 0)) (applyLC (topLC r l) u) y)
    (hr : Rest D u x) :
    AllJetAt B (a (x 0)) u x := by
  let f : Hy (Z → I → ℝ) := fun y => (indC l (y 0))⁻¹ • applyLC (topLC r l) u y
  refine longitudinal hx hr (fun y hy n => (hu y hy n).cd) fun y hy => ?_
  refine rayRet.recover (f := f) p g j ha (fun z hz =>
    ((c z hz).2.smul (hf z hz)).mono (by ugrow [])) hb
    (fun z hz => (hu z hz).pd 1) ?_ hy
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  filter_upwards [(c z hz).1, (hu z hz 2).cd] with i hc hd
  rw [indC] at hc
  unfold f indC applyLC topLC indR
  rw [leading_resid _ _ hd (right_ne_zero_of_mul hc), inv_smul_smul₀ hc, add_sub_cancel]

def two (ε p q d : ℝ) := d ^ q + ε * d ^ p

namespace two

variable {ε p p' q q' s d : ℝ}

lemma pos (he : 0 < ε) (hd : 0 < d) : 0 < two ε p q d := by unfold two; positivity

lemma mono (he : 0 < ε) (hd : d ∈ Ioc 0 1) (hp : p' ≤ p) (hq : q' ≤ q) :
    two ε p q d ≤ two ε p' q' d :=
  add_le_add (rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hd.1 hd.2 hp) he.le)

lemma shift (hd : 0 < d) : d ^ s * two ε p q d = two ε (p+s) (q+s) d := by
  simp only [two, rpow_add hd]
  ring

end two

variable {m p q δ : ℝ} {ε : Hy ℝ}

lemma two.falls (hr : 0 < r.κ) (he : Ev (0 < ε)) (hp : m < p) (hq : m < q) :
    Falls B (m*r.κ) (fun t => two ε p q (r.d 0 t)) := by
  have h (p : ℝ) (hp : m < p) : Falls B (m*r.κ) (fun t => r.d 0 t ^ p) := by
    simpa only [Frame.Rates.d_eq, ← exp_mul, sub_zero, mul_assoc,
      mul_left_comm, mul_comm] using Falls.exponential (B := B) (mul_lt_mul_of_pos_right hp hr)
  exact (h q hq).add ((h p hp).scale he)

structure FarBox (c : Y) (w : ℝ) (x : Hy Z) : Prop where
  time : Near atBot (x 0)
  box : Ev (sp x ∈ Metric.ball c w)

namespace FarBox

variable {c : Y} {w : ℝ} {x y : Hy Z}

lemma small (hx : FarBox c w x) (hr : 0 < r.κ) : Ev (r.d 0 (x 0) ∈ Ioc 0 1) := by
  filter_upwards [hx.time.ev (eventually_le_atBot 0)] with i hi
  exact ⟨r.d_pos .., exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hi) hr.le)⟩

lemma pos (hx : FarBox c w x) : 0 < w :=
  ev_const.mp (hx.box.mono fun h => dist_nonneg.trans_lt h)

private def down (c : Y) (w : ℝ) (x : Z) :=
  {y : Z | y 0 < x 0 + 1 ∧ sp y ∈ Metric.ball c w}

private lemma past (x : Z) : PastOpen (down c w x) where
  isOpen := (isOpen_lt (continuous_apply 0) continuous_const).inter
    ((show IsOpen (Metric.ball c w) from Metric.isOpen_ball).preimage
      (show Continuous (sp : Z → Y) from continuous_pi fun k => continuous_apply k.succ))
  past h hs := by simp [down] at *; exact ⟨hs.trans_lt h.1, h.2⟩

private lemma mem (hx : FarBox c w x) : Ev (x ∈ down c w x) :=
  hx.box.mono fun h => ⟨by simp, h⟩

private lemma cover (hx : FarBox c w x) (hy : Ev (y ∈ down c w x)) : FarBox c w y where
  box := hy.mono fun h => h.2
  time := by
    refine tendsto_atBot.2 fun b => ?_
    change Ev (y 0 ≤ b)
    filter_upwards [hy, hx.time.ev (eventually_le_atBot (b-1))] with i hy h
    linarith [hy.1]

private lemma rest {E : Type*} [NormedAddCommGroup E] {u : Hy (Z → E)} (hx : FarBox c w x)
    (h : ∀ y : Hy Z, FarBox c w y → Ev (w/2 ≤ y 1 - c 0) →
      Ev (u =ᶠ[𝓝 y] fun _ => 0)) :
    Rest (down c w x) u x := by
  let v : Hy ℝ := c 0 + w/2 - x 1
  have e [UIdx] (t : ℝ) : jog x v t 1 = x 1 + t * v := by simp [jog]
  have a : Ev (|x 1 - c 0| < w) := hx.box.mono fun h => (dist_pi_lt_iff hx.pos).mp h 0
  have m : Ev (MapsTo (jog x v) (Icc 0 1) (down c w x)) := by
    filter_upwards [hx.box, a] with i hi ha t ht
    refine ⟨by simp [jog], (dist_pi_lt_iff hx.pos).mpr fun k => ?_⟩
    change dist (jog x v t k.succ) (c k) < w
    by_cases hk : k = 0
    · subst k
      rw [Fin.succ_zero_eq_one, e, Real.dist_eq]
      rcases ht with ⟨ht, ht'⟩
      dsimp [v]
      rw [abs_lt] at ha ⊢
      constructor <;> nlinarith [hx.pos]
    · have ne : k.succ ≠ 1 := fun hh => hk (Fin.succ_inj.mp hh)
      simpa [jog, ne] using! (dist_pi_lt_iff hx.pos).mp hi k
  refine ⟨v, bound_one_iff.mpr ⟨2*w, ?_⟩, m, h _ (hx.cover (m.mono fun h => h (by simp))) ?_⟩
  · filter_upwards [a] with i ha
    dsimp [v]; rw [abs_lt] at ha
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact .of_forall (by intro; rw [e]; dsimp [v]; linarith)

end FarBox

/-- The leading operator has good indicial estimates.
`z` is the true operator in comoving coordinates, modeled on `topLC r l`. -/
structure Model (B : Budget) (c : Y) (w : ℝ) (r : Frame.Rates) (m δ : ℝ)
    (l z : Hy (Z → LC I ℝ)) : Prop where
  pos : 0 < r.κ
  gap : 0 < δ
  grows (s t : Hy ℝ) (ht : Near atBot t) (hs : Ev (s ≤ t)) :
    ‖Micro.ampAlong (indR r l) s t‖ ≲ exp (m*r.κ*(t-s))
  rate (x : Hy Z) (hx : FarBox c w x) : AllJetAt B 1 (fun y => indR r l (y 0)) x
  coeff (x : Hy Z) (hx : FarBox c w x) : Ev (indC l (x 0) ≠ 0) ∧
    AllJetAt B 1 (fun y => (indC l (y 0))⁻¹) x
  error (x : Hy Z) (hx : FarBox c w x) :
    AllJetAt B (r.d 0 (x 0) ^ δ) (z - topLC r l) x

variable [RetAPI] {c : Y} {w : ℝ}

namespace Model

variable (M : Model B c w r m δ l z)
  (he : Ev (0 < ε)) (hp : m < p)
  (hr : ∀ y : Hy Z, FarBox c w y → Ev (w/2 ≤ y 1 - c 0) →
    Ev (u =ᶠ[𝓝 y] fun _ => 0))
  (hf : ∀ y : Hy Z, FarBox c w y →
    AllJetAt B (two ε p q (r.d 0 (y 0))) (applyLC z u) y)

include M he hp hr hf

private lemma step {s s' : ℝ} (hs : m < s) (hs' : m < s') (hq : s' ≤ q)
    (h : s' ≤ s + δ)
    (hu : ∀ y : Hy Z, FarBox c w y → AllJetAt B (two ε p s (r.d 0 (y 0))) u y)
    (x : Hy Z) (hx : FarBox c w x) :
    AllJetAt B (two ε p s' (r.d 0 (x 0))) u x := by
  refine gain (.of_forall (FarBox.past x)) hx.mem ?_
    (fun y hy => M.rate y (hx.cover hy)) (fun y hy => M.coeff y (hx.cover hy))
    (two.falls M.pos he hp hs') (two.falls M.pos he hp hs)
    (fun y hy => hu y (hx.cover hy)) ?_ (hx.rest hr)
  · intro z a b hb ha
    have t : Near atBot b := by simpa only [tx_zero] using (hx.cover hb).time
    exact M.grows a b t ha
  intro y hy
  have t := hx.cover hy
  let d : Hy ℝ := r.d 0 (y 0)
  have small : Ev (d ∈ Ioc 0 1) := t.small M.pos
  have a : two ε p q d ≲[B] two ε p s' d := by
    apply Budget.Bound.of_le
    · exact he.mono fun h => (two.pos h (r.d_pos ..)).le
    filter_upwards [he, small] with i hi hd using two.mono hi hd le_rfl hq
  have b : d ^ δ * two ε p s d ≲[B] two ε p s' d := by
    simp only [d, two.shift (r.d_pos _ _)]
    apply Budget.Bound.of_le
    · exact he.mono fun h => (two.pos h (r.d_pos ..)).le
    filter_upwards [he, small] with i hi hd using two.mono hi hd (by linarith [M.gap]) h
  refine (((hf y t).mono a).sub ((jet_applyLC (M.error y t) (hu y t)).mono b)).congr ?_
  exact .of_forall (.of_forall fun _ => by
    simp only [applyLC, Pi.sub_apply, ← LC.residL_apply, map_sub,
      sub_apply, sub_sub_cancel])

/-- Boost a low decay estimate by using a high decay estimate on the
wave residual; allow a second, low decay error of tiny size. -/
theorem boost (hq : p ≤ q)
    (hu : ∀ y : Hy Z, FarBox c w y → AllJetAt B (r.d 0 (y 0) ^ p) u y)
    (x : Hy Z) (hx : FarBox c w x) :
    AllJetAt B (two ε p q (r.d 0 (x 0))) u x := by
  let s (n : ℕ) := min q (p+n*δ)
  have lower (n : ℕ) : m < s n := lt_min (hp.trans_le hq) (hp.trans_le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) M.gap.le)))
  have H (n : ℕ) : ∀ y : Hy Z, FarBox c w y →
      AllJetAt B (two ε p (s n) (r.d 0 (y 0))) u y := by
    induction n with
    | zero =>
      intro y hy
      rw [show s 0 = p by simp [s, hq]]
      exact (hu y hy).mono (.of_le (.of_forall (rpow_nonneg (r.d_pos ..).le _))
        (he.mono fun h => le_add_of_nonneg_right
          (mul_nonneg h.le (rpow_nonneg (r.d_pos ..).le _))))
    | succ n ih =>
      refine M.step he hp hr hf (lower n) (lower _) (min_le_left ..) ?_ ih
      dsimp [s]; rw [← min_add_add_right]
      exact min_le_min (by linarith [M.gap]) (by push_cast; linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/δ)
  have : s n = q := min_eq_left (by linarith [(div_lt_iff₀ M.gap).mp hn])
  simpa only [this] using H n x hx

end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Boost
