module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Playback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Spec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RealPen

/-!
# The wave equation on the screen

Part of [V] K8.

To estimate the screen residual we work **before angle substitution**
and polynomially, clearing a final power of the relative period p
(in addition to the determinant factors). Use the `RealRep` asymptotic
algebra: the representation extends from the data to **all slots** of
the actual pencil by differentiation (`pencil_rep`), thus to the
polynomial equation itself. That equation vanishes in the expansions by
the construction; thus it's negligible. Finally, identify with the
residual (at the angle), divide and extract the estimates, also for
the variation.

Results:

* `error`: residual (and variation) is beyond all orders.
* `eik_estimate`: the eikonal equation of each branch to good accuracy
  above radius 1/k. This is not needed for `error`, but comes from the
  same representation and is important for the lens estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit

set_option autoImplicit false

noncomputable section

open Set Filter Topology

open Corner.Dilation

open scoped Dominance Est
open scoped Accelerate
open Focus Focus.Rows Gauge
open ER Veil

/-! ## Actual pencil

Q variables: parameter y, screen point x (axis coordinates), and angle.
At fixed y use associated stage point (lab position and angle) and
the unit-scale pencil on the lab fields. The corresponding actual
pencil for comparison with the series is simply that one rescaled
(computed **before** substituting the angle).
-/

abbrev FieldQ := Q → ℝ
abbrev Stage := Pt × ℝ

def stage (h : Hub) (q : Q) : Stage := (h.ax.lab q.1.2, q.2)
def mapLab (h : Hub) (y : ℝ) (z : Stage) : Q := ((y, h.ax.localize z.1), z.2)

def labScale (h : Hub) (k : ℝ) (z : Stage) := screenScale k (h.ax.localize z.1)

section
variable (h : Hub) (c : Coil) (k : ℝ) (χ : Y → ℝ) (y : ℝ)
def G : TenF := fun x => mean c k (y, h.ax.localize x)
def Φ : ScalF := fun x => wavePhase k χ (y, h.ax.localize x)
def A (w : Stage) : Ten ℝ := (labScale h k w)⁻¹ • (fun l => loud c k l (mapLab h y w))
def P (i : Port) : ScalF := fun x => backdrop c k (.port i) (y, h.ax.localize x)

/-- The pencil at unit scale (relative period k⁻¹), on lab fields at fixed y.
`G` is mean metric; `Φ` is phase built with chosen phase correction χ; `A`
is amplitude with the screen prefactor 1/s folded in; `P` are ports. -/
def unit :=
  unitPen (P h c k y) k⁻¹ (G h c k y) (Φ h k χ y) (A h c k y)

/-- The actual pencil at q. -/
def nib (q : Q) :=
  let s := screenScale k q.1.2
  Pencil.scale s s⁻¹ ((unit h c k χ q.1.1).here (stage h q))
end

/-! ## Derivative geometry

Related calculation: `Look.step` and `Look.phase` (`Corner.Plate`)
for the formal diagonal operators (fields on `Pt`, radius scaling).
Here, fields on `Q` and screen scaling:
spool a weighted family of lab fields onto Q by reading at associated stage
point and multiplying by screen scale to the weight. To read a derivative
of a field (increasing the weight), take a scaled derivative D of the
spooled field and correct for the weight. Also calculate phase gradient.
-/

def spool (h : Hub) (k : ℝ) (n : ℕ) (v : ℝ → Stage → ℝ) (q : Q) :=
  screenScale k q.1.2 ^ n * v q.1.1 (stage h q)

def scaleQ (k : ℝ) (q : Q) := screenScale k q.1.2
def periodQ (k : ℝ) (q : Q) := period k q.1.2

def B (h : Hub) (j : Fin 3) (i : Fin 4) (x : Pt) :=
  h.toAxis x j.succ i

def pdQ (j : Fin 4) : FieldQ → FieldQ := pd (.inl (.inr j))
def pdAngle : FieldQ → FieldQ := pd (.inr ())

/-- Scaled lab derivative. -/
def D (h : Hub) (k : ℝ) (i : Fin 4) (u : FieldQ) (q : Q) :=
  (if i = 0 then scaleQ k q * pdQ 0 u q else 0) +
  ∑ j : Fin 3, B h j i q.1.2 * (scaleQ k q * pdQ j.succ u q)

def ds (h : Hub) (k : ℝ) (i : Fin 4) (q : Q) :=
  ∑ j : Fin 3, B h j i q.1.2 * pd j.succ (screenScale k) q.1.2

variable {h : Hub}

section
open scoped PD
variable (hh : h.Good)
include hh

theorem axis {x : Pt} (hx : x ∈ h.dom) : h.ax.GoodAt h.G (x 0) :=
  hh.heart.axis_diamond (h.dom_sub hx)

theorem lab {x : Pt} (hx : x ∈ h.dom) : h.ax.GoodAt h.G (h.ax.lab x 0) :=
  hh.ax_lab (diamond_time (h.dom_sub hx))

variable {q : Q} (hx : q.1.2 ∈ h.dom)
include hx

theorem at_stage : mapLab h q.1.1 (stage h q) = q := by
  simp [mapLab, stage, (axis hh hx).localize_lab]

theorem map_cat : CAt ⊤ (mapLab h q.1.1) (stage h q) := by
  unfold mapLab stage
  est [(lab hh hx).localize_reg]

theorem scale_stage (k : ℝ) :
    labScale h k (stage h q) = scaleQ k q := by
  simp [labScale, stage, scaleQ, (axis hh hx).localize_lab]

theorem labScale_cat (k : ℝ) :
    CAt ⊤ (labScale h k) (stage h q) :=
  cat_scale.chain ((lab hh hx).localize_reg.chain (x := stage h q)
    (f := Prod.fst) contDiffAt_fst)

theorem lab_cat {u : FieldQ} (hu : CAt 1 u q) :
    CAt 1 (u ∘ mapLab h q.1.1) (stage h q) :=
  CAt.chain (g := u) (f := mapLab h q.1.1) (by rw [at_stage hh hx]; exact hu)
    ((map_cat hh hx).lower le_top)

theorem lab_derivatives {u : FieldQ} (hu : CAt 1 u q) :
    (∀ (k : ℝ) (i : Fin 4), D h k i u q =
      scaleQ k q * pd (.inl i) (u ∘ mapLab h q.1.1) (stage h q)) ∧
    pdAngle u q = pd (.inr ()) (u ∘ mapLab h q.1.1) (stage h q) := by
  have cu : CAt 1 u ((q.1.1, h.ax.localize (h.ax.lab q.1.2)), q.2) := by
    rw [(axis hh hx).localize_lab]; exact hu
  have cl := (lab hh hx).localize_reg
  unfold mapLab stage
  constructor
  · intro k i
    have clock : pd i h.ax.localize (h.ax.lab q.1.2) 0 = if i = 0 then 1 else 0 :=
      hh.toAxis_clock hx i
    trans scaleQ k q * ∑ j, pd i h.ax.localize (h.ax.lab q.1.2) j * pdQ j u q
    swap
    · pdiff; simp [Fintype.sum_sum_type, pdQ, (axis hh hx).localize_lab]
    rw [Fin.sum_univ_succ, clock, mul_add, Finset.mul_sum, D]
    congr 1
    · split <;> simp [pdQ]
    · exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  · pdiff
    simp [Fintype.sum_sum_type, pdAngle, (axis hh hx).localize_lab]

omit hh hx in
theorem scale_time (k : ℝ) (x : Pt) : pd 0 (screenScale k) x = 0 :=
  pd_stationary fun _ e => by simp [screenScale, rho, awaken, rad, e]

theorem scale_derivatives (k : ℝ) :
    (∀ i, pd (.inl i) (labScale h k) (stage h q) = ds h k i q) ∧
    pd (.inr ()) (labScale h k) (stage h q) = 0 := by
  unfold stage
  have d := (labScale_cat hh hx k).diff le_top
  constructor
  · intro i
    rw [pd_inl i d]
    change pd i (fun x => screenScale k (h.ax.localize x)) (h.ax.lab q.1.2) = _
    rw [pd_comp i (cat_scale.diff le_top) ((lab hh hx).localize_reg.diff le_top),
      (axis hh hx).localize_lab, Fin.sum_univ_succ, scale_time, smul_zero, zero_add]
    rfl
  · rw [pd_inr () d]
    simp [labScale, pd_const]

/-- Spooling and differentiation: raise weight on a lab derivative,
not on angle derivative. Apply the product rule at the stage point to
the identity pulling the spool back there (`e`). -/
theorem advance (k : ℝ) (hnz : scaleQ k q ≠ 0) (n : ℕ)
    (v : ℝ → Stage → ℝ) (hu : CAt 1 (spool h k n v) q) :
    (∀ i, spool h k (n+1) (fun y => pd (.inl i) (v y)) q =
      D h k i (spool h k n v) q - n * ds h k i q * spool h k n v q) ∧
    spool h k n (fun y => pd (.inr ()) (v y)) q = pdAngle (spool h k n v) q := by
  -- Undoing spool: v on stage is also C¹.
  have e : spool h k n v ∘ mapLab h q.1.1 =ᶠ[𝓝 (stage h q)]
      fun z => labScale h k z ^ n * v q.1.1 z := by
    have c : ContinuousAt (fun z : Stage => z.1 0) (stage h q) := by fun_prop
    filter_upwards [c.eventually (lab hh hx).near] with z hz
    simp [spool, mapLab, stage, hz.lab_localize, labScale]
  have cw := (lab_cat hh hx hu).congr e.symm
  have cs := (labScale_cat hh hx k).lower (l := 1) le_top
  have ne : labScale h k (stage h q) ^ n ≠ 0 := by
    rw [scale_stage hh hx k]
    exact pow_ne_zero _ hnz
  have cv : CAt 1 (v q.1.1) (stage h q) := by
    apply (((cs.pow n).inv ne).mul cw).congr_of_eventuallyEq
    filter_upwards [(cs.pow n).continuousAt.eventually (eventually_ne_nhds ne)] with z nz
    exact (inv_mul_cancel_left₀ nz _).symm
  have dp (i) : pd i (spool h k n v ∘ mapLab h q.1.1) (stage h q) =
      n * labScale h k (stage h q) ^ (n-1) * pd i (labScale h k) (stage h q) *
        v q.1.1 (stage h q) +
      labScale h k (stage h q) ^ n * pd i (v q.1.1) (stage h q) := by
    rw [pd_congr i e]
    pdiff
    rfl
  constructor
  · intro i
    rw [(lab_derivatives hh hx hu).1, dp, (scale_derivatives hh hx k).1, scale_stage hh hx]
    unfold spool scaleQ
    cases n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  · rw [(lab_derivatives hh hx hu).2, dp, (scale_derivatives hh hx k).2,
      mul_zero, zero_mul, zero_add, scale_stage hh hx]
    rfl

theorem phase_gradient (k : ℝ) (χ : Y → ℝ)
    (hc : CAt 1 (fun q : Q => χ q.1) q) (i : Fin 4) :
    pd i (Φ h k χ q.1.1) (stage h q).1 =
      axisQ (D h k) (ds h k) (fun q => χ q.1) i q := by
  -- Differentiate on stage.
  let u := fun q : Q => χ q.1
  let v := u ∘ mapLab h q.1.1
  let time := fun z : Stage => z.1 0
  have cv : CAt 1 v (stage h q) := lab_cat hh hx hc
  have cs := (labScale_cat hh hx k).lower (l := 1) le_top
  have ct : CAt 1 time (stage h q) := by unfold time; est
  have dt : pd (.inl i) time (stage h q) = if i = 0 then 1 else 0 := by
    unfold time; pdiff; simp [eq_comm]
  trans pd (.inl i) (fun z => time z + labScale h k z * v z) (stage h q)
  · exact (pd_inl i (ct.diff1.add (cs.diff1.fun_mul cv.diff1))).symm
  · have vq : v (stage h q) = u q := congrArg u (at_stage hh hx)
    rw [pd_add _ ct.diff1 (cs.diff1.fun_mul cv.diff1), pd_mul _ cs.diff1 cv.diff1,
      dt, (scale_derivatives hh hx k).1, scale_stage hh hx, vq, ← add_assoc,
      axisQ, Pi.add_apply, (lab_derivatives hh hx hc).1]
    split <;> rfl

end

/-! ## Intertwining derivatives with series

Recall a representation is a local asymptotic expansion on Q (in conormal
estimates with additional y cost on truncation errors; see `Cable`).
Fix a site and a face f that applies there.

### Multipliers

Jacobian entries are regular backgrounds (so Taylor inset on inner face).
Representations for s (scale) and p: one-mode calculations.
-/

variable {K : Scale} {x : ℋ Pt} {f : Face}
local notation "k" => (K.val)
local notation "a" => (step K.val)
local notation "s" => (screenScale k x)
local notation "p" => (k⁻¹ / s)
local notation "m" => (cn k x)

namespace RealRep

variable {U : ℋ Sheet} {u : ℋ FieldQ}

theorem jac (t : Site h K x) (o : On K x f) (j : Fin 3) (i : Fin 4) :
    RealRep K f x (f.B h j i) (fun q => B h j i q.1.2) := by
  have hu := t.good.jac_reg (G := K.g) j.succ i
  apply localize (U := Face.const (B h j i)) _ _ t o
  · exact spatial_const (((hu.estimates x t.dom).cost t.cn_lo).clm Complex.reCLM)
      (Ev.all (.refl ..))
  · intro v
    by_cases v = 0
    · subst v; simpa [Face.const] using! hu
    · simp [Face.const, *, Regular.zero]

theorem shift {v w : ℋ (Pt → ℝ)}
    (hv : Rate K x m (gain k 4) v)
    (e : Ev (v =ᶠ[𝓝 x] k⁻¹ • (w ∘ face f k))) :
    RealRep K f x (Rows.period * Face.const w) (fun q => v q.1.2) := by
  simp only [period_const]
  exact single fourth rfl rfl hv (by simpa [a_four] using e)

theorem scale (t : Site h K x) (o : On K x f) :
    RealRep K f x f.scale (scaleQ k) := by
  cases f
  · exact spatial_const (t.scale.mono t.s_small)
      (o.rim.mono fun hh => germ_s hh.le)
  · exact shift (t.scale.mono (by dominance only [o.s_inner])) (Ev.all (.refl ..))

theorem period_rep (t : Site h K x) (o : On K x f) :
    RealRep K f x f.p (periodQ k) := by
  cases f
  · apply shift (t.pp.mono (by dominance only [o.s_outer]))
    evt [o.rim] with hr
    filter_upwards [germ_s hr.le] with y hy
    rw [hy, div_eq_mul_inv]
    rfl
  · apply spatial_const (t.pp.mono p_small)
    exact Ev.all (Eventually.of_forall (fun y => period_inner y))

/-! ### Scaled lab derivatives D and derivative of scale ds

For spatial derivatives we have to include the multiplier s to preserve
size bounds. Then a differentiated coefficient, on the face, gets the
multiplier `f.radius`: on the inner face s absorbs dilation. -/

def stretch (f : Face) (k' : ℝ) (i : Fin 4) :=
  match f with
  | .inner => factor k' i
  | .outer => (1:ℝ)

theorem pd_face [Cur] (U : Sheet) (i : Tone) (j : Fin 4) (y : Pt) :
    pd j (charged k i U ∘ face f k) y =
      stretch f k j • charged k i (Focus.sdiff j U) (face f k y) := by
  have e : pd j (charged k i U) = charged k i (Focus.sdiff j U) :=
    pd_const_real_smul ..
  rw [← e]
  cases f
  · rw [stretch, one_smul]; rfl
  · exact pd_dilate K.pos.ne' _

theorem time (hr : RealRep K f x U u) :
    RealRep K f x (Focus.sdiff 0 U) (pdQ 0 u) := by
  apply (hr.pt 0 (Sym.fixed 1) (by simp [cn, Dom.refl]) ?_).congr
  · intro θ; simp [pdQ]
  · intro i
    evt []
    refine Eventually.of_forall (fun y => ?_)
    dsimp only
    rw [pd_face]
    cases f <;> simp [stretch, factor]

theorem affordable (j : Fin 3) : K.g.Dom (s * m j.succ) 1 := by
  simp only [cn, ite_eq_right j.succ_ne_zero]
  dominance only []

theorem spatial (hr : RealRep K f x U u) (t : Site h K x) (o : On K x f) (j : Fin 3) :
    RealRep K f x (Face.const f.radius * Focus.sdiff j.succ U)
      (scaleQ k * pdQ j.succ u) := by
  apply hr.pt j.succ t.scale (affordable j)
  intro i
  have e : Ev (∀ᶠ y in 𝓝 x, screenScale k y * stretch f k j.succ =
      f.radius (face f k y)) := by
    cases f
    · simpa [stretch] using! o.rim.mono (fun hh => germ_s hh.le)
    · evt []
      refine Eventually.of_forall (fun y => ?_)
      rw [screenScale, stretch, factor, ite_eq_right j.succ_ne_zero, mul_right_comm,
        inv_mul_cancel₀ K.pos.ne', one_mul]
      rfl
  evt [e]
  filter_upwards [e] with y ey
  rw [pd_face, smul_smul, ey, Function.comp_apply]
  simp only [charged, Face.const, coef_C_mul, Pi.smul_apply, Pi.mul_apply]
  rw [smul_comm]
  rfl

theorem scaled_derivative (t : Site h K x) (o : On K x f) (hr : RealRep K f x U u)
    (i : Fin 4) :
    RealRep K f x (f.D h i U) (D h k i u) := by
  have rt : RealRep K f x (if i = 0 then f.scale * Focus.sdiff 0 U else 0)
      (fun q => if i = 0 then scaleQ k q * pdQ 0 u q else 0) := by
    by_cases i = 0
    · simpa [*] using! (scale t o).mul hr.time
    · simpa [*] using! zero
  let v : ℋ (Fin 3 → FieldQ) := fun j q => B h j i q.1.2 * (scaleQ k q * pdQ j.succ u q)
  exact rt.add (sum (v := v) _ (fun j => (jac t o j i).mul (hr.spatial t o j)))

theorem radius_part (t : Site h K x) (o : On K x f) (j : Fin 3) :
    RealRep K f x (Face.const (pd j.succ f.radius))
      (fun q => pd j.succ (screenScale k) q.1.2) := by
  apply spatial_const ((t.scale.pd j.succ le_top).mono (affordable j))
  cases f
  · evt [o.rim] with hh
    filter_upwards [(germ_s hh.le).fderiv (𝕜 := ℝ)] with y hy
    rw [pd, hy]
    rfl
  · evt []
    refine Eventually.of_forall (fun y => ?_)
    change pd j.succ (k⁻¹ • (rho ∘ dilate k)) y = _
    rw [pd_const_real_smul, Pi.smul_apply, pd_dilate K.pos.ne',
      factor, ite_eq_right j.succ_ne_zero, inv_smul_smul₀ K.pos.ne']
    rfl

theorem scale_derivative (t : Site h K x) (o : On K x f) (i : Fin 4) :
    RealRep K f x (f.ds h i) (ds h k i) :=
  sum (v := fun j q => B h j i q.1.2 * pd j.succ (screenScale k) q.1.2)
    _ (fun j => (jac t o j i).mul (radius_part t o j))

/-! ### The spooled derivatives

For a weight n field, spooling derivatives raised or kept the weight,
according to `advance`; now these formulas directly give representations
of these new spools (`next_d` and `next_angle`).
-/

-- Change a represented field by an identity wherever another
-- represented field is C¹ (true in the germ by the estimates).

theorem under (hr : RealRep K f x U u) (t : Site h K x)
    {V : ℋ Sheet} {v w : ℋ FieldQ} (g : RealRep K f x V v)
    (e : ∀ [Cur] q, q.1.2 ∈ h.dom → CAt 1 v q → w q = u q) :
    RealRep K f x U w := by
  apply hr.congr
  intro θ
  evt [rate_cat (g.bound θ), t.dom] with hv hx
  filter_upwards [site_cts.eventually (h.open_dom.mem_nhds hx), hv]
  exact e

/-- Corrected derivative of a field of weight n, matching the slot formulas
of `pencil` definitionally (used also with ds=0 on the unit scale). -/
def slotD {R : Type} [CommRing R] (D : R → R) (ds : R) (n : ℕ) (u : R) :=
  match n with
  | 0 => D u
  | 1 => D u - ds * u
  | _ => D u - n * ds * u

theorem slotD_eq {R : Type} [CommRing R] (D : R → R) (ds : R) (n : ℕ) (u : R) :
    slotD D ds n u = D u - n * ds * u := by
  unfold slotD; split <;> simp

section
variable {n : ℕ} {v : ℋ (ℝ → Stage → ℝ)}
    (hr : RealRep K f x U (spool h K.val n v)) (t : Site h K x)
include hr t

theorem next_d (o : On K x f) (i : Fin 4) :
    RealRep K f x (slotD (f.D h i) (f.ds h i) n U)
      (spool h k (n+1) (fun y => slotD (pd (.inl i)) 0 n (v y))) := by
  simp only [slotD_eq, mul_zero, zero_mul, sub_zero]
  apply ((scaled_derivative t o hr i).sub
    (((natCast n).mul (scale_derivative t o i)).mul hr)).under t hr
  intro _ q hq cat
  simpa only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply] using
    (advance t.good hq k (screen_pos K _).ne' n v cat).1 i

theorem next_angle :
    RealRep K f x U.angDer
      (spool h k n (fun y => pd (.inr ()) (v y))) := by
  apply hr.angle.under t hr
  intro _ q hq cat
  exact (advance t.good hq k (screen_pos K _).ne' n v cat).2

end

theorem germ (hr : RealRep K f x U u) (t : Site h K x) {v : ℋ FieldQ}
    (e : ∀ [Cur] q, q.1.2 ∈ h.dom → v q = u q) :
    RealRep K f x U v :=
  hr.under t hr (fun q hq _ => e q hq)

end RealRep

/-! ## Pencil representation -/

variable {c : ℋ Coil} {χ : ℋ (Y → ℝ)} {U : ℋ Sheet}
open RealRep

theorem gradient_rep (t : Site h K x) (o : On K x f)
    (hr : RealRep K f x U (fun q => χ q.1)) (i : Fin 4) :
    RealRep K f x (axisQ (f.D h) (f.ds h) U i)
      (spool h k 0 (fun y z => pd i (Φ h k χ y) z.1)) := by
  have r : RealRep K f x (if i = 0 then 1 else 0) (if i = 0 then 1 else 0) := by
    by_cases e : i = 0
    · simp only [ite_eq_left e]; exact one
    · simp only [ite_eq_right e]; exact RealRep.zero
  apply ((r.add ((scale_derivative t o i).mul hr)).add (scaled_derivative t o hr i)).under t hr
  intro _ q hq cat
  rw [spool, pow_zero, one_mul]
  exact phase_gradient t.good hq k χ cat i

/-- The formal pencil at the phase correction U represents all actual slots
(provided U represents the actual phase correction).
The bases G and A are read at the stage point; q (phase gradient)
by its own formula. Descend the remaining slot grammar by
`next_d` and `next_angle` (the scale factors of the pencil are
exactly the weights in the spool). -/
theorem pencil_rep (hc : Coil.Ready h K c) (t : Site h K x) (o : On K x f)
    (hr : RealRep K f x U (fun q => χ q.1)) (v : Slot) :
    RealRep K f x ((c.ink h f U) v) (fun q => nib h c k χ q v) := by
  have ph := gradient_rep (χ := χ) t o hr
  have g0 (l) : RealRep K f x (c.slow f l)
      (spool h k 0 (fun y z => G h c k y z.1 l)) :=
    (mean_rep hc t o l).germ t (by
      intro _ q hq
      simp [spool, stage, G, (axis t.good hq).localize_lab])
  have a0 (l) : RealRep K f x (c.amp f l)
      (spool h k 1 (fun y z => A h c k y z l)) :=
    (close_loud hc t o l).rep.germ t (by
      intro _ q hq
      rw [spool, pow_one, A, Pi.smul_apply, smul_eq_mul,
        scale_stage t.good hq, at_stage t.good hq]
      exact mul_inv_cancel_left₀ (screen_pos K _).ne' _)
  have a1 (i : Fin 4) (l) := (a0 l).next_d t o i
  cases v with
  | «p» =>
    exact (period_rep t o).germ t (by
      intro _ q hq
      change (screenScale k q.1.2)⁻¹ * k⁻¹ = _ / _
      rw [div_eq_mul_inv, mul_comm])
  | port l =>
    apply (((scale t o).pow l.weight).mul (backdrop_rep hc t o (.port l))).germ t
    intro _ q hq
    change _ * P h c k _ _ _ = _
    simp only [P, stage, (axis t.good hq).localize_lab]
    rfl
  | G l => exact g0 l
  | G1 i l => exact (g0 l).next_d t o i
  | G2 i j l => exact ((g0 l).next_d t o j).next_d t o i
  | q i => exact ph i
  | q1 i j => exact (ph j).next_d t o i
  | A l => exact a0 l
  | A1 i l => exact a1 i l
  | A2 i j l => exact (a1 j l).next_d t o i
  | dot l => exact (a0 l).next_angle t
  | ddot l => exact ((a0 l).next_angle t).next_angle t
  | dot1 i l => exact (a1 i l).next_angle t

/-! ### Any polynomial of the slots -/

theorem polynomial (hc : Coil.Ready h K c) (t : Site h K x) (o : On K x f)
    (hr : RealRep K f x U (fun q => χ q.1))
    (F : ∀ {R : Type} [CommRing R] [Algebra ℚ R], Pencil R → R)
    (hF : ∀ {ι R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
      (B : PolyRel ι R S) (P : ι → Pencil R) (V : Pencil S),
      (∀ v, B.rel 0 (fun i => P i v) (V v)) → B.rel 0 (fun i => F (P i)) (F V)) :
    RealRep K f x (F (c.ink h f U)) (fun q => F (nib h c k χ q)) := by
  -- Apply F with its PolyRel law to the pencil of actual slots, i.e.,
  -- to a pencil in the ring of fields ("bundled" Q-functions).
  let formal : ℋ (Pencil Sheet) := c.ink h f U
  let V : Pencil (Cur → FieldQ) := fun v cur =>
    letI := cur; fun q => nib h c k χ q v
  have r : RealRep K f x (F formal) (fun [cur : Cur] => F V cur) :=
    hF (poly K f x) @formal V (pencil_rep (χ := χ) hc t o hr)
  refine r.congr (fun θ => Ev.all (Eventually.of_forall (fun q => ?_)))
  rename_i cur
  -- Read the result pointwise.
  let eval : (Cur → FieldQ) →+* ℝ :=
    (Pi.evalRingHom (fun _ => ℝ) q).comp (Pi.evalRingHom (fun _ => FieldQ) cur)
  exact Eq.symm (hF (mapPoly eval) (fun _ => V) _ (fun _ => rfl))

theorem eik_rep (hc : Coil.Ready h K c) (t : Site h K x) (o : On K x f)
    (B₀ : Branch) :
    RealRep K f x (c.eik h f B₀)
      (fun q => (nib h c k (chi c k B₀) q).eik) :=
  polynomial (χ := chi c k B₀) hc t o (close_chi hc t o B₀).rep
    (fun P => P.eik) Pencil.eik.polyrel

/-- Actual restored polynomial wave equation. Use the mixed phase.
`reinstate` restores the deleted term and multiplies by p to clear the
remaining negative power; on the formal side it's the `.reinst` read.
-/
def equation (h : Hub) (c : Coil) (k' : ℝ) (q : Q) : Ten ℝ :=
  reinstate (nib h c k' (joint h c k') q)

theorem equation_rep (hc : Coil.Ready h K c) (t : Site h K x) (o : On K x f)
    (l : IdS) :
    RealRep K f x (c.read h f (.reinst l)) (fun q => equation h c k q l) :=
  polynomial (χ := joint h c k) hc t o (mixed_rep hc t o) (fun P => reinstate P l)
    (fun _ _ _ hp => reinstate.polyrel _ _ _ hp l)

/-- Main estimate before angle substitution:
the restored polynomial vanishes at each order on the formal side, so
we can read the estimate of any truncation error in its representation
as an estimate of the polynomial itself. -/
theorem equation_rate (hc : Coil.Ready h K c) (t : Site h K x)
    (θ : ℋ ℝ) (N : ℕ) :
    Rate K ((0, x), θ) (qm m (root k N)⁻¹) (gain k N) (equation h c k) := by
  obtain ⟨f, o⟩ := exists_on K x
  apply Sym.pi
  intro l
  apply (equation_rep hc t o l).collect true N (one_rootInv N) Dom.refl _ θ
  intro i _
  exact erased_price (t.zone_near o) (hc.spec.restored t.good f i l)

/-! ## Chain rule and identification -/

namespace Fine

variable [Cur] {j : Coil} (hc : Fine h j) (hh : h.Good)
include hc hh

/-- At the chosen angle, the unit pencil full residual is the actual
residual multiplied by the slow determinant. Use the chain rule lemma
for `unitPen` (spells out its input slots). -/
theorem complete {x : Pt} (hx : x ∈ h.dom) (y : ℝ) :
    ((unit h j k (joint h j k) y).here (h.ax.lab x, angle h j k (y, x))).full k =
      Raw.det (mean j k (y, x)) • j.residual h k y x := by
  let χ := joint h j k
  let z := h.ax.lab x
  have hz := lab hh hx
  have hz' : h.ax.localize z ∈ h.dom := by rwa [(axis hh hx).localize_lab]
  have φ : CAt ⊤ (Φ h k χ y) z := by
    have cq : CAt ⊤ χ (y, h.ax.localize z) := hc.joint_cat K hz'
    unfold Φ wavePhase
    est [hz.localize_reg, @cat_scale]
  have cg : CAt ⊤ (G h j k y) z :=
    contDiffAt_pi.mpr (fun l =>
      (hc.slow_cat K l (z := (y, h.ax.localize z)) hz').chain
        (f := fun x => (y, h.ax.localize x)) (contDiffAt_const.prodMk hz.localize_reg))
  have ca (θ : ℝ) : CAt ⊤ (A h j k y) (z, θ) := by
    have hq : ((y, x), θ).1.2 ∈ h.dom := hx
    exact ((labScale_cat hh hq k).inv (screen_pos K _).ne').smul
      (contDiffAt_pi.mpr (fun l =>
        (hc.blend K (.amp l) (mapLab h y (z, θ)) hz').chain (map_cat hh hq)))
  have chain := unitPen.chain (P h j k y) (inv_ne_zero K.pos.ne') 0
    (φ.lower le_top) (cg.lower le_top) ((ca _).lower le_top)
  simp -zeta only [inv_inv, add_zero] at chain
  have eq : (fun x => G h j k y x + k⁻¹ • A h j k y (x, k * Φ h k χ y x)) =
      j.metric h k y ∘ h.ax.localize := by
    funext x
    rw [A, smul_smul]
    rw [← div_eq_mul_inv]
    rfl
  rw [eq] at chain
  -- Express x as the localization of its lab coordinate z
  -- so the slot and input fields line up directly.
  rw [show x = h.ax.localize z from (axis hh hx).localize_lab.symm, hz.lab_localize]
  change ((unit h j k χ y).here (z, k * Φ h k χ y z)).full k = _
  rw [Pencil.full, unit, chain, Coil.residual, Coil.input, hz.lab_localize]
  rfl

/-- The actual restored equation at the angle computes the lab residual,
up to the explicit normalization factor. -/
theorem identity (x : Pt) (hx : x ∈ h.dom) (y : ℝ)
    (ne : Raw.det (mean j k (y, x)) ≠ 0) :
    j.residual h k y x = (period k x * (Raw.det (mean j k (y, x)))⁻¹ * k^2) •
      equation h j k ((y, x), angle h j k (y, x)) := by
  let W := (unit h j k (joint h j k) y).here (h.ax.lab x, angle h j k (y, x))
  let r := screenScale k x
  let V := Pencil.scale r r⁻¹ W
  let d := Raw.det (mean j k (y, x))
  change _ = ((k⁻¹/r * d⁻¹) * k^2) • reinstate V
  have hr : 0 < r := screen_pos K _
  have hk : 0 < k := K.pos
  have hd : d ≠ 0 := ne
  have vp : V.p = r⁻¹ * k⁻¹ := rfl
  have vi : V.p * (r*k) = 1 := by rw [vp]; field_simp
  have vf : V.full (r*k) = r^2 • (d • j.residual h k y x) := by
    unfold V W d
    rw [Pencil.scale_full _ (mul_inv_cancel₀ hr.ne'), hc.complete hh hx]
  rw [reinstate_mul _ _ vi, vf, smul_smul, smul_smul, smul_smul, vp]
  rw [show k⁻¹/r * d⁻¹ * k^2 * (r⁻¹ * k⁻¹) * r^2 * d = 1 by field_simp, one_smul]

end Fine

/-! ## Division and residual estimates

Raw.det of the mean is safely nonzero (uniformly close to compact
background values), paying no powers on inversion.
For the residual we substitute into `equation_rate` and divide.
-/

theorem det_cat (g : Ten ℝ) : CAt ⊤ Raw.det g := by
  have : CAt ⊤ unpack g := by unfold unpack; est
  exact this.det

theorem mean_safe (hc : Coil.Ready h K c) (t : Site h K x) :
    K.g.Safe {g | Raw.det g ≠ 0} (mean c k (0, x)) := by
  have f : K.g.Safe (diamond h.t h.R) x :=
    Safe.of_compact (diamond_compact ..) (t.dom.mono (fun hx => h.dom_sub hx))
  have base : K.g.Safe {g | Raw.det g ≠ 0} (h.g (h.ax.lab x)) := by
    apply f.map (f := h.g ∘ h.ax.lab)
    · exact fun y hy => ((t.good.base y hy).self_of_nhds.2.1.continuousAt.comp
        (t.good.lab_reg hy).continuousAt).continuousWithinAt
    · exact fun y hy => (t.good.base y hy).self_of_nhds.1.temporal.lorentz.det
  apply base.perturb
  · exact isOpen_ne_fun
      (continuous_iff_continuousAt.mpr fun g => (det_cat g).continuousAt) continuous_const
  · simp only [dist_eq_norm]
    have hd := (mean_diff hc t).val.norm
    dsimp at hd
    dominance only [hd]

theorem nearby (hc : Coil.Ready h K c) (t : Site h K x) :
    Ev (∀ᶠ z in 𝓝 (0, x), z.2 ∈ h.dom ∧ Raw.det (mean c k z) ≠ 0) := by
  evt [t.dom, (mean_rate hc t).uc.continuous, (mean_safe hc t).mem] with hx cont ne
  exact (continuous_snd.continuousAt.eventually (h.open_dom.mem_nhds hx)).and
    (((det_cat _).continuousAt.comp cont).eventually (eventually_ne_nhds ne))

theorem divisor (hc : Coil.Ready h K c) (t : Site h K x) :
    Rate K (0, x) (ym m 1) 1 (fun z => (Raw.det (mean c k z))⁻¹) :=
  (mean_rate hc t).smooth (g := fun g => (Raw.det g)⁻¹)
    (fun g hg => (det_cat g).inv hg) (mean_safe hc t)

theorem residual_est (hc : Coil.Ready h K c) (t : Site h K x) (N : ℕ) :
    Rate K (0, x) (ym (fast k) (k / root k N)) (k^2 * gain k N)
      (Function.uncurry (c.residual h k)) := by
  have cost (j : YI) : K.g.Dom (ym (fast k) p⁻¹ j) (ym (fast k) (k / root k N) j) := by
    cases j
    · change K.g.Dom p⁻¹ (k / root k N)
      dominance only [t.s_pos, t.s_small]
    · exact Dom.refl
  have graph : Rate K (0, x) (ym (fast k) (k / root k N)) (gain k N)
      (fun z => equation h c k (z, angle h c k z)) := by
    refine substitute ?_ ((angle_ok hc t).cost cost) (equation_rate hc t _ N)
    rintro (_ | _)
    · change K.g.Dom (root k N)⁻¹ (k / root k N)
      dominance only []
    · exact t.cn_hi _
  have factor : Rate K (0, x) (ym m 1) (k^2)
      (fun z => period k z.2 * (Raw.det (mean c k z))⁻¹ * k^2) :=
    (((on_Y t.pp).mul (divisor hc t)).mul (Sym.const Dom.refl)).mono
      (by dominance only [t.s_large])
  apply (((factor.cost t.toFast).cost cost).smul graph).congr
  evt [fine hc, nearby hc t] with hf near
  exact near.mono (fun z hz => hf.identity t.good z.2 hz.1 z.1 hz.2)

/-- Negligibility, primal and variation, with full derivatives. Spend
arbitrarily many powers to change costs as needed; in the variation,
one y derivative only loses half the gain up to a fixed power. -/
public theorem error (hc : Coil.Ready h K c) (t : Site h K x) (r : ℝ) :
    Rate K x 1 (k^r) (c.residual h k 0) ∧
    Rate K x 1 (k^r) (fun y => deriv (fun v => c.residual h k v y) 0) := by
  have cost (i : Fin 4) : K.g.Dom (k⁻¹ * fast k i) ((1 : Fin 4 → ℝ) i) := by
    change K.g.Dom (k⁻¹ * k) 1
    dominance only []
  constructor
  all_goals
    refine recost k⁻¹ (c := fast k) (fun n => ?_) cost
    obtain ⟨N, hN⟩ := exists_nat_gt (32 * (3 - r + n))
  · exact (at_zero (residual_est hc t N)).mono (by dominance only [hN])
  · exact (vary (residual_est hc t N)).mono (by dominance only [hN])

/-! ## Eikonal estimate on the exterior part of the screen -/

@[expose] public def branchPhase (c : Coil) (k' : ℝ) (B₀ : Branch) (x : Pt) :=
  wavePhase k' (chi c k' B₀) (0, x)

@[expose] public def eikGrad (h : Hub) (c : Coil) (k' : ℝ) (B₀ : Branch) (x : Pt) :=
  grad4 (branchPhase c k' B₀ ∘ h.ax.localize) (h.ax.lab x)

variable {B₀ : Branch}

/-- Eikonal defect on its branch, before dividing out the determinant.
Use its representation and the price of each primal coefficient. On
the outer face everything vanishes, as do the first two primal orders on
inner (away from the core). Higher orders there vanish only to infinite
order in the expansion at infinity, so charge enough opposite powers. -/
theorem eik_raw (hc : Coil.Ready h K c) (t : Site h K x) (ext : Ev (1 < k*rad x)) :
    Rate K x m (a^2*p)
      (fun y => (nib h c k (chi c k B₀) ((0, y), 0)).eik) := by
  obtain ⟨f, o⟩ := exists_on K x
  apply at_zero (freeze ((eik_rep hc t o B₀).collect false 24 (one_rootInv _)
    (by dominance only [t.s_pos, t.s_small]) ?_ 0))
  intro i hd
  cases f
  · exact erased_price (t.zone_near o) ((hc.spec.outer i trivial).eik B₀)
  · rcases le_or_gt i.n 1 with hi | hi
    · apply Sym.zero.congr
      evt [t.zone_near o, ext, hc.spec.inner_eik_low t.good i ⟨hi, hd⟩ B₀] with hh h₁ h₂
      filter_upwards [hh, ((continuous_const.mul continuous_rad).continuousAt.eventually
        (lt_mem_nhds h₁))] with y hy hr
      simp [charged, h₂ _ hy (by rw [face, rad_dilate K.pos.le]; exact hr)]
    · apply (t.sharp o.tail_ok (hc.spec.inner_eik_ph t.good i B₀) 6 ?_).mono
      · simp only [cash, flip]
        dominance only [t.s_pos, t.s_small, show 2 ≤ i.n from hi]
      · intro j _
        exact ((hc.spec.inner i trivial).eik B₀).mono (fun hh => hh j)

/-- Conormal estimates for the eikonal defect (for each branch phase, with
the actual mean metric), above radius 1/k. -/
public theorem eik_estimate (hc : Coil.Ready h K c) (t : Site h K x) (ext : Ev (1 < k*rad x))
    (B₀ : Branch) :
    Rate K x m (a^2*p)
      (fun y => Raw.quad (invTen (mean c k (0, y))) (eikGrad h c k B₀ y)) := by
  apply (((at_zero (divisor hc t)).mul (eik_raw (B₀ := B₀) hc t ext)).mono
    (by simp [Dom.refl])).congr
  evt [nearby hc t] with near
  have ct : ContinuousAt (fun y => ((0:ℝ), y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ct.eventually near] with y hy
  let W := (unit h c k (chi c k B₀) 0).here (h.ax.lab y, 0)
  have g : W.G = mean c k (0, y) := congrArg (fun z => mean c k (0, z))
    (axis t.good hy.1).localize_lab
  have det : Raw.det W.G ≠ 0 := g ▸ hy.2
  simp only [nib, Pencil.scale_eik]
  change Raw.quad _ W.q = _ * W.eik
  rw [← g, Pencil.eik_eq (invTen_isInv det), inv_mul_cancel_left₀ det]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit
