module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionLeading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionFiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap

/-!
# The boundary equations

The criterion at each step of the recursion, applied to the metric
and a first variation. Assembly provider for `FG.Theory` and `FG.FixTheory`.

* `Boundary`: transfer of `Action.Recursion`. Start with smooth
  fields (allowing only one-sided symmetry). `Fits` describes a
  field in radial gauge through the cubic. In a fixed centered
  collar chart it gives an actually symmetric tangential germ
  presenting the field modulo fourth order.
* `Study`: in a chart centered at the given wall point, we package
  metric + variation into a dual number. The compact equation
  transforms tensorially on the interior side; its chart
  representative therefore still has the given order of vanishing,
  with leading term related to that on the disk. Thus the algebraic
  calculation tells us whether this leading term vanishes at the
  given wall point.
* This pointwise test lets us deduce that the equation vanishes to
  one order higher iff the corresponding boundary condition holds
  near the point; here we can use a **different** collar chart for
  each wall point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Collar Cal Filter Ext WAction Ext.EE.Spot
open scoped Matrix

variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F]
  [Field E] [Algebra F E] [Spots F E] [Laws F E]
  {k h : Disk F E} {t : F} {w : V3 F}

local notation "φ" => algebraMap F E

namespace Boundary

open WAction.OnRing.Block
open Ext.EE.Spot.Fiber
open scoped DualNumber

/-! ## Germs at the wall -/

abbrev Y (x : V4 F) := x 0

-- No notation depending on variables in variable declarations.

local notation "R" => Fiber (put 0 w) E

lemma nice_wall_put : niceV (put 0) w :=
  nice_put (nice_const _) (fun _ => nice_proj _)

def wallMap : R →+* Fiber w E := Fiber.comp nice_wall_put

def y : R := germ _ fun x => φ (x 0)

omit [Laws F F] in
lemma rep_y : Bridge.BaseRep (y : R) Y := Bridge.baseRep (nice_proj _)

omit [Laws F F] in
lemma y_regular : IsLeftRegular (y : R) := by
  intro a b e
  have ha := rep_liftField a
  have hb := rep_liftField b
  have eq := ((rep_y.rep.mul ha).iff (rep_y.rep.mul hb)).mp e
  apply (ha.iff hb).mpr
  filter_upwards [hood_hood eq, ha.nice.eventually, hb.nice.eventually] with x eq ha hb
  by_cases hz : φ (x 0) = 0
  · have hy : nice (fun v => φ (v 0)) x := nice_map (nice_proj _)
    have de := D_congr (hy.mul ha) eq 0
    rw [D_mul hy ha, D_mul hy hb, hz, D_map (nice_proj _)] at de
    simpa [D_proj] using de
  · exact mul_left_cancel₀ hz (hood_self eq)

lemma wall_value {ι : Type} (G : Matrix ι ι R) :
    (G.map wallMap).map value = G.map value :=
  Matrix.ext fun i j =>
    have h := rep_liftField (G i j)
    (h.comp nice_wall_put).value_eq.trans h.value_eq.symm

lemma recursion [Algebra ℚ E] : WallMap (coord _) (y : R) (coord _) wallMap where
  regular := y_regular
  radial := by
    funext i
    rw [Pi.single_apply]
    have e := rep_y (E := E) (w := w)
    dsimp [Bridge.BaseRep, Y] at e
    split
    · subst i
      exact ((e.deriv 0).iff Rep.one).mpr (.of_forall fun _ => by
        simp [D_map (nice_proj _), D_proj])
    · exact ((e.deriv i).iff Rep.zero).mpr (.of_forall fun _ => by
        simp [D_map (nice_proj _), D_proj, *])
  zero := ((rep_y.rep.comp nice_wall_put).iff Rep.zero).mpr (by simp [Y])
  map_d i a := by
    have h := rep_liftField a
    apply (((h.deriv i.succ).comp nice_wall_put).iff ((h.comp nice_wall_put).deriv i)).mpr
    filter_upwards [(tendsto_hood nice_wall_put).eventually h.nice.eventually] with x hx
    rw [D_comp hx nice_wall_put]
    simp [Fin.sum_univ_succ, put_succ, D_const, D_proj]

lemma prime_value [Algebra ℚ E] {G : M3 R} {g : V4 F → M3 E}
    (hg : RepM G g) (n : ℕ) :
    ((prime (coord _))^[n] G).map value = (n.factorial : E) • YC n g w := by
  induction n generalizing g G with
  | zero =>
    simp [YC, coeffM_zero]
    exact Matrix.ext fun i j => (hg i j).value_eq
  | succ n ih =>
    let g' := fun x => Matrix.of fun i j => D 0 (fun y => g y i j) x
    have hg' : RepM (prime (coord _) G) g' := fun i j => (hg i j).deriv 0
    have nz : (n:E)+1 ≠ 0 := by
      rw [← map_natCast φ, ← map_one φ, ← map_add, map_ne_zero]
      positivity
    rw [Function.iterate_succ_apply, ih hg']
    ext i j
    simp only [YC, coeffM, Matrix.of_apply, Matrix.smul_apply, coeff_succ,
      smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have e : (fun s => g' (put s w) i j) =ᶠ[hoodAt 0] dot (fun s => g (put s w) i j) :=
      ((niceAt_put_left w 0).tendsto.eventually (hg i j).nice.eventually).mono
        fun _ h => (dot_put_left h).symm
    rw [← coeff_congr ((hg' i j).nice.compAt (niceAt_put_left w 0)) e]
    field_simp
    rfl

lemma of_vanish [Factor F E] {A : M4 R} {g : Disk F E} (r : RepM A g)
    (h : ∀ᶠ v in hood w, ∀ n < 4, YC n g v = 0) :
    ∃ Q, A = (y:R)^4 • Q := by
  obtain ⟨q, hq, e⟩ := YC_vanish r.nice h
  exact ⟨_, (r.iff ((rep_y.pow 4).smulM (repM hq))).mpr e⟩

lemma of_pos [Factor F E] {A : M4 R} {g : Disk F E} (r : RepM A g)
    (h : ∀ᶠ x in hood (put 0 w), 0 < x 0 → g x = 0) :
    ∃ Q, A = (y:R)^4 • Q := by
  apply of_vanish r
  filter_upwards [(tendsto_hood nice_wall_put).eventually
    (r.nice.eventually.and (hood_hood h))] with v hv n hn
  ext i j
  have e := coeff_of_pos ((hv.1 i j).compAt (niceAt_put_left v 0)) (niceAt.const 0)
    (((niceAt_put_left v 0).tendsto.eventually hv.2).mono fun y hy hp =>
      congrArg (fun m => m i j) (hy hp)) n
  exact e.trans (coeff_const_zero _)

/-! ## Radial jet representatives -/

structure Fits (k : Disk F E) (t : F) (w : V3 F) (c : E) : Prop where
  unit : w ⬝ᵥ w = 1
  side : SymSide k (put t w)
  jet : Here t w (fun t w => ∀ n < 4, packCoef n k t w =
    block (if n = 0 then c else 0) 0 0 (coef n k t w))

def tang (k : Disk F E) (t : F) (x : V4 F) : M3 E :=
  Matrix.of fun i j => via t k x (min i j).succ (max i j).succ

def G (k : Disk F E) (t : F) (w : V3 F) := germM (put 0 w) (tang k t)

def K (k : Disk F E) (t : F) (w : V3 F) := germM (put 0 w) (via t k)

variable [Collar.Theory]

namespace Fits

variable {c : E} (p : Fits k t w c)
include p

lemma rep : RepM (K k t w) (via t k) := repM (nice_via p.unit p.side.nice)

lemma repG : RepM (G k t w) (tang k t) := fun _ _ => p.rep _ _

lemma symm : (G k t w).IsSymm :=
  p.repG.isSymm_iff.mpr (.of_forall fun _ => Matrix.ext fun i j =>
    by simp only [tang, Matrix.transpose_apply, Matrix.of_apply, min_comm, max_comm])

lemma coeffs :
    ∀ᶠ v in hood w, ∀ n < 4,
      YC n (via t k) v =
        block (if n = 0 then c else 0) 0 0 (patch (coef n k) t v) ∧
      YC n (tang k t) v = patch (coef n k) t v := by
  have near : Here t w (fun t w => SymSide k (put t w)) :=
    Here.iff.mpr ((tendsto_put.eventually p.side.eventually).mono fun _ h _ => h)
  filter_upwards [p.jet.patch p.unit, near.patch p.unit, (tendsto_hood nice_wall_put).eventually
    (panel_put zero_abs p.unit).eventually] with v jet side hp n hn
  have hv : v ≠ 0 := by simpa using hp.tail_ne
  have hs : (patch (coef n k) t v).IsSymm := by
    unfold patch
    dsimp only
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      side.coef (dot_unit hv), Matrix.mul_assoc]
  have he : YC n (via t k) v = block (if n = 0 then c else 0) 0 0 (patch (coef n k) t v) := by
    simp [YC_via hv side.nice, jet n hn, border, block_mul, patch]
  refine ⟨he, ?_⟩
  ext i j
  change YC n (via t k) v (min i j).succ (max i j).succ = _
  rw [he, block_succ, put_succ]
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hs.apply]

lemma radial [Factor F E] :
    ∃ Q, K k t w - block (C _ c) 0 0 (G k t w) = (y:R)^4 • Q := by
  let b x := block c 0 0 (tang k t x)
  have rb : RepM (block (C _ c) 0 0 (G k t w)) b := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact rep_C _ _
    · exact Rep.zero
    · exact Rep.zero
    · exact p.repG _ _
  apply of_vanish (p.rep.sub rb)
  filter_upwards [p.coeffs, (tendsto_hood nice_wall_put).eventually
    (p.rep.nice.eventually.and rb.nice.eventually)] with v hf hg n hn
  rw [show (fun y => via t k y - b y) = via t k - b from rfl,
    FinitePart.YC_sub hg.1 hg.2, sub_eq_zero, (hf n hn).1, ← (hf n hn).2]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (if n = 0 then c else 0) = coeff n (fun _ => c) _
    cases n <;> simp [coeff_zero, coeff_succ_const]
  · exact (coeff_const_zero n).symm
  · exact (coeff_const_zero n).symm
  · rfl

lemma wallRep : RepM ((G k t w).map wallMap) (patch (wall k) t) := by
  have r : RepM ((G k t w).map wallMap) (fun v => tang k t (put 0 v)) :=
    fun i j => (p.repG i j).comp nice_wall_put
  apply r.congr
  filter_upwards [p.coeffs] with v h
  have e := (h 0 (by decide)).2
  rw [YC, coeffM_zero, show coef 0 k = wall k from funext fun _ => funext fun _ => coef_zero] at e
  exact e

lemma valueG :
    ((G k t w).map wallMap).map value = wall k t w :=
  (Matrix.ext fun i j => (p.wallRep i j).value_eq).trans (patch_center p.unit _)

lemma primeG [Algebra ℚ E] (n : ℕ) (hn : n < 4) :
    (((prime (coord _))^[n] (G k t w)).map wallMap).map value =
      (n.factorial : E) • coef n k t w := by
  rw [wall_value, prime_value p.repG, (hood_self p.coeffs n hn).2, patch_center p.unit]

lemma metricG (hd : (wall k t w).det ≠ 0) : EE.IsMetric (G k t w) := by
  refine ⟨p.symm, ?_⟩
  rw [← p.valueG, wall_value] at hd
  have r := rep_liftField (G k t w).det
  exact r.isUnit (by rw [← r.value_eq, RingHom.map_det]; exact hd)

end Fits

/-! ## Collaring an output tensor -/

def jacT (o : Kind) (t : F) (x : V4 F) : M4 E :=
  let b := WAction.jac E (col t) x
  match o with
  | .ric | .ein => bᵀ
  | .den => b⁻¹

def out (o : Kind) (n : ℕ) (t : F) (H : Disk F E) (x : V4 F) : M4 E :=
  let b := jacT o t x
  (co (x 0)^2 / co (x 0)^n) • (b * stripM n H (col t x) * bᵀ)

section

variable (o : Kind) (hw : w ⬝ᵥ w = 1)
include hw

lemma out_rep {n : ℕ} {H : Disk F E} (hh : OrderM n H (put t w)) :
    RepM (germM (put 0 w) (out o n t H)) (out o n t H) ∧
    (out o n t H (put 0 w) = 0 ↔ stripM n H (put t w) = 0) := by
  let p := panel_put zero_abs hw
  have hc := (p.chart t).nice
  have ed : IsUnit (WAction.jac E (col t) (put 0 w)).det := by
    change IsUnit ((φ).mapMatrix _).det
    rw [← RingHom.map_det]
    exact (p.pos _).ne'.isUnit.map _
  have hb : niceM (jacT o t : _ → M4 E) (put 0 w) := by
    cases o
    · exact (nice_jac hc).transpose
    · exact (nice_jac hc).transpose
    · exact (nice_jac hc).inv ed.ne_zero
  have db : IsUnit (jacT o t (put 0 w) : M4 E).det := by
    cases o <;> simp only [jacT, Matrix.det_transpose, Matrix.det_nonsing_inv]
    · exact ed
    · exact ed
    · simp; exact ed.ne_zero
  constructor
  · have hn : nice (fun x => co (x 0)) (put 0 w) := nice_co.comp_spatial (nice_proj _)
    apply repM
    exact ((hb.mul (niceM.comp (by rw [col_put hw, pt_zero]; exact hh.strip) hc)).mul
      hb.transpose).smul_base ((hn.pow 2).div (hn.pow n) (pow_ne_zero _ (co_pos _).ne'))
  · have u := (Matrix.isUnit_iff_isUnit_det _).mpr db
    have v := (Matrix.isUnit_iff_isUnit_det (jacT o t (put 0 w) : M4 E)ᵀ).mpr
      (by rw [Matrix.det_transpose]; exact db)
    simp [out, col_put hw, pt_zero, co, v.mul_left_eq_zero, u.mul_right_eq_zero]

omit hw [Laws F E] in
lemma pull_out {n : ℕ} {H : Disk F E} {x} (p : Panel x)
    (hh : OrderM n H (col t x)) :
    pullT (col t) (fun x => co (x 0)) o 1 H x = x 0 ^ n • out o n t H x := by
  have e := hood_self hh.eqn
  have en : co (x 0)^2 * z (col t x)^n =
      x 0 ^ n * (co (x 0)^2 / co (x 0)^n) := by
    have nz := (co_pos (x 0)).ne'
    field_simp
    rw [mul_comm, ← mul_pow, p.rel t]
  cases o <;>
    simp only [pullT, WAction.pull, e, out, jacT, one_smul, Matrix.transpose_transpose,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, en]

lemma col_side {P : V4 F → Prop} (hp : ∀ᶠ x in side (put t w), P x) :
    ∀ᶠ x in hood (put 0 w), 0 < x 0 → P (col t x) := by
  have p := panel_put zero_abs hw
  have ht := p.tendsto t
  rw [col_put hw, pt_zero] at ht
  filter_upwards [ht.eventually (eventually_side.mp hp), p.eventually] with x hp px hx
  exact hp (pos_of_mul_pos_right (by rwa [px.rel t]) (co_pos _).le)

end

/-! ## Setting up the recursion -/

variable [Algebra ℚ E]

structure Study (o : Kind) (μ : V4 F → E) (k h : Disk F E) (t : F) (w : V3 F) : Prop where
  hw : w ⬝ᵥ w = 1
  hk : MetricSide k (put t w)
  rk : Here t w (Radial3 k)
  hh : SymSide h (put t w)
  rh : Here t w (RadialVar3 h)
  vol : nice μ (put t w)
  ne : o = .den → μ (put t w) ≠ 0

def collVol (t : F) (μ : V4 F → E) (x : V4 F) :=
  co (x 0)^4 • μ (col t x)

def OrderPair (o : Kind) (μ : V4 F → E) (k h : Disk F E) (t : F) (w : V3 F) (n : ℕ) :=
  OrderM n (T o z μ k) (put t w) ∧ OrderM n (dT o z μ k h) (put t w)

def Test (k h : Disk F E) (t : F) (w : V3 F) : ℕ → Prop
  | 0 => True
  | 1 => coef 1 k t w = 0 ∧ coef 1 h t w = 0
  | 2 => coef 2 k t w = target (wall k) t w ∧
         coef 2 h t w = dTarget (wall k) (wall h) t w
  | _ => CubicTF k k t w ∧ EE.pair (wall k t w)⁻¹ (coef 3 h t w) +
         EE.pair (EE.linInv (wall k t w)⁻¹ (wall h t w)) (coef 3 k t w) = 0

variable {o : Kind} {μ : V4 F → E} {n : ℕ}

namespace Study

variable (p : Study o μ k h t w)
include p

section
omit [Algebra ℚ E]

omit [Laws F F] [Collar.Theory] in
lemma here : Here t w (Study o μ k h) := by
  have hv : ∀ᶠ x in hood (put t w), o = .den → μ x ≠ 0 := by
    by_cases he : o = .den
    · exact (p.vol.eventually_ne (p.ne he)).mono fun _ h _ => h
    · exact .of_forall fun _ h => (he h).elim
  apply Here.iff.mpr
  filter_upwards [Here.iff.mp p.rk.here, Here.iff.mp p.rh.here,
    tendsto_put.eventually p.hk.eventually, tendsto_put.eventually p.hh.eventually,
    tendsto_put.eventually p.vol.eventually, tendsto_put.eventually hv]
    with q rk rh hk hh vol ne hw using ⟨hw, hk, rk hw, hh, rh hw, vol, ne⟩

lemma fk : Fits k t w 1 := ⟨p.hw, p.hk.toSymSide, p.here.mono fun _ _ hv q n hn =>
  (q.rk.self hv).packCoef_block hv q.hk.toSymSide n (by omega)⟩

lemma fh : Fits h t w 0 := ⟨p.hw, p.hh, p.here.mono fun _ _ hv q n hn =>
  by simpa using (q.rh.self hv).packCoef_block hv q.hh n (by omega)⟩

omit [Laws F E] in
lemma det : (wall k t w).det ≠ 0 :=
  p.hk.wall_ne p.hw (p.rk.self p.hw)

omit [Spots F F] [City F] [Laws F F] [Laws F E] [Collar.Theory] in
lemma panel : Panel (put 0 w) := panel_put zero_abs p.hw

lemma patch_frame : Frame ((G k t w).map wallMap) (patch (wall k) t) :=
  ⟨p.fk.wallRep, by rw [patch_center p.hw]; exact p.det⟩

lemma lift : Bridge.Match y (germ _ (collVol t μ)) (K k t w) Y (collVol t μ) (via t k) := by
  refine ⟨rep_y, rep ?_, p.fk.rep, ?_⟩
  · unfold collVol
    simp only [Algebra.smul_def]
    have e : nice μ (col t (put 0 w)) := by rw [col_put p.hw, pt_zero]; exact p.vol
    exact (nice_map ((nice_co.comp_spatial (nice_proj _)).pow 4)).mul
      (e.comp (p.panel.chart t).nice)
  · rw [via, det_pull, col_put p.hw, pt_zero]
    exact smul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (co_pos _).ne')
      (p.panel.pos t).ne')) p.hk.det_ne

lemma unit (e : o = .den) : IsUnit (germ (put 0 w) (collVol t μ)) :=
  p.lift.vol.isUnit (by simpa [collVol, col_put p.hw, pt_zero, co] using p.ne e)

end

local notation "K₀" => K k t w
local notation "K₁" => K h t w
local notation "V₀" => germ (put 0 w) (collVol t μ)
local notation "T₀" => T o z μ k
local notation "T₁" => dT o z μ k h
local notation "liftOut" => fun b => germM (put 0 w) (out o n t b)

lemma chart_equation [Factor F E] [WAction.Theory] (ho : OrderPair o μ k h t w n) :
    (∃ Q, OnRing.T (coord _) o y V₀ K₀ - (y:R)^n • liftOut T₀ = (y:R)^4 • Q) ∧
    (∃ Q, OnRing.dT (coord _) o y V₀ K₀ K₁ - (y:R)^n • liftOut T₁ = (y:R)^4 • Q) := by
  have e : ∀ᶠ x in hood (put 0 w), 0 < x 0 →
      T o Y (collVol t μ) (via t k) x = x 0 ^ n • out o n t T₀ x ∧
      dT o Y (collVol t μ) (via t k) (via t h) x = x 0 ^ n • out o n t T₁ x := by
    have ht := p.panel.tendsto t
    rw [col_put p.hw, pt_zero] at ht
    filter_upwards [p.panel.eventually, col_side p.hw p.hk.interior, col_side p.hw p.hh.interior,
      ht.eventually ho.1.eventually, ht.eventually ho.2.eventually]
      with x q hk hh ok oh hx
    have c := q.covariant hx.ne' (hk hx) (μ := μ) (ν := collVol t μ) (d := 1) (by rw [one_mul]; rfl)
    exact ⟨(c.T_pull o).trans (pull_out o q ok), (c.dT_pull o (hh hx)).trans (pull_out o q oh)⟩
  constructor
  · exact of_pos ((p.lift.T o).sub ((rep_y.pow n).smulM (out_rep o p.hw ho.1).1))
      (e.mono fun _ h x => sub_eq_zero.mpr (h x).1)
  · exact of_pos ((p.lift.dT o p.fh.rep).sub ((rep_y.pow n).smulM (out_rep o p.hw ho.2).1))
      (e.mono fun _ h x => sub_eq_zero.mpr (h x).2)

/-! ## Transfer in dual numbers -/

open Ext.EE

section

omit p [Collar.Theory]
variable {B : Type} [CommRing B] {ι : Type}
  (a : B) (m : ℕ) {u v u' v' : Matrix ι ι B}

omit [CommRing B] in
lemma joint_eq :
    duoM u v = duoM u' v' ↔ u = u' ∧ v = v' :=
  ⟨fun e => ⟨congrArg (Matrix.map · TrivSqZeroExt.fst) e,
    congrArg (Matrix.map · TrivSqZeroExt.snd) e⟩,
   fun ⟨x, y⟩ => by rw [x, y]⟩

lemma joint_zero : duoM u v = 0 ↔ u = 0 ∧ v = 0 := joint_eq

lemma joint_pow :
    duo a 0 ^ m • duoM u v = duoM (a ^ m • u) (a ^ m • v) := by
  rw [show duo a 0 ^ m = duo (a^m) 0 from
    (map_pow (TrivSqZeroExt.inlHom B B) a m).symm, duoM_smul, zero_smul, add_zero]

lemma joint_div (e : ∃ q, u = a ^ m • q) (e' : ∃ q, v = a ^ m • q) :
    ∃ q, duoM u v = duo a 0 ^ m • q := by
  obtain ⟨q, rfl⟩ := e
  obtain ⟨q', rfl⟩ := e'
  exact ⟨duoM q q', (joint_pow ..).symm⟩

lemma joint_prime [Algebra ℚ B] (D : CoordD (Fin 4) B) (u v : M3 B) :
    prime D.dual (duoM u v) = duoM (prime D u) (prime D v) :=
  Matrix.ext fun _ _ => D.dual_duo ..

end

local notation "γ" => duoM (G k t w) (G h t w)

def coefBoth (k h : Disk F E) (t : F) (w : V3 F) (n) :=
  duoM (coef n k t w) (coef n h t w)

local notation "C₂" => coefBoth k h t w
local notation "g₀" => patch (wall k) t
local notation "g₁" => patch (wall h) t
local notation "ℛ" => duoM (EE.Spot.ricci g₀ w) (EE.Spot.linRicci g₀ g₁ w)

lemma restrict_ric :
    (((coord _).dual.ricci ((γ).map (dualize wallMap))).map (dualize value)) = ℛ := by
  rw [dualize_map, CoordD.ricci_duo _ p.patch_frame.isUnit_det, dualize_map]
  exact congrArg₂ duoM (Matrix.ext fun i j => (p.patch_frame.ricci i j).value_eq)
    (Matrix.ext fun i j => (p.patch_frame.linRicci p.fh.wallRep i j).value_eq)

lemma prescribe :
    prescribed (C₂ 0) ℛ = duoM (target (wall k) t w) (dTarget (wall k) (wall h) t w) := by
  have e : C₂ 0 = duoM (g₀ w) (g₁ w) := by rw [coefBoth, coef_zero, coef_zero,
    patch_center p.hw, patch_center p.hw]
  rw [prescribed, e, inv_duoM p.patch_frame.det_ne.isUnit, pair_duo, half_duo,
    duo_mul, duo_mul, duoM_smul, duoM_neg, duoM_add, target, dTarget, negSch, dNegSch]
  have q (x : E) : half * half * x = x / 4 := by
    simp [half, div_eq_mul_inv]
    rw [← mul_inv, mul_comm _ x]
    norm_num
  simp only [zero_mul, mul_zero, add_zero, q]
  rw [add_comm (_ • g₁ w), ← add_assoc]
  rfl

lemma test_eq :
    Step n (C₂ 0) ℛ (C₂ 1) (C₂ 2) (C₂ 3) ↔ Test k h t w n := by
  match n with
  | 0 => rfl
  | 1 => exact joint_zero
  | 2 =>
    rw [Step, p.prescribe]
    exact joint_eq
  | n+3 =>
    change pair (C₂ 0)⁻¹ (C₂ 3) = 0 ↔ _
    rw [coefBoth, coefBoth, coef_zero, coef_zero, inv_duoM p.det.isUnit, pair_duo]
    exact TrivSqZeroExt.ext_iff

lemma joint_coeff (hn : n < 4) :
    (((prime (coord _).dual)^[n] γ).map (dualize wallMap)).map (dualize value) =
      (n.factorial : DualNumber E) • C₂ n := by
  have e (m) : (prime (coord _).dual)^[m] γ =
      duoM ((prime (coord _))^[m] (G k t w)) ((prime (coord _))^[m] (G h t w)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, joint_prime, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have cast : (n.factorial : DualNumber E) = duo (n.factorial:E) 0 :=
    (map_natCast (TrivSqZeroExt.inlHom E E) _).symm
  rw [e, dualize_map, dualize_map, p.fk.primeG n hn, p.fh.primeG n hn, coefBoth,
    cast, duoM_smul, zero_smul, add_zero]

variable [Factor F E]

local notation "κ" => duoM K₀ K₁
local notation "ν" => OnRing.volDuo V₀ K₀ K₁
local notation "Yd" => duo (y:R) 0
local notation "b₀" => liftOut T₀
local notation "b₁" => liftOut T₁

omit [Algebra ℚ E] in
lemma joint_radial :
    ∃ Q, κ - border γ = Yd ^ 4 • Q := by
  rw [border_duo, duoM_sub]
  apply joint_div
  · simpa only [border, map_one] using p.fk.radial
  · simpa only [map_zero] using p.fh.radial

variable [WAction.Theory]

lemma joint_equation (ho : OrderPair o μ k h t w n) :
    ∃ Q, OnRing.T (coord _).dual o Yd ν κ - Yd ^ n • duoM b₀ b₁ = Yd ^ 4 • Q := by
  rw [OnRing.T_duo _ _ _ _ p.lift.frame.isUnit_det, joint_pow, duoM_sub]
  exact joint_div _ _ (p.chart_equation ho).1 (p.chart_equation ho).2

variable [EE.Theory]

lemma joint_step (ho : OrderPair o μ k h t w n) (hn : n < 4) :
    (b₀).map value = 0 ∧ (b₁).map value = 0 ↔ Test k h t w n := by
  have hu : o = .den → IsUnit ν := fun e =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (p.unit e)
  have hg : IsMetric γ := (p.fk.metricG p.det).duo p.fh.symm
  have hk : IsUnit (κ).det := isUnit_det_duoM p.lift.frame.isUnit_det _
  have e0 := p.joint_coeff (n := 0) (by decide)
  have e1 := p.joint_coeff (n := 1) (by decide)
  have e2 := p.joint_coeff (n := 2) (by decide)
  have e3 := p.joint_coeff (n := 3) (by decide)
  rw [show Nat.factorial 1 = 1 from rfl, Nat.cast_one, one_smul] at e1
  simp only [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, one_smul] at e0
  have eq := recursion.dual.step hg hu (dualize value) e1 e2 e3 hn hk p.joint_radial
    (p.joint_equation ho)
  rw [dualize_map, dualize_map, wall_value, wall_value, joint_zero,
    p.restrict_ric, e0, p.test_eq] at eq
  exact eq

lemma step (ho : OrderPair o μ k h t w n) (hn : n < 4) :
    stripM n T₀ (put t w) = 0 ∧ stripM n T₁ (put t w) = 0 ↔ Test k h t w n := by
  have e (H : Disk F E) (hh : OrderM n H (put t w)) :
      stripM n H (put t w) = 0 ↔ (liftOut H).map value = 0 := by
    obtain ⟨r, u⟩ := out_rep o p.hw hh
    rw [show (liftOut H).map value = _ from Matrix.ext fun i j => (r i j).value_eq, u]
  rw [e T₀ ho.1, e T₁ ho.2]
  exact p.joint_step ho hn

/-! ## Iterating -/

lemma tests (ho : OrderPair o μ k h t w 4) :
    Clean k t w ∧ CleanVar k h t w := by
  have e (n : ℕ) (hn : n < 4) : Test k h t w n := by
    rw [← p.step ⟨ho.1.mono hn.le, ho.2.mono hn.le⟩ hn, stripM_put p.hw, stripM_put p.hw,
      ho.1.vanish p.hw n hn, ho.2.vanish p.hw n hn, and_self]
  obtain ⟨a, b⟩ := e 1 (by decide)
  obtain ⟨c, d⟩ := e 2 (by decide)
  obtain ⟨f, g⟩ := e 3 (by decide)
  exact ⟨⟨a, c, f⟩, b, d, g⟩

omit p [Laws F F] [Collar.Theory] [EE.Theory] [Factor F E] [WAction.Theory] in
lemma propagate (ho : OrderPair o μ k h t w n) :
    Here t w (fun t w => OrderPair o μ k h t w n) :=
  Here.iff.mpr ((tendsto_put.eventually (ho.1.eventually.and ho.2.eventually)).mono
    fun _ h _ => h)

lemma iterate
    (hc : ∀ i < n, Here t w (fun s v => Test k h s v i))
    (hn : n ≤ 4) : OrderPair o μ k h t w n := by
  induction n with
  | zero =>
    exact ⟨.of_nice (nice_T _ (nice_z _) p.vol p.hk.nice p.hk.det_ne),
      .of_nice (nice_dT _ (nice_z _) p.vol p.hk.nice p.hk.det_ne p.hh.nice)⟩
  | succ n ih =>
    have ho := ih (fun i hi => hc i (by omega)) (by omega)
    have e : Here t w (fun s v =>
        stripM n T₀ (put s v) = 0 ∧ stripM n T₁ (put s v) = 0) := by
      refine (p.here.and ((propagate ho).and (hc n (by omega)))).mono ?_
      exact fun _ _ _ j => (j.1.step j.2.1 hn).mpr j.2.2
    have e' := Here.disk.mp e
    simp only [put_tail] at e'
    exact ⟨ho.1.succ (e'.mono fun _ h z => (h z).1), ho.2.succ (e'.mono fun _ h z => (h z).2)⟩

lemma criterion :
    OrderPair o μ k h t w 4 ↔ Here t w (Clean k) ∧ Here t w (CleanVar k h) := by
  constructor
  · intro ho
    have e := p.here.and (propagate ho)
    exact ⟨e.mono fun _ _ _ h => (h.1.tests h.2).1, e.mono fun _ _ _ h => (h.1.tests h.2).2⟩
  · rintro ⟨hc, hv⟩
    refine p.iterate (fun i hi => (hc.and hv).mono ?_) le_rfl
    rintro s v _ ⟨a, b⟩
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl
    · exact trivial
    · exact ⟨a.one, b.one⟩
    · exact ⟨a.two, b.two⟩
    · exact ⟨a.tf, b.tf⟩

end Study

end Boundary

variable [Algebra ℚ E] [Collar.Theory] [WAction.Theory] [Factor F E] [EE.Theory]

omit [Factor F E] [WAction.Theory] [EE.Theory] in
private lemma null_pair
    (hw : w ⬝ᵥ w = 1)
    (hk : MetricSide k (put t w)) (rk : Here t w (Radial3 k))
    (o : Kind) {μ} (hμ : nice μ (put t w)) (hne : o = .den → μ (put t w) ≠ 0) :
    Boundary.Study o μ k 0 t w ∧ Here t w (CleanVar k 0) := by
  have p : Boundary.Study o μ k 0 t w :=
    ⟨hw, hk, rk, ⟨fun _ _ => nice_const _, by simp [Matrix.IsSymm]⟩,
      Here.of_forall fun _ _ hv => radialVar3_side hv (fun _ _ => nice_const _)
        (.of_forall fun _ => by simp [RadialVar]),
      hμ, hne⟩
  have h0 (x) : OrderM 4 (0 : Disk F E) x := fun _ _ => Order.zero ..
  have hv : Here t w (CleanVar k 0) := by
    refine p.here.mono fun s v h q => (cleanVar_quiet h q.hk.nice q.det q.hh
      (q.rh.self h) ?_).mpr ?_
    swap
    · have e := (h0 (put s v)).vanish h
      exact ⟨e.quiet q.hh.nice, e.cubicTF q.hh.nice⟩
    · exact Here.of_forall fun _ _ _ => by ext; simp [wall, gamma, pack]
  exact ⟨p, hv⟩

theorem order_proof
    (hw : w ⬝ᵥ w = 1)
    (hk : MetricSide k (put t w)) (rk : Here t w (Radial3 k))
    (o : Kind) {μ} (hμ : nice μ (put t w)) (hne : o = .den → μ (put t w) ≠ 0) :
    OrderM 4 (T o z μ k) (put t w) ↔ Here t w (Clean k) := by
  obtain ⟨p, hv⟩ := null_pair hw hk rk o hμ hne
  have h0 (x) : OrderM 4 (0 : Disk F E) x := fun _ _ => Order.zero ..
  have hd := graded_dT o hk.nice hk.det_ne hμ (h0 _)
  simpa only [Boundary.OrderPair, and_iff_left hv, and_iff_left hd] using p.criterion

theorem order_var_proof
    (hw : w ⬝ᵥ w = 1)
    (hk : MetricSide k (put t w)) (rk : Here t w (Radial3 k)) (ck : Here t w (Clean k))
    (hh : SymSide h (put t w)) (rh : Here t w (RadialVar3 h))
    (o : Kind) {μ} (hμ : nice μ (put t w)) (hne : o = .den → μ (put t w) ≠ 0) :
    OrderM 4 (dT o z μ k h) (put t w) ↔ Here t w (CleanVar k h) := by
  have p : Boundary.Study o μ k h t w := ⟨hw, hk, rk, hh, rh, hμ, hne⟩
  have ho := (order_proof hw hk rk o hμ hne).mpr ck
  simpa only [Boundary.OrderPair, and_iff_right ck, and_iff_right ho] using p.criterion

/-! ## Explicit quadratic adjustment -/

namespace Boundary

open WAction.OnRing.Block Ext.EE.Spot.Fiber

omit [Factor F E] [WAction.Theory] [EE.Theory] [Algebra ℚ E] in
lemma out_value_ric {n : ℕ} (hw : w ⬝ᵥ w = 1) (hk : OrderM n k (put t w)) :
    (germM (put 0 w) (out .ric n t k)).map value = packCoef n k t w := by
  have p := panel_put zero_abs hw
  have ht := p.tendsto t
  rw [col_put hw, pt_zero] at ht
  have r := (out_rep .ric hw hk).1
  have e : ∀ᶠ x in hood (put 0 w), via t k x = (x 0)^n • out .ric n t k x := by
    filter_upwards [p.eventually, ht.eventually hk.eventually] with x p hk
    exact pull_out .ric p hk
  rw [← YC_center hw hk.nice, YC_factor (nice_via hw hk.nice) r.nice e, ite_eq_left le_rfl,
    Nat.sub_self, YC, coeffM_zero]
  exact Matrix.ext fun i j => (r i j).value_eq

lemma quadratic (hw : w ⬝ᵥ w = 1) (hk : MetricSide k (put t w))
    (rk : Here t w (Radial3 k)) (one : Here t w (fun t w => coef 1 k t w = 0)) :
    coef 2 (N z k) t w = obstruction (wall k t w) (ricci (patch (wall k) t) w)
      ((2 : E) • coef 2 k t w) := by
  obtain ⟨p, hv⟩ := null_pair hw hk rk .ric (μ := 0) (nice_const 0) (by simp)
  have ho : OrderPair .ric 0 k 0 t w 2 := by
    refine p.iterate (fun i hi => (one.and hv).mono ?_) (by decide)
    rintro _ _ _ ⟨a, b⟩
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · exact trivial
    · exact ⟨a, b.one⟩
  have hg := p.fk.metricG p.det
  obtain ⟨J, eq, eJ⟩ := recursion.lift_border hg (by decide : 2 < 4) p.lift.frame.isUnit_det
    (by simpa only [border, map_one] using p.fk.radial) (p.chart_equation ho).1
  change OnRing.N _ _ _ = _ at eq
  obtain ⟨g, hp⟩ := recursion.slow hg eq
  have e := recursion.second hg hp eq
  have eh := recursion.prime_second hp
  rw [eJ, ← eh] at e
  rw [coef_tg, ← out_value_ric hw ho.1, ← wall_value, e]
  have eb : (((prime (coord _)) (prime (coord _) (G k t w))).map wallMap).map value =
      (2 : E) • coef 2 k t w := p.fk.primeG 2 (by decide)
  have er : ((coord _).ricci ((G k t w).map wallMap)).map value =
      ricci (patch (wall k) t) w := Matrix.ext fun i j => (p.patch_frame.ricci i j).value_eq
  change (obstruction _ _ _).map value = _
  rw [obstruction, mAdd, mAdd, mScale, mScale, mScale, mTrace, Matrix.map_mul,
    ← EE.inv_map value p.patch_frame.isUnit_det, EE.map_half, eb, er, p.fk.valueG]
  rfl

omit [Collar.Theory] [WAction.Theory] [EE.Theory] in
lemma recover {g : M3 E} (hg : EE.IsMetric g) (r b : M3 E) :
    let c := obstruction g r ((2:E) • b);
    -r + (EE.pair g⁻¹ r / 4) • g - b = -c + (EE.pair g⁻¹ c / 4) • g := by
  have e : obstruction g r ((2:E) • b) = r + b + EE.pair g⁻¹ b • g := by
    rw [obstruction, ← hg.pair_inv, EE.pair_smul, smul_smul, EE.half_mul_two, one_smul,
      smul_smul, mul_right_comm, EE.two_mul_half, one_mul]
  dsimp only
  rw [e, EE.pair_add, EE.pair_add, EE.pair_smul, hg.pair_inv_self, Fintype.card_fin, Nat.cast_ofNat]
  have : CharZero E :=
    ⟨fun m n e => Nat.cast_injective (R := ℚ)
      ((algebraMap ℚ E).injective (by simpa only [map_natCast]))⟩
  module

end Boundary

omit [Collar.Theory] [WAction.Theory] [Factor F E] [EE.Theory]
  [Streets F] [Spots F F] [City F] [Laws F F] [Laws F E] [Algebra F E]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
private lemma scalar_eq (g : V3 F → M3 E) :
    scalar g w = EE.pair (g w)⁻¹ (ricci g w) := rfl

theorem fixTheory : FixTheory where
  fix2_N hw hk rk one := by
    rw [Boundary.quadratic hw hk rk one, fix2, target, negSch, scalar_eq, patch_center hw]
    dsimp only
    exact Boundary.recover
      ⟨hk.toSymSide.wall hw, (hk.wall_ne hw (rk.self hw)).isUnit⟩ _ _

/-! ## Background and assembly -/

variable [Hyp.API]

section
variable [Cal.Circle F] [CircleLaw F]

omit [EE.Theory]

private lemma vacuum_F (x : V4 F) : N z (base F) x = 0 := by
  have e : phys z (base (F := F) F) = Hyp.G := by
    ext; simp [phys, base, Hyp.G]
  have v (q : V4 F) (hq : z q ≠ 0) : N z (base F) q = 0 := by
    rw [(WAction.Theory.interior (Fintype.card_fin _) (nice_z _) metric_base hq).phys_N,
      e, Hyp.ricci_G hq, neg_smul, neg_add_cancel, smul_zero]
  by_cases hz : z x = 0
  · exact side_eqM (nice_T _ (nice_z _) (nice_const 0) nice_base det_base_ne)
      (fun _ _ => nice_const 0) hz.ge (side_pos.mono fun q h => v q h.ne')
  · exact v x hz

omit [Factor F E] in
private lemma vacuum (x : V4 F) : N z (base E) x = 0 := by
  let e := scalarMap_algebraMap F E
  have h := e.T_map .ric 0 (nice_z x) nice_base
  rw [e.base_map, show (fun y : V4 F => φ ((0 : V4 F → F) y)) = 0 by ext; simp] at h
  change N z (base E) x = (N z (base F) x).map φ at h
  rw [h, vacuum_F]; simp

end

omit [WAction.Theory] [Factor F E] [EE.Theory] [Hyp.API] in
private lemma volume (x : V4 F) : IsVolumeAt (base E) (baseVol E) x := by
  let e := scalarMap_algebraMap F E
  have v : IsVolumeAt (base F) (baseVol F) x := by
    rw [baseVol_eq_vol]
    exact metric_base.isVolumeAt
  have h := e.isVolumeAt_map nice_base v
  rw [e.base_map] at h
  exact h

theorem theory [Skin.Theory] : FG.Theory where
  order_iff := order_proof
  order_var_iff := order_var_proof
  lead_order := lead_order_proof
  lead_lie _ hk _ hl := lead_lie_proof hk hl
  lead_pull := lead_pull_proof
  finite_part := FinitePart.proof
  outer := outer_formula
  N_base := vacuum
  volume_base := volume
  negSch_symm hb :=
    ((hb.jet.ricci_isSymm hb.isSymm.inv).neg).add (hb.isSymm.smul _)
  dNegSch_symm hb hc :=
    (((hb.jet.linRicci_isSymm hb.isSymm.inv
      (IsSymmAt.jet ⟨hc.nice, hc.symm⟩)).neg).add (hb.isSymm.smul _)).add (hc.isSymm.smul _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.FG.theory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.FG.fixTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
