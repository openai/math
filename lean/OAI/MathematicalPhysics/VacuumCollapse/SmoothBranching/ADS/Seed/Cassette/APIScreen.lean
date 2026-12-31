module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APIHierarchy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Screen frames and vacuum criterion

We use redundant frames (no angular charts). At fixed angular position the frame entries are a
radial unit vector and an orthonormal basis of the tangent plane on the unit
sphere. At any v, the same moving frame, with a scaling on the screen vectors,
corresponds to unit radial change and unit angular changes.

* Orthonormal frame algebra and sections; frames may have either orientation.
* `Framed`: the compact metric of a hierarchy solution expressed in these frames.
* `RicAPI`: criterion for this metric to give a vacuum spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open scoped FastInstances

/-! ## Frames -/

variable {R R' : Fr} {O : Two ℝ}

lemma Fr.Valid.rad_eq (h : R.Valid) (i) : rad (R i) = 1 :=
  rad_eq_one.mpr ((h i i).trans (ite_eq_left rfl))

lemma Fr.Valid.norm_le (h : R.Valid) : ‖R‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (norm_le_rad _).trans_eq (h.rad_eq i)

lemma Fr.Valid.norm_lt (h : R.Valid) : ‖R‖ < 2 :=
  h.norm_le.trans_lt (by norm_num)

lemma Fr.Valid.head (h : R.Valid) (i : Fin 2) : R 0 ⬝ᵥ R i.succ = 0 :=
  (h _ _).trans (ite_eq_right (Ne.symm (Fin.succ_ne_zero _)))

lemma Fr.Valid.dot_screen (h : R.Valid) (i j : Fin 2) :
    R i.succ ⬝ᵥ R j.succ = rd i j := by
  rw [h]; simp [rd]

open Matrix in
lemma Fr.Valid.expand (h : R.Valid) (w : V 3) :
    (R 0 ⬝ᵥ w) • R 0 + ((R 1 ⬝ᵥ w) • R 1 + (R 2 ⬝ᵥ w) • R 2) = w := by
  let M := Matrix.of R
  have hM : Mᵀ * M = 1 := by
    rw [_root_.mul_eq_one_comm]
    ext i j; rw [one_apply]; exact h i j
  have e : (M *ᵥ w) ᵥ* M = w := by rw [vecMul_mulVec, hM, vecMul_one]
  refine Eq.trans ?_ e
  funext i
  conv_rhs => rw [vecMul, dotProduct, Fin.sum_univ_three, add_assoc]
  rfl

lemma Fr.Valid.dot (h : R.Valid) (v w : V 3) :
    (R 0 ⬝ᵥ v) * (R 0 ⬝ᵥ w) +
      ((R 1 ⬝ᵥ v) * (R 1 ⬝ᵥ w) + (R 2 ⬝ᵥ v) * (R 2 ⬝ᵥ w)) = v ⬝ᵥ w := by
  conv_rhs => rw [← h.expand v]
  simp [add_dotProduct, smul_dotProduct]

lemma turn_head (O : Two ℝ) (R : Fr) : turn O R 0 = R 0 := rfl

lemma turn_screen (O : Two ℝ) (R : Fr) (i : Fin 2) :
    turn O R i.succ = O 0 i • R 1 + O 1 i • R 2 := by rw [turn]; exact Fin.cons_succ ..

lemma turn_rd (R : Fr) : turn rd R = R := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [turn_screen]
  fin_cases j <;> simp [rd]

lemma OrthB.cols (h : OrthB O) (i j) :
    O 0 i * O 0 j + O 1 i * O 1 j = rd i j := congrFun (congrFun h.1 i) j

lemma OrthB.rows (h : OrthB O) (i j) :
    O i 0 * O j 0 + O i 1 * O j 1 = rd i j := congrFun (congrFun h.2 i) j

lemma Fr.Valid.turn_valid (h : R.Valid) (hO : OrthB O) : (turn O R).Valid := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [turn_head, turn_screen, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, h _ _, hO.cols, rd, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  simp only [eq_comm]

def across (R R' : Fr) : Two ℝ :=
  fun i j => (R i.succ) ⬝ᵥ (R' j.succ)

lemma Fr.Valid.same_head (h : R.Valid) (h' : R'.Valid) (he : R 0 = R' 0) :
    ∃ O, OrthB O ∧ turn O R = R' := by
  refine ⟨across R R', ⟨?_, ?_⟩, ?_⟩
  · funext i j
    have hh := h.dot (R' i.succ) (R' j.succ)
    rw [he, h'.head, zero_mul, zero_add, h'.dot_screen] at hh
    exact hh
  · funext i j
    have hh := h'.dot (R i.succ) (R j.succ)
    rw [← he, h.head, zero_mul, zero_add, h.dot_screen] at hh
    simp_rw [dotProduct_comm (R' _)] at hh
    exact hh
  · funext i
    cases i using Fin.cases with
    | zero => exact he
    | succ j =>
      rw [turn_screen]
      have hh := h.expand (R' j.succ)
      rw [he, h'.head, zero_smul, zero_add] at hh
      exact hh

lemma Fr.Valid.mk {R : Fr}
    (h : R 0 ⬝ᵥ R 0 = 1)
    (a : ∀ i : Fin 2, R 0 ⬝ᵥ R i.succ = 0)
    (b : ∀ i j : Fin 2, R i.succ ⬝ᵥ R j.succ = rd i j) : R.Valid := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact h
  · rw [a, ite_eq_right (Ne.symm (Fin.succ_ne_zero _))]
  · rw [dotProduct_comm, a, ite_eq_right (Fin.succ_ne_zero _)]
  · rw [b]; simp [rd]

/-- Local section on the unit sphere. -/
def sail (s : ℝ) (n : V 3) : Fr :=
  Fin.cons n (fun i => Pi.single i.succ 1 -
    (n i.succ / (1 + s * n 0)) • (n + Pi.single 0 s))

lemma sail_head (s : ℝ) (n : V 3) : sail s n 0 = n := rfl

lemma sail_screen (s : ℝ) (n : V 3) (i : Fin 2) :
    sail s n i.succ = Pi.single i.succ 1 -
      (n i.succ / (1 + s * n 0)) • (n + Pi.single 0 s) := by
  rw [sail]
  exact Fin.cons_succ ..

lemma sail_valid {s : ℝ} {n : V 3} (hs : s ^ 2 = 1) (hn : rad n = 1)
    (h : 1 + s * n 0 ≠ 0) : (sail s n).Valid := by
  have hh := rad_eq_one.mp hn
  have head (i : Fin 2) : n ⬝ᵥ sail s n i.succ = 0 := by
    rw [sail_screen, dotProduct_sub, dotProduct_single, dotProduct_smul, dotProduct_add,
      dotProduct_single, hh, smul_eq_mul, mul_comm (n 0) s,
      div_mul_cancel₀ _ h, mul_one, sub_self]
  have diag (i : Fin 2) : s * sail s n i.succ 0 = - n i.succ := by
    rw [sail_screen]
    simp only [Pi.sub_apply, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _),
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, ↓reduceIte]
    rarith [hs * (n i.succ / (1 + s * n 0)), div_mul_cancel₀ (n i.succ) h]
  refine .mk hh head ?_
  intro i j
  rw [sail_screen _ _ i, sub_dotProduct, smul_dotProduct, add_dotProduct, head,
    single_dotProduct, single_dotProduct, diag, sail_screen]
  simp [Pi.single_apply, Fin.succ_ne_zero, rd]
  simp only [div_eq_mul_inv]
  rarith

lemma sail_cd {s : ℝ} {n : V 3} (h : 1 + s * n 0 ≠ 0) :
    ContDiffAt ℝ ∞ (sail s) n := by
  have app := fun (i : Fin 3) => (contDiff_apply ℝ ℝ i (n := ∞)).contDiffAt (x := n)
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact contDiffAt_id
  | succ i =>
    simp_rw [sail_screen]
    exact contDiffAt_const.sub
      (((app _).div (contDiffAt_const.add (contDiffAt_const.mul (app _))) h).smul
        (contDiffAt_id.add contDiffAt_const))

lemma sail_cover (n : V 3) : ∃ s : ℝ, s ^ 2 = 1 ∧ 1 + s * n 0 ≠ 0 := by
  by_cases h : 1 + 1 * n 0 = 0
  · exact ⟨-1, by norm_num, by rarith [h]⟩
  · exact ⟨1, by norm_num, h⟩

lemma Fr.exists_valid {n : V 3} (h : rad n = 1) : ∃ R : Fr, R.Valid ∧ R 0 = n := by
  obtain ⟨s, hs, hs'⟩ := sail_cover n
  exact ⟨_, sail_valid hs h hs', rfl⟩

/-! ## Rectangles -/

section

variable {k : ℕ∞ω}

lemma X.cd_u : ContDiff ℝ k X.u := contDiff_fst
lemma X.cd_frame : ContDiff ℝ k X.frame := contDiff_snd.fst
lemma X.cd_par : ContDiff ℝ k X.par := contDiff_snd.snd
lemma Y.cd_u : ContDiff ℝ k Y.u := contDiff_fst.fst
lemma Y.cd_frame : ContDiff ℝ k Y.frame := contDiff_fst.snd.fst
lemma Y.cd_par : ContDiff ℝ k Y.par := contDiff_fst.snd.snd
lemma Y.cd_v : ContDiff ℝ k Y.v := contDiff_snd

end

lemma open_face (t) : IsOpen {x | face t x} :=
  (isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.snd.norm continuous_const))

lemma open_box (t) : IsOpen {y | box t y} :=
  ((open_face t).preimage continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)

/-- Spacetime point in the end chart. -/
def project (y : Y) : V 4 := tx y.u ((1 + y.v) • y.frame 0)

/-- Time vector in that chart. -/
def tu : V 4 := tx 1 0

/-- Unit radial vector (corresponding to v). -/
def tv (R : Fr) : V 4 := tx 0 (R 0)

/-- Screen vectors: horizontal angular changes. -/
def leg (y : Y) (i : Fin 2) : V 4 := tx 0 ((1 + y.v) • y.frame i.succ)

/-- Radial differential. -/
def radial (R : Fr) (a : V 4) : ℝ := R 0 ⬝ᵥ sp a

/-- Duals to screen vectors. -/
def screen (y : Y) (a : V 4) : Row ℝ :=
  fun i => (1 + y.v)⁻¹ * (y.frame i.succ ⬝ᵥ sp a)

variable {t : ℝ} {y : Y}

lemma box_v (h : box t y) : 0 < 1 + y.v := by
  have hv := (abs_lt.mp h.2).1
  rarith [hv]

lemma radial_tu (R) : radial R tu = 0 := by simp [radial, tu]

lemma radial_tv (h : R.Valid) : radial R (tv R) = 1 := by
  rw [radial, tv, sp_tx]; exact h _ _

lemma radial_leg (h : y.frame.Valid) (i) : radial y.frame (leg y i) = 0 := by
  simp [radial, leg, dotProduct_smul, h.head]

lemma screen_tu (y) : screen y tu = 0 := by
  funext i; simp [screen, tu]

lemma screen_tv (h : y.frame.Valid) : screen y (tv y.frame) = 0 := by
  funext i
  rw [screen, tv, sp_tx, dotProduct_comm, h.head, mul_zero]
  rfl

lemma screen_leg (h : y.frame.Valid) (hy : 1 + y.v ≠ 0) (i) :
    screen y (leg y i) = rd i := by
  funext j
  rw [screen, leg, sp_tx, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hy,
    dotProduct_comm, h.dot_screen]

lemma screen_dot (h : y.frame.Valid) (a b : V 4) :
    innerR (screen y a) (screen y b) =
      ((sp a ⬝ᵥ sp b) - radial y.frame a * radial y.frame b) / (1 + y.v) ^ 2 := by
  change screen y a 0 * screen y b 0 + screen y a 1 * screen y b 1 = _
  conv_rhs => rw [← h.dot (sp a) (sp b)]
  unfold radial screen
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_eq_mul_inv, ← inv_pow]
  rarith

lemma same_vec {a b : V 4} (ht : a 0 = b 0) (hs : sp a = sp b) : a = b := by
  rw [← tx_sp a, ht, hs, tx_sp]

lemma leg_expand (h : y.frame.Valid) (hy : 1 + y.v ≠ 0) (a : V 4) :
    a 0 • tu + radial y.frame a • tv y.frame +
      (screen y a 0 • leg y 0 + screen y a 1 • leg y 1) = a := by
  have ee (i : Fin 2) :
      sp (screen y a i • leg y i) = (y.frame i.succ ⬝ᵥ sp a) • y.frame i.succ := by
    rw [sp_smul, leg, sp_tx, smul_smul, screen, mul_comm _ (1 + y.v),
      mul_inv_cancel_left₀ hy]
  apply same_vec
  · simp [tu, tv, leg]
  · rw [sp_add, sp_add, sp_add, ee, ee, sp_smul, sp_smul, tu, tv, sp_tx, sp_tx,
      smul_zero, zero_add]
    exact h.expand _

/-! ## Compact pairing -/

def slip (y : Y) (q : Row ℝ) (a : V 4) :=
  screen y a - (y.v * a 0) • q

def blanket (y : Y) (h : Two ℝ) (e : ℝ) (q : Row ℝ) (f : ℝ) (a b : V 4) :=
  e * (a 0 * radial y.frame b + radial y.frame a * b 0 -
    2 * y.v ^ 2 * f * (a 0 * b 0)) +
  innerR (slip y q a) (mv h (slip y q b))

def Pack.hereH (g : Pack Bulk) (y : Y) : Two ℝ := fun i j => g.H i j y
def Pack.hereQ (g : Pack Bulk) (y : Y) : Row ℝ := fun i => g.Q i y

/-- Compact metric at a frame, paired with spacetime vectors. -/
def Pack.pair (g : Pack Bulk) (y : Y) :=
  blanket y (g.hereH y) (g.E y) (g.hereQ y) (g.F y)

lemma slip_tv (h : y.frame.Valid) (q) : slip y q (tv y.frame) = 0 := by
  rw [slip, screen_tv h]; simp [tv]

lemma slip_leg (h : y.frame.Valid) (hy : 1 + y.v ≠ 0) (q) (i) :
    slip y q (leg y i) = rd i := by
  rw [slip, screen_leg h hy]; simp [leg]

lemma slip_tu (y : Y) (q) : slip y q tu = -(y.v • q) := by
  rw [slip, screen_tu]; simp [tu]

/-! ## Elementary screen algebra -/

section

variable {A : Type} [CommRing A] (x y z : Row A)

lemma innerR_eq : innerR x y = x 0 * y 0 + x 1 * y 1 := rfl

lemma innerR_comm : innerR x y = innerR y x := by
  simp only [innerR_eq]; ring

lemma innerR_add : innerR x (y + z) = innerR x y + innerR x z := by
  simp only [innerR_eq, Pi.add_apply]; ring

lemma innerR_smul (a : A) : innerR x (a • y) = a * innerR x y := by
  simp only [innerR_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma innerR_zero : innerR x 0 = 0 := by simp [innerR_eq]

lemma innerR_rd (i : Fin 2) : innerR x (rd i) = x i := by
  fin_cases i <;> simp [innerR_eq, rd]

lemma rd_innerR (i : Fin 2) : innerR (rd i) x = x i := by rw [innerR_comm, innerR_rd]

variable (h : Two A)

lemma mv_add : mv h (x + y) = mv h x + mv h y :=
  funext fun _ => innerR_add _ _ _

lemma mv_smul (a : A) : mv h (a • x) = a • mv h x :=
  funext fun _ => innerR_smul _ _ _

lemma mv_zero : mv h 0 = 0 :=
  funext fun _ => innerR_zero _

lemma mv_rd (i) : mv h (rd i) = flp h i :=
  funext fun _ => innerR_rd _ _

lemma rd_mv : mv rd x = x := funext fun _ => rd_innerR _ _

lemma mv_innerR : innerR (mv h x) y = innerR x (mv (flp h) y) := by
  simp only [innerR_eq, mv, flp]; ring
end

/-! ## Pairing identities -/

lemma blanket_tv (hv : y.frame.Valid) (h e q f a) :
    blanket y h e q f a (tv y.frame) = e * a 0 := by
  rw [blanket, radial_tv hv, slip_tv hv, mv_zero, innerR_zero]
  simp [tv]

lemma blanket_screen (hv : y.frame.Valid) (hy : 1 + y.v ≠ 0) (h e q f i j) :
    blanket y h e q f (leg y i) (leg y j) = h i j := by
  rw [blanket, slip_leg hv hy, slip_leg hv hy, rd_innerR, mv_rd]
  simp [leg, flp]

lemma blanket_flip (y : Y) (h e q f a b) :
    blanket y h e q f a b = blanket y (flp h) e q f b a := by
  rw [blanket, blanket, ← mv_innerR _ _ h, innerR_comm]
  rarith

lemma slip_add (y : Y) (q a b) : slip y q (a + b) = slip y q a + slip y q b := by
  funext i
  simp only [slip, screen, sp_add, dotProduct_add, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rarith

lemma slip_smul (y : Y) (q) (r : ℝ) (a) : slip y q (r • a) = r • slip y q a := by
  funext i
  simp only [slip, screen, sp_smul, dotProduct_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rarith

lemma blanket_add (y : Y) (h e q f a b c) :
    blanket y h e q f a (b + c) = blanket y h e q f a b + blanket y h e q f a c := by
  simp only [blanket, radial, slip_add, sp_add, dotProduct_add, Pi.add_apply,
    mv_add, innerR_add]
  rarith

lemma blanket_smul (y : Y) (h e q f a) (r : ℝ) (b) :
    blanket y h e q f a (r • b) = r * blanket y h e q f a b := by
  simp only [blanket, radial, slip_smul, sp_smul, dotProduct_smul, Pi.smul_apply,
    smul_eq_mul, mv_smul, innerR_smul]
  rarith

def swatch (y : Y) (h : Two ℝ) (e : ℝ) (q : Row ℝ) (f : ℝ) : Mat 4 4 :=
  Matrix.of fun i j => blanket y h e q f (Pi.single i 1) (Pi.single j 1)

lemma blanket_expand (y : Y) (h e q f a b) :
    ∑ j, blanket y h e q f a (Pi.single j 1) * b j = blanket y h e q f a b := by
  let l : V 4 →ₗ[ℝ] ℝ :=
    { toFun := blanket y h e q f a
      map_add' := blanket_add y h e q f a
      map_smul' := blanket_smul y h e q f a }
  change ∑ j, l (Pi.single j 1) * b j = l b
  simp_rw [mul_comm (l _), ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma bil_swatch (y : Y) (h e q f a b) :
    bil (swatch y h e q f) a b = blanket y h e q f a b := by
  rw [bil, dotProduct]
  change ∑ i, a i * ∑ j, blanket y h e q f (Pi.single i 1) (Pi.single j 1) * b j = _
  simp_rw [blanket_expand, mul_comm (a _), blanket_flip _ h]
  rw [blanket_expand]

/-! ## End chart -/

open scoped Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Region of spacetime covered by frames. -/
def strip (t : ℝ) : Set (V 4) :=
  {z | z 0 < t ∧ |Align.v z| < 2 / 3}

/-- A frame over the strip. -/
structure Fits (t : ℝ) (p : V 4) (y : Y) : Prop where
  box : box t y
  valid : y.frame.Valid
  par : y.par = p

variable {p z : V 4}

lemma open_strip (t) : IsOpen (strip t) :=
  (isOpen_lt (continuous_apply _) continuous_const).inter
    (isOpen_lt Align.continuous_v.abs continuous_const)

lemma strip_rad (h : z ∈ strip t) : 0 < rad (sp z) := by
  rw [← Align.one_add_v]
  rarith [(abs_lt.mp h.2).1]

lemma project_time (y) : project y 0 = y.u := rfl

lemma Fits.norm_lt (h : Fits t p y) : ‖p‖ < 2 := h.par ▸ h.box.1.2.2

lemma Fits.pos (h : Fits t p y) : 0 < 1 + y.v := box_v h.box

lemma Fits.project_rad (h : Fits t p y) : rad (sp (project y)) = 1 + y.v := by
  rw [project, sp_tx, rad_smul, abs_of_pos h.pos, h.valid.rad_eq, mul_one]

lemma Fits.project_dir (h : Fits t p y) : dir (sp (project y)) = y.frame 0 := by
  rw [project, sp_tx, dir_smul h.pos]
  simp [dir, h.valid.rad_eq]

lemma Fits.project_v (h : Fits t p y) : Align.v (project y) = y.v := by
  rw [Align.v, h.project_rad, add_sub_cancel_left]

lemma Fits.mem (h : Fits t p y) : project y ∈ strip t :=
  ⟨h.box.1.1, by rw [h.project_v]; exact h.box.2⟩

def hoist (R : Fr) (p z : V 4) : Y := ((z 0, R, p), Align.v z)

lemma fits_hoist (hz : z ∈ strip t) (hp : ‖p‖ < 2) (h : R.Valid) :
    Fits t p (hoist R p z) :=
  ⟨⟨⟨hz.1, h.norm_lt, hp⟩, hz.2⟩, h, rfl⟩

lemma project_hoist (p : V 4) (h : R 0 = dir (sp z)) : project (hoist R p z) = z := by
  change tx _ ((1 + Align.v z) • R 0) = _
  rw [Align.one_add_v, h, rad_smul_dir]
  exact tx_sp z

lemma exists_fits (hz : z ∈ strip t) (hp : ‖p‖ < 2) :
    ∃ y, Fits t p y ∧ project y = z := by
  obtain ⟨_, h, h'⟩ := Fr.exists_valid (rad_dir (rad_pos_iff.mp (strip_rad hz)))
  exact ⟨_, fits_hoist hz hp h, project_hoist _ h'⟩

/-- Compact metric realization. -/
structure Framed (t : ℝ) (p : V 4) (g : Pack Bulk) (m : V 4 → Mat 4 4) : Prop where
  norm_lt : ‖p‖ < 2
  smooth {z : V 4} : z ∈ strip t → ContDiffAt ℝ ∞ m z
  pair {y : Y} : Fits t p y → ∀ a b, bil (m (project y)) a b = g.pair y a b

structure Sound (t : ℝ) (p : V 4) (g : Pack Bulk) (m : V 4 → Mat 4 4) : Prop where
  pos {y : Y} : Fits t p y → 0 < g.E y
  lorentz {z : V 4} : z ∈ strip t → Lorentz (m z)
  ricci {z : V 4} : z ∈ strip t → Align.v z ≠ 0 → Coord.ricci (Align.endPhys m) z = 0
  weyl {z : V 4} : z ∈ strip t → Align.v z = 0 → Coord.weyl m z = 0

/-- Vacuum criterion (contract).

The projected radial equations together with the edge focusing laws imply that
the physical spacetime is vacuum. At scri we have also the vanishing Weyl condition
for the compact metric.
-/
class RicAPI : Prop where
  sound {t : ℝ} {p : V 4} {e : Edge Base} {g m} : Canonical t e g → Framed t p g m → Sound t p g m

/-! ## Angular differentiation on the ambient space -/

lemma frAng_head (R : Fr) (i) : frAng R i 0 = R i.succ := by
  simp [frAng, Ne.symm (Fin.succ_ne_zero _)]

lemma frAng_screen (R : Fr) (i) (j : Fin 2) :
    frAng R i j.succ = -(rd i j : ℝ) • R 0 := by
  by_cases h : i = j
  · simp [frAng, rd, Fin.succ_ne_zero, h]
  · simp [frAng, rd, Fin.succ_ne_zero, h, Ne.symm h]

lemma frAng_add (R R' : Fr) (i) :
    frAng (R + R') i = frAng R i + frAng R' i := by
  simp [frAng, Pi.single_add, add_sub_add_comm]

lemma frAng_smul (a : ℝ) (R : Fr) (i) :
    frAng (a • R) i = a • frAng R i := by
  simp [frAng, smul_sub, Pi.single_smul]

def frAngL (i : Fin 2) : Fr →ₗ[ℝ] Fr where
  toFun R := frAng R i
  map_add' _ _ := frAng_add ..
  map_smul' _ _ := frAng_smul ..

variable {k : ℕ∞ω}

lemma cd_frAng (i) : ContDiff ℝ k (fun R => frAng R i) :=
  (frAngL i).toContinuousLinearMap.contDiff

def X.ray (i : Fin 2) (x : X) : X := (0, frAng x.frame i, 0)
def Y.ray (i : Fin 2) (y : Y) : Y := (X.ray i y.1, 0)

def X.rayL (i : Fin 2) : X →ₗ[ℝ] X where
  toFun := X.ray i
  map_add' := by intros; simp [X.ray, X.frame, frAng_add, Prod.mk_add_mk]
  map_smul' := by intros; simp [X.ray, X.frame, frAng_smul, Prod.smul_mk]

def Y.rayL (i : Fin 2) : Y →ₗ[ℝ] Y :=
  (X.rayL i).comp (LinearMap.fst ..) |>.prod 0

lemma X.cd_ray (i) : ContDiff ℝ k (X.ray i) :=
  (X.rayL i).toContinuousLinearMap.contDiff

lemma Y.cd_ray (i) : ContDiff ℝ k (Y.ray i) :=
  (Y.rayL i).toContinuousLinearMap.contDiff

lemma X.ang_apply (f : Base) (i) (x) : ang f i x = fderiv ℝ f x (X.ray i x) := rfl
lemma Y.ang_apply (f : Bulk) (i) (y) : ang f i y = fderiv ℝ f y (Y.ray i y) := rfl

lemma X.cda_ang {f : Base} {x} (h : ContDiffAt ℝ ∞ f x) (i) :
    ContDiffAt ℝ ∞ (ang f i) x :=
  (h.fderiv_right le_rfl).clm_apply (X.cd_ray i).contDiffAt

lemma Y.cda_ang {f : Bulk} (h : ContDiffAt ℝ ∞ f y) (i) :
    ContDiffAt ℝ ∞ (ang f i) y :=
  (h.fderiv_right le_rfl).clm_apply (Y.cd_ray i).contDiffAt

lemma X.cd_ang {f : Base} (h : ContDiff ℝ ∞ f) (i) :
    ContDiff ℝ ∞ (ang f i) :=
  contDiff_iff_contDiffAt.mpr fun _ => X.cda_ang h.contDiffAt i

lemma cda_dt {f : Base} {x} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dt f) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cda_dt' {f : Bulk} (h : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (dt' f) y :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cda_dv {f : Bulk} (h : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (dv f) y :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cda_P {f : Bulk} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (P f) y :=
  (Y.cd_v.contDiffAt.mul (cda_dv h)).neg

lemma SmoothPack.F {g : Pack Bulk} (h : SmoothPack g y) :
    ContDiffAt ℝ ∞ g.F y :=
  h.y_.neg.add (contDiffAt_const.mul
    ((Y.cda_ang (h.Q 0) 0).add (Y.cda_ang (h.Q 1) 1)))

lemma SmoothPack.S {g : Pack Bulk} (h : SmoothPack g y) (i j) :
    ContDiffAt ℝ ∞ (g.S i j) y :=
  contDiffAt_const.mul (cda_P (h.H i j))

lemma Y.cd_col (i) : ContDiff ℝ k (fun y : Y => y.frame i) :=
  contDiff_pi.mp Y.cd_frame i

lemma cd_project : ContDiff ℝ k project :=
  Y.cd_u.tx ((contDiff_const.add Y.cd_v).smul (Y.cd_col 0))

lemma cd_leg (i) : ContDiff ℝ k (fun y => leg y i) :=
  contDiff_const.tx ((contDiff_const.add Y.cd_v).smul (Y.cd_col _))

lemma cd_tv : ContDiff ℝ k tv :=
  contDiff_const.tx (contDiff_apply ..)

lemma df_project (y a : Y) :
    fderiv ℝ project y a =
      tx a.u ((1 + y.v) • a.frame 0 + a.v • y.frame 0) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) y
  have hc := (hasFDerivAt_apply 0 y.frame).comp y h.fst.snd.fst
  have hh := h.fst.fst.prodMk ((h.snd.const_add 1).smul hc)
  exact DFunLike.congr_fun ((txCLE 3).hasFDerivAt.comp y hh).fderiv a

lemma df_project_u (y) : fderiv ℝ project y ((1, 0), 0) = tu := by
  rw [df_project]
  change tx 1 ((1 + y.v) • (0 : V 3) + (0 : ℝ) • _) = tx 1 0
  simp

lemma df_project_v (y) : fderiv ℝ project y (0, 1) = tv y.frame := by
  rw [df_project]
  change tx 0 ((1 + y.v) • (0 : V 3) + (1 : ℝ) • _) = _
  simp [tv]

lemma df_project_ray (y i) : fderiv ℝ project y (Y.ray i y) = leg y i := by
  rw [df_project]
  change tx 0 (_ • frAng y.frame i 0 + (0 : ℝ) • _) = _
  rw [frAng_head, zero_smul, add_zero, leg]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette
