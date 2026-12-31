module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Penrose-chart boost calculations

This is the tensor coordinate change used for coding. We need
both price and arc properties after this change (including
probes in which Penrose null coordinates themselves might have
very rapid variation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open scoped XPay

variable {p : SetUp}

open Rotate

/-! ### Algebra -/

section
omit [Request] [Design] [Forecast]

/-- Congruence with real matrix and factor. -/
def wrap (f : K) (m : RM) (x : KM) : KM :=
  (↑f : KC) • (KC.cmat m * x * (KC.cmat m)ᵀ)

variable (f g : K) (m n : RM) (x y : KM)

@[simp] theorem wrap_zero : wrap f m 0 = 0 := by simp [wrap]
theorem wrap_add : wrap f m (x+y) = wrap f m x + wrap f m y := by
  rw [wrap, wrap, wrap, mul_add, add_mul, smul_add]
theorem wrap_sub : wrap f m (x-y) = wrap f m x - wrap f m y := by
  rw [wrap, wrap, wrap, mul_sub, sub_mul, smul_sub]
theorem wrap_smul (z : KC) : wrap f m (z • x) = z • wrap f m x := by
  rw [wrap, wrap, mul_smul_comm, smul_mul_assoc, smul_comm]

theorem wrap_wrap : wrap f m (wrap g n x) = wrap (f*g) (m*n) x := by
  simp only [wrap, mul_smul_comm, smul_mul_assoc, KC.ofK_mul, mul_smul, KC.cmat_mul,
    Matrix.transpose_mul, mul_assoc]

@[simp] theorem wrap_one : wrap 1 1 x = x := by simp [wrap]

theorem wrap_symm {x} (h : x.IsSymm) : (wrap f m x).IsSymm := by
  unfold Matrix.IsSymm wrap
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h.eq, mul_assoc]

abbrev bar (x : KM) := x.map conj

theorem bar_smul (z : KC) : bar (z • x) = conj z • bar x :=
  Matrix.ext fun i j => map_mul conj z (x i j)

theorem bar_wrap : bar (wrap f m x) = wrap f m (bar x) := by
  rw [wrap, bar_smul, KC.conj_ofK]
  have h : (KC.cmat m).map conj = KC.cmat m := Matrix.ext fun _ _ => KC.conj_ofK _
  unfold bar
  rw [Matrix.map_mul, Matrix.map_mul, h]
  rw [show ((KC.cmat m)ᵀ).map conj = _ from congrArg Matrix.transpose h]; rfl

end

section
omit [Request] [Design] [Forecast]

variable (i : Role) (b : Bool) (P : Pane.Plate) (z : K4)

def joint := if b then P.jac z else (P.jac z)⁻¹

def strap := match i with
 | .metric => (joint b P z)ᵀ
 | .source => joint (!b) P z

def lace := match i with
 | .metric => if b then (P.unit ^ 2)⁻¹ else P.unit ^ 2
 | .source => (joint b P z).det

/-- The boost (true) or its inverse (false). -/
abbrev dress := wrap (lace i b P z) (strap i b P z)

theorem boost_eq : boost i P z = dress i true P z := by
  funext x
  cases i
  · change _ = _ • (_ * x * ((KC.cmat (P.jac z))ᵀ)ᵀ)
    rw [Matrix.transpose_transpose]; rfl
  · simp only [dress, wrap, strap, lace, joint, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      KC.cmat_inv, KC.c_det]
    rfl

variable {P z}

theorem joint_inv (l : P.Law) (s : z ∈ Glass.patch) :
    joint b P z * joint (!b) P z = 1 := by
  cases b
  · exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (l.det s))
  · exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (l.det s))

theorem dress_inv (l : P.Law) (s : z ∈ Glass.patch) (x) :
    dress i b P z (dress i (!b) P z x) = x := by
  unfold dress
  rw [wrap_wrap]
  have e := joint_inv b l s
  cases i
  · simp only [lace, strap, ← Matrix.transpose_mul, mul_eq_one_comm.mp e, Matrix.transpose_one]
    cases b <;> simp [l.unit_pos.ne']
  · simp only [lace, strap, ← Matrix.det_mul, e, Matrix.det_one, Bool.not_not, mul_eq_one_comm.mp e,
      wrap_one]

/-- Covariance of boost: changing frames by a proper rotation.
Unmat takes the field matrix at the new point back to the old. -/
theorem dress_rotate {z' : K4} (R : Iso) (r : R.m.det = 1)
    (e : P.jac z' = R.m * P.jac z) (x) :
    dress i true P z (R.unmat x) = dress i true P z' x := by
  have a : R.unmat x = wrap 1 R.mᵀ x := by
    rw [wrap, KC.ofK_one, one_smul, show KC.cmat R.mᵀ = R.mcᵀ from rfl,
      Matrix.transpose_transpose]
    rfl
  unfold dress
  rw [a, wrap_wrap, mul_one]

  cases i
  · simp [lace, strap, joint, e]
  · simp [lace, strap, joint, e, r, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv R.orth]

theorem az_det (t z : K) : (Iso.az t z).m.det = 1 := by
  let R := Iso.az t (z/2)
  have e : (Iso.az t z).m = R.m * R.m :=
    (by simpa [R] using Iso.azMat_add (z/2) (z/2))
  rw [e, Matrix.det_mul]
  simpa using congrArg Matrix.det R.orth

end

section
omit [Request] [Design] [Forecast]

theorem price_dress {P : Pane.Plate} (l : P.Law) (d : 0 ≤ P.d) {z}
    (s : z ∈ Glass.patch) {x q} (w : Price q x) (i b) :
    Price (q - 600*P.d) (dress i b P z x) := by
  have j b : Price (-(100*P.d)) (joint b P z) := by
    cases b
    · exact l.price_inv_jac z s
    exact (l.price_jac z s).mono (by linarith only [d])
  have a : Price (-(100*P.d)) (KC.cmat (strap i b P z)) := by
    rw [price_cmat_iff]; cases i
    · exact (j b).transposeZ
    exact j (!b)
  have c : Price (4*(-(100*P.d))) (lace i b P z) := by
    cases i
    · unfold lace
      cases b
      · exact (l.unit.pow 2).mono (by push_cast; linarith only [d])
      · simpa using (l.unit_low.inv.pow 2).mono
          (show 4*(-(100*P.d)) ≤ _ by push_cast; linarith only [d])
    simpa [lace] using (j b).detZ
  exact (c.ofK.smul ((a.mul w).mul a.transposeZ)).mono (by linarith only)

end

/-! ### Lifting -/

namespace OK

variable {X R : Type} [Reps X R] {U : Set X}

omit [Request] [Design] [Forecast] in
private theorem lifts_inv {f : X → RM} (e : LiftsOn f U)
    (d : ∀ x ∈ U, (f x).det ≠ 0) : LiftsOn (fun x => (f x)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((lifts_det e).inv d).smul (.matrix (fun i j => ?_))
  simp only [Matrix.adjugate_apply]
  refine lifts_det (.matrix (fun i' j' => ?_))
  simp only [Matrix.updateRow_apply]
  by_cases h : i' = j
  · simp only [ite_eq_left h]; exact LiftsOn.const _
  simp only [ite_eq_right h]; exact e.entry ..

variable [Pane.Factory]

theorem stage_law (h : p.OK) (c) : (p.stagePlate c).Law :=
  Pane.Factory.plate (h.stage_ink c)

theorem lifts_dress [TransferTheory] [FilterTheory]
    (h : p.OK) (i b) {r : X → p.C.Ray} {z : X → K4} {m : X → KM}
    (lr : LiftsOn r U) (lz : LiftsOn z U) (s : ∀ x ∈ U, z x ∈ Glass.patch)
    (lm : LiftsOn m U) :
    LiftsOn (fun x => dress i b (p.glassPlate (r x)) (z x) (m x)) U := by
  let P := fun x => p.glassPlate (r x)
  have l x : (P x).Law := Pane.Factory.plate (h.ray_ink _)
  have d := h.lifts_jac.comp (lr.pair lz) (fun x e => s x e)
  have j b : LiftsOn (fun x => joint b (P x) (z x)) U := by

    cases b
    · exact lifts_inv d (fun x e => (l x).det (s x e))
    exact d
  have a : LiftsOn (fun x => lace i b (P x) (z x)) U := by
    cases i
    · have u := (lr.post h.lifts_unit).pow 2
      cases b
      · exact u
      exact u.inv (fun x _ => pow_ne_zero _ (l x).unit_pos.ne')
    exact lifts_det (j b)
  have g : LiftsOn (fun x => strap i b (P x) (z x)) U := by
    cases i
    · exact .matrix (fun _ _ => (j b).entry ..)
    exact j _
  have k : LiftsOn (fun x => KC.cmat (strap i b (P x) (z x))) U :=
    .matrix (fun i j => (g.entry i j).ofK)
  exact a.ofK.smul ((k.mul lm).mul (.matrix (fun _ _ => k.entry ..)))

end OK

/-! ### Regularity in site probes -/

variable {X : Type} [Arcs X] {U : Set X}

omit [Request] [Design] [Forecast] in
theorem hol_az [ElemTheory] {g : X → K} (e : Hol g U) (w : ∀ x ∈ U, Price 0 (g x)) :
    Hol (fun x => Iso.azMat (g x)) U := by
  intro _ a m i j
  have d := e a m
  have k := fun x (t : x ∈ delta) => (w _ (m t)).sub (w _ (m zero_mem_delta))
  have c := d.cos k
  have s := d.sin k
  fin_cases i <;> fin_cases j <;> simp only [Iso.azMat, Matrix.of_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.reduceFinMk] <;>
    first | exact .const _ | exact c | exact s | exact s.neg

namespace OK

variable (h : p.OK)
include h

theorem pocketUnit_price : Price (-(2*p.t.w)) p.t.b.pocketUnit := by
  rw [Spine.pocketUnit, div_eq_mul_inv, two_mul, neg_add]
  exact h.regular.len.val.mul h.regular.a.inv

variable [Pane.Factory] {c : p.S.Clause}

abbrev rotation (p : SetUp) (c : p.S.Clause) (z z' : K4) :=
  (((p.pane c).port z' 1 - (p.pane c).port z 1) * p.t.b.pocketUnit / 3)

theorem jac_fiber {z z' : K4} (s : z ∈ Glass.patch)
    (x : z' 2 = z 2) (y : z' 3 = z 3) :
    (p.stagePlate c).jac z' = Iso.azMat (rotation p c z z') * (p.stagePlate c).jac z := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, z' = slide u v z := by
    refine ⟨z' 0-z 0, z' 1-z 1, ?_⟩
    funext i; fin_cases i <;> simp [x, y, slide]
  rw [(h.stage_law c).jac_slide s]
  unfold rotation
  rw [(h.geometry c).slide_eq, slide, Pi.add_apply, add_sub_cancel_left]
  exact congrArg (· * _) (Geo.Spring.wheel_m (b := p.t.b) 0 _).symm

end OK

/-- Site-probe hypothesis (only imposes a cost on movement in
pocket Z and transverse coordinates). -/
structure Fly (p : SetUp) (c : p.S.Clause) (z : X → K4) (U : Set X) : Prop where
  hol : Hol z U
  patch : Set.MapsTo z U Glass.patch
  small : ∃ v ∈ Glass.patch, ∀ x ∈ U,
    High 0 (Glass.xs (z x) - Glass.xs v) ∧
    High (2*p.t.w) ((p.pane c).port (z x) 1 - (p.pane c).port v 1)

namespace OK

variable (h : p.OK) [Pane.Factory] [ElemTheory] {c : p.S.Clause} {z : X → K4}
include h

theorem hol_joint (f : p.Fly c z U) (b) :
    Hol (fun x => joint b (p.stagePlate c) (z x)) U := by
  obtain ⟨v, s, k⟩ := f.small
  -- Reference points on the right fibers, all moving little.
  let a (x) := ![v 0, v 1, z x 2, z x 3]
  have g : Hol a U := by
    apply hol_pi_iff.mpr
    intro i; fin_cases i
    · exact Hol.const _
    · exact Hol.const _
    · exact f.hol.apply 2
    · exact f.hol.apply 3
  have d : Set.MapsTo a U (disc 0 v) := by
    intro x m
    refine high_pi_iff.mpr ?_
    intro i; fin_cases i
    · exact (mem_disc_self (p := 0) (x := v 0))
    · exact (mem_disc_self (p := 0) (x := v 1))
    · exact (k x m).1.apply 0
    · exact (k x m).1.apply 1
  have sa : Set.MapsTo a U Glass.patch := fun _ m => f.patch m
  -- Return from a to z: the rotation needs more than just a holomorphic
  -- parameter, so pay for its size from the angular-coordinate constraint.
  let R x := Iso.az 0 (rotation p c (a x) (z x))
  have A : Hol (fun x => (R x).m) U := by
    have hg := ((h.geometry c).hol.comp g sa).apply 1
    have hz := ((h.geometry c).hol.comp f.hol f.patch).apply 1
    refine hol_az (g := fun x => rotation p c (a x) (z x)) ?_ ?_
    · unfold rotation
      simp only [div_eq_mul_inv]
      exact ((hz.sub hg).mul (.const _)).mul (.const _)

    intro x m
    have ea := ((h.geometry c).drift_fiber s (sa m) le_rfl (d m)).apply 1
    have dz : High (2*p.t.w) ((p.pane c).port (z x) 1 - (p.pane c).port (a x) 1) := by
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using
        (k x m).2.sub (ea.mono (by xpay p.t.y.pos []))
    have q : Low 0 (3 : K) := by zprice []
    simpa using (dz.price.mul h.pocketUnit_price).div q
  have e (x) (m : x ∈ U) :
      (p.stagePlate c).jac (z x) = (R x).m * (p.stagePlate c).jac (a x) :=
    h.jac_fiber (sa m) rfl rfl
  have l := h.stage_law c
  cases b
  · refine (((l.inv_jac.hol _ s).comp g d).mul A.transposeZ).congr ?_
    intro x m
    simp only [joint, Bool.false_eq_true, ite_false, e x m, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv (R x).orth]
  exact (A.mul ((l.jac.hol _ s).comp g d)).congr fun _ m => (e _ m).symm

theorem hol_dress (i b) (f : p.Fly c z U) {m : X → KM} (w : Hol m U) :
    Hol (fun x => dress i b (p.stagePlate c) (z x) (m x)) U := by
  have l : Hol (fun x => lace i b (p.stagePlate c) (z x)) U := by
    cases i
    · exact Hol.const _
    exact (h.hol_joint f b).detZ
  have j : Hol (fun x => strap i b (p.stagePlate c) (z x)) U := by
    cases i
    · exact (h.hol_joint f b).transposeZ
    exact h.hol_joint f _
  have k := (j.cmat.mul w).mul j.cmat.transposeZ
  exact fun _ a e i j => (l a e).ofK.mul (k a e i j)

end OK

/-! ### Transport along fibers -/

variable (p)

abbrev angleZ (Z : K) := Z*p.t.b.pocketUnit/3
abbrev timeT (T : K) := T*p.t.b.pocketUnit*p.t.b.red
abbrev unitT := p.t.b.red*p.t.b.pocketUnit
abbrev rotor (Z) := Iso.az 0 (p.angleZ Z)

/-- A symmetry for reading modes. Stay at the same clock
values on the current sheets; possibly observe at a different
fiber and a different spectator, paying a time deck. -/
structure Swing (n m : Spot) (T Z : K) : Prop where
  eq : m.1 = n.1
  star : p.starPt m = slide T Z (p.starPt n)
  round : p.refrain T (m.v - n.v)

abbrev travel (j Z) (x : KM) :=
  KC.phase (j * p.angleZ Z) • (p.rotor Z).mat x

/-- Desk incidence and data. -/
def Sitting (c : p.S.Clause) (n : Spot) : Prop :=
  p.Core n.q ∧ p.here n (.ink c)

def chair (c : p.S.Clause) (n : Spot) : K4 :=
  (p.pane c).back (p.starPt n)

def label (c : p.S.Clause) (n : Spot) : Air :=
  ![p.starPt n 0, n.v, n.ξ, n.η, p.chair c n 2, p.chair c n 3]

def note (c : p.S.Clause) (n : Spot) : KC :=
  KC.wave (p.primary c (p.shift n) (p.chair c n))

/-- Book a spot reading at a site. -/
def attend (c : p.S.Clause) (ξ η v : K) (z : K4) : Spot :=
  (![ξ, η], ![0, v], (p.pane c).port z)

def visit (c : p.S.Clause) (w : Air) :=
  p.attend c (w 2) (w 3) (w 1) (p.site c w)

/-- Both directions of transfer at a sitting. -/
def send (i : Role) (c : p.S.Clause) (n : Spot) (x : KM) :=
  (p.note c n)⁻¹ • dress i true (p.stagePlate c) (p.chair c n) x

def take (i : Role) (c : p.S.Clause) (n : Spot) (x : KM) :=
  p.note c n • dress i false (p.stagePlate c) (p.chair c n) x

@[simp] theorem note_ne (c n) : p.note c n ≠ 0 := KC.wave_ne_zero _

theorem note_eq (c n) :
    p.note c n =
      KC.wave ((p.S.phase c).value p.t.l (p.pane c) n.ξ (p.starPt n)) := rfl

theorem refrain_zero : p.refrain 0 0 := by
  unfold refrain; simp only [zero_mul]; exact Round.zero

theorem star_zero (n : Spot) (t : n.τ = 0) : p.starPt n = n.q := by
  funext i; fin_cases i <;> simp [starPt, starPoint, slide, t]

theorem star_attend (c ξ η v z) :
    p.starPt (p.attend c ξ η v z) = (p.pane c).port z :=
  star_zero _ _ rfl

variable {p}
variable {n m : Spot} {c : p.S.Clause} {T Z : K}

theorem Swing.symm (a : p.Swing n m T Z) : p.Swing m n (-T) (-Z) := by
  refine ⟨a.eq.symm, ?_, ?_⟩
  · rw [a.star]
    funext i; simp only [slide, Pi.add_apply]; fin_cases i <;> simp
  · simpa [refrain] using a.round.neg

theorem Swing.core (a : p.Swing n m T Z) : p.Core n.q ↔ p.Core m.q := by
  rw [← core_star, ← core_star (n := m), a.star]
  simp [Core, Porch, slide]

theorem Swing.deck (a : p.Swing n m T Z) (i v) :
    p.Swing (p.deck n i v) (p.deck m i v) T Z := by
  refine ⟨congrArg (· + i) a.eq, ?_, a.round⟩
  rw [deck_star, deck_star, a.star]; exact add_right_comm ..

theorem Sitting.atSite (s : p.Sitting c n) : p.t.At c n.ξ n.η (p.starPt n) :=
  here_ink.mp s.2

theorem Sitting.window (s : p.Sitting c n) : p.starPt n ∈ p.t.window (p.S.ray c) :=
  s.atSite.window

namespace OK

variable (h : p.OK)
include h

theorem chair_site (s : p.Sitting c n) : p.Site c n.ξ n.η (p.chair c n) :=
  h.at_site s.atSite (core_star.mpr s.1).1

theorem chair_port (s : p.Sitting c n) :
    (p.pane c).port (p.chair c n) = p.starPt n :=
  h.right c s.window

theorem label_eq (s : p.Sitting c n) :
    p.label c n = p.air c n.v n.ξ n.η (p.chair c n) := by
  rw [air, h.chair_port s]; rfl

theorem label_on (s : p.Sitting c n) : p.OnAir c (p.label c n) := by
  rw [h.label_eq s, h.onAir]
  exact h.chair_site s

variable {ξ η : K} {z : K4} {w : Air}

theorem sitting (l : p.Site c ξ η z) (v) : p.Sitting c (p.attend c ξ η v z) := by
  refine ⟨h.site_core l, ?_⟩
  rw [here_ink, star_attend]
  exact h.site_at l

theorem chair_attend (s : z ∈ Glass.patch) (c ξ η v) :
    p.chair c (p.attend c ξ η v z) = z := by
  rw [chair, star_attend]
  exact (h.geometry c).left s

theorem label_attend (l : p.Site c ξ η z) (v) :
    p.label c (p.attend c ξ η v z) = p.air c v ξ η z := by
  rw [h.label_eq (h.sitting l v), h.chair_attend l.1]; rfl

theorem sit_visit (l : p.OnAir c w) : p.Sitting c (p.visit c w) :=
  h.sitting (h.site_air l) _

theorem visit_label (l : p.OnAir c w) : p.label c (p.visit c w) = w :=
  (h.label_attend (h.site_air l) _).trans (h.air_site c l.1)

/-- Existence of a swing between prescribed readings. -/
theorem swing_label (s : p.Sitting c n) (t : p.Sitting c m)
    {v} (r : p.refrain T v)
    (l : p.label c m = p.label c n + ![T, v, 0, 0, 0, 0]) :
    ∃ Z, p.Swing n m T Z := by
  have x : p.chair c m 2 = p.chair c n 2 := (congrFun l 4).trans (add_zero _)
  have y : p.chair c m 3 = p.chair c n 3 := (congrFun l 5).trans (add_zero _)

  obtain ⟨u, z, e⟩ : ∃ u z, p.chair c m = slide u z (p.chair c n) := by
    refine ⟨p.chair c m 0-p.chair c n 0, p.chair c m 1-p.chair c n 1, ?_⟩
    funext i
    simp only [slide, Pi.add_apply]
    fin_cases i <;> simp [x, y]
  have a := congrArg (p.pane c).port e
  rw [(h.geometry c).slide_eq, h.chair_port s, h.chair_port t] at a
  have d : (p.pane c).stepT p.t.l u z = T :=
    add_left_cancel ((congrFun a 0).symm.trans (congrFun l 0))
  rw [d] at a
  refine ⟨_, ?_, a, ?_⟩
  · funext i; fin_cases i
    · exact (congrFun l 2).trans (add_zero _)
    · exact (congrFun l 3).trans (add_zero _)
  · rwa [show m.v = n.v + v from congrFun l 1, add_sub_cancel_left]

theorem swing_sit (s : p.Sitting c n) (d : p.Swing n m T Z) :
    p.Sitting c m := by
  refine ⟨d.core.mp s.1, h.ready.separation.shift (h.band (shelf_star.mpr s.1.shelf)) ?_ s.atSite⟩
  rw [d.star]
  unfold Spot.ξ Spot.η
  rw [d.eq]
  constructor
  · simp only [sub_self]; exact High.zero
  · simp only [sub_self]; exact High.zero
  simp [Theater.Glimpse, slide, High.zero]

theorem swing_chair (s : p.Sitting c n) (d : p.Swing n m T Z) :
    p.chair c m 2 = p.chair c n 2 ∧ p.chair c m 3 = p.chair c n 3 := by
  obtain ⟨u, z, e⟩ := (h.geometry c).lift T Z
  rw [chair, d.star, (h.geometry c).back_slide s.window e]
  simp [chair, slide]

theorem swing_air (s : p.Sitting c n) (d : p.Swing n m T Z) :
    p.label c m = p.label c n + ![T, m.v-n.v, 0, 0, 0, 0] := by
  funext i
  simp only [label, d.star, Spot.ξ, Spot.η, d.eq, slide, Pi.add_apply]
  fin_cases i <;> simp [(h.swing_chair s d).1, (h.swing_chair s d).2]

theorem swing_note (s : p.Sitting c n) (d : p.Swing n m T Z) :
    p.note c m = p.note c n * KC.phase (p.S.ax c * p.angleZ Z) := by
  obtain ⟨k, i, a⟩ := (h.carrier c).lattice
  rw [note_eq, note_eq, d.star, (h.geometry c).value_slide h.lamp a _ _ _ s.window,
    KC.wave_add]
  have b := d.round.fast.mul i

  rw [show m.ξ = n.ξ from congrFun d.eq 0, add_div, KC.wave_add]
  have e : IntK (p.t.y.time.inherited*k*(T*p.t.b.pocketUnit*p.t.b.red)/(2*K.pi)) := by
    convert b using 1; ring
  rw [e.wave_eq_one, one_mul]
  have z : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  rw [show KC.wave (_ / (2*K.pi)) = _ from
    congrArg KC.phase (mul_div_cancel₀ _ z)]

variable [Pane.Factory]

theorem take_send (s : p.Sitting c n) (i x) : p.take i c n (p.send i c n x) = x := by
  rw [take, send]
  change _ • wrap _ _ (_ • _) = _
  rw [wrap_smul, smul_smul, mul_inv_cancel₀ (note_ne p c n), one_smul]
  exact dress_inv i false (h.stage_law c) (h.chair_site s).1 x

theorem send_take (s : p.Sitting c n) (i x) : p.send i c n (p.take i c n x) = x := by
  rw [take, send]
  change _ • wrap _ _ (_ • _) = _
  rw [wrap_smul, smul_smul, inv_mul_cancel₀ (note_ne p c n), one_smul]
  exact dress_inv i true (h.stage_law c) (h.chair_site s).1 x

theorem send_injective (s : p.Sitting c n) (i) :
    Function.Injective (p.send i c n) := (Function.LeftInverse.injective (h.take_send s i))

theorem swing_jac (s : p.Sitting c n) (d : p.Swing n m T Z) :
    (p.stagePlate c).jac (p.chair c m) = (p.rotor Z).m * (p.stagePlate c).jac (p.chair c n) := by
  obtain ⟨x, y⟩ := h.swing_chair s d
  rw [h.jac_fiber (h.chair_site s).1 x y, rotation, h.chair_port s,
    h.chair_port (h.swing_sit s d), d.star, slide, Pi.add_apply, add_sub_cancel_left]; rfl

theorem swing_send (s : p.Sitting c n) (d : p.Swing n m T Z) (i x) :
    p.send i c m (p.travel (p.S.ax c) Z x) = p.send i c n x := by
  rw [send, travel, h.swing_note s d, send]
  unfold dress
  rw [wrap_smul, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ (KC.phase_ne_zero _), mul_one]
  have e := dress_rotate i (p.rotor Z) (az_det ..) (h.swing_jac s d) ((p.rotor Z).mat x)
  rw [Iso.unmat_mat] at e
  exact congrArg (_ • ·) e.symm

theorem swing_take (s : p.Sitting c n) (d : p.Swing n m T Z) (i x) :
    p.take i c m x = p.travel (p.S.ax c) Z (p.take i c n x) := by
  apply h.send_injective (h.swing_sit s d) i
  rw [h.swing_send s d, h.send_take s, h.send_take (h.swing_sit s d)]

end OK

/-! ### The axial reading -/

abbrev song (p : SetUp) (f : Braid) (n : Spot) (ζ : K) : KM :=
  f (Pict.key (p.shift n) ![n.τ, ζ, n.v]) (p.t.b.pocketChart n.q)

section
omit [Request] [Design] [Forecast]

def Tune (g : K → KM) : Prop := ∀ i j, Card.Regular (fun ζ => g ζ i j)

abbrev lineCoeff (g : K → KM) (j : K) : KM :=
  fourierCoeffZ (fun u => g (2*K.pi*u)) j

theorem lineCoeff_entry (g j i l) :
    lineCoeff g j i l = Card.coeff (fun ζ => g ζ i l) j :=
  coeff_entry _ _ i l

variable {g g' : K → KM}

theorem Tune.lifts (t : Tune g) : Lifts g := .matrix (fun i j => (t i j).lifts)

theorem Tune.turn (t : Tune g) (ζ) {z} (e : Turn z) :
    g (ζ+z) = g ζ := Matrix.ext fun i j => (t i j).turn ζ e

theorem Tune.shift (t : Tune g) (w) : Tune (fun ζ => g (ζ+w)) :=
  fun i j => regular_shift (t i j) _

theorem Tune.mat (t : Tune g) (R : Iso) : Tune (fun ζ => R.mat (g ζ)) :=
  fun i j => {
    turn := by intro ζ z e; dsimp only; rw [t.turn ζ e]
    lifts := (((LiftsOn.const R.mc).mul t.lifts).mul (.const R.mcᵀ)).entry _ _
  }

theorem coeff_mat (g j) (R : Iso) : lineCoeff (fun ζ => R.mat (g ζ)) j = R.mat (lineCoeff g j) :=
  (map_fourierCoeffZ (show KM →ₗ[KC] KM from
    ⟨⟨_, R.mat_add⟩, fun _ _ => R.mat_smul ..⟩) _ _).symm

variable [FourierTheory]

theorem Tune.coeff_shift (t : Tune g) (w) {j} (i : IntK j) :
    lineCoeff (fun ζ => g (ζ+w)) j = KC.phase (j*w) • lineCoeff g j := by
  ext a b : 1
  rw [Matrix.smul_apply, lineCoeff_entry, lineCoeff_entry]
  exact SetUp.coeff_shift (t a b) w i

theorem Tune.unique (t : Tune g) (t' : Tune g')
    (e : ∀ j, IntK j → lineCoeff g j = lineCoeff g' j) : g = g' := by
  funext ζ; apply Matrix.ext
  intro i j
  refine congrFun ((t i j).unique (t' i j) ?_) ζ
  intro j v
  rw [← lineCoeff_entry, ← lineCoeff_entry, e _ v]

end

theorem heard_iff [FourierTheory] {g g'} (t : Tune g) (t' : Tune g') (Z) :
    (∀ j, IntK j → lineCoeff g' j = p.travel j Z (lineCoeff g j)) ↔
    g' = fun ζ => (p.rotor Z).mat (g (ζ+p.angleZ Z)) := by
  refine ⟨fun h => t'.unique ((t.shift _).mat _) (fun j i => ?_), ?_⟩
  · rw [h _ i, coeff_mat, t.coeff_shift _ i, Iso.mat_smul]
  · rintro rfl j i
    rw [coeff_mat, t.coeff_shift _ i, Iso.mat_smul]

/-- Axial reading. -/
abbrev noteAt (p : SetUp) (f : Braid) (j : K) (n : Spot) :=
  orbit f n.τ n.v (p.shift n) j (p.t.b.pocketChart n.q)

theorem noteAt_eq (p : SetUp) (f j n) :
    p.noteAt f j n = lineCoeff (p.song f n) j :=
  orbit_mat ..

variable {f : Braid}

theorem AxHard.tune (t : p.AxHard f) (h : p.OK) (s : p.Shelf n.q) :
    Tune (p.song f n) :=
  fun i j => (t.uses i j).regular h s

theorem AxHard.note_also (t : p.AxHard f) (h : p.OK) (s : p.Shelf n.q)
    (e : p.Also n m) (j) : p.noteAt f j m = p.noteAt f j n :=
  Matrix.ext fun i j => (t.uses i j).color_also h s e _

namespace OK

variable (h : p.OK)
include h

theorem swing_key (d : p.Swing n m T Z) : CartInt (p.shift m - p.shift n) := by
  rw [shift, shift, d.eq, d.star, sub_sub_sub_cancel_left]
  simpa using (h.clock_refrain (p.starPt n) d.round Z).neg

theorem unitT_pos : 0 < p.unitT := mul_pos h.regular.red_pos h.regular.pocketUnit_pos

theorem swing_actual (d : p.Swing n m T Z) :
    ∃ D, m.q = slide D Z n.q ∧ p.timeT D + m.τ = p.timeT T + n.τ := by
  refine ⟨n.τ/p.unitT + T - m.τ/p.unitT, ?_, ?_⟩
  · have e := d.star
    unfold starPt starPoint slide at e
    unfold slide
    rw [← eq_sub_iff_add_eq] at e
    rw [e]; funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    fin_cases i <;> simp [unitT]
    abel
  · have := h.regular.red_pos
    have := h.regular.pocketUnit_pos
    unfold timeT unitT
    field_simp; ring

theorem swing_chart (s : n.q ∈ p.t.b.pocketBand) (d : p.Swing n m T Z) :
    ∃ a : Sky, p.t.b.pocketChart m.q = a.turn.pos (p.t.b.pocketChart n.q) ∧
      a 0 + m.τ = p.timeT T + n.τ ∧ a 1 = p.angleZ Z := by
  obtain ⟨D, l, e⟩ := h.swing_actual d
  exact ⟨![p.timeT D, p.angleZ Z, 0], by rw [l]; exact Geo.Spring.slide_chart h.regular s _ _, e, rfl⟩

end OK

omit [Request] [Design] [Forecast] in
theorem turn_mat (a : Sky) :
    a.turn.mat = (Iso.az 0 (a 1)).mat := rfl

theorem AxHard.note_swing [FourierTheory] (t : p.AxHard f) (h : p.OK)
    (s : p.Core n.q) (d : p.Swing n m T Z) {j} (i : IntK j) :
    p.noteAt f j m = p.travel j Z (p.noteAt f j n) := by
  rw [noteAt_eq, noteAt_eq]
  refine (heard_iff (p := p) (t.tune h s.shelf) (t.tune h (d.core.mp s).shelf) Z).mpr ?_ j i
  obtain ⟨a, l, x, y⟩ := h.swing_chart (h.shelf_pocket s.shelf) d
  let b : Sky := ![p.timeT T, 0, m.v-n.v]
  have beat : p.scene.beat b := OK.beat.mpr
    ⟨by change IntK (_*0/_); rw [mul_zero, zero_div]; exact .zero, d.round⟩
  funext ζ
  unfold song
  have e : still a + ![m.τ, ζ, m.v] = b + ![n.τ, ζ+p.angleZ Z, n.v] := by
    funext k; simp only [still, Pi.add_apply]
    fin_cases k <;> simp [b, x, y, add_comm]
  have w := t.period ![m.τ, ζ, m.v] (p.shift n) (h.swing_key d)
  rw [add_sub_cancel] at w
  unfold rotor
  rw [w, l, ← t.sync.beat beat (p.shift n) ![n.τ, ζ+p.angleZ Z, n.v], ← e, t.sync.turn,
    ← show a.turn.mat = (Iso.az 0 (p.angleZ Z)).mat from (by rw [turn_mat, y]),
    Iso.pull, Iso.mat_unmat]

/-! ### Code reading -/

theorem read_attend (h : p.OK) {z : K4} (s : z ∈ Glass.patch) (i f c v ξ η) :
    p.read i f c v ξ η z =
      p.send i c (p.attend c ξ η v z) (p.noteAt f (p.S.ax c) (p.attend c ξ η v z)) := by
  rw [read, send, note, h.chair_attend s, noteAt, shift, star_attend, boost_eq]; rfl

theorem code_visit (h : p.OK) {w} (l : p.OnAir c w) (i f) :
    p.code i f c w =
      p.send i c (p.visit c w) (p.noteAt f (p.S.ax c) (p.visit c w)) := by
  rw [code, ite_eq_left l, read_attend h (h.site_air l).1]; rfl

namespace AxHard

variable [Pane.Factory] [FourierTheory] (t : p.AxHard f) (h : p.OK) (i : Role)
include t h

theorem code_at (s : p.Sitting c n) :
    p.code i f c (p.label c n) = p.send i c n (p.noteAt f (p.S.ax c) n) := by
  have l := h.label_on s
  obtain ⟨_, d⟩ := h.swing_label s (h.sit_visit l) p.refrain_zero
    (by rw [h.visit_label l]; funext i; fin_cases i <;> simp)
  rw [code_visit h l, t.note_swing h s.1 d (h.carrier c).index, h.swing_send s d]

theorem code_site {ξ η z} (l : p.Site c ξ η z) (v) :
    p.code i f c (p.air c v ξ η z) = p.read i f c v ξ η z := by
  rw [← h.label_attend l, read_attend h l.1]
  exact t.code_at h i (h.sitting l v)

theorem code_refrain {T v} (r : p.refrain T v) (c w) :
    p.code i f c (w + ![T, v, 0, 0, 0, 0]) = p.code i f c w := by
  let u := w + ![T, v, 0, 0, 0, 0]
  have e : p.OnAir c u ↔ p.OnAir c w := by simp [OnAir, u, stub]; rfl
  change p.code i f c u = _
  by_cases l : p.OnAir c w
  · have l' := e.mpr l
    have s := h.sit_visit l
    obtain ⟨_, d⟩ := h.swing_label s (h.sit_visit l') r (by rw [h.visit_label l, h.visit_label l'])
    rw [code_visit h l, code_visit h l', t.note_swing h s.1 d (h.carrier c).index, h.swing_send s d]
  rw [code, code, ite_eq_right l, ite_eq_right (mt e.mp l)]

omit [Pane.Factory] [FourierTheory] h in
theorem read_old (c v ξ η z) {u} (e : IntK u) :
    p.read i f c v ξ (η+u) z = p.read i f c v ξ η z := by
  have k : p.localKey c ξ (η+u) z = p.localKey c ξ η z + ![0, u] := by
    funext j; simp only [localKey, Pi.add_apply, Pi.sub_apply]
    fin_cases j <;> simp; abel
  have a : CartInt (![0, u]) := ints.mpr (by intro j; fin_cases j; exact .zero; exact e)
  unfold read; dsimp only
  rw [k]
  unfold primary orbit
  simp only [Pi.add_apply, Matrix.cons_val_zero, add_zero, t.period _ _ a]

omit [Pane.Factory] [FourierTheory] h in
theorem code_old (g : p.S.atTx c = none) (w) {z} (e : IntK z) :
    p.code i f c (w + Pi.single 3 z) = p.code i f c w := by
  have b : p.OnAir c (w + Pi.single 3 z) ↔ p.OnAir c w := by
    simp [OnAir, stub]
    exact ⟨fun a => site_old a g _, fun a => site_old a g _⟩
  simp only [code, b]
  split
  · simp [site, t.read_old _ _ _ _ _ _ e]
  rfl

end AxHard

/-! ### Probe regularity both ways -/

namespace OK

variable (h : p.OK)
include h

theorem swing_cone (s : p.Sitting c n) (d : m ∈ p.cone n) : p.Sitting c m :=
  ⟨h.zone_core s.1 ((h.cone_eq s.1) ▸ d), h.here_move s.1.shelf s.2 d⟩

theorem cone_xs (s : p.Sitting c n) (d : m ∈ p.cone n) :
    High (width p.t.y) (Glass.xs (p.chair c m) - Glass.xs (p.chair c n)) :=
  h.go p.width_pos.le s.window (h.swing_cone s d).window
    (h.cone_shift s.1.shelf d).move

theorem fly (s : p.Sitting c n) : p.Fly c (p.chair c) (p.cone n) where
  hol := h.cone_back s.1.shelf s.2
  patch := fun _ d => (h.chair_site (h.swing_cone s d)).1
  small := by
    refine ⟨_, (h.chair_site s).1, fun m d => ⟨(h.cone_xs s d).mono p.width_pos.le, ?_⟩⟩
    rw [h.chair_port s, h.chair_port (h.swing_cone s d)]
    exact ((h.boxAt_star (h.bandFee_lo s.1.shelf) d).apply 1).mono (by xpay p.t.y.pos [])

theorem cone_label (s : p.Sitting c n) (d : m ∈ p.cone n) :
    p.label c m ∈ box p.humid (p.label c n) := by
  intro i; fin_cases i
  · exact h.boxAt_star_t d
  · exact d.2.1 1
  · exact d.1 0
  · exact d.1 1
  · exact (h.cone_xs s d).apply 0
  · exact (h.cone_xs s d).apply 1

theorem hol_label (s : p.Sitting c n) : Hol (p.label c) (p.cone n) := by
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact (p.hol_star _).apply 0
  · exact Hol.id.snd.fst.apply 1
  · exact Hol.id.fst.apply 0
  · exact Hol.id.fst.apply 1
  · exact (h.fly s).hol.apply 2
  · exact (h.fly s).hol.apply 3

variable {w : Air}

theorem hol_visit (l : p.OnAir c w) :
    Hol (p.visit c) (box p.humid w) := by
  have e : Hol stub (box p.humid w) := by
    refine hol_pi_iff.mpr (fun i => ?_)
    fin_cases i
    · exact Hol.const _
    · exact Hol.const _
    · exact Hol.id.apply 4
    · exact Hol.id.apply 5
  have f := (h.geometry c).hol.comp e fun _ d => (h.onAir_move l d).1
  refine Hol.pair (hol_pi_iff.mpr ?_) (Hol.pair (hol_pi_iff.mpr ?_) ?_)
  · intro i; fin_cases i
    · exact Hol.id.apply 2
    · exact Hol.id.apply 3
  · intro i; fin_cases i
    · exact Hol.const _
    · exact Hol.id.apply 1
  have g : Hol (fun x => Theater.slice (p.pane c) (x 0) 0 (x 4) (x 5))
      (box p.humid w) := by
    refine hol_pi_iff.mpr (fun i => ?_)
    fin_cases i
    · exact Hol.id.apply 0
    · exact Hol.const _
    · exact f.apply 2
    · exact f.apply 3
  exact g.congr fun _ d => (h.site_spec c (h.onAir_move l d).1).2.1.symm

theorem visit_cone (l : p.OnAir c w) :
    Set.MapsTo (p.visit c) (box p.humid w) (p.cone (p.visit c w)) := by
  rw [h.cone_eq (h.sit_visit l).1]
  intro x d
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact d 2
    · exact d 3
  · intro i; fin_cases i
    · exact show High _ (0-0 : K) by rw [sub_self]; exact High.zero
    · exact d 1
  have l' := h.onAir_move l d
  change (p.pane c).port (p.site c x) ∈ box _ ((p.pane c).port (p.site c w))
  rw [(h.site_spec c l'.1).2.1, (h.site_spec c l.1).2.1]
  have a := ((h.geometry c).go l.1 l'.1 p.width_pos.le).mpr
    (high_pi_iff.mpr (by intro i; fin_cases i; exact d 4; exact d 5))
  intro i; fin_cases i
  · exact d 0
  · exact show High _ (0-0 : K) by rw [sub_self]; exact High.zero
  · exact a.1.mono (le_of_eq (add_comm ..))
  · exact a.2.mono (le_of_eq (add_comm ..))

end OK

/-- Reading relation. -/
def Lists (p : SetUp) (i : Role) (A : p.Amp) (f : Braid) : Prop :=
  ∀ {c n}, p.Sitting c n →
    A c (p.label c n) = p.send i c n (p.noteAt f (p.S.ax c) n)

/-- Demodulated reading. -/
def bareRead (p : SetUp) (f : Braid) (c : p.S.Clause) (n) :=
  KC.wave (-p.sound (.ink c) n) • p.noteAt f (p.S.ax c) n

theorem bareRead_entry (p : SetUp) (f c n i j) :
    p.bareRead f c n i j = p.strip (entry f i j) (.ink c) n := rfl

theorem AxHard.hol_bare (t : p.AxHard f) (s : p.Sitting c n) :
    Hol (p.bareRead f c) (p.cone n) :=
  fun _ a b i j => (t.uses i j).hol s.1.shelf s.2 a b

variable {i : Role} {A : p.Amp}

theorem Lists.vent (l : p.Lists i A f) (s : p.Sitting c n) :
    p.vent A c (p.label c n) =
    dress i true (p.stagePlate c) (p.chair c n) (p.bareRead f c n) := by
  rw [SetUp.vent, l s, send, bareRead, sound_eq, note, KC.wave_neg, KC.wave_neg]
  rw [p.secondary_fiber (z := p.chair c n) (z' := stub (p.label c n)) c _ rfl rfl, smul_smul, KC.wave_add,
    mul_inv_rev]
  exact (wrap_smul ..).symm

variable [Pane.Factory] [ElemTheory]

theorem Lists.hol (l : p.Lists i A f) (h : p.OK) (g : p.Packed A)
    (s : p.Sitting c n) : Hol (p.bareRead f c) (p.cone n) := by
  refine (h.hol_dress i false (h.fly s) ((g.hol c _).comp
    (h.hol_label s) fun _ d => h.cone_label s d)).congr ?_
  intro x d
  dsimp only
  rw [l.vent (h.swing_cone s d)]
  exact dress_inv i false (h.stage_law c) ((h.fly s).patch d) _

variable [FourierTheory]

omit [ElemTheory] in
theorem AxHard.lists (t : p.AxHard f) (h : p.OK) (i) : p.Lists i (p.code i f) f :=
  fun s => t.code_at h i s

theorem AxHard.hol_vent (t : p.AxHard f) (h : p.OK) (i c w) :
    Hol (p.vent (p.code i f) c) (box p.humid w) := by
  by_cases a : p.OnAir c w
  · have s := h.sit_visit a
    have g : Hol (fun x => p.vent (p.code i f) c (p.label c x)) (p.cone _) :=
      (h.hol_dress i true (h.fly s) (t.hol_bare s)).congr fun _ d =>
        (Lists.vent (t.lists h i) (h.swing_cone s d)).symm
    exact (g.comp (h.hol_visit a) (h.visit_cone a)).congr fun _ d =>
      congrArg _ (h.visit_label (h.onAir_move a d))
  refine (Hol.const 0).congr fun x d => ?_
  have b : ¬ p.OnAir c x := fun b => a (h.onAir_move b (by rw [box_eq d]; exact mem_box_self))
  rw [vent, code, ite_eq_right b, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
