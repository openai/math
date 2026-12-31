module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame.Pen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Glasses and clock

F §§D1–2. Second half of the geometric construction.

* Inversion: `Salon.back`; family estimates using `Ringlet.Race`.
* Moving frame (`field`) and normalized velocities (`Salon.n`).
* Slip for calibrated clocks: `Salon.Ride.slip`.
* Clock construction: `exists_clear`.
* Assembly: `furnish` (`Prints` will be provided in the treatment of dilation series).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc T.Glide Glass
open scoped FastAdd Matrix

variable [Zoom]

/-!
# Inversion on the whole window

Use the leading depth/angle model for a first inverse (a triangular
polynomial) and correct by price contraction. Invert fibers at the
very end. Includes liftability in the family.
-/

section

abbrev Base := K × K
abbrev box := {x : Base | Price 0 x}

theorem box_disc {x} (hx : x ∈ box) : disc 0 x ⊆ box :=
  fun _ hy => add_back (mem_disc.mp hy).price hx

namespace Salon
variable (s : Salon) (t : K)

def gauge (p : V) : Base := (p 2 / D₅ t ^ 2, (p 3 - s.y) / D₅ t)

/-- Leading gauge coordinates. -/
def shadow (q : V) : Base := (s.α * q 2 - s.κ t * q 3 ^ 2, s.β t * q 3)

/-- Leading inverse, with zero fibers. -/
def mark (x : Base) : V :=
  let y := x.2 / s.β t
  ![0, 0, (x.1 + s.κ t * y ^ 2) / s.α, y]

abbrev reach (x : Base) : V := s.port t (s.mark t x)

def step (p : V) (x : Base) := s.gauge t p - (s.gauge t (s.reach t x) - x)

def seed (p : V) := fixedZ (s.step t p) (disc 0 (s.gauge t p))

/-- Fiber correction for target increment v. -/
def addend (v : V) : V :=
  let time := v 0 / s.base 0 0
  let z := (v 1 - s.base 1 0 * time) / (s.base 1 1 * t^10)
  fiber ((time + t^12 * z) / t^15) z

def back (p : V) :=
  let x := s.seed t p
  s.mark t x + s.addend t (p - s.reach t x)

theorem hol_gauge {U} : Hol (s.gauge t) U := by
  unfold gauge
  simp only [div_eq_mul_inv]
  exact .pair (.mul (.apply .id 2) (.const _)) (.mul (.sub (.apply .id 3) (.const _)) (.const _))

theorem hol_mark {U} : Hol (s.mark t) U := by
  unfold mark
  simp only [div_eq_mul_inv]
  have y := (Hol.id (U := U)).snd.mul (.const (s.β t)⁻¹)
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact Hol.const 0
  · exact Hol.const 0
  · exact (Hol.id.fst.add ((Hol.const (s.κ t)).mul (y.pow 2))).mul (.const s.α⁻¹)
  · exact y

theorem hol_addend {U} : Hol (s.addend t) U := by
  unfold addend
  simp only [div_eq_mul_inv]
  have v := Hol.id (U := U)
  have a := (v.apply 0).mul (.const (s.base 0 0)⁻¹)
  have z := ((v.apply 1).sub ((Hol.const (s.base 1 0)).mul a)).mul (.const (s.base 1 1*t^10)⁻¹)
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact (a.add ((Hol.const (t^12)).mul z)).mul (.const (t^15)⁻¹)
  · exact z
  · exact Hol.const 0
  · exact Hol.const 0

theorem step_eq (p x) : s.step t p x = x ↔ s.gauge t p = s.gauge t (s.reach t x) := by
  rw [step, ← sub_add, add_eq_right, sub_eq_zero]

namespace Ride

variable {s t} {d : ℝ} (h : s.Ride t d)
include h

theorem gauge_in : Set.MapsTo (s.gauge t) (window d s.y) box :=
  fun _ hp => ⟨(hp.1.div (h.exact_D.pow 2).low).mono (by push_cast; rarith),
    (hp.2.div h.exact_D.low).mono (by rarith)⟩

theorem shadow_mark (x : Base) : s.shadow t (s.mark t x) = x := by
  simp [shadow, mark, mul_div_cancel₀ _ h.exact_α.ne_zero, mul_div_cancel₀ _ h.exact_β.ne_zero]

theorem mark_shadow (q : V) : slide (q 0) (q 1) (s.mark t (s.shadow t q)) = q := by
  have b := mul_div_cancel_left₀ (q 3) h.exact_β.ne_zero
  have a := mul_div_cancel_left₀ (q 2) h.exact_α.ne_zero
  simp only [shadow, mark, b, sub_add_cancel, a]
  ext i; fin_cases i <;> simp [slide]

variable [ArcTheory]

theorem mark_in : Set.MapsTo (s.mark t) box patch := by
  intro x hx
  have b : Price 0 (x.2 / s.β t) := (hx.2.div h.exact_β.low).mono (by rarith)
  have c := hx.1.add ((h.price_κ.mul (b.pow 2)).mono (by rarith))
  exact ⟨(c.div h.exact_α.low).mono (by rarith), b⟩

theorem hol_reach : Hol (s.reach t) box := h.hol.comp (s.hol_mark t) h.mark_in

variable {p q : V}

theorem discrepancy (hq : q ∈ patch) :
    Price (9*d/10) (s.gauge t (s.port t q) - s.shadow t q) :=
  ⟨h.depth hq, h.angle hq⟩

theorem basin (hp : p ∈ window d s.y) :
    BasinZ (s.step t p) (disc 0 (s.gauge t p)) := by
  have hd := box_disc (h.gauge_in hp)
  refine BasinZ.of_hol ?_ ?_ (show 0 < 9*d/10 by rarith [h.pos])
  · exact .sub (.const _) (.sub ((s.hol_gauge t).comp (h.hol_reach.mono hd)
      (Set.mapsTo_univ _ _)) .id)
  · intro x hx
    rw [step, sub_right_comm, sub_self, zero_sub]
    have a := h.discrepancy (h.mark_in (hd hx))
    rw [h.shadow_mark] at a
    exact a.neg

theorem seed_in : Set.MapsTo (s.seed t) (window d s.y) box :=
  fun _ hp => box_disc (h.gauge_in hp) (h.basin hp).mem

theorem hol_seed : Hol (s.seed t) (window d s.y) :=
  hol_fixedZ (fun _ hp => h.basin hp) ⟨_, s.hol_gauge t, fun _ _ => mem_disc_self⟩
    (.sub ((s.hol_gauge t).comp (.fst .id) (Set.mapsTo_univ _ _))
      (.sub ((s.hol_gauge t).comp (h.hol_reach.comp (.snd .id)
        (fun _ hx => box_disc (h.gauge_in hx.1) hx.2)) (Set.mapsTo_univ _ _)) (.snd .id)))

theorem hol_back : Hol (s.back t) (window d s.y) :=
  .add ((s.hol_mark t).comp h.hol_seed h.seed_in)
    ((s.hol_addend t).comp (.sub .id (h.hol_reach.comp h.hol_seed h.seed_in)) (Set.mapsTo_univ _ _))

theorem back_in : Set.MapsTo (s.back t) (window d s.y) patch := by
  intro p hp
  have a := h.mark_in (h.seed_in hp)
  exact ⟨a.1.add .zero, a.2.add .zero⟩

theorem addend_jog (u z) : s.addend t (s.jog t u z) = fiber u z := by
  have hz := mul_ne_zero (h.exact_diag 1).ne_zero (pow_ne_zero 10 h.exact.ne_zero)
  rw [addend, h.jog_eq]
  simp [fiber, mul_div_cancel_left₀ _ (h.exact_diag 0).ne_zero, mul_div_cancel_left₀ _ hz,
    mul_div_cancel_left₀ _ (pow_ne_zero 15 h.exact.ne_zero)]

theorem add_addend {p} (e : s.gauge t p = s.gauge t (s.port t q)) :
    s.port t (q + s.addend t (p - s.port t q)) = p := by
  have x : p 2 = s.port t q 2 :=
    (div_left_inj' (pow_ne_zero 2 h.exact_D.ne_zero)).mp (congrArg Prod.fst e)
  have y : p 3 = s.port t q 3 :=
    sub_left_inj.mp ((div_left_inj' h.exact_D.ne_zero).mp (congrArg Prod.snd e))
  unfold addend
  change s.port t (slide _ _ q) = p
  rw [port_slide, h.jog_eq, mul_div_cancel₀ _ (pow_ne_zero 15 h.exact.ne_zero),
    add_sub_cancel_right, mul_div_cancel₀ _ (h.exact_diag 0).ne_zero,
    mul_div_cancel₀ _ (mul_ne_zero (h.exact_diag 1).ne_zero (pow_ne_zero 10 h.exact.ne_zero)),
    add_sub_cancel]
  ext i; fin_cases i <;> simp [fiber, x, y]

theorem right : Set.LeftInvOn (s.port t) (s.back t) (window d s.y) :=
  fun _ hp => h.add_addend ((s.step_eq ..).mp (h.basin hp).fixed)

theorem left : Set.LeftInvOn (s.back t) (s.port t) patch := by
  intro q hq
  have e : s.port t q = s.reach t (s.shadow t q) + s.jog t (q 0) (q 1) := by
    nth_rw 1 [← h.mark_shadow q, port_slide]
  have fixed : s.seed t (s.port t q) = s.shadow t q := by
    apply (h.basin (h.into_window hq)).eq
    · exact (h.discrepancy hq).sub_symm.high (by rarith [h.pos])
    rw [step_eq, e, h.jog_eq]
    simp [fiber, gauge]
  simp only [back, fixed]
  rw [e, add_sub_cancel_left, h.addend_jog]
  exact h.mark_shadow q

end Ride
end Salon

/-! ## Reading the family -/

namespace Ringlet

def buds (r : Ringlet) (d : ℝ) :=
  {a : K × V | a.1 ∈ r.eyes ∧ a.2 ∈ window d a.1}

private theorem lifts_pair {g : K → Mat} {v w : K → V} {U} (hg : LiftsOn g U)
    (hv : LiftsOn v U) (hw : LiftsOn w U) :
    LiftsOn (fun y => pair (g y) (v y) (w y)) U :=
  LiftsOn.sum (s := Finset.univ) fun i _ => (hv.apply i).mul ((hg.mulVec hw).apply i)

structure Race (r : Ringlet) (t : K) (d : ℝ) : Prop
    extends r.OK, Speed r.w t d

namespace Race

variable {r : Ringlet} {t : K} {d : ℝ} (h : r.Race t d)
include h

theorem ride (y) (hy : y ∈ r.eyes) : (r.s y).Ride t d := ⟨h.at_eye y hy, h.toSpeed⟩

variable [TransferTheory] [FilterTheory]

theorem β : LiftsOn (fun y => (r.s y).β t) r.eyes := (h.lifts_E.entry 3 3).mul (.const _)

variable [ArcTheory]

theorem diff {v} (hv : LiftsOn v r.eyes) :
    LiftsOn (fun y => difZ (r.s y).g 0 (v y)) r.eyes :=
  LiftsOn.difZ_family (r := 5*r.w) h.lifts_g (fun _ hy => (h.at_eye _ hy).hol_g) (.const _) hv

theorem cross : LiftsOn (fun y => (r.s y).cross t) r.eyes :=
  (lifts_pair (h.diff (.const _)) (.const _) (.const _)).div (.const _) (fun _ _ => two_ne_zero)

theorem acc : LiftsOn (fun y => (r.s y).acc t) r.eyes := by
  have hi : LiftsOn (fun y => ((r.s y).g 0)⁻¹) r.eyes :=
    (LiftsOn.const η⁻¹).congr fun y hy => by rw [(h.at_eye y hy).std]
  refine .smul (.const _) (hi.mulVec (((h.diff (.const _)).mulVec (.const _)).sub ?_))
  exact LiftsOn.pi fun i => (lifts_pair (h.diff (.const _)) (.const _) (.const _)).div
    (.const _) (fun _ _ => two_ne_zero)

theorem cube : LiftsOn (fun y => (r.s y).cube t) r.eyes := by
  have b : LiftsOn (fun y => half (r.s y).g (ray t)) r.eyes :=
    .smul (.const _) (LiftsOn.iterZ_family (r := 5*r.w) (n := 2)
      (f := fun y => (r.s y).g) (a := fun _ => 0) (v := fun _ _ => ray t)
      h.lifts_g (fun _ hy => (h.at_eye _ hy).hol_g) (.const _) (.const _))
  have v := LiftsOn.const (U := r.eyes) (ray t)
  have f := lifts_pair ((h.diff h.acc).add b) v v
  have g := (lifts_pair (h.diff v) v h.acc).add (lifts_pair (h.diff v) h.acc v)
  exact ((f.add (.mul (.const 2) g)).add
    (.mul (.const 4) (lifts_pair (.const η) h.acc h.acc))).div (.const 6) (fun _ _ => by norm_num)

theorem κ : LiftsOn (fun y => (r.s y).κ t) r.eyes := by
  have b : LiftsOn (fun y => half (r.s y).P (ray t)) r.eyes :=
    .smul (.const _) (LiftsOn.iterZ_family (r := 5*r.w) (n := 2)
      (f := fun y => (r.s y).P) (a := fun _ => 0) (v := fun _ _ => ray t)
      h.coord (fun _ hy => (h.at_eye _ hy).hol_P) (.const _) (.const _))
  have a := LiftsOn.difZ_family (r := 5*r.w) (f := fun y => (r.s y).P) (a := fun _ => 0)
    h.coord (fun _ hy => (h.at_eye _ hy).hol_P) (.const _) h.acc
  exact ((a.add b).apply 2).neg

theorem port : LiftsOn (fun a => (r.s a.1).port t a.2) (r.eyes ×ˢ patch) := by
  have y := (LiftsOn.id (U := r.eyes ×ˢ patch)).fst
  have hy : Set.MapsTo Prod.fst (r.eyes ×ˢ patch) r.eyes := fun _ ha => ha.1
  have q := (LiftsOn.id (U := r.eyes ×ˢ patch)).snd
  have x := q.apply 2
  have z := q.apply 3
  have w₂ := ((z.pow 2).smul (h.acc.comp y hy)).add (x.smul (.const (e 2)))
  have w₃ := (((z.mul x).mul (h.cross.comp y hy)).add
    ((z.pow 3).mul (h.cube.comp y hy))).smul (.const (e 0))
  have p : LiftsOn (fun a => (r.s a.1).path t a.2) (r.eyes ×ˢ patch) :=
    .smul (.const _) (.add (z.smul (.const _))
      (.smul (.const _) (w₂.add (.smul (.const _) w₃))))
  have a := h.coord.comp (y.pair p) (fun _ ha => ⟨ha.1, (h.ride _ ha.1).path_in ha.2⟩)
  have m := h.lifts_E.comp y hy
  exact a.add (.add (.smul (.mul (.const _) (q.apply 0)) (m.mulVec (.const _)))
    (.smul (.mul (.const _) (q.apply 1)) (m.mulVec (.const _))))

theorem mark : LiftsOn (fun a => (r.s a.1).mark t a.2) (r.eyes ×ˢ box) := by
  have y := (LiftsOn.id (U := r.eyes ×ˢ box)).fst
  have hy : Set.MapsTo Prod.fst (r.eyes ×ˢ box) r.eyes := fun _ ha => ha.1
  have x := (LiftsOn.id (U := r.eyes ×ˢ box)).snd
  have z := x.snd.div (h.β.comp y hy) (fun _ ha => (h.ride _ ha.1).exact_β.ne_zero)
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact (x.fst.add ((h.κ.comp y hy).mul (z.pow 2))).div
      ((h.lifts_E.entry 2 2).comp y hy) (fun _ ha => (h.ride _ ha.1).exact_α.ne_zero)
  · exact z

theorem reach : LiftsOn (fun a => (r.s a.1).reach t a.2) (r.eyes ×ˢ box) :=
  h.port.comp (.pair (.fst .id) h.mark) (fun _ ha => ⟨ha.1, (h.ride _ ha.1).mark_in ha.2⟩)

omit [TransferTheory] [FilterTheory] [ArcTheory] in
theorem gauge {U : Set (K × V)} : LiftsOn (fun a => (r.s a.1).gauge t a.2) U :=
  .pair (.div (.apply (.snd .id) 2) (.const _) (fun _ _ => pow_ne_zero _ h.exact_D.ne_zero))
    (.div (.sub (.apply (.snd .id) 3) (.fst .id)) (.const _) (fun _ _ => h.exact_D.ne_zero))

omit [ArcTheory] in
theorem addend {v} (hv : LiftsOn v (r.buds d)) :
    LiftsOn (fun a => (r.s a.1).addend t (v a)) (r.buds d) := by
  have y := (LiftsOn.id (U := r.buds d)).fst
  have m := h.lifts_E.comp y (fun _ ha => ha.1)
  have time := (hv.apply 0).div (m.entry 0 0) (fun _ ha => ((h.at_eye _ ha.1).exact_diag 0).ne_zero)
  have z := ((hv.apply 1).sub ((m.entry 1 0).mul time)).div ((m.entry 1 1).mul (.const (t^10)))
    (fun _ ha => mul_ne_zero ((h.at_eye _ ha.1).exact_diag 1).ne_zero
      (pow_ne_zero _ h.exact.ne_zero))
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact (time.add (.mul (.const (t^12)) z)).div (.const (t^15))
      (fun _ _ => pow_ne_zero _ h.exact.ne_zero)
  · exact z
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0

variable [GenericTheory]

theorem seed : LiftsOn (fun a => (r.s a.1).seed t a.2) (r.buds d) := by
  refine BasinZ.lifts_fixedZ (fun _ ha => (h.ride _ ha.1).basin ha.2) h.gauge ?_
  refine .sub (h.gauge.comp (.fst .id) (Set.mapsTo_univ _ _)) (.sub ?_ (.snd .id))
  exact h.gauge.comp (.pair (.fst (.fst .id))
    (h.reach.comp (.pair (.fst (.fst .id)) (.snd .id))
      (fun _ ha => ⟨ha.1.1, box_disc ((h.ride _ ha.1.1).gauge_in ha.1.2) ha.2⟩)))
    (Set.mapsTo_univ _ _)

theorem back : LiftsOn (fun a => (r.s a.1).back t a.2) (r.buds d) := by
  have y := (LiftsOn.id (U := r.buds d)).fst
  have sx : Set.MapsTo (fun a => (a.1, (r.s a.1).seed t a.2)) (r.buds d) (r.eyes ×ˢ box) :=
    fun _ ha => ⟨ha.1, (h.ride _ ha.1).seed_in ha.2⟩
  have v := LiftsOn.id.snd.sub (h.reach.comp (y.pair h.seed) sx)
  exact (h.mark.comp (y.pair h.seed) sx).add (h.addend v)

end Race
end Ringlet

end

/-!
# Moving frame

We use `Geo.Meridian.ortho` as the triangular orthonormal frame.
We compare it with the TC basis. The comparison at the eye is
exact up to change of units.
-/

section

open Geo.Meridian (ortho mink Close)
open Geo (OrthoTheory)
open Lamp (Triad)

theorem η_mink : (mink : Mat) = η := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Uniqueness via the triangular flag. -/
def UniqueFrame : Prop :=
  ∀ {g F : Mat}, Close g → Triad g F → F = ortho g

theorem reversal_sq : reversal * reversal = 1 := by
  rw [reversal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem reversal_η : reversal * η * reversal = η := by
  have h : reversal * η = η * reversal := by
    rw [reversal, η, keta, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  rw [h, mul_assoc, reversal_sq, mul_one]

theorem mimic (F : Mat) (i j) :
    (reversal * F * reversal) i j =
      ![-1,-1,1,-1] i * F i j * ![-1,-1,1,-1] j := by
  rw [reversal, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem mimic_diag (F : Mat) (i) : (reversal * F * reversal) i i = F i i := by
  rw [mimic]; fin_cases i <;> simp

theorem triad_flip {g F : Mat} (h : Triad g F) :
    Triad (reversal * g * reversal) (reversal * F * reversal) := by
  have zero : ∀ {i j}, F i j = 0 → (reversal * F * reversal) i j = 0 :=
    fun e => by rw [mimic, e, mul_zero, zero_mul]
  refine ⟨?_, zero h.axial, ⟨zero h.fiber₀.1, zero h.fiber₀.2⟩,
    ⟨zero h.fiber₁.1, zero h.fiber₁.2⟩, zero h.tangent,
    fun i => by rw [mimic_diag]; exact h.positive i⟩
  have sq (m : Mat) : reversal * (reversal * m) = m := by rw [← mul_assoc, reversal_sq, one_mul]
  change _ = η
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    show reversalᵀ = reversal from (Matrix.isSymm_diagonal _).eq, ← reversal_η, ← show _ = η from h.gram]
  simp only [mul_assoc, sq]

def field (b : Ann K) (p : V) := ortho (b.gPocket p)

namespace field

variable {b : Ann K} {w : ℝ} (h : b.Regular w) {p : V}
include h

theorem close (hp : p ∈ strip w) : Close (b.gPocket p) := by
  refine ⟨(h.pocket_symm (band h hp)).eq, fun i j => ?_⟩
  rw [η_mink]
  exact (h.close (band h hp) i j).trans (by norm_num)

theorem unique (hu : UniqueFrame) (hp : p ∈ strip w) {F} (hf : Triad (b.gPocket p) F) :
    F = field b p := hu (close h hp) hf

theorem slide_eq [PocketTheory] (hp : p ∈ strip w) (t z) : field b (slide t z p) = field b p :=
  congrArg ortho (h.pocket_slide (band h hp) t z)

theorem deck [PocketTheory] (hp : p ∈ strip w) {a} (ha : Turn a) :
    field b (p + Pi.single 3 (b.a*a)) = field b p :=
  congrArg ortho (h.pocket_deck (band h hp) ha)

variable [OrthoTheory]

theorem diag (hp : p ∈ strip w) (i) : |field b p i i - 1| ≤ 0.01 := by
  simpa only [field, Matrix.one_apply_eq] using (OrthoTheory.isOrtho (close h hp)).bound i i

theorem exact_diag (hp : p ∈ strip w) (i) : ExactPrice 0 (field b p i i) :=
  exact_of_small ((diag h hp i).trans (by norm_num))

theorem price (hp : p ∈ strip w) : Price 0 (field b p) :=
  price_matrix_close (B := 1) .one fun i j =>
    ((OrthoTheory.isOrtho (close h hp)).bound i j).trans (by norm_num)

theorem triad (hp : p ∈ strip w) : Triad (b.gPocket p) (field b p) := by
  have o := OrthoTheory.isOrtho (close h hp)
  refine ⟨o.basis.trans η_mink, o.ez 0 (by decide), ⟨o.et_x, o.et_y⟩,
    ⟨o.ez 2 (by decide), o.ez 3 (by decide)⟩, o.ey, fun i => ?_⟩
  linarith [(abs_le.mp (diag h hp i)).1]

theorem flip_eq [PocketTheory] (hu : UniqueFrame) (hp : p ∈ strip w) :
    field b (T.Glide.flip p) = reversal * field b p * reversal := by
  symm
  apply unique h hu (show T.Glide.flip p ∈ strip w from hp)
  rw [h.pocket_flip_metric (band h hp)]
  exact triad_flip (triad h hp)

theorem lifts : LiftsOn (field b) (strip w) := by
  obtain ⟨r,hr⟩ := h.pocket_reg.lifts
  exact ⟨fun x => ortho (r x), fun _ hp _ hx =>
    OrthoTheory.reads (hr (band h hp) hx) (close h hp)⟩

theorem hol (hp : p ∈ strip w) : Hol (field b) (disc (2*w) p) :=
  let g := (h.pocket_reg.hol _ (band h hp)).mono (disc_anti (by rarith [h.width]))
  fun _ ha hm => OrthoTheory.arc (g ha hm) (fun _ ht => close h (strip_disc hp (hm ht)))

theorem shift [ArcTheory] (hp : p ∈ strip w) {z} (hz : z ∈ disc (2*w) p)
    {r : ℝ} (he : Price r (z-p)) :
    Price (r-2*w) (field b z - field b p) :=
  ((hol h hp).price_sub_disc (fun _ hz => price h (strip_disc hp hz))
    hz mem_disc_self he).mono (by rarith)

end field

namespace Salon

theorem OK.center [ArcTheory] {s : Salon} (h : s.OK) (hu : UniqueFrame) :
    s.base = s.u • field s.b s.o := by
  have pu : 0 < s.u := by
    unfold u; linarith [(abs_le.mp h.fair.ratio).1]
  have zero : ∀ {i j}, s.base i j = 0 → (s.u⁻¹ • s.base) i j = 0 :=
    fun e => by rw [Matrix.smul_apply, e, smul_zero]
  have hd : Triad (s.b.gPocket s.o) (s.u⁻¹ • s.base) := by
    refine ⟨?_, zero (congrFun h.col₁ 0),
      ⟨zero (congrFun h.col₀ 2), zero (congrFun h.col₀ 3)⟩,
      ⟨zero (congrFun h.col₁ 2), zero (congrFun h.col₁ 3)⟩, zero h.fair.tangent, fun i => ?_⟩
    · rw [Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h.gram,
        smul_smul, ← pow_two, inv_pow, inv_smul_smul₀ (pow_ne_zero _ pu.ne')]
    · exact mul_pos (inv_pos.mpr pu) (by linarith [(abs_le.mp (h.E_diag i)).1])
  rw [← field.unique h.reg hu (strip_center s.y) hd, smul_inv_smul₀ pu.ne']

namespace Ride

variable [ArcTheory] {s : Salon} {t : K} {d : ℝ} (h : s.Ride t d) {q : V}
include h

theorem port_strip (hq : q ∈ patch) : s.port t q ∈ strip s.w :=
  h.window_strip (h.into_window hq)

theorem across [OrthoTheory] [PocketTheory] (hu : UniqueFrame) (hq : q ∈ patch) :
    Price (99*d/100) (s.base - s.u • field s.b (s.port t q)) := by
  rw [h.center hu, show field s.b (s.port t q) = field s.b (s.P (s.path t q)) from
    congrArg ortho (h.gp hq), ← smul_sub]
  have pe := (h.expansion hq).err1 h.bound20 h.exact_D.price
  have f := field.shift h.reg (strip_center s.y) (h.into (h.path_in hq)) pe
  exact (h.exact_u.price.smul f.sub_symm).mono (by rarith [h.fast, h.w0])

end Ride
end Salon

end

/-!
# Velocity conversion

Divide columns of the port Jacobian by their natural scales and
measure in the unit u times the moving frame. The result n is close
to the matrix [time, screen, depth, ray]. We also record the expression
of the Penrose metric as their Gram (up to two scale factors).

-/

section

/-! ## Unit matrices and perturbations -/

structure Tight (A : Mat) : Prop where
  price : Price 0 A
  det : ExactPrice 0 A.det

namespace Tight
variable {A B : Mat}

theorem left (h : Tight A) : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ h.det.ne_zero.isUnit
theorem right (h : Tight A) : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ h.det.ne_zero.isUnit

theorem price_inv (h : Tight A) : Price 0 A⁻¹ :=
  (h.price.matrix_invZ h.det.low).mono (by rarith)

theorem of_left (ha : Price 0 A) (hb : Price 0 B) (he : B * A = 1) : Tight A := by
  have e : B.det * A.det = 1 := by rw [← Matrix.det_mul, he, Matrix.det_one]
  have eb := left_ne_zero_of_mul_eq_one e
  refine ⟨ha, ha.detZ.mono (by rarith), ?_⟩
  rw [← inv_eq_of_mul_eq_one_right e]
  exact (hb.detZ.inv eb).mono (by rarith)

theorem perturb [ArcTheory] (h : Tight A) (e : High 0 (B - A)) : Tight B := by
  refine ⟨add_back e.price h.price, ?_⟩
  have hd := (Hol.id (U := disc 0 A)).detZ.high_sub_disc
    (fun _ hx => (add_back (mem_disc.mp hx).price h.price).detZ) e mem_disc_self e
  rw [← add_sub_cancel A.det B.det]
  exact h.det.add (hd.mono (by rarith))

end Tight

theorem col_mul (A B : Mat) (i) : (A * B).col i = A *ᵥ B.col i := rfl

theorem col_sub (A B : Mat) (i) : (A-B).col i = A.col i - B.col i := rfl

def columns (f : I → V) : Mat := Matrix.of fun i j => f j i

theorem price_cols {r : ℝ} {M : Mat} : Price r M ↔ ∀ i, Price r (M.col i) :=
  ⟨fun h i => price_pi_iff.mpr fun j => h.entry j i,
   fun h => price_matrix_iff.mpr fun i j => (h j).apply i⟩

/-! ## Model matrix of normalized columns -/

def model (t : K) := columns ![e 0, screen t, e 2, ray t]

theorem model_det (t : K) : (model t).det = yaw t := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_four]
    change 1 * 1 * 1 * yaw t = _
    simp
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact (not_lt.mpr (by decide) h).elim

def unroll (t : K) (v : V) : V :=
  ![v 0 + pitch t * v 1 - yaw t * v 3, v 1 + pitch t * v 3 / yaw t,
    v 2, v 3 / yaw t]

namespace Speed
variable {t : K} {w d : ℝ} (h : Speed w t d)
include h

theorem tight : Tight (model t) := by
  refine ⟨price_cols.mpr fun i => ?_, by rw [model_det]; exact h.exact_yaw⟩
  fin_cases i
  · exact price_e _
  · exact h.price_screen
  · exact price_e _
  · exact h.price_ray

theorem roll (v) : model t *ᵥ unroll t v = v := by
  have hy := h.exact_yaw.ne_zero
  ext i; fin_cases i <;>
    simp [model, columns, e, screen, fiber, ray, unroll, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four] <;> field_simp
  · linear_combination -(v 3) * h.square_yaw
  · ring

end Speed

namespace Salon

variable (s : Salon) (t : K) (q : V)

abbrev F := field s.b (s.port t q)
abbrev rider := s.u • s.F t q
def actual := s.J (s.path t q) * columns (s.Y t q (D₅ t))

/-- Normalized columns in the scaled moving frame. -/
def n := (s.rider t q)⁻¹ * s.actual t q

/-- Column sizes. -/
def weight : I → K := fun i => D₅ t ^ 2 * factor (D₅ t) i

namespace Ride

variable [ArcTheory] {s t q} {d : ℝ} (h : s.Ride t d)
include h

omit [ArcTheory] in
theorem weight_eq : weight t = ![D₅ t ^ 3, D₅ t ^ 2, D₅ t ^ 2, D₅ t] := by
  ext i; fin_cases i
  · exact (pow_succ _ 2).symm
  · exact mul_one _
  · exact mul_one _
  · change D₅ t ^ 2 * (D₅ t)⁻¹ = D₅ t
    rw [pow_two, mul_assoc, mul_inv_cancel₀ h.exact_D.ne_zero, mul_one]

theorem col (hq : q ∈ patch) (i) :
    (s.jacP t q).col i = weight t i • (s.actual t q).col i :=
  h.column hq i

theorem actual_estimate (hq : q ∈ patch) :
    Price (99*d/100) (s.actual t q - s.base * model t) := by
  have w := h.price_W le_rfl (by rarith [h.fast, h.w0]) hq.1 hq.2
  have j := h.hol_J.price_sub_disc h.price_J (h.path_in hq) mem_disc_self
    (by rw [sub_zero]; exact w)
  have y : Price (d - 20*s.w) (columns (s.Y t q (D₅ t)) - model t) := price_cols.mpr fun i =>
    let ⟨_,_,hi⟩ := h.Y_trey hq i
    hi.err1 h.bound20 h.exact_D.price
  rw [actual, ← sub_add_sub_cancel _ (s.J (s.path t q) * model t), ← mul_sub, ← sub_mul]
  exact .add (((h.price_J _ (h.path_in hq)).matMul y).mono (by rarith [h.fast, h.w0]))
    ((j.matMul h.tight.price).mono (by rarith [h.fast, h.w0]))

theorem col₂ (hq : q ∈ patch) :
    Price (99*d/100) ((D₅ t ^ 2)⁻¹ • (s.jacP t q).col 2 - s.base.col 2) := by
  rw [h.col hq, show weight t 2 = D₅ t ^ 2 by rw [h.weight_eq]; rfl,
    inv_smul_smul₀ (pow_ne_zero _ h.exact_D.ne_zero), ← Matrix.mulVec_single_one s.base]
  exact price_cols.mp (h.actual_estimate hq) 2

theorem col₃ (hq : q ∈ patch) :
    Price (99*d/100) ((D₅ t)⁻¹ • (s.jacP t q).col 3 - s.base *ᵥ ray t) := by
  rw [h.col hq, show weight t 3 = D₅ t by rw [h.weight_eq]; rfl,
    inv_smul_smul₀ h.exact_D.ne_zero]
  exact price_cols.mp (h.actual_estimate hq) 3

variable [Geo.OrthoTheory]

theorem triad (hq : q ∈ patch) : Lamp.Triad (s.b.gPocket (s.port t q)) (s.F t q) :=
  field.triad h.reg (h.port_strip hq)

theorem diag (hq : q ∈ patch) (i) : ExactPrice 0 (s.F t q i i) :=
  field.exact_diag h.reg (h.port_strip hq) i

theorem tight_rider (hq : q ∈ patch) : Tight (s.rider t q) := by
  have pf : Price 0 (s.F t q) := field.price h.reg (h.port_strip hq)
  have pg := pocket_price h.reg (band h.reg (h.port_strip hq))
  refine Tight.of_left ((h.exact_u.price.smul pf).mono (by rarith))
    ((h.exact_u.inv.price.smul
      (price_keta.matMul (pf.transposeZ.matMul pg))).mono (by rarith)) ?_
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h.exact_u.ne_zero, mul_assoc,
    (h.triad hq).gram, keta_square]

theorem rider_n (hq : q ∈ patch) : s.rider t q * s.n t q = s.actual t q := by
  rw [n, ← mul_assoc, (h.tight_rider hq).right, one_mul]

theorem n_col (hq : q ∈ patch) (i) :
    (s.jacP t q).col i = (weight t i * s.u) • (s.F t q *ᵥ (s.n t q).col i) := by
  rw [h.col hq, ← h.rider_n hq, col_mul, rider, Matrix.smul_mulVec, smul_smul]

theorem jac_eq (hq : q ∈ patch) :
    s.jacP t q = s.rider t q * s.n t q * Matrix.diagonal (weight t) := by
  rw [h.rider_n hq]
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (h.col hq j) i

variable [PocketTheory]

theorem paper_n (hq : q ∈ patch) (i j) :
    s.paper t q i j =
      (factor (D₅ t) i * factor (D₅ t) j) * pair η ((s.n t q).col i) ((s.n t q).col j) := by
  rw [← h.metric_eq hq]
  have me : s.metric t q i j = pair (s.metric t q) (e i) (e j) := by
    rw [pair, e, e, single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
  rw [me, metric, T.Glide.pull, pair_scale, Jacobian.pair_conj]
  change _ * pair _ (s.jacP t q *ᵥ _) (s.jacP t q *ᵥ _) = _
  rw [e, e, Matrix.mulVec_single_one, Matrix.mulVec_single_one, h.n_col hq, h.n_col hq,
    pair_left, pair_right, ← Jacobian.pair_conj, (h.triad hq).gram]
  have u := h.exact_u.ne_zero
  have d := h.exact_D.ne_zero
  unfold weight η
  field_simp

variable (hu : UniqueFrame)
include hu

theorem n_estimate (hq : q ∈ patch) : Price (99*d/100) (s.n t q - model t) := by
  have m := ((h.across hu hq).matMul h.tight.price).mono (show 99*d/100 ≤ _ by rarith)
  change Price _ ((s.base - s.rider t q) * model t) at m
  rw [sub_mul] at m
  have p := (h.tight_rider hq).price_inv.matMul ((h.actual_estimate hq).sub_trans m)
  rw [mul_sub, ← mul_assoc, (h.tight_rider hq).left, one_mul] at p
  exact p.mono (by rarith)

theorem tight_n (hq : q ∈ patch) : Tight (s.n t q) :=
  h.tight.perturb ((h.n_estimate hu hq).high (by rarith [h.pos]))

theorem det (hq : q ∈ patch) : (s.jacP t q).det ≠ 0 := by
  rw [h.jac_eq hq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Fin.prod_univ_four, h.weight_eq]
  refine mul_ne_zero (mul_ne_zero (h.tight_rider hq).det.ne_zero
    (h.tight_n hu hq).det.ne_zero) ?_
  simp [h.exact_D.ne_zero]

theorem velocity (hq : q ∈ patch) {v : V} (hv : Price 0 v) :
    let z := (s.jacP t q)⁻¹ *ᵥ (s.F t q *ᵥ v)
    Price (99*d/100)
      (s.u • ![D₅ t^3 * z 0, D₅ t^2 * z 1, D₅ t^2 * z 2, D₅ t * z 3] - unroll t v) := by
  intro z
  let a := s.u • (Matrix.diagonal (weight t) *ᵥ z)
  have b : s.n t q *ᵥ a = v := by
    have e : s.rider t q *ᵥ (s.n t q *ᵥ a) = s.rider t q *ᵥ v := by
      unfold a z
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← h.jac_eq hq, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (h.det hu hq).isUnit, Matrix.one_mulVec, rider, Matrix.smul_mulVec]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (h.tight_rider hq).det.ne_zero.isUnit) e
  have pa : Price 0 a := by
    have r := (h.tight_n hu hq).price_inv.mulVec hv
    rw [← b, Matrix.mulVec_mulVec, (h.tight_n hu hq).left, Matrix.one_mulVec] at r
    exact r.mono (by rarith)
  have r := h.tight.price_inv.mulVec ((h.n_estimate hu hq).sub_symm.mulVec pa)
  rw [Matrix.sub_mulVec, b, ← h.roll v, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    h.tight.left, Matrix.one_mulVec] at r
  have e : ![D₅ t^3 * z 0, D₅ t^2 * z 1, D₅ t^2 * z 2, D₅ t * z 3] =
      Matrix.diagonal (weight t) *ᵥ z := by
    ext i
    rw [Matrix.mulVec_diagonal, h.weight_eq]
    fin_cases i <;> rfl
  rw [e]
  exact r.mono (by rarith)

end Ride
end Salon

end

/-!
# Clock slip

Consider the scaled s column (last column of n) as velocity. We
need not only near-nullity but an improved estimate in the axial
component: we extract it using a combination of the first two
columns that is exactly axial. This gives the small clock slope
along s after the clock calibration.
-/

section

def lead (t : K) (v : V) := v 0 - v 3 / yaw t

namespace Salon

abbrev north (s : Salon) (t : K) (q : V) := (s.n t q).col 3
def axial (s : Salon) (t : K) (q : V) := (s.n t q).col 1 + pitch t • (s.n t q).col 0

namespace Ride

variable [ArcTheory] [Geo.OrthoTheory]
variable {s : Salon} {t : K} {d : ℝ} (h : s.Ride t d) {q : V}
include h

theorem first (hq : q ∈ patch) : s.rider t q *ᵥ (s.n t q).col 0 = s.base *ᵥ e 0 := by
  have a := h.col hq 0
  rw [h.column₀ hq, ← h.rider_n hq, col_mul, h.weight_eq] at a
  exact smul_right_injective V (pow_ne_zero _ h.exact_D.ne_zero) a.symm

theorem second (hq : q ∈ patch) : s.rider t q *ᵥ (s.n t q).col 1 = s.base *ᵥ screen t := by
  have a := h.col hq 1
  rw [h.column₁ hq, ← h.rider_n hq, col_mul, h.weight_eq] at a
  exact smul_right_injective V (pow_ne_zero _ h.exact_D.ne_zero) a.symm

omit h [ArcTheory] [Geo.OrthoTheory] in
theorem up (t) : screen t + pitch t • e 0 = e 1 := by
  ext i; fin_cases i <;> simp [screen, fiber, e]

theorem axial_eq (hq : q ∈ patch) :
    s.axial t q = s.axial t q 1 • e 1 := by
  have tri := h.triad hq
  have ax : (s.F t q).col 1 = s.F t q 1 1 • e 1 := by
    ext i
    rw [Pi.smul_apply, e, smul_eq_mul, Pi.single_apply]
    fin_cases i
    · exact tri.axial.trans (mul_zero _).symm
    · exact (mul_one _).symm
    · exact tri.fiber₁.1.trans (mul_zero _).symm
    · exact tri.fiber₁.2.trans (mul_zero _).symm
  have a : s.axial t q = (s.base 1 1 / (s.u * s.F t q 1 1)) • e 1 := by
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (h.tight_rider hq).det.ne_zero.isUnit)
    rw [axial, Matrix.mulVec_add, Matrix.mulVec_smul, h.first hq, h.second hq,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add, up,
      Matrix.mulVec_smul, rider, Matrix.smul_mulVec,
      e, Matrix.mulVec_single_one, Matrix.mulVec_single_one, h.col₁, ax,
      smul_smul s.u, smul_smul, div_mul_cancel₀ _ (mul_ne_zero h.exact_u.ne_zero
        (h.diag hq 1).ne_zero)]
    ext i; fin_cases i <;> simp [fiber, e]
  rw [a, Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one]

variable [PocketTheory]

theorem axial_pair (hq : q ∈ patch) :
    s.axial t q 1 * s.north t q 1 = D₅ t * s.paper t q 1 3 + pitch t * s.paper t q 0 3 := by
  calc
    _ = pair η (s.axial t q) (s.north t q) := by
      conv => rhs; rw [h.axial_eq hq, pair_left, pair_std]
      simp [e]
    _ = _ := by
      rw [h.paper_n hq, h.paper_n hq]
      have e : factor (D₅ t) 0 * factor (D₅ t) 3 = 1 := mul_inv_cancel₀ h.exact_D.ne_zero
      rw [e, one_mul, ← mul_assoc, show factor (D₅ t) 1 = 1 from rfl, one_mul]
      rw [show D₅ t * factor (D₅ t) 3 = 1 from e, one_mul, axial, pair, add_dotProduct, smul_dotProduct]; rfl

theorem north_pair (hq : q ∈ patch) :
    Price (299*d/100) (pair η (s.north t q) (s.north t q)) := by
  have a := h.exact_D.price.mul (h.exact_D.price.mul (h.ss hq))
  rw [h.paper_n hq, show factor (D₅ t) 3 = _⁻¹ from rfl, mul_assoc (D₅ t)⁻¹,
    mul_inv_cancel_left₀ h.exact_D.ne_zero, mul_inv_cancel_left₀ h.exact_D.ne_zero] at a
  exact a.mono (by rarith)

variable (hu : UniqueFrame)
include hu

theorem axial_sub (hq : q ∈ patch) : Price (99*d/100) (s.axial t q 1 - 1) := by
  have c := price_cols.mp (h.n_estimate hu hq)
  have a := (c 1).add ((h.price_pitch.smul (c 0)).mono (by rarith [h.pos]))
  rw [col_sub, col_sub, smul_sub, sub_add_sub_comm, show (model t).col 1 +
    pitch t • (model t).col 0 = e 1 from up t] at a
  exact a.apply 1

theorem nearness (hq : q ∈ patch) : Price (99*d/100) (s.north t q - ray t) :=
  price_cols.mp (h.n_estimate hu hq) 3

theorem north_one (hq : q ∈ patch) : Price (2*d/5) (s.north t q 1) :=
  add_back (((h.nearness hu hq).apply 1).mono (by rarith [h.pos])) h.price_pitch.neg

theorem axial_error (hq : q ∈ patch) :
    Price (139*d/100) (s.north t q 1 + pitch t * s.north t q 0) := by
  rw [show s.north t q 1 + pitch t * s.north t q 0 =
      D₅ t * s.paper t q 1 3 + pitch t * (s.paper t q 0 3 + s.north t q 0)
        - (s.axial t q 1 - 1) * s.north t q 1 by linear_combination h.axial_pair hq]
  have a := h.exact_D.price.mul (h.screen_row hq)
  have b : Price (99*d/100) (s.paper t q 0 3 + s.north t q 0) := by
    rw [show s.paper t q 0 3 + s.north t q 0 =
      (s.paper t q 0 3 - (-1)) + (s.north t q 0 - 1) by ring]
    exact (h.time hq).add ((h.nearness hu hq).apply 0)
  have c := (h.axial_sub hu hq).mul (h.north_one hu hq)
  exact ((a.mono (by rarith [h.pos])).add ((h.price_pitch.mul b).mono (by rarith))).sub
    (c.mono (by rarith))

theorem n_col_price (hq : q ∈ patch) (i) : Price 0 ((s.n t q).col i) :=
  price_cols.mp (h.tight_n hu hq).price i

theorem yaw_defect (hq : q ∈ patch) :
    Price (179*d/100) ((yaw t * s.north t q 0)^2 - (s.north t q 3)^2) := by
  let v := s.north t q
  rw [show (yaw t * v 0)^2 - (v 3)^2 =
    (v 1 + pitch t * v 0) * (v 1 - pitch t * v 0) + (v 2)^2 - pair η v v by
      rw [pair_std]; linear_combination (v 0)^2 * h.square_yaw]
  have a := (h.axial_error hu hq).mul ((h.north_one hu hq).sub
    ((h.price_pitch.mul ((h.n_col_price hu hq 3).apply 0)).mono (by rarith)))
  have b : Price (99*d/100) (v 2) := add_back ((h.nearness hu hq).apply 2) .zero
  exact ((a.mono (by rarith)).add ((b.pow 2).mono (by push_cast; rarith [h.pos]))).sub
    ((h.north_pair hq).mono (by rarith [h.pos]))

theorem lead_north (hq : q ∈ patch) :
    Price (179*d/100) (lead t (s.north t q)) := by
  have e := h.nearness hu hq
  have ep : ExactPrice 0 (yaw t * s.north t q 0 + s.north t q 3) := by
    have ex := h.exact_yaw.price.mul (e.apply 0)
    have a : ExactPrice 0 (2 * yaw t) := by
      simpa only [add_zero] using exact_two.mul h.exact_yaw
    rw [show yaw t * s.north t q 0 + s.north t q 3 =
      2 * yaw t + (yaw t * (s.north t q 0 - 1) + (s.north t q 3 - yaw t)) by ring]
    exact a.add (((ex.mono (by rarith)).add (e.apply 3)).high (by rarith [h.pos]))
  have defect := h.yaw_defect hu hq
  rw [sq_sub_sq] at defect
  have b := defect.div ep.low
  rw [mul_div_cancel_left₀ _ ep.ne_zero] at b
  have p := b.div h.exact_yaw.low
  rw [sub_div, mul_div_cancel_left₀ _ h.exact_yaw.ne_zero] at p
  exact p.mono (by rarith)

theorem lead_depth (hq : q ∈ patch) :
    Price (99*d/100) (lead t ((s.n t q).col 2)) := by
  have e := price_cols.mp (h.n_estimate hu hq) 2
  exact (add_back (e.apply 0) .zero).sub
    (((add_back (e.apply 3) .zero).div h.exact_yaw.low).mono (by rarith))

end Ride
end Salon

/-! ## Clock -/

namespace Salon.Ride

variable [ArcTheory]
variable {s : Salon} {l : Lamp} {d : ℝ} (h : s.Ride l.τ d) {q : V}
  (hl : l.Clear s.b s.w d)
include h hl

theorem flight_hol : Hol (l.C ∘ s.port l.τ) patch := by
  have foot := h.hol_P.comp (s.hol_path _) h.path_in
  have hm : Set.MapsTo (fun q => s.P (s.path l.τ q)) patch (disc (100*s.w) s.o) :=
    fun _ hq => ((h.expansion hq).err1 h.bound20 h.exact_D.price).high (by rarith [h.fast,h.w0])
  apply (((hl.hol _).comp foot hm).add ((s.hol_jog l.τ).apply 0)).congr
  intro q _
  dsimp only [Function.comp_apply]
  rw [port, h.jog_eq]
  exact (hl.slide_eq ..).symm

theorem hol_clock : Hol (l.χ ∘ s.port l.τ) patch := .mul (.const _) (h.flight_hol hl)

variable [Geo.OrthoTheory] [PocketTheory] (hu : UniqueFrame)
include hu

theorem flight_dif (hq : q ∈ patch) (i) {p : ℝ}
    (he : p ≤ 179*d/100) (hm : Price p (lead l.τ ((s.n l.τ q).col i)))
    (hw : Price (278*d/100-p) (weight l.τ i)) :
    Price (278*d/100) (difZ (l.C ∘ s.port l.τ) q (e i)) := by
  have f := (h.into_window hq).1
  have slope := hl.slope (f.high (by rarith [h.fast,h.w0])) f
    (h.triad hq) (h.n_col_price hu hq i)
  have a := (h.diag hq 0).price.mul hm
  have b := add_back (slope.mono (show p ≤ _ by
    exact le_min (by rarith [h.fast, h.w0, he]) (by linarith only [he,h.pos])))
    (a.mono (by rarith))
  have c := (hl.hol (s.port l.τ q)).at_disc mem_disc_self
  have ph := h.hol.atZ (wide.near hq)
  rw [Function.comp_def, c.difZ_comp ph, ← jac_mulVec ph, e,
    Matrix.mulVec_single_one, ← jacP, h.n_col hq, c.difZ_dir_smul]
  exact ((hw.mul h.exact_u.price).mul b).mono (by rarith)

variable [IntegrationTheory]

/-- Slip. It suffices to compare with the point with base coordinates
zero on the same fiber-parameter slice. -/
theorem slip (lift : LiftsOn (s.port l.τ) patch) (hq : q ∈ patch) :
    Price (0.3*d)
      ((l.χ (s.port l.τ q) - l.χ s.o)/l.L - s.base 0 0 * (l.τ^3 * q 0 - q 1)) := by
  let f := l.C ∘ s.port l.τ
  let a := slide (q 0) (q 1) 0
  let v := q 2 • e 2 + q 3 • e 3
  have eq : a + v = q := by
    ext i; fin_cases i <;> simp [v, a, slide, e]
  let g := line a v
  have hv : Price 0 v :=
    .add ((hq.1.smul (price_e _)).mono (by rarith)) ((hq.2.smul (price_e _)).mono (by rarith))
  have ha : a ∈ patch :=
    ⟨Price.zero.add Price.zero, Price.zero.add Price.zero⟩
  have into : Set.MapsTo g (Set.Icc 0 1) patch := by
    intro x hx
    have px : Price 0 x :=
      Price.one.of_abs_le (by rw [abs_of_nonneg hx.1, abs_one]; exact hx.2)
    have pu := (px.smul hv).mono (show 0 ≤ _ by rarith)
    exact ⟨ha.1.add (pu.apply 2), ha.2.add (pu.apply 3)⟩
  have lf : LiftsOn f patch := hl.lifts.comp lift (Set.mapsTo_univ ..)
  have dg (x) : HasDifZ g x 1 v := by
    simpa only [zero_add, one_smul, smul_zero, add_zero] using
      (HasDifZ.const a).add ((HasDifZ.id (x := x) (v := 1)).smul (.const v))
  have fh : Hol f patch := h.flight_hol hl
  obtain ⟨x,hx,hx'⟩ := mean_valueZ (f := fun t => f (g t))
    (f' := fun t => difZ f (g t) v) zero_lt_one
    (lf.comp (.add (.const _) (.smul .id (.const _))) into)
    (fun x hx => (dg x).comp (fh.atZ (wide.near (into (Set.Ioo_subset_Icc_self hx)))))
  rw [show g 1 = q by simpa only [g, line, one_smul] using eq,
    show g 0 = a from line_origin .., sub_zero, mul_one] at hx'
  have hxq := into (Set.Ioo_subset_Icc_self hx)
  have gap : Price (278*d/100) (f q - f a) := by
    have ph := fh.atZ (wide.near hxq)
    have A := h.flight_dif hl hu hxq 2 (by rarith [h.pos]) (h.lead_depth hu hxq)
      (by rw [h.weight_eq]; exact (h.exact_D.price.pow 2).mono (by push_cast; rarith [h.pos]))
    have B := h.flight_dif hl hu hxq 3 le_rfl (h.lead_north hu hxq)
      (by rw [h.weight_eq]; exact h.exact_D.price.mono (by rarith [h.pos]))
    rw [hx']
    unfold v
    rw [ph.difZ_dir_add, ph.difZ_dir_smul, ph.difZ_dir_smul]
    exact ((hq.1.mul A).add (hq.2.mul B)).mono (by rarith)
  have fa : f a = l.C s.o + s.base 0 0 * (l.τ^15 * q 0 - l.τ^12 * q 1) := by
    unfold f a
    rw [Function.comp_apply, port_slide, h.origin, h.jog_eq]
    exact hl.slide_eq ..
  have mt := hl.freq.ne'
  have tp := hl.pos.ne'
  have ratio : (l.χ (s.port l.τ q) - l.χ s.o)/l.L - s.base 0 0 * (l.τ^3 * q 0 - q 1)
      = (f q - f a)/l.τ^12 := by
    rw [fa]
    simp only [Lamp.χ, Lamp.L, f, Function.comp_apply]
    field_simp
    ring
  rw [ratio]
  exact (gap.div (h.exact.pow 12).low).mono (by push_cast; linarith only [h.pos])

end Salon.Ride

end

/-!
# Common clock

Calibrate its differential on x = 0 in the moving frame. We use
one primitive around the angular cover; a very small rounding makes
the final period integral.
-/

section

namespace Clock

/-! ## Primitive without rounding -/

section

def primitive (f : K → K) (x : K) : K := integralZ (boxZ 0 x) f

variable [IntegrationTheory] {f : K → K} (hf : Lifts f)
include hf

theorem primitive_lifts : Lifts (primitive f) :=
  liftsOn_boxZ (f := fun _ => f) (.const _) .id
    (hf.comp (.snd .id) (Set.mapsTo_univ ..))

theorem primitive_dif (x) : HasDifZ (primitive f) x 1 (f x) :=
  hasDifZ_primitive hf (Set.subset_univ _) ⟨0, Set.subset_univ _⟩

theorem primitive_hol {w : ℝ} (h : ∀ x, Hol f (disc w x)) (x) :
    Hol (primitive f) (disc w x) := by
  intro g hg hm
  refine arc_boxZ (f := fun _ => f) (.const _) hg (fun _ _ => hf.mono (Set.subset_univ _)) ?_
  intro z hz
  have e (a : K) : Cart.boxMap 0 a z = a*z := by
    -- one-dimensional box
    change 0 + (a - 0)*z = _
    ring
  simp only [e]
  refine h (x*z) (hg.mul (.const z)) ?_
  intro t ht
  rw [unitZ_set_k] at hz
  have pz : Price 0 z :=
    Price.one.of_abs_le (by rw [abs_of_nonneg hz.1, abs_one]; exact hz.2)
  rw [mem_disc, ← sub_mul]
  exact ((mem_disc.mp (hm ht)).mul_price pz).mono (by rarith)

theorem primitive_shift (p : ∀ x, Price 0 (f x)) {x y} (h : High 0 (x-y)) :
    High 0 (primitive f x - primitive f y) := by
  have inc : ∀ {x y}, y < x → High 0 (x-y) → High 0 (primitive f x - primitive f y) := by
    intro x y e ha
    obtain ⟨z,_,eq⟩ := mean_valueZ e ((primitive_lifts hf).mono (Set.subset_univ _))
      (fun a _ => primitive_dif hf a)
    rw [eq, mul_comm]
    exact (ha.mul_price (p z)).mono (by rarith)
  rcases lt_trichotomy y x with e|rfl|e
  · exact inc e h
  · rw [sub_self]; exact .zero
  · exact (inc e h.sub_symm).sub_symm

theorem primitive_add {u} (hu : ∀ x, f (x+u) = f x) (x) :
    primitive f (x+u) = primitive f x + primitive f u := by
  have eq := boxZ_translate (t := u) (a := 0) (b := x) (hf.mono (Set.subset_univ _))
  simp only [zero_add, hu] at eq
  unfold primitive
  rw [eq, add_comm (integralZ _ f), boxZ_add_k (hf.mono (Set.subset_univ _))]

theorem primitive_neg (h : ∀ x, f (-x) = f x) (x) :
    primitive f (-x) = -primitive f x := by
  have eq := boxZ_scale (c := -1) (a := 0) (b := x) (hf.mono (Set.subset_univ _))
  have d : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simp only [d, pow_one, neg_one_smul, h, neg_zero] at eq
  exact eq.symm

theorem increment_many {z} (h : ∀ x, f (x+1) = f x + z) {a} (ha : IntK a) :
    f a - f 0 = z*a := by
  let g (x : K) := f x - z*x
  have hg : Lifts g := hf.sub (.mul (.const _) .id)
  have eq {x y} (hx : IntK x) (hy : IntK y) (hle : x ≤ y) : g y = g x := by
    have t := gridBoxZ_telescope hx hy hle (hg.mono (Set.subset_univ _))
    have e (x) : g (x+1) - g x = 0 := by unfold g; rw [h]; ring
    simp only [e, integralZ_zero] at t
    exact sub_eq_zero.mp t.symm
  have e : g a = g 0 := (le_total 0 a).elim (eq .zero ha) (fun l => (eq ha .zero l).symm)
  unfold g at e
  linear_combination e

end

/-! ## Design -/

structure Dial where
  b : Ann K
  t : K
  M : K

namespace Dial

variable (c : Dial)

abbrev F (y) := field c.b (center y)

def ω (y : K) := (-c.F y 0 0 / yaw c.t - c.F y 0 3) / c.F y 3 3

def ψ (y : K) := (-c.F y 0 2 - c.ω y * c.F y 3 2) / c.F y 2 2

def span := c.b.a * (2*K.pi)

def count := c.M * primitive c.ω c.span

/-- Correction for integer period. -/
def corr := (c.count.floor - c.count) / (c.M * c.span)

def face (p : V) :=
  p 0 + c.ψ (p 3) * p 2 + primitive c.ω (p 3) + c.corr * p 3

def light : Lamp := ⟨c.t, c.M, c.face⟩

theorem slide_eq (p : V) (t z) : c.face (slide t z p) = c.face p + t := by
  simp [face, slide]; ring

structure SetUp (w d : ℝ) : Prop extends Speed w c.t d where
  rates : Lamp.Rates w d c.t c.M
  reg : c.b.Regular w

namespace SetUp

variable {c} {w d : ℝ} (h : c.SetUp w d)
include h

theorem low_span : Low w c.span := by
  have la : Low w c.b.a := by
    simpa only [inv_inv, neg_neg] using h.reg.a.inv.inv (inv_ne_zero h.reg.a.pos.ne')
  exact (la.mul (exact_two.mul ExactPrice.pi_const).low).mono (by rarith)

theorem price_corr : Price (2.35*d) c.corr := by
  have m := h.rates.low.mul (h.exact.pow 12).inv.low
  rw [mul_inv_cancel_right₀ (pow_ne_zero _ h.exact.ne_zero)] at m
  have p : Price 0 (c.count.floor - c.count) :=
    Price.one.of_abs_le (by
      rw [abs_one]
      apply abs_le.mpr
      constructor <;> linarith [c.count.floor_le, c.count.lt_floor_add_one])
  exact (p.div (m.mul h.low_span)).mono (by push_cast; linarith only [h.fast, h.width])

variable [Geo.OrthoTheory]

theorem diag (y i) : ExactPrice 0 (c.F y i i) :=
  field.exact_diag h.reg (strip_center _) i

theorem price_F (y) : Price 0 (c.F y) :=
  field.price h.reg (strip_center _)

theorem price_ω (y) : Price 0 (c.ω y) :=
  let p := h.price_F y
  let a := ((p.entry 0 0).neg.div h.exact_yaw.low).mono (show 0 ≤ _ by rarith)
  ((a.sub (p.entry _ _)).div (h.diag y _).low).mono (by rarith)

theorem price_ψ (y) : Price 0 (c.ψ y) :=
  let p := h.price_F y
  ((((p.entry _ _).neg.sub (((h.price_ω y).mul (p.entry _ _)).mono (by rarith))).div
    (h.diag y _).low)).mono (by rarith)

theorem lifts_F : Lifts c.F :=
  (field.lifts h.reg).comp Ringlet.lifts_center (fun _ _ => strip_center _)

theorem lifts_ω : Lifts c.ω :=
  (((h.lifts_F.entry _ _).neg.div (.const _) (fun _ _ => h.exact_yaw.ne_zero)).sub
    (h.lifts_F.entry _ _)).div (h.lifts_F.entry _ _) (fun y _ => (h.diag y _).ne_zero)

theorem lifts_ψ : Lifts c.ψ :=
  ((h.lifts_F.entry _ _).neg.sub (h.lifts_ω.mul (h.lifts_F.entry _ _))).div
    (h.lifts_F.entry _ _) (fun y _ => (h.diag y _).ne_zero)

theorem hol_F (y) : Hol c.F (disc (2*w) y) := by
  apply (field.hol h.reg (strip_center y)).comp
  · refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.id
  · intro z hz
    have e : center z - center y = (z-y) • Frame.e 3 := by
      ext i; fin_cases i <;> simp [center, Frame.e]
    rw [mem_disc, e]
    exact ((mem_disc.mp hz).smul_price (price_e _)).mono (by rarith)

/-! ## Calibrated slope at zero depth -/

def test (c : Dial) (y : K) (v : V) := v 0 + c.ψ y * v 2 + c.ω y * v 3

theorem calibrated (y) (v : V) :
    test c y (c.F y *ᵥ v) = c.F y 0 0 * (v 0 - v 3 / yaw c.t) := by
  have k : Lamp.Triad (c.b.gPocket (center y)) (c.F y) :=
    field.triad h.reg (strip_center _)
  have a : c.ω y * c.F y 3 3 = _ :=
    div_mul_cancel₀ (-c.F y 0 0 / yaw c.t - c.F y 0 3) (h.diag y 3).ne_zero
  have b : c.ψ y * c.F y 2 2 = _ :=
    div_mul_cancel₀ (-c.F y 0 2 - c.ω y * c.F y 3 2) (h.diag y 2).ne_zero
  simp only [test, Matrix.mulVec, dotProduct, Fin.sum_univ_four, k.fiber₀, k.fiber₁,
    k.axial, k.tangent]
  linear_combination v 3 * a + v 2 * b

theorem test_sub {v v' : V} {r} (y : K) (hp : Price r (v-v')) :
    Price r (test c y v - test c y v') := by
  rw [test, test, add_sub_add_comm, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact ((hp.apply 0).add (((h.price_ψ y).mul (hp.apply 2)).mono (by rarith))).add
    (((h.price_ω y).mul (hp.apply 3)).mono (by rarith))

variable [IntegrationTheory]

theorem lifts : Lifts c.face :=
  .add (.add (.add (.apply .id 0)
      (.mul (h.lifts_ψ.comp (.apply .id 3) (Set.mapsTo_univ ..)) (.apply .id 2)))
    ((primitive_lifts h.lifts_ω).comp (.apply .id 3) (Set.mapsTo_univ ..)))
    (.mul (.const _) (.apply .id 3))

/-! ## Symmetries -/

theorem odd [PocketTheory] (hu : UniqueFrame) (p : V) :
    c.face (T.Glide.flip p) = -c.face p := by
  have sym (y) : c.F (-y) = reversal * c.F y * reversal := by
    unfold F
    rw [show center (-y) = T.Glide.flip (center y) by simp [center,T.Glide.flip],
      field.flip_eq h.reg hu (strip_center y)]
  have ev (y) : c.ω (-y) = c.ω y := by
    rw [ω, ω, sym, mimic_diag, mimic_diag, mimic]
    simp
  have od (y) : c.ψ (-y) = -c.ψ y := by
    rw [ψ, ψ, ev, sym, mimic_diag, mimic, mimic]
    simp; ring
  simp [face, T.Glide.flip, od, primitive_neg h.lifts_ω ev]
  ring

theorem period [PocketTheory] (p : V) {a} (ha : Turn a) :
    IntK (c.light.χ (p + Pi.single 3 (c.b.a * a)) - c.light.χ p) := by
  have ne := (exact_two.mul ExactPrice.pi_const).ne_zero
  have deck (y) : c.F (y+c.span) = c.F y := by
    have u : Turn (2*K.pi) := by rw [Turn, div_self ne]; exact .one
    have e := field.deck h.reg (strip_center y) u
    unfold F span
    rw [← e]
    congr 1
    ext i; fin_cases i <;> simp [center]
  have dw (y) : c.ω (y+c.span) = c.ω y := by rw [ω, ω, deck]
  have dp (y) : c.ψ (y+c.span) = c.ψ y := by rw [ψ, ψ, dw, deck]
  let f (x : K) := c.M * c.face (p + (c.span*x) • e 3)
  have lf : Lifts f :=
    .mul (.const _) (h.lifts.comp
      (.add (.const _) (.smul (.mul (.const _) .id) (.const _))) (Set.mapsTo_univ ..))
  have inc (x) : f (x+1) = f x + c.count.floor := by
    simp [f, face, e, mul_add c.span, ← add_assoc, dp, primitive_add h.lifts_ω dw]
    have u := div_mul_cancel₀ (c.count.floor - c.count)
      (mul_ne_zero h.rates.freq.ne' h.low_span.ne_zero)
    rw [← corr] at u
    unfold count at *
    linear_combination u
  have eq := increment_many lf inc ha
  have e : (c.span * (a / (2*K.pi))) • Frame.e 3 = Pi.single 3 (c.b.a * a) := by
    rw [span, mul_assoc, mul_div_cancel₀ _ ne, Frame.e, ← Pi.single_smul, smul_eq_mul, mul_one]
  unfold f at eq
  rw [e, mul_zero, zero_smul, add_zero] at eq
  change IntK (c.M * c.face _ - c.M * c.face _)
  rw [eq]
  exact (IntK.floor _).mul ha

/-! ## Holomorphic clock -/

variable [ArcTheory]

omit [IntegrationTheory] in
theorem hol_ω (y) : Hol c.ω (disc (2*w) y) :=
  let a := h.hol_F y
  (((a.entryZ _ _).neg.div (.const _) (fun _ _ => h.exact_yaw)).sub
    (a.entryZ _ _)).div (a.entryZ _ _) (fun z _ => h.diag z _)

omit [IntegrationTheory] in
theorem hol_ψ (y) : Hol c.ψ (disc (2*w) y) :=
  let a := h.hol_F y
  ((a.entryZ _ _).neg.sub ((h.hol_ω y).mul (a.entryZ _ _))).div
    (a.entryZ _ _) (fun z _ => h.diag z _)

theorem hol_primitive (y) : Hol (primitive c.ω) (disc (2*w) y) :=
  primitive_hol h.lifts_ω h.hol_ω y

theorem hol (p) : Hol c.face (disc (100*w) p) := by
  have m : Set.MapsTo (fun q => q 3) (disc (100*w) p) (disc (2*w) (p 3)) :=
    fun _ hq => ((mem_disc.mp hq).apply 3).mono (by rarith [h.width])
  exact .add (.add (.add (.apply .id 0)
      (.mul ((h.hol_ψ _).comp (.apply .id 3) m) (.apply .id 2)))
    ((h.hol_primitive _).comp (.apply .id 3) m)) (.mul (.const _) (.apply .id 3))

omit [ArcTheory] in
theorem shift {p} (hp : High (100*w) (p 2)) (q : V) (hq : q ∈ disc (100*w) p) :
    High 0 (c.face q - c.face p) := by
  have g := (mem_disc.mp hq).mono (show 0 ≤ _ by rarith [h.width])
  have x := hp.mono (show 0 ≤ _ by rarith [h.width])
  have y : High 0 (q 2) :=
    sub_add_cancel (q 2) (p 2) ▸ (g.apply 2).add x
  rw [face, face, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, ← mul_sub c.corr]
  refine High.add (.add (.add (g.apply 0) ?_)
    (primitive_shift h.lifts_ω h.price_ω (g.apply 3))) ?_
  · exact (((h.price_ψ _).mul_high y).sub ((h.price_ψ _).mul_high x)).mono (by rarith)
  · exact (h.price_corr.mul_high (g.apply 3)).mono (by linarith only [h.pos])

theorem dif (p v) :
    difZ c.face p v = test c (p 3) v +
      difZ c.ψ (p 3) (v 3) * p 2 + c.corr * v 3 := by
  have id := HasDifZ.id (x := p) (v := v)
  have prim := (h.hol_primitive (p 3)).at_disc mem_disc_self
  have e := (((id.apply 0).add (((id.apply 3).comp
    ((h.hol_ψ _).at_disc mem_disc_self)).mul (id.apply 2))).add ((id.apply 3).comp prim)).add
    ((HasDifZ.const c.corr).mul (id.apply 3))
  have a := prim.difZ_dir_smul (v 3) 1
  rw [smul_eq_mul, mul_one, (primitive_dif h.lifts_ω _).difZ, smul_eq_mul] at a
  refine e.difZ.trans ?_
  rw [a, test]
  ring

variable [PocketTheory]

/-! ## Calibrated slope off the center -/

omit [IntegrationTheory] in
theorem track {p : V} {r} (hs : p ∈ strip w) (hp : Price r (p 2)) :
    Price (r-2*w) (field c.b p - c.F (p 3)) := by
  let z := slide (p 0) (p 1) (center (p 3))
  have e : p - z = p 2 • Frame.e 2 := by
    ext i; fin_cases i <;> simp [z, slide, center, Frame.e]
  have hz : z ∈ strip w := by
    show High _ ((0 : K)+0)
    exact High.zero.add .zero
  rw [F, ← field.slide_eq h.reg (strip_center _) (p 0) (p 1)]
  apply field.shift h.reg hz
  · rw [mem_disc, e]
    exact ((show High _ _ from hs).smul_price (price_e 2)).mono (by rarith)
  rw [e]
  exact (hp.smul (price_e _)).mono (by rarith)

theorem slope {p : V} {r} (hs : p ∈ strip w) (hp : Price r (p 2))
    {v : V} (hv : Price 0 v) :
    Price (min (r-10*w) (2.35*d)) (difZ c.face p (field c.b p *ᵥ v)
      - field c.b p 0 0 * (v 0 - v 3 / yaw c.t)) := by
  let z := field c.b p *ᵥ v
  let y := p 3
  let m := v 0 - v 3 / yaw c.t
  have pz : Price 0 z := ((field.price h.reg hs).mulVec hv).mono (by rarith)
  have pm : Price 0 m := (hv.apply 0).sub (((hv.apply 3).div h.exact_yaw.low).mono (by rarith))
  have e := h.track hs hp
  have ez := e.mulVec hv
  rw [Matrix.sub_mulVec] at ez
  have a := h.test_sub y ez
  rw [h.calibrated] at a
  have drift : Price (r-2*w) (test c y z - field c.b p 0 0 * m) :=
    (a.mono (by rarith)).sub_trans (by
      rw [← sub_mul]
      exact (((e.entry 0 0).sub_symm).mul pm).mono (by rarith))
  have b := ((h.hol_ψ y).price_difZ_disc (fun x _ => h.price_ψ x) mem_disc_self (pz.apply 3)).mul hp
  have l := drift.add (b.mono (by rarith))
  rw [h.dif, add_sub_right_comm (_ + _) (c.corr * _), add_sub_right_comm (test _ _ _)]
  exact (l.mono ((min_le_left ..).trans (by rarith [h.width]))).add
    ((h.price_corr.mul (pz.apply 3)).mono ((min_le_right ..).trans (by rarith)))

theorem clear (hu : UniqueFrame) : c.light.Clear c.b w d := by
  refine ⟨h.rates, c.slide_eq, h.odd hu, h.period, h.lifts, h.hol, h.shift, ?_⟩
  intro p r hx hp F hf v hv
  have hs : p ∈ strip w := hx.mono (by rarith [h.width])
  rw [field.unique h.reg hu hs hf]
  exact h.slope hs hp hv

end SetUp
end Dial
end Clock

theorem speed {w d : ℝ} {t m : K} (h : Lamp.Rates w d t m) : Speed w t d :=
  ⟨h.nonneg, by rarith [h.nonneg, h.small], h.price⟩

theorem exists_clear [ArcTheory] [IntegrationTheory] [Geo.OrthoTheory] [PocketTheory]
    (hu : UniqueFrame) {w d} {t m : K} {b}
    (hr : Ann.Regular b w) (h : Lamp.Rates w d t m) :
    ∃ l : Lamp, l.τ = t ∧ l.M = m ∧ l.Clear b w d :=
  let c : Clock.Dial := ⟨b,t,m⟩
  have hc : c.SetUp w d := ⟨speed h,h,hr⟩
  ⟨c.light, rfl, rfl, hc.clear hu⟩

end

/-!
# Building the glasses

All properties apart from the dilation templates.
-/

section

def Salon.glass (s : Salon) (t : K) : Glass :=
  ⟨s.y, s.tc, s.port t, s.back t, s.β t, s.κ t⟩

variable [ArcTheory] [Geo.OrthoTheory] [PocketTheory] [IntegrationTheory]

theorem Salon.Ride.lit (hu : UniqueFrame) {s : Salon} {l : Lamp} {d : ℝ}
    (h : s.Ride l.τ d) (hl : l.Clear s.b s.w d) (lift : LiftsOn (s.port l.τ) patch) :
    (s.glass l.τ).Lit s.b s.w d l := by
  have hp : -0.8*d ≤ 0 := by linarith only [h.pos]
  have he : 5*s.w < d + -0.8*d := by linarith only [h.fast,h.w0]
  have r : 0.9*d ≤ 9*d/10 := by linarith only
  have m : 0.9*d ≤ 99*d/100 := by linarith only [h.pos]
  exact {
    eye := h.eye
    fair := h.fair
    origin := h.origin l.τ
    slide_eq q u z := (s.port_slide _ q u z).trans (by rw [h.jog_eq]; rfl)
    hol := h.hol
    into := h.into_window
    left := h.left
    hol_back := h.hol_back
    into_back := h.back_in
    right := h.right
    band := h.window_band
    det := h.det hu
    wide := h.broad hp he
    wide_val hq := (h.drift hp he (by rw [mem_disc, sub_zero] at hq; exact hq.price)).mono
      (by linarith only [h.fast,h.w0])
    β_bound := h.β_bound
    κ_bound := h.κ_bound
    drift hq := (h.drift le_rfl (by linarith only [hp, he]) hq).mono
      (by linarith only [h.fast,h.w0])
    depth hq := (h.depth hq).mono r
    angle hq := (h.angle hq).mono r
    across hq hf := by
      rw [field.unique h.reg hu (h.port_strip hq) hf]
      exact (h.across hu hq).mono m
    column₀ hq := (h.column₀ hq).trans (by rw [e, Matrix.mulVec_single_one]; rfl)
    column₁ := h.column₁
    column₂ hq := (h.col₂ hq).mono m
    column₃ hq := (h.col₃ hq).mono m
    velocity hq hf hv := by
      rw [field.unique h.reg hu (h.port_strip hq) hf]
      exact (h.velocity hu hq hv).mono m
    hol_metric := h.hol_metric
    slide_metric := by
      intro q hq u z
      have hs : slide u z q ∈ patch := ⟨hq.1.add .zero, hq.2.add .zero⟩
      exact (h.metric_eq hs).trans ((s.paper_slide _ _ _ _).trans (h.metric_eq hq).symm)
    flat := by
      intro q hq
      change Price _ (s.metric _ q - _)
      rw [h.metric_eq hq]
      exact (h.flat hq).mono (by linarith only [h.pos])
    hol_clock := h.hol_clock hl
    slip := h.slip hl hu lift
  }

/-- Patterns working in each salon (no compatibility between eyes is needed). -/
def Prints (p p' : Pattern) : Prop :=
  ∀ (lam : K) (l : Lamp) (s : Salon) (d : ℝ), s.Ride l.τ d →
    Fits s.w d l p (s.tc.germ s.b lam) (s.metric l.τ) ∧
    Fits s.w d l p' (s.tc.germ s.b lam) (fun q => (s.metric l.τ q)⁻¹)

variable [GenericTheory] [FilterTheory] [TransferTheory]

theorem furnish (hu : UniqueFrame) {p p'} (hp : Prints p p')
    {tests b w d lam mz c τ M} (h : Ann.Regular b w) (hf : Touch.Family tests b lam mz w c)
    (hr : Lamp.Rates w d τ M) :
    ∃ l : Lamp, l.τ = τ ∧ l.M = M ∧ l.Clear b w d ∧ ∃ g, ArrayOK b w d lam c l p p' g := by
  obtain ⟨l,rfl,rfl,hl⟩ := exists_clear hu h hr
  let r : Ringlet := ⟨b,w,c ∘ center⟩
  have ok : r.Race l.τ d := ⟨Ringlet.ok_of_family h hf, speed hr⟩
  exact ⟨l,rfl,rfl,hl,fun y => (r.s y).glass l.τ, {
    at_eye _ _ := rfl
    tc _ _ := rfl
    lit y hy := (ok.ride y hy).lit hu hl
      (ok.port.comp (f := fun q => (y,q)) (.pair (.const y) .id) (fun _ hq => ⟨hy, hq⟩))
    fits y hy := (hp lam l _ _ (ok.ride y hy)).1
    cofits y hy := (hp lam l _ _ (ok.ride y hy)).2
    β := ok.β
    κ := ok.κ
    port := ok.port
    back := ok.back
  }⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
