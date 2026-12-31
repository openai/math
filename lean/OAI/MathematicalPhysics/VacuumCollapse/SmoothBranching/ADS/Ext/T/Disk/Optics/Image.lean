module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.ReelTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Optics.Darkroom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Global
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Shooting the disk

The active sheet of the actual private venue meets our sharp
`Plate` criterion (`Darkroom`). We show this by separating:
* broadest soft stratum: the naked soft metric without seams;
* small oscillatory stratum: hard field;
* narrowest, tiny patch correction: effect of seams on soft.

First we work symbolically in the seat's frame, given
a matrix converting to the Atlas frame, and a near-identity
test on Minkowski. Later we verify this test with the actual
time/axial detuning and meridian rotation.

This file also closes both the `Kino` and `Reel` interfaces by
applying our criterion to the pure venue and to a print with
one more (repair) layer. And it includes, at the start, the
static pitch list we use for all the optical charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

/-!
## Pitch selection — no Doppler resonance

A countable exclusion argument (ADS tprivate). This gives one
list of pitches across all disks, using only the invariants
available *before* creating waves. The nonresonance in
`Duhamel.Chart` is qualitative in price terms; we need it
separately for every (ordinary finite) Fourier mode of a
post-burst memory observable, not uniformly in mode.
-/

section
open Ultra ZoomCalc

open scoped Matrix

variable [Request] [Design] [Block]

open T.Round Duhamel

/-- Frame factors between physical and computational coordinates. -/
def ft := K.real (√3)
def fz : K := 1/3

lemma ft_exact : ExactPrice 0 ft := .real (by positivity)
lemma fz_exact : ExactPrice 0 fz :=
  (Shadows.one.div (.ofNat 3) (by norm_num)).exactPrice (by norm_num)

variable [Radii.Spec] [Ridge]

/-- Lamp frequencies rebased by the fixed frame (no 2π yet). -/
def tim (j : Center) : KV 2 := ft • target j
def azi (j : Center) : KV 2 := fz • axial j

variable [Ridge.Valid] (j : Center)

private lemma e_price (i : Hand) : Price 0 (endRate j i) := by
  have p : Price 0 (Atlas.omega i) := by
    fin_cases i
    · exact Atlas.omega_zero_sh.price
    · exact Atlas.omega_one_sh.price
  simpa using ((endRate_error j i).mono (show (0:ℝ) ≤ _ from
    mul_nonneg (by norm_num) Round.hVal_pos.le)).add p.neg

private lemma sep : Low 0 (endRate j 0 - endRate j 1) := by
  have g : Low 0 (-Atlas.omega 0 - -Atlas.omega 1) :=
    (Atlas.omega_zero_sh.neg.sub Atlas.omega_one_sh.neg).low
      (by karith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])
  convert g.add (((endRate_error j 0).sub (endRate_error j 1)).high
    (mul_pos (by norm_num) Round.hVal_pos)) using 1
  karith

private lemma target_eq (i : Hand) :
    target j i = endRate j i * axial j i :=
  (div_mul_cancel₀ _ (axial_pos j i).ne').symm

lemma tim_price : Price nVal (tim j) := by
  refine (zero_add nVal) ▸ ft_exact.price.smul (show Price nVal (target j) from ?_)
  apply price_pi_iff.mpr
  intro i
  rw [target_eq]
  simpa using (e_price j i).mul (axial_exact j i).price

lemma azi_price : Price nVal (azi j) := by
  have : Price nVal (axial j) := price_pi_iff.mpr fun i => (axial_exact j i).price
  simpa [azi] using fz_exact.price.smul this

omit [Radii.Spec] [Ridge] [Ridge.Valid] in
private lemma cancel {a b : K} {p q : ℝ} (ha : Low p a) (h : High q (a * b)) :
    High (q-p) b := by simpa [mul_div_cancel_left₀ _ ha.ne_zero] using h.div ha

private lemma detectable (k : KV 2)
    (T : High nVal (k ⬝ᵥ tim j)) (Z : High nVal (k ⬝ᵥ azi j)) :
    High 0 k := by
  rw [tim, dotProduct_smul, smul_eq_mul] at T
  rw [azi, dotProduct_smul, smul_eq_mul] at Z
  have u := cancel ft_exact.low T
  have v := cancel fz_exact.low Z
  rw [sub_zero, dotProduct, Fin.sum_univ_two] at u v
  rw [target_eq, target_eq] at u
  have w := (e_price j 1).mul_high v
  rw [zero_add] at w
  have e : High nVal
      ((endRate j 0 - endRate j 1) * (axial j 0 * k 0)) := by
    convert u.sub w using 1
    karith
  have h := cancel (sep j) e
  rw [sub_zero] at h
  have g : High nVal (axial j 1 * k 1) := by
    convert v.sub h using 1
    karith
  apply high_pi_iff.mpr
  intro i
  have f : High nVal (axial j i * k i) := by
    fin_cases i
    · exact h
    · exact g
  simpa using cancel (axial_exact j i).low f

private def bad (k : KV 2) : Set ℝ :=
  {p | Low 0 k ∧ High nVal (k ⬝ᵥ (tim j + K.real p • azi j))}

private lemma unique (k : KV 2) : (bad j k).Subsingleton := by
  rintro x ⟨hk, h⟩ y ⟨_, g⟩
  by_contra n
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h g
  have e : High nVal (K.real (x-y) * (k ⬝ᵥ azi j)) := by
    convert h.sub g using 1
    rw [map_sub, sub_mul, add_sub_add_left_eq_sub]
  have d := cancel (ExactPrice.real (sub_ne_zero.mpr n)).low e
  rw [sub_zero] at d
  apply hk
  refine detectable j k ?_ d
  have w := (Price.real x).mul_high d
  rw [zero_add] at w
  simpa using h.sub w

variable [Forecast]

/-- Compatibility between the pitch list and the raw wave lattice. -/
class Free [Net] : Prop where
  low (j : Center) (i a) (k : KV 2) : CartInt k → Limited k → k ≠ 0 →
    Low nVal (k ⬝ᵥ (tim j + K.real (Net.pitch i a) • azi j))

private def badSet : Set ℝ := ⋃ j, ⋃ k : Hand → ℤ, bad j (fun i => ↑(k i))

private lemma possible : ∃ _ : Net, Free := by
  obtain ⟨n, h⟩ := Net.avoiding badSet (Set.countable_iUnion fun j =>
    Set.countable_iUnion fun _ => (unique j _).countable)
  refine ⟨n, ⟨?_⟩⟩
  intro j i a k hk gk nz e
  simp only [cartInt_pi, cartInt_k] at hk
  choose m hm using fun l => (limited_pi_iff.mp gk l).exists_int (hk l)
  apply h i a
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
  rw [← show k = (fun l => ↑(m l)) from funext hm]
  refine ⟨fun g => nz ?_, e⟩
  funext l
  simpa using (g.apply l).shadows.eq_intCast (hk l)

@[no_expose] def picked : { _n : Net // Free } :=
  ⟨possible.choose, possible.choose_spec⟩

@[instance_reducible] def makeNet : Net := picked.val

lemma makeFree : letI := makeNet; Free := picked.prop

/-! ## The rich chart for a pen -/

omit [Radii.Spec] [Ridge] [Ridge.Valid] [Forecast] in
lemma axis_unit (a : Net.Axis K) :
    a.e ⬝ᵥ a.e = 1 ∧ a.f ⬝ᵥ a.f = 1 ∧ a.e ⬝ᵥ a.f = 0 := by
  simp only [Net.Axis.e, Net.Axis.f, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by karith [a.norm], by karith [a.norm], by karith⟩

omit [Radii.Spec] [Ridge] [Ridge.Valid] [Forecast] in
section

lemma freq_add : DVal + nVal = -Freq := by
  unfold nVal rVal ℓVal Freq N τVal
  karith

lemma w_scale : -(3 * τVal) = ℓVal := by unfold ℓVal τVal; karith

lemma den_price {p : K} (hp : |p| ≤ 0.5) :
    ExactPrice 0 ((1-p^2).sqrt) := by
  have bound : |p| ≤ K.real 1 := hp.trans (by rw [map_one]; norm_num)
  obtain ⟨y, g⟩ := Limited.of_bound bound
  have hy : |y| ≤ 1 / 2 := g.abs.le (.div .one (.ofNat 2) (by norm_num))
    (hp.trans (by norm_num))
  exact (Shadows.one.sub (g.pow 2)).sqrt.exactPrice
    (Real.sqrt_pos.mpr (by karith [sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2])).ne'

lemma rad_eq {l : K} (h : ExactPrice DVal l) : ExactPrice εVal (rZ / l) := by
  have f := (ExactPrice.mon rVal).div h
  unfold rVal at f
  rwa [add_sub_cancel_left] at f

lemma ang_price {l : K} (h : ExactPrice DVal l) : Price 0 (l * fz) :=
  (h.price.mul fz_exact.price).mono
    (add_nonneg (add_nonneg Round.hVal_pos.le εVal_pos.le) le_rfl)

lemma period_price : ExactPrice 0 (2 * K.pi) :=
  ((Shadows.ofNat 2).mul .pi_const).exactPrice (by positivity)

lemma ratio_price {l : K} (h : ExactPrice DVal l) :
    ExactPrice DVal (l / (2 * K.pi)) := by
  simpa using h.div period_price

end

variable [Net] [Free]

omit [Radii.Spec] [Ridge] [Ridge.Valid] [Free] in
lemma pitch_mild (i a) : |K.real (Net.pitch i a)| ≤ 0.5 := by
  replace ⟨l, u⟩ := Net.range i a
  exact ((Shadows.real _).abs.lt (.div .one (.ofNat 2) (by norm_num))
    (show |_| < (1/2:ℝ) from abs_lt.mpr ⟨by karith [l], by karith [u]⟩)).le.trans (by norm_num)

/-- Corridor configuration for the center, pen, parity, and length.
Azimuth phase uses length times 1/3. The two frequencies include
the physical-to-phase factor 1/(2π). -/
def pen (j : Center) (i : Bool) (a : Year.Cell) (l : K) (h : ExactPrice DVal l) :
    Chart where
  a := (Net.axis a).k.e
  b := (Net.axis a).k.f
  aa := (axis_unit _).1
  bb := (axis_unit _).2.1
  ab := (axis_unit _).2.2
  ℓ := rZ / l
  ringSize := rad_eq h
  j := K.real (Net.pitch i a)
  mild := pitch_mild i a
  α := l * fz
  az := mul_ne_zero h.low.ne_zero fz_exact.low.ne_zero
  azPrice := ang_price h
  wind := Round.wind
  wind_int := cartInt_pi.mpr fun _ => cartInt_k.mpr (wind_int _)
  wind_price := price_pi_iff.mpr fun _ => (wind_exact _).price.mono w_scale.le
  nT := (l / (2 * K.pi)) • tim j
  nZ := (l / (2 * K.pi)) • azi j
  nT_price := ((ratio_price h).price.smul (tim_price j)).mono freq_add.ge
  nZ_price := ((ratio_price h).price.smul (azi_price j)).mono freq_add.ge
  nonres k hk gk nz := by
    rw [smul_comm (K.real _), ← smul_add, dotProduct_smul, dotProduct_smul]
    have d := (rad_eq h).div (den_price (pitch_mild i a))
    exact (d.low.mul ((ratio_price h).low.mul (Free.low j i a k hk gk nz))).mono
      (by rw [freq_add]; unfold Freq; karith)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Optics.makeNet
  SmoothBranching.ADS.Ext.T.Disk.Optics.makeFree

/-! ## Preparing an image -/

section
open Ultra ZoomCalc

open scoped Matrix

variable [Request] [Design] [Block]

open Duhamel Luma Set
local notation "D2" => KV 2
local notation "D4" => KV 4
local notation "M4" => KMat 4 4
local notation "η" => keta 4
local notation "M2" => KMat 2 2
open Bridge Ell RawVac

def through (P : M4) : M4 →ₗ[K] M4 where
  toFun Y := Pᵀ * Y * P
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma through_mul (A B Y : M4) :
    through (A*B) Y = through B (through A Y) := by
  simp only [through, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_mul, mul_assoc]

lemma through_price {A Y : M4} {p : ℝ} (a : Price 0 A) (y : Price p Y) :
    Price p (through A Y) := by change Price p (Aᵀ * Y * A); zprice [a, y]

structure Proper (P : M4) : Prop where
  ok : Price 0 P
  aligned : Price metricNote (through P Soft.eta - η)

variable {P : M4}

lemma Proper.push (h : Proper P) {y r} (a : Price r y) :
    Price r (through P y) := through_price h.ok a

lemma seam [Ridge] {θ S H} (h : Valid toll θ S H) : Soft.Seam toll S H where
  width := by zprice []
  sourceS := h.sourceS
  sourceH := h.sourceH
  priceS := price_pi_iff.mpr fun x => (h.priceS x).mono (by zprice [])
  priceH := price_pi_iff.mpr fun x => (h.priceH x).mono (by zprice [])
  zeroS j _ z := h.shoreS (mem_iUnion.mpr ⟨j, _, z, rfl⟩)
  zeroH j _ z := h.shoreH (mem_iUnion.mpr ⟨j, _, z, rfl⟩)

lemma through_joint {P : M4} [ArcTheory] [FourierTheory] {s : Ward.Space} {f : FieldMap}
    {w p} (g : Ward.Page s w f) (wide : ∀ Z ∈ plain, disc (w - rVal) Z ⊆ s.region)
    (b : w - rVal ≤ p) :
    Joint (fun Z ψ => through P (f Z ψ)) p :=
  fun Z z ψ => ((g.joint (wide Z z) ψ).linear (through P)).mono
    (prod_mono (disc_anti b) Subset.rfl)

section
variable [Radii.Spec] [Ridge] [KRespond]
variable [ArcTheory] [FourierTheory] [IntegrationTheory] [ElemTheory]
  [Ridge.Valid] [Atlas.Geometry] [Soft.LogTheory] [Cal.ZoomTheory]
  [Mer.PatchTheory] [KerrK.Theory] [Mer.Socket] [Mer.Theory] [LightTheory] [Soft.World]

lemma prepared {x : Flock} {θ S H} (v : Valid toll θ S H) (g : Quality x toll θ S H)
    (m : Proper P) (j) {c : Chart} (e : c.wind = Round.wind) :
    Plate c (fun Z ψ => through P (x.active S H j Z ψ)) := by
  obtain ⟨p, _, _, core, pk, rv, _⟩ := g.sharp
  have b : Soft.Batch p := ⟨pk, rv⟩
  have a := (b.report (seam v)).state j
  have n := (b.report (Soft.Seam.zero le_rfl)).state j
  let B := Soft.here j (Soft.Forge.naked p)
  have ax : x.soft S H = Soft.globalSolve p S H := by rw [Flock.soft, core]; rfl
  refine {
    reg := by rw [e]; exact (g.active j).reg.linear (through P)
    lift := (g.active j).lifts.linear (through P)
    symm := ?_
    layers := ⟨fun Z => through P (B Z), fun Z ψ => through P (x.hard j Z ψ), ?_⟩
  }
  · exact {
      film := through_joint (g.active j)
        (fun _ z => Soft.halo_disc z (by zprice [])) (by zprice [])
      naked Z z := ((n.hol Z z).mono (disc_anti (by zprice []))).linear (through P)
      thread := through_joint (g.hard j) (fun _ _ => subset_univ _) (by zprice [])
      naked_price Z z := by
        have f := Soft.Forge.ref_near (Soft.halo_price j z) (by zprice [])
        have q : Price metricNote (B Z - Soft.eta) :=
          ((n.rough Z z).mono (by zprice [])).sub_trans (f.mono (by zprice []))
        have i := m.push q
        rw [map_sub] at i
        exact i.sub_trans m.aligned
      peak Z _ ψ := (m.push (g.peak j Z ψ)).mono (by zprice [])
      weak Z z ψ := by
        rw [Flock.active, ax, ← map_add, ← map_sub, add_sub_add_right_eq_sub]
        exact m.push (Soft.Forge.actual_diff b (seam v) (Soft.halo_thin j z))
      pad Z _ u ψ := by rw [g.vanishes j u, Pi.zero_apply, map_zero]
    }
  · intro Z z ψ
    have h : (x.active S H j Z ψ).IsSymm := by
      rw [Flock.active, ax]
      exact (a.symm _ (plain_strip z)).add (g.symm j Z ψ)
    change (Pᵀ * _ * P).IsSymm
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h.eq, mul_assoc]

end

/-! ## Matching the Minkowski form

The atlas has a null frame in the fiber pair; the pencil frame
is diagonal in the computational coordinates. We must account
also for the screw undoing the detuning.
-/

def clockMat : M2 := Matrix.diagonal (vec2 ft fz)

/-- Atlas change for the fiber pair. -/
def clock (d : Screw K) : M2 := Atlas.frame⁻¹ * (Ward.dial d * clockMat)

/-- Full frame change to the atlas. -/
def glass (d : Screw K) (a : Net.Axis K) := diag2 (clock d) a.mat

variable {d : Screw K}

lemma frame_clock (d) : Atlas.frame * clock d = Ward.dial d * clockMat := by
  rw [clock, ← mul_assoc, Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, one_mul]

lemma dial_id (h : d.Mild) : Ward.dial d.unwind * Ward.dial d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Ward.dial, Screw.unwind,
      h.a.low.ne_zero]

lemma clock_link (h : d.Mild) : Ward.spin d * clock d = clockMat := by
  rw [Ward.spin, mul_assoc, frame_clock, ← mul_assoc, dial_id h, one_mul]

lemma clock_price : Price 0 clockMat := by
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact ft_exact.price
  · exact Price.zero
  · exact Price.zero
  · exact fz_exact.price

lemma dial_price (h : d.Mild) : Price 0 (Ward.dial d) :=
  price_matrix_iff.mpr (Ward.frame_dial h).price

lemma axis_price (a : Net.Axis K) : Price 0 a.mat :=
  price_matrix_iff.mpr fun i j => Price.one.of_abs_le ((a.abs_mat i j).trans_eq abs_one.symm)

lemma diag_price {X Y : M2} {p : ℝ} (x : Price p X) (y : Price p Y) : Price p (diag2 X Y) := by
  refine price_matrix_iff.mpr ?_
  intro i j
  fin_cases i
  · exact (Ward.price_stack (x.apply 0) (.zero)).apply j
  · exact (Ward.price_stack (x.apply 1) (.zero)).apply j
  · exact (Ward.price_stack (.zero) (y.apply 0)).apply j
  · exact (Ward.price_stack (.zero) (y.apply 1)).apply j

lemma glass_price (h : d.Mild) (a) : Price 0 (glass d a) :=
  diag_price (by unfold clock; zprice [Atlas.frame_inv_limited.price, dial_price h, clock_price])
    (axis_price a)

lemma dial_near (e : Screw.Close (2*hVal) d 1) : Price sVal (Ward.dial d - 1) := by
  refine Price.mono (price_matrix_iff.mpr fun i j => ?_) (by zprice [] : sVal ≤ 2*hVal)
  fin_cases i <;> fin_cases j
  · exact e.1
  · simp [Ward.dial]
  · exact e.2
  · simp [Ward.dial]

lemma atlas_form : Soft.eta = diag2 (Atlas.fiber 0) 1 := by
  rw [← Soft.ref_zero, Soft.ref, Atlas.metric]
  simp [Mer.atX, Atlas.factor_zero]

lemma mink_form : η = diag2 (keta 2) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

section
open Atlas

private def flat : M2 := Matrix.diagonal (vec2 (-1/3) 9)

private lemma flat_price : Price 0 flat := by
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [flat]
  all_goals zprice []

private lemma aligned : clockMatᵀ * flat * clockMat = keta 2 := by
  simp only [clockMat, Matrix.diagonal_transpose, flat, Matrix.diagonal_mul_diagonal, keta]
  congr 1
  apply ext2
  · have sq : ft ^ 2 = 3 := by rw [ft, ← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    change ft * (-1/3) * ft = -1
    karith [sq]
  · change (1/3:K) * 9 * (1/3) = 1; norm_num

private lemma flat_near : Price sVal (fiberPolar Atlas.rad 0 - flat) := by
  have x : Price sVal (Atlas.rad - 3) := by rw [Atlas.rad, add_sub_cancel_left]; zprice []
  have y : Price sVal Atlas.spin := by unfold Atlas.spin; zprice []
  have l : Low 0 Atlas.rad := rad_sh.low (by norm_num)
  have m : Price sVal (-(2/Atlas.rad) * Atlas.spin) := by zprice [l, y]
  rw [fiberPolar_equator]
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  · change Price _ (-1 + 2/Atlas.rad - -1/3)
    rw [show -1+2/Atlas.rad - -1/3 = -2*(Atlas.rad-3)/Atlas.rad/3 by field_simp [l.ne_zero]; ring]
    zprice [x, l]
  · exact m.sub .zero
  · exact m.sub .zero
  · change Price _ (Atlas.rad^2 + Atlas.spin^2 + 2/Atlas.rad * Atlas.spin^2 - 9)
    rw [add_sub_right_comm, add_sub_right_comm (Atlas.rad^2),
      show Atlas.rad^2 - 9 = (Atlas.rad-3)*(Atlas.rad+3) by karith]
    zprice [x, l, rad_sh.price, y]

private lemma detuned {A X : M2} (a : Price 0 A) (x : Price sVal (X-flat))
    (i : Price sVal (A-1)) : Price sVal (Aᵀ * X * A - flat) := by
  rw [show _ - flat = Aᵀ * (X-flat) * A + Aᵀ * flat * (A-1) + (A-1)ᵀ * flat by
    rw [mul_sub, sub_mul, mul_sub, Matrix.transpose_sub, Matrix.transpose_one,
      sub_mul, mul_one, one_mul]; abel]
  zprice [a, x, i, flat_price]

lemma clock_match (h : d.Mild) (e : Screw.Close (2*hVal) d 1) :
    Price sVal ((clock d)ᵀ * fiber 0 * clock d - keta 2) := by
  have f := detuned (dial_price h) flat_near (dial_near e)
  rw [fiber, mer_zero, vec2_zero, vec2_one, ← aligned]
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc, frame_clock,
    Matrix.transpose_mul, ← mul_assoc, mul_assoc clockMatᵀ, mul_assoc clockMatᵀ,
    ← sub_mul, ← mul_sub]
  zprice [f, clock_price]

end

lemma diag_sub (X X' Y Y' : M2) :
    diag2 X Y - diag2 X' Y' = diag2 (X-X') (Y-Y') := by
  have dh (x y : D2) : stack2 x 0 - stack2 y 0 = stack2 (x-y) 0 :=
    ext4 rfl rfl (sub_self _) (sub_self _)
  have dl (x y : D2) : stack2 0 x - stack2 0 y = stack2 0 (x-y) :=
    ext4 (sub_self _) (sub_self _) rfl rfl
  ext i j
  fin_cases i
  · exact congrFun (dh _ _) j
  · exact congrFun (dh _ _) j
  · exact congrFun (dl _ _) j
  · exact congrFun (dl _ _) j

lemma glass_proper (h : d.Mild) (e : Screw.Close (2*hVal) d 1) (a) :
    Proper (glass d a) where
  ok := glass_price h a
  aligned := by
    change Price metricNote ((glass d a)ᵀ * Soft.eta * glass d a - η)
    rw [glass, atlas_form, diag2_transpose, diag2_mul, diag2_mul, mul_one,
      a.transpose_mul, mink_form, diag_sub, sub_self]
    exact (diag_price (clock_match h e) Price.zero).mono (by zprice [])

/-! ## Realization -/

open Glide Bridge.Gear

/-- Disk, heading cell (central included), pencil orientation. -/
structure Take where
  j : Center
  a : Year.Cell
  o : Bool

abbrev Sheet := D4 → M4

namespace Take
variable (e : Take)

def seat : Seat := ⟨Belt.base (.disk e.j),e.a⟩

lemma turn_basis (U) :
    e.seat.mer U = U 2 • e.seat.axis.e + U 3 • e.seat.axis.f := by
  apply ext2 <;> simp [Seat.mer, bot2, Net.Axis.mat, Net.Axis.e, Net.Axis.f,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

variable [Ridge] [Loop]

omit [Loop] in
lemma origin : e.seat.belt.origin = loc e.j := by rfl

variable [Loop.Layout]

lemma len_price : ExactPrice DVal e.seat.belt.len := by
  simpa using! (ExactPrice.mon DVal).mul
    (ExactPrice.real (Loop.Layout.L_pos (.disk e.j)).ne')

lemma len_pos : 0 < e.seat.belt.len :=
  mul_pos (mon_pos _) ((map_zero _).symm.trans_lt (K.real_strictMono (Loop.Layout.L_pos _)))

variable [Forecast] [Radii.Spec] [Ridge.Valid] [Net] [Free]

def chart := pen e.j e.o e.a e.seat.belt.len e.len_price

lemma warm : Warmth e.chart := ⟨div_pos (mon_pos _) e.len_pos⟩

lemma radial :
    e.chart.ℓ = εZ / K.real (Loop.L (.disk e.j)) := by
  change mon (DVal + εVal) / (mon DVal * _) = _
  rw [mon_add, mul_div_mul_left _ _ (mon_pos DVal).ne']
  rfl

lemma α (U) : e.chart.α * U 1 = e.seat.az U := by
  change (e.seat.belt.len * (1/3)) * _ = _
  rw [← mul_div_assoc, mul_one]; rfl

lemma phase (U) :
    e.chart.phase U = (lamp e.j).phase (e.seat.time U) (e.seat.az U) := by
  funext i
  simp only [Chart.phase, chart, pen, tim, azi, Lamp.phase, Seat.time, Seat.az, lamp, fz, ft,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma span (U) :
    e.chart.ℓ • e.chart.mer U = e.seat.mer U := by
  rw [Chart.mer, smul_add, smul_smul, smul_smul, Chart.x, Chart.y,
    mul_div_cancel₀ _ e.warm.pos.ne', mul_div_cancel₀ _ e.warm.pos.ne', e.turn_basis]
  rfl

lemma mer (U) :
    (lamp e.j).mer (e.chart.mer U) = e.seat.belt.x (e.seat.mer U) := by
  rw [Lamp.mer, Belt.x, e.origin, ← e.span, smul_smul]
  change loc e.j + rZ • _ = _ + (e.seat.belt.len * (rZ / e.seat.belt.len)) • _
  rw [mul_div_cancel₀ _ e.len_pos.ne']

lemma lamp_X (U) :
    (lamp e.j).X (e.chart.mer U) (e.seat.time U) (e.seat.az U) = e.seat.map U := by
  rw [Lamp.X, e.mer]; rfl

omit [Radii.Spec] [Ridge.Valid] [Loop.Layout] [Forecast] [Net] [Free] [Ridge] in
lemma fiber (U) :
    vec2 (e.seat.time U) (e.seat.az U) = e.seat.belt.len • (clockMat *ᵥ top2 U) := by
  apply ext2 <;> simp [Seat.time, Seat.az, clockMat, ft, fz, top2, mul_assoc, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

variable [RawFamily] [KRespond] [Fleet] [Silo.Vista] [Fill.Table] [Gear]
local notation "A(" j ")" => Gear.frame j
local notation "fit(" j ")" => Gear.fits j plain

def prismMat := glass (screw e.j) e.seat.axis

def focus (U) := Ward.focus (lamp e.j) A(e.j) (e.chart.mer U) (e.seat.time U) (e.seat.az U)

omit [Net] [Free] [Loop.Layout] in
section

lemma mild : (screw e.j).Mild := by
  rw [lock]; exact Round.cog_mild _ (quality.detune _)

lemma proper : Proper e.prismMat :=
  glass_proper e.mild (by rw [lock]; exact Round.cog_close _ (quality.detune _)) _

lemma align : A(e.j) * clock (screw e.j) = clockMat := clock_link e.mild

end

lemma focus_dom {U} (p : e.chart.mer U ∈ plain) :
    e.focus U ∈ Atlas.domain :=
  Ward.focus_dom _ ((ready e.j).mer p) _ _

lemma cart (U) : Ward.cart A(e.j) (e.focus U) = e.seat.map U :=
  (fit(e.j).frame.cart_focus ..).trans (e.lamp_X U)

lemma polar (U) :
    Ward.polar A(e.j) (e.focus U) =
      e.seat.belt.polar (e.seat.time U) (e.seat.az U) (e.seat.mer U) := by
  rw [Ward.polar, focus, Ward.focus, top2_stack2, fit(e.j).frame.right,
    bot2_stack2, e.mer]
  rfl

lemma jac (U) :
    e.seat.frame U = Ward.jac A(e.j) (e.focus U) * e.prismMat := by
  rw [Ward.jac, e.polar, focus, Ward.focus, bot2_stack2, e.mer,
    Seat.frame, Seat.rot, Belt.frame, mul_assoc, mul_assoc, prismMat, glass, diag2_mul, diag2_mul,
    e.align, mul_one]
  rfl

lemma focus_affine :
    e.focus = fun U => stack2 0 e.seat.belt.origin + e.seat.belt.len • (e.prismMat *ᵥ U) := by
  funext U
  rw [focus, Ward.focus, e.fiber, ← e.align, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, fit(e.j).frame.left, e.mer, Belt.x, prismMat, glass, diag2_mulVec]
  exact ext4 (zero_add _).symm (zero_add _).symm rfl rfl

lemma stable (U w) : Bow.Stable w U e.focus := by
  rw [e.focus_affine]
  refine ⟨(Hol.const _).add ((Hol.const _).smul ((Hol.const _).mulVecZ .id)), ?_⟩
  rintro V ⟨q, h, b⟩
  refine ⟨_, h, ?_⟩
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mulVec_sub]
  zprice [e.len_price, e.proper.ok, b]

variable [Atlas.Geometry] {U : D4} {w : ℝ}

lemma stable_X (p : e.chart.mer U ∈ plain) (h : 0 ≤ w) : Bow.Stable w U e.seat.map := by
  have g : Bow.Stable w (e.focus U) (Ward.cart A(e.j)) :=
    ⟨(fit(e.j).frame.cart_hol (e.focus_dom p)).mono (disc_anti h),
      (fit(e.j).frame.cart_disc h (e.focus_dom p)).mapsTo⟩
  rw [show e.seat.map = fun V => Ward.cart A(e.j) (e.focus V) from (funext e.cart).symm]
  exact g.comp (e.stable ..)

lemma jac_price (p : e.chart.mer U ∈ plain) : Price 0 (e.seat.frame U) := by
  rw [e.jac]
  simpa using (fit(e.j).frame.jac_frame (e.focus_dom p)).price.mul e.proper.ok

lemma jac_hol (p : e.chart.mer U ∈ plain) :
    Hol e.seat.frame (disc 0 U) := by
  rw [funext e.jac]
  exact ((fit(e.j).frame.jac_hol (e.focus_dom p)).comp
    (e.stable ..).hol (e.stable ..).maps).mul (.const _)

end Take

/-! ## From realization to sharp criterion -/

lemma hue_stable (v) : Bow.Stable 0 v Lamp.hue := by
  unfold Lamp.hue
  exact Bow.Stable.pi fun i => by
    fin_cases i
    · exact Bow.Stable.id.apply _
    · exact Bow.Stable.id.apply _

variable [Radii.Spec] [Ridge] [RawFamily] [KRespond] [Forecast] [Glide.Loop]
  [Glide.Fleet] [Silo.Vista] [Fill.Table] [Gear]
local notation "fit(" j ")" => Gear.fits j plain

def paper (j : Center) (φ : D2) : Sheet := Ward.weatherMetric (key j) (venue (.disk j)) φ

def pane (j : Center) := Ward.pane (lamp j) (Gear.frame j)

/-- View from the Atlas pane of any computational tensor. -/
def view (j : Center) (G : Sheet) (Z t z) :=
  through (pane j Z z) (G ((lamp j).X Z t z))

lemma view_paper [Atlas.Geometry] (j) (φ) {Z} (p : Z ∈ plain) (t z) :
    view j (paper j φ) Z t z =
      fire.active j Z (φ + (lamp j).phase t z) :=
  (((Gear.realizes j).shows fit(j) (Gear.right j)).at_X fit(j) p t z φ).symm

lemma quiet_paper [Atlas.Geometry] (j) (φ) {Z} (p : Z ∈ plain) (r : ¬ Ring Z) (t z) :
    view j (paper j φ) Z t z = fire.active j Z 0 := by
  rw [view_paper _ _ p]
  exact (quality.active j).reg.soft p r _

/-- A copy close to the venue, perfect in the core, quiet off the ring. -/
structure Print (j : Center) (G : KV 3 → Sheet) (w : ℝ) : Prop where
  fee : 2*toll ≤ w
  width (v X) : Hol (G v) (disc w X)
  faint (v X) : Price (4*w) (G v X - paper j (Lamp.hue v) X)
  core {Z} : Price 0 Z → ∀ v t z, G v ((lamp j).X Z t z) = paper j (Lamp.hue v) ((lamp j).X Z t z)
  quiet {Z} : Z ∈ plain → ¬ Ring Z → ∀ v t z, view j (G v) Z t z = view j (G 0) Z 0 0

namespace Take
variable [Ridge.Valid] [Loop.Layout] [Net] [Free] [Atlas.Geometry] (e : Take)

def stock : FieldMap :=
  fun Z ψ => through e.prismMat (fire.active e.j Z ψ)

omit [Radii.Spec] [RawFamily] [KRespond] [Forecast] [Fleet] [Silo.Vista] [Fill.Table] [Gear]
  [Ridge.Valid] [Loop.Layout] [Net] [Free] [Atlas.Geometry] in
lemma pull (g U) :
    e.seat.metric g U = through (e.seat.frame U) (g (e.seat.map U)) := rfl

lemma pull_eq (g U) :
    e.seat.metric g U =
      through e.prismMat (view e.j g (e.chart.mer U) (e.seat.time U) (e.seat.az U)) := by
  rw [pull, view, e.jac, through_mul, focus, fit(e.j).frame.jac_focus, e.lamp_X]
  rfl

variable {U : D4}

lemma image (φ) (p : e.chart.mer U ∈ plain) :
    e.seat.metric (paper e.j φ) U = showAt e.chart e.stock φ U := by
  rw [e.pull_eq, view_paper _ _ p, showAt, stock, e.phase]

variable {G : KV 3 → Sheet} {w : ℝ}

lemma coat (h : Print e.j G w) (v) :
    Glaze e.chart e.stock (Lamp.hue v) (e.seat.metric (G v)) w where
  fee := h.fee
  hol p := by
    have i : 0 ≤ w := by zprice [h.fee]
    have a := (e.jac_hol p).mono (disc_anti i)
    have b := e.stable_X p i
    have x := (a.transposeZ.mul ((h.width v _).comp b.hol b.maps)).mul a
    exact x
  weak p := by
    rw [← e.image _ p, pull, pull, ← map_sub]
    exact through_price (e.jac_price p) (h.faint v _)
  match_core m := by
    rw [← e.image _ (plain_price m), pull, pull, ← e.lamp_X, h.core m]

lemma quiet (h : Print e.j G w) {V} (p : e.chart.mer U ∈ plain)
    (r : ¬ Ring (e.chart.mer U)) (m : e.chart.mer U = e.chart.mer V) (v v') :
    e.seat.metric (G v) U = e.seat.metric (G v') V := by
  rw [e.pull_eq, e.pull_eq, ← m, h.quiet p r v, h.quiet p r v']

lemma rigid (h : Print e.j G w) {V v v'} (p : e.chart.mer U ∈ plain)
    (m : e.chart.mer U = e.chart.mer V)
    (n : Lamp.hue v + e.chart.phase U = Lamp.hue v' + e.chart.phase V) :
    e.seat.metric (G v) U = e.seat.metric (G v') V := by
  by_cases r : Ring (e.chart.mer U)
  · rw [(e.coat h v).match_core r.price,
        (e.coat h v').match_core (m ▸ r.price), showAt, showAt, m, n]
  exact e.quiet h p r m v v'

variable [ArcTheory] [FourierTheory] [IntegrationTheory] [ElemTheory]
  [Soft.LogTheory] [Cal.ZoomTheory]
  [Mer.PatchTheory] [KerrK.Theory] [Mer.Socket] [Mer.Theory] [LightTheory] [Soft.World]

lemma plate : Plate e.chart e.stock :=
  prepared Gear.valid Gear.quality e.proper _ rfl

lemma glaze_paper (φ) :
    Glaze e.chart e.stock φ (e.seat.metric (paper e.j φ)) (2*toll) :=
  e.plate.glaze le_rfl (fun _ => e.image φ)

lemma glaze :
    Glaze e.chart e.stock 0 (e.seat.metric (venue (.disk e.j))) (2*toll) := by
  rw [← Ward.weather_zero (key e.j) (venue (.disk e.j))]
  exact e.glaze_paper 0

lemma portrait (h : Print e.j G w) :
    Portrait e.chart e.stock Lamp.hue (fun v => e.seat.metric (G v)) w :=
  ⟨e.plate, hue_stable, e.coat h, fun p r => e.quiet h p r rfl⟩

end Take

/-! ## Quiet across the weather -/

omit [Radii.Spec] [Ridge] [RawFamily] [KRespond] [Forecast]
  [Glide.Loop] [Glide.Fleet] [Silo.Vista] [Fill.Table] [Gear] in
lemma through_inj {A} (f : Ward.Frame A) : Function.Injective (through A) := by
  have i Y : through A⁻¹ (through A Y) = Y := by
    rw [← through_mul, Matrix.mul_nonsing_inv _ f.unit]
    change (1:M4)ᵀ * Y * 1 = Y
    simp
  exact Function.LeftInverse.injective (g := through A⁻¹) i

omit [Radii.Spec] [Ridge] [RawFamily] [KRespond] [Forecast]
  [Glide.Loop] [Glide.Fleet] [Silo.Vista] [Fill.Table] [Gear] in
lemma rotate_iff (b : K) (X Y : M4) :
    through (AxK.rotM b) X = Y ↔ X = AxK.rotM b * Y * (AxK.rotM b)ᵀ := by
  rw [← Ward.az_m 0]
  generalize Rotate.Iso.az 0 b = g
  change g.mᵀ * _ * g.m = _ ↔ _
  have o : g.m * g.mᵀ = 1 := mul_eq_one_comm.mp g.orth
  constructor
  · intro e
    rw [← e, ← mul_assoc, ← mul_assoc, o, one_mul, mul_assoc, o, mul_one]
  · intro e
    rw [e, ← mul_assoc, ← mul_assoc, g.orth, one_mul, mul_assoc, g.orth, mul_one]

variable [AxK.Theory] [Atlas.Geometry] {j : Center} {Z : D2}

omit [AxK.Theory] in
lemma pane_frame (p : Z ∈ plain) (z) : Ward.Frame (pane j Z z) :=
  fit(j).frame.pane_frame ((ready j).mer p) _

omit [AxK.Theory] in
lemma pane_yaw (j Z z b) :
    pane j Z (z+b) = AxK.rotM b * pane j Z z :=
  fit(j).frame.pane_rot ..

lemma view_yaw (p : Z ∈ plain) (G t z b) :
    view j G Z t (z+b) = view j G Z t z ↔
      G (AxK.rot b ((lamp j).X Z t z)) =
        AxK.rotM b * G ((lamp j).X Z t z) * (AxK.rotM b)ᵀ := by
  rw [view, view, pane_yaw, through_mul, Lamp.X_yaw,
    (through_inj (pane_frame p z)).eq_iff, rotate_iff]

lemma view_tick (p : Z ∈ plain) (G t z a) :
    view j G Z (t+a) z = view j G Z t z ↔
      G (AxK.shiftT a ((lamp j).X Z t z)) = G ((lamp j).X Z t z) := by
  rw [view, view, Lamp.X_tick, (through_inj (pane_frame p z)).eq_iff]

lemma view_weather (j Z G R φ t z) :
    view j (Ward.weatherMetric R G φ) Z t z =
      view j G Z (t + (R *ᵥ φ) 0) (z + (R *ᵥ φ) 1) := by
  simp only [view, Ward.weatherMetric, Ward.motion, Ward.az_pos, Ward.az_m]
  rw [Lamp.X_yaw, Lamp.X_tick, pane_yaw, through_mul]
  rfl

/-- Does the Cartesian update preserve the two symmetries
whenever present? -/
structure Tied (G H : Sheet) : Prop where
  tick {a X} : G (AxK.shiftT a X) = G X → H (AxK.shiftT a X) = H X
  yaw {b X} :
    G (AxK.rot b X) = AxK.rotM b * G X * (AxK.rotM b)ᵀ →
    H (AxK.rot b X) = AxK.rotM b * H X * (AxK.rotM b)ᵀ

lemma Tied.quiet {G} (h : Tied (venue (.disk j)) G)
    (p : Z ∈ plain) (r : ¬ Ring Z) (R φ t z) :
    view j (Ward.weatherMetric R G φ) Z t z = view j G Z 0 0 := by
  have m (t z) : view j (venue (.disk j)) Z t z = fire.active j Z 0 := by
    have e := quiet_paper j 0 p r t z
    rwa [paper, Ward.weather_zero] at e
  rw [view_weather]
  suffices ∀ a b, view j G Z (0+a) (0+b) = view j G Z 0 0 by
    simpa only [zero_add] using this (t+_) (z+_)
  intro a b
  exact ((view_yaw p _ _ _ _).mpr (h.yaw ((view_yaw p _ _ _ _).mp
    ((m ..).trans (m ..).symm)))).trans
      ((view_tick p _ _ _ _).mpr (h.tick ((view_tick p _ _ _ _).mp
        ((m ..).trans (m ..).symm))))

end

/-! ## The numerical and sharp certificates -/

section
open Ultra ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block]

open Duhamel

section
variable [ArcTheory] {c : Chart} {F : FieldMap} {U : KV 4} {m : Bow.Mount K}
  {φ : KV 2} {γ : Sheet} {w : ℝ}

omit [ArcTheory] in
lemma in_plain (c : Chart) (b : Bow.mer U ≤ 3.6) :
    c.mer U ∈ plain :=
  plain_of_four _ (b.trans (by karith))

lemma Glaze.sound (h : Glaze c F φ γ w) (a : Plate c F) (b : Bow.mer U ≤ 3.6) :
    Notes U (0.62*hVal) (0.62*hVal) (-0.36*hVal) γ silence :=
  (h.play (in_plain _ b) a).jets.mono (by zprice []) (by zprice []) (by zprice [])

lemma Glaze.coast (h : Glaze c F φ γ w) (a : Plate c F) (f : Facing c m)
    (b : Bow.mer U ≤ 3.6) (d : 1.25*m.ℓ ≤ Bow.mer U) (i j) :
    Price (0.62*hVal) (Bow.pd i (Bow.pd j γ) U) := by
  rw [← f.span] at d
  exact ((h.quiet (in_plain _ b) a f.toWarmth (by karith [d, f.pos])).jets.two i j).mono
    (by zprice [])

variable [FourierTheory] [ElemTheory]

lemma Record.calm {G R} (h : Record c m G R φ γ w)
    (b : Bow.mer U ≤ 3.6) (y : |U 3| ≤ 0.61*m.ℓ) :
    Calm m γ (gauge c R φ) U := by
  rw [← h.span] at y
  have i : 0.62*hVal ≤ gaugeNote := by zprice []
  have a := (h.grad y).mono i i (by zprice [] : -0.36*hVal ≤ _)
  have r := (h.residual (b.trans (by karith)) y).mono i i i
  exact ⟨by simpa using a.zero, a.one, a.two, by simpa using r.zero, r.one, r.two⟩

variable [IntegrationTheory] [Solver]

lemma Glaze.kino (h : Glaze c F φ γ w) (a : Plate c F) (f : Facing c m) : Kino m γ where
  metric b := (h.sound a b).zero
  deriv b := (h.sound a b).one
  second b := (h.sound a b).two
  outer b d := h.coast a f b (d.trans (Bow.mer_box le_rfl).2)
  inner _ := by
    obtain ⟨R, g⟩ := a.record f h
    have r := g.optic.rich
    exact ⟨_, ⟨g.lift_gauge r φ, fun U => (g.hol_gauge r φ U).mono (disc_anti (by zprice []))⟩,
      price_pi_iff.mpr (fun U => (g.price_gauge r φ U).mono (by zprice [])),
      fun _ => g.calm⟩

lemma Portrait.reel {g} (h : Portrait c F Lamp.hue g w) (f : Facing c m)
    (rigid : ∀ {U V}, c.mer U ∈ plain → c.mer U = c.mer V → ∀ {v v'},
      Lamp.hue v + c.phase U = Lamp.hue v' + c.phase V → g v U = g v' V) :
    Reel m c g where
  kino v := (h.coat v).kino h.toPlate f
  coast b d v := (h.coat v).coast h.toPlate f b d
  rate b v _ := h.rate (in_plain _ b) v
  rate_deriv b i v _ := h.rate_pd (in_plain _ b) v i
  metric := metric_change h.metric (by
    intro t p
    change viewed c F t = (Disk.couple g t)⁻¹
    rw [viewed, Disk.couple, (h.coat _).match_core p.1.1.price, Lamp.hue_addSeat])
  rigid b d _ _ := rigid (in_plain _ b) d
  soft b := h.soft (in_plain _ b)

end

open Bridge Ell Glide

variable [Forecast] [Radii.Spec] [Ridge] [Ridge.Valid] [Loop] [Loop.Layout] [Net] [Free]

lemma Take.casting (e : Take) :
    Casting (Gear.lamp e.j) e.seat e.o e.chart :=
  ⟨rfl, rfl, e.radial, rfl, e.α, rfl, e.phase⟩

lemma Take.facing (e : Take) :
    Facing e.chart (e.seat.mount e.o) :=
  ⟨e.warm, rfl, e.radial, by
    have b := Net.range e.o e.a
    have x := K.real_strictMono.monotone b.1
    have y := K.real_strictMono.monotone b.2
    norm_num [map_ofNat] at x y
    exact ⟨(by karith : (-0.08:K) = -(2/25)).trans_le x, y.trans_eq (by karith)⟩⟩

variable [Silo.Vista] [RawFamily] [KRespond] [Fleet] [Fill.Table] [Gear]
variable [ArcTheory] [FourierTheory] [IntegrationTheory] [ElemTheory]
  [Atlas.Geometry] [Soft.LogTheory] [Cal.ZoomTheory]
  [Mer.PatchTheory] [KerrK.Theory] [Mer.Socket] [Mer.Theory] [LightTheory] [Soft.World] [Solver]

lemma makeKinoTheory : KinoTheory where
  here := by
    rintro ⟨⟨mag, lane⟩, a⟩ n e o
    change mag = .base at e
    subst mag
    cases lane with
    | main => exact (n rfl).elim
    | disk j =>
      let t : Take := ⟨j, a, o⟩
      exact t.glaze.kino t.plate t.facing

lemma Print.plays {j G w} (h : Print j G w) :
    Plays (Gear.lamp j) (Belt.base (.disk j)) G := by
  rintro ⟨b, a⟩ n o
  change b = _ at n
  subst b
  let t : Take := ⟨j, a, o⟩
  exact ⟨_, t.casting, (t.portrait h).reel t.facing (fun p m => t.rigid h p m)⟩

open Fill Fill.Birth Stage Stage.Scenario Silo

variable [Script] [Bell] [AlmanacTables] [Aperture] [Cap] [Echo]
  [Entry] [Warden.RepairTheory] [AxK.Theory] [Forecast.Ready]

lemma makeReelTheory : ReelTheory where
  plays j h c := by
    let R := Gear.key j
    have b : 4*stout ≤ budget := by
      dsimp only [budget, Slip.f, Menu.K]
      rw [h.x, h.page]
      eprice []
    have e : Scenario.venue = Bridge.venue (.disk j) := h.venue_eq
    have k v : paper j (Lamp.hue v) = ground R v := by rw [ground, e]; rfl
    have q : Tied (Bridge.venue (.disk j)) vault := by
      rw [← e]
      exact ⟨h.repair.time, h.repair.axial⟩
    have u := h.broad_vault R (Gear.right j).price
    apply Print.plays (w := stout)
    exact {
      fee := by eprice []
      width v X := by
        have a := (u.hol (Lamp.hue v, X)).comp ((Hol.const _).pair .id)
          (fun _ d => High.pair (show _ ∈ disc _ _ from mem_disc_self) d)
        exact a
      faint v X := by rw [k]; exact (((h.near_budget R).apply v).apply X).mono b
      core p v t z := by rw [k]; exact h.nom_outer (c.core h p t z).2 R v
      quiet p r v t z := (q.quiet p r R _ _ _).trans (q.quiet p r R _ _ _).symm
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Optics.makeKinoTheory
  SmoothBranching.ADS.Ext.T.Disk.Optics.makeReelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Optics
