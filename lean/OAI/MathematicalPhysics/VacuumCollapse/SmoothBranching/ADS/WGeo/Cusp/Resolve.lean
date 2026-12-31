module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Stations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-! # Belt resolution

ADS hgeo. Leading crease profiles for a posed primary. We use the
state control from the partial primary solve: in suitable variables
the packets are very close to their corresponding binding states.
And the majority binding state is close to a squeezed Gaussian.

Applying this to the `hum` (regularized sign), the majority profiles
are error-function shaped; minority is negligible because of its low
energy. We get Schwartz precision for the underlying densities. We
need more than qualitative control to tune the slope in the primary
solve. Our target is errors smaller than `Pose.haze^2`, with the
Gaussian profiles and parameters still in K.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ext ZoomCalc.KGrow

open Pack Wave.Mem ZoomCalc

open Wave Ultra

-- Shared context

set_option linter.unusedSectionVars false

section
variable [Zoom] {x y z : K} {a : ℝ}

theorem vanish (hx : High 0 (x-y)) (hy : Shadows y a) : Shadows x a :=
  repaint hy (tiny.mp hx.shadows)

theorem same_unit (hx : Shadows x a) (ha : a ≠ 0) : x ≐ₖ 1 := by
  have g := mild.mp (hx.inv ha).limited
  exact ⟨mild.mp hx.limited, by kgrow [g,hx.ne_zero ha]⟩

variable [SobTheory] {b : Budget} {u v : Y → KC}

theorem Cap.light (h : Cap b x u) (hy : y ≲ₖ[b] 1) : Cap b x (y • u) := by
  simpa only [one_mul] using h.scale hy

theorem Cap.unit (h : Cap b 1 u) (hy : y ≲ₖ[b] x) : Cap b x (y • u) := by
  simpa only [mul_one] using h.scale hy

theorem Cap.sub (h : Cap b x u) (g : Cap b x v) : Cap b x (u - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    h.add (g.light (y:= -1) KBound.rfl.neg)

theorem Cap.adjust (h : Cap b x u) (g : x ≺ₖ[b] y) : Cap .base y u :=
  Cap.mk h.band (fun j => (((h.sobs j).trans_strict g).mono b.base_le).bound)

theorem Cap.of_price [KIPTheory] (h : Band 0 u) (ha : 0 < a) (hp : Price a u) (hx : Low 0 x) :
    Cap .base x u := by
  refine Cap.mk h (fun j => ?_)
  have s : Price a (sob j u) := by
    simpa only [mul_zero, sub_zero] using price_sob h le_rfl (by simpa using h.price_knorm2 hp) j
  exact KBound.of_abs_le ((s.high ha).abs_lt hx).le

end

variable [Request] [Design] [Block] [Book] [Loom] [PoseTheory]

/-! ## Pose scales -/

open PoseTheory
open Pose (major minor)

theorem delta_eq : slipRoot = Pose.haze ^ 128 := by
  have e : slip = (Pose.haze ^ 128) ^ 8 := by rw [← pow_mul]; exact haze_pow.symm
  rw [slipRoot, e, K.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num),
    K.exp_log (pow_pos haze_pos _)]

theorem soft_haze : Pose.haze ≺ₖ 1 :=
  tiny.mp (shadows_zero_iff.mpr fun x hx => by rw [abs_of_pos haze_pos]; exact haze_small x hx)

theorem delta_tiny : slipRoot ≺ₖ 1 := by rw [delta_eq]; kgrow [soft_haze]

theorem delta_haze : slipRoot ≺ₖ Pose.haze^2 := by
  rw [delta_eq]; kgrow [soft_haze,haze_pos]

theorem delta_price : ExactPrice 0 slipRoot := by rw [delta_eq]; zprice [PoseTheory.haze_price]

theorem delta_fog : slipRoot ≐ₖ[haze] 1 := by
  have e : slipRoot ^ 8 = slip := by rw [delta_eq, ← pow_mul]; exact haze_pow
  kgrow [e,haze_slip_inv,slip_pos,delta_tiny]

theorem logPlume : 1 ≺ₖ[haze] Pose.logPlume := by
  rw [logPlume_eq]
  kgrow [haze_logSize,show 0 < 1-a₀ from scale_pos]

def allot (e : Side) : ℝ := if e.2 then 0 else book.factor * book.m e.1

def share (e : Side) := K.real (allot e)

theorem share_major (i) : share (major i) = Pose.mass i := rfl

theorem allot_minor (i) : allot (minor i) = 0 := rfl

theorem share_minor (i) : share (minor i) = 0 := map_zero _

theorem mass_sh (i) : Shadows (Pose.mass i) (book.factor * book.m i) := .real _

theorem mass_bd (i) : Pose.mass i ≲ₖ 1 := mild.mp (mass_sh i).limited

def spanR (i : Chamber) := book.T i ^ 2 + book.R i ^ 2

def span (P : Pose) (i : Chamber) := P.T i ^ 2 + Pose.R i ^ 2

theorem spanR_pos (i) : 0 < spanR i :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (book_good.R_pos i) _)

abbrev Valid := Pose.Valid

namespace Valid

variable {P : Pose} (h : Valid P)
include h

theorem time_sh (i) : Shadows (P.T i) (book.T i) :=
  shadows_iff.mpr fun _ hx => (h.time i).trans_lt (haze_small _ hx)

theorem span_sh (i) : Shadows (span P i) (spanR i) :=
  ((h.time_sh i).pow 2).add ((Shadows.real _).pow 2)

theorem b (i) : P.b i ≲ₖ 1 := by
  have l := h.lo i
  have u := h.hi i
  unfold Pose.targetB at l u
  kgrow [l,u]

theorem minor_small (i) : P.energy (minor i) ≺ₖ[haze] 1 := by
  change Pose.mass i * (P.b i / Pose.logPlume) ≺ₖ[haze] 1
  kgrow [mass_bd i,h.b i,logPlume]

theorem major_err (i) : P.energy (major i) - Pose.mass i ≺ₖ[haze] 1 := by
  rw [← energy_total P, ← neg_sub, add_sub_cancel_left]
  kgrow [h.minor_small i]

theorem energy_sh (e) : Shadows (P.energy e) (allot e) := by
  rcases e with ⟨i,_|_⟩
  · exact repaint (mass_sh i) ((h.major_err i).mono haze.base_le)
  · exact tiny.mpr ((h.minor_small i).mono haze.base_le)

theorem amp (e) : K.sqrt (P.energy e / 2) ≲ₖ 1 :=
  mild.mp (((h.energy_sh e).div (.ofNat _) (by norm_num : (2 : ℝ) ≠ 0)).sqrt.limited)

theorem amp_err (i) : K.sqrt (P.energy (major i) / 2) - K.sqrt (Pose.mass i / 2) ≲ₖ slipRoot := by
  let a := K.sqrt (P.energy (major i) / 2)
  let b := K.sqrt (Pose.mass i / 2)
  have e : (a+b)*(a-b) = (P.energy (major i) - Pose.mass i)/2 := by
    rw [← sq_sub_sq, K.sq_sqrt (div_nonneg (energy_pos h _).le zero_le_two),
      K.sq_sqrt (div_nonneg (mass_pos _).le zero_le_two), sub_div]
  have g : a-b ≺ₖ[haze] 1 := by
    kgrow [e,h.major_err i,show 0 ≤ a from K.sqrt_nonneg _, show 0 ≤ b from K.sqrt_nonneg _]
  exact ((g.trans_bound delta_fog.2).mono haze.base_le).bound

end Valid

/-! ## Displacement widths -/

def size (e : Side) := K.sqrt (|Pose.beta e| * Pose.f e)

theorem size_sq (e) : size e ^ 2 = |Pose.beta e| * Pose.f e :=
  K.sq_sqrt (mul_nonneg (abs_nonneg _) (f_pos e).le)

theorem size_pos (e) : 0 < size e :=
  K.sqrt_pos.mpr (mul_pos (abs_pos.mpr (beta_price e).ne_zero) (f_pos e))

theorem size_err (i) : Price scale (size (major i) - K.real (book.ip i)) := by
  have t := (Shadows.real _).pos (book_good.ip_pos i)
  have e : K.real (book.ip i)^2 = |Pose.beta (major i)| * Pose.aim (major i) := by
    have p := (Shadows.real _).pos (book_good.R_pos i)
    change _ = |K.real (book.R i)| * K.real (book.ip i ^ 2 / book.R i)
    rw [abs_of_pos p, map_div₀, map_pow, mul_div_cancel₀ _ p.ne']
  have g : Price scale (size (major i)^2 - K.real (book.ip i)^2) := by
    rw [size_sq, e, ← mul_sub]
    exact pml (beta_price _).abs.price ((f_err _).mono (by unfold scale; eprice []))
  rw [sq_sub_sq] at g
  have k : Low 0 (size (major i) + K.real (book.ip i)) :=
    ((Shadows.real _).low (book_good.ip_pos i).ne').of_abs_le
      (by rw [abs_of_pos t]; exact (le_add_of_nonneg_left (size_pos _).le).trans (le_abs_self _))
  have a := g.div k
  rwa [sub_zero, mul_div_cancel_left₀ _ k.ne_zero] at a

theorem size_sh (i) : Shadows (size (major i)) (book.ip i) :=
  vanish ((size_err i).high scale_pos) (.real _)

theorem size_minor (i) : size (minor i) ≐ₖ[haze] 1 := by
  have s : slip ≐ₖ[haze] 1 := by
    have e : slipRoot ^ 8 = slip := by rw [delta_eq, ← pow_mul]; exact haze_pow
    rw [← e]
    kgrow [delta_fog]
  have a : Pose.aim (minor i) ≐ₖ[haze] 1 := by
    change slip^2 * K.real (book.fm i) ≐ₖ[haze] 1
    kgrow [s, book_good.fm_pos i]
  have g : Pose.f (minor i) ≐ₖ[haze] 1 := by
    kgrow [a,(f_err (minor i)).high (show 0 < 2*(1-a₀) by eprice [])]
  change K.sqrt (|-K.real (book.R i)| * _) ≐ₖ[haze] 1
  kgrow [g,f_pos (minor i),book_good.R_pos i]

def softWidth := (K.sqrt (K.real squeeze))⁻¹

theorem soft_pos : 0 < softWidth :=
  inv_pos.mpr (K.sqrt_pos.mpr ((Shadows.real _).pos squeeze_pos))

theorem soft_sq : softWidth^2 = (K.real squeeze)⁻¹ := by
  rw [softWidth, inv_pow, K.sq_sqrt ((Shadows.real _).pos squeeze_pos).le]

def width (P : Pose) (b : Coast) (i : Chamber) :=
  (dial P b (major i)).sigma softWidth

section
namespace Dial.Ready

variable {d : Dial} (h : d.Ready plume)
include h

theorem second_mul :
    d.second * d.size = 2 * (d.α * d.u) * |d.β| / d.N := by
  have s : d.size^2 = |d.β| * d.f :=
    K.sq_sqrt (mul_nonneg (abs_nonneg _) h.pos.le)
  rw [second, mul_assoc, ← sq, s, Dial.b]
  have hf := h.pos.ne'
  have hn := h.N.ne_zero
  field_simp

theorem second_sq :
    d.second^2 * d.size^2 = ((2*d.u)^2 * d.v^2) / d.N^2 := by
  rw [← mul_pow, h.second_mul, div_pow, mul_pow, sq_abs, Dial.v]
  congr 1; ring

theorem first_sq :
    d.first^2 * d.size^2 = (d.v^2 - d.u^2)^2 / d.N^2 := by
  rw [first, ← mul_pow, div_mul_cancel₀ _ h.size_pos.ne', Dial.a, div_pow, sub_sq_comm]

theorem gauge_eq : d.gauge = d.size⁻¹ := by
  apply (sq_eq_sq₀ (KC.abs_nonneg _) (inv_pos.mpr h.size_pos).le).mp
  apply mul_right_cancel₀ (pow_ne_zero 2 h.size_pos.ne')
  rw [KC.sq_abs, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h.size_pos.ne')]
  simp only [KC.normSq_apply, KC.mk_re, KC.mk_im]

  rw [add_mul, h.first_sq, h.second_sq, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h.N.ne_zero)]
  rw [Dial.N]; ring

theorem resolution :
    d.sigma softWidth * d.size =
      K.sqrt (((2*d.u)^2 * d.v^2 * K.real squeeze +
        (d.v^2 - d.u^2)^2 / K.real squeeze) / d.N^2) := by
  rw [← K.sqrt_sq (mul_nonneg (h.sigma_pos soft_pos.ne').le h.size_pos.le)]
  congr 1
  rw [mul_pow, sigma, K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    mul_pow, div_pow, soft_sq, div_inv_eq_mul, add_mul, mul_right_comm, h.first_sq,
    mul_right_comm _ (K.real squeeze), h.second_sq]
  ring

end Dial.Ready
end

theorem day_u (P : Pose) (e) : (lamp P e).day.u = P.T e.1 := Beacon.land_u ..
theorem day_v (P : Pose) (e) : (lamp P e).day.v = Pose.beta e := Beacon.land_v ..

theorem beta_sq (e) : Pose.beta e ^ 2 = Pose.R e.1 ^ 2 := by
  unfold Pose.beta; split
  · rw [neg_sq]
  · rfl

theorem day_N (P : Pose) (e) : (lamp P e).day.N = span P e.1 := by
  rw [Dial.N, day_u, day_v, beta_sq, span]

theorem Valid.primary_width {P : Pose} (h : Valid P) (i) :
    Shadows (Primary.width P i) (book.width i) := by
  have t := h.time_sh i
  have r : Shadows (Pose.R i) (book.R i) := .real _
  have g := Shadows.real book.g
  exact (((((((Shadows.ofNat 2).mul t).pow 2).mul (r.pow 2)).mul g).add
    ((((r.pow 2).sub (t.pow 2)).pow 2).div g book_good.g_pos.ne')).div
      ((h.span_sh i).pow 2) (pow_ne_zero 2 (spanR_pos i).ne')).sqrt.div (.real _) (book_good.ip_pos i).ne'

/-! ## Primary at a pose -/

variable [UniformPair]

structure Display (P : Pose) (X : Sheaf) : Prop where
  focus : Focus P scale X
  energy (e) : mass X e = P.energy e
  band (e j) : Band 0 (part P e j X 0)
  error (e j) : Price scale (part P e j X 0 - K.sqrt (P.energy e / 2) • UniformPair.u e)

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [KGeom]
  [KIPTheory] [PhaseTheory] [QuadTheory] [SobTheory] [Kinematics]
  [TubeTheory] [MomentTheory] [OpticTheory] [Pack.PolarTheory] [Jensen]
  [ShutterTheory] [Through] [ThroughTheory]

namespace Display

variable {P : Pose} {X : Sheaf}

theorem posed {S : KS2 → K} {s : Stem} {d : GeoVec} (hp : Valid P)
    (g : Posed P S s d) : Display P s.X where
  focus := {
    valid := hp
    width := ⟨le_rfl, by unfold scale; eprice []⟩
    fits := g.can ▸ g.ready.fits.X
    axial := fun θ => congrArg Bud.X (g.pole.axial θ)
    carrier := g.carrier
    norm := g.norm
  }
  energy := g.energy
  band e j := (g.web e j).band 0
  error e j := g.error e j 0

variable (h : Display P X)
include h

theorem valid : Valid P := h.focus.valid

theorem ok (b e) :
    Dial.Show scale 0 plume (dial P b e) (slide P X e) (slide P X e) :=
  h.focus.dial_ok b e

theorem day (e) :
    Dial.Show scale 0 plume (lamp P e).day (slide P X e) (slide P X e) :=
  h.ok .land e

theorem size (b e) : (dial P b e).size = Cusp.size e := by cases b <;> rfl

theorem width_pos (b i) : 0 < width P b i := (h.ok b (major i)).sigma_pos soft_pos.ne'

section
variable [GaugeBook]

theorem width_eq (i) :
    width P .land i * Cusp.size (major i) = Primary.width P i * K.real (book.ip i) := by
  have d := (h.day (major i)).resolution
  rw [day_u, day_v, day_N, beta_sq, ← show book.g = squeeze from GaugeBook.squeeze _] at d
  rw [Primary.width]
  rw [div_mul_cancel₀ _ ((Shadows.real _).pos (book_good.ip_pos i)).ne']
  exact d

theorem width_err (i) :
    Price scale (width P .land i - Primary.width P i) := by
  have g := size_sh i
  have k := (pml (h.valid.primary_width i).price (size_err i).sub_symm).div
    (g.low (book_good.ip_pos i).ne')
  rwa [sub_zero, mul_sub, ← h.width_eq, ← sub_mul, mul_div_cancel_right₀ _ (size_pos _).ne'] at k

theorem width_sh (i) :
    Shadows (width P .land i) (book.width i) :=
  vanish ((h.width_err i).high scale_pos) (h.valid.primary_width i)

end

/-! ## Density accuracy -/

theorem packet_cap (e j) :
    Cap .base (K.sqrt (P.energy e / 2)) (part P e j X 0) := by
  have a : Cap .base 1 (UniformPair.u e) := UniformPair.tame e
  let s := K.sqrt (P.energy e / 2)
  have t : Low 0 s := by
    unfold s; kgrow [energy_price h.valid e,energy_pos h.valid e]
  have b := a.unit (y:=s) KBound.rfl
  have k := Cap.of_price ((h.band e j).sub b.band) scale_pos (h.error e j) t
  change Cap .base s (part P e j X 0 - s • UniformPair.u e) at k
  have m := k.add b
  rwa [sub_add_cancel] at m

theorem toned_cap (b e j) : Cap .base 1 ((dial P b e).toned (slide P X e) j) := by
  rw [toned]
  exact (h.packet_cap e j).widen (h.valid.amp e)

omit h in
theorem squeezed_cap : Cap .base 1 squeezed := by
  have a : Cap .base 1 (UniformPair.u (major 0)) := UniformPair.tame _
  have c : Cap .base slipRoot (_ - squeezed) := UniformPair.narrow 0
  have d := a.sub (c.widen delta_tiny.bound)
  rwa [sub_sub_cancel] at d

omit h in
theorem shape_eq (i) :
    Dial.shape (share (major i)) softWidth = K.sqrt (Pose.mass i / 2) • squeezed := by
  rw [Dial.shape, squeezed_eq_qDil]
  rfl

omit h in
theorem shape_cap (i) : Cap .base 1 (Dial.shape (share (major i)) softWidth) := by
  rw [shape_eq]
  exact squeezed_cap.light (mild.mp (((mass_sh i).div (.ofNat _) (by norm_num)).sqrt.limited))

theorem toned_error (b i j) :
    Cap .base slipRoot
      ((dial P b (major i)).toned (slide P X (major i)) j - Dial.shape (share (major i)) softWidth) := by
  have a : Cap .base 1 (UniformPair.u (major i)) := UniformPair.tame _
  have c : Cap .base slipRoot (_ - squeezed) := UniformPair.narrow i
  have k : Cap .base slipRoot (part P (major i) j X 0 -
      K.sqrt (P.energy (major i) / 2) • UniformPair.u (major i)) :=
    Cap.of_price ((h.band _ _).sub (a.band.const_smul (K.sqrt (P.energy (major i) / 2)))) scale_pos (h.error _ _) delta_price.low
  have g := (k.add (c.light (h.valid.amp (major i)))).add (squeezed_cap.unit (h.valid.amp_err i))
  rw [smul_sub, sub_smul, sub_add_sub_cancel, sub_add_sub_cancel] at g
  rw [toned, shape_eq]
  exact g

theorem slim (b i) :
    Cap .base slipRoot ((dial P b (minor i)).shroud (slide P X (minor i))) := by
  have g := h.ok b (minor i)
  have s : (dial P b (minor i)).gauge ≐ₖ[haze] 1 := by
    rw [g.gauge_eq, h.size]
    simpa only [inv_one] using (size_minor i).inv
  have a := g.cap haze_le_thin s (fun j => toned P X b (minor i) j ▸
    (h.packet_cap (minor i) j).relax haze.base_le)

  exact a.adjust (by kgrow [h.valid.minor_small i,delta_fog])

variable [RotateTheory]

/-- Schwartz accuracy. -/
theorem clear (b e) :
    Dial.Clear (dial P b e) (slide P X e) (share e) (width P b e.1) slipRoot := by
  rcases e with ⟨i,_|_⟩
  · have g := h.ok b (major i)
    have s : (dial P b (major i)).gauge ≐ₖ 1 := by
      rw [g.gauge_eq, h.size]
      simpa only [inv_one] using (same_unit (size_sh i) (book_good.ip_pos i).ne').inv
    exact g.clear s (show 0 ≤ share (major i) from (mass_pos i).le) soft_pos.ne'
      (h.toned_cap b _) (shape_cap i) (h.toned_error b i)
  · have a := h.slim b i
    rw [show share (i,true) = _ from share_minor i]
    exact ⟨h.width_pos b i,a.widen delta_tiny.bound,by rw [zero_smul, sub_zero]; exact a⟩

end Display

/-! ## Limits of dial settings -/

theorem side_sum {A : Type} [AddCommMonoid A] (g : Side → A) :
    ∑ e, g e = ∑ i, (g (major i) + g (minor i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]; rfl

theorem sum_allot (f : Side → ℝ) :
    ∑ e, f e * allot e = book.factor * ∑ i, book.m i * f (major i) := by
  rw [side_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [allot_minor, mul_zero, add_zero, mul_comm]
  exact mul_assoc ..

theorem factor_pos : 0 < book.factor :=
  pos_of_mul_pos_left (by
    refine lt_of_le_of_ne (Shadows.zero.le (mass_sh 0) (mass_pos 0).le) (fun e => ?_)
    exact (mass_pos 0).ne' (by rw [Pose.mass, ← e, map_zero])) (book_good.m_pos 0).le

theorem total_pos : 0 < book.total :=
  Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty

theorem factor_total : book.factor * book.total = p₀ := div_mul_cancel₀ _ total_pos.ne'

theorem unit_pos : 0 < p₀ := factor_total ▸ mul_pos factor_pos total_pos

theorem target_pos : 0 < target := by unfold target; norm_num

theorem ratio_sh : Shadows ratio (book.factor * target)⁻¹ :=
  (Shadows.real _).inv (mul_pos factor_pos target_pos).ne'

def cuspR : Coast → Chamber → ℝ
  | .land, i => book.T i ^ 2 / spanR i
  | .sea, _ => 1

def gradeR (b : Coast) :=
  book.factor * ∑ i, book.m i * cuspR b i

def poleR (i : Chamber) := -book.T i / spanR i
def equatorR (i : Chamber) := Pair.f (-book.T i) (book.R i)
def windR (i : Chamber) := poleR i + equatorR i

namespace Display
open scoped KArith

variable {P : Pose} {X : Sheaf} (h : Display P X)
include h

theorem mass_sh (e) : Shadows (mass X e) (allot e) :=
  (h.energy e).symm ▸ h.valid.energy_sh e

theorem cusp_sh (b e) : Shadows (dial P b e).cusp (cuspR b e.1) := by
  cases b
  · rw [dial, Dial.cusp, day_u, day_N]
    exact ((h.valid.time_sh _).pow 2).div (h.valid.span_sh _) (spanR_pos _).ne'
  · rw [dial, Beacon.sea_cusp]
    exact Shadows.one

theorem pole_sh (e) : Shadows (lamp P e).day.pole (poleR e.1) := by
  rw [Dial.pole, day_u, day_N]
  exact (h.valid.time_sh _).neg.div (h.valid.span_sh _) (spanR_pos _).ne'

theorem equator_sh (e) : Shadows (lamp P e).day.equator (equatorR e.1) := by
  rw [Dial.equator, Dial.pole, Dial.a, day_u, day_v, beta_sq, day_N,
    div_mul_div_comm, ← sq, equatorR, Pair.f, neg_sq]
  have t := h.valid.time_sh e.1
  exact (t.neg.mul ((t.pow 2).sub ((Shadows.real _).pow 2))).div
    ((h.valid.span_sh _).pow 2) (pow_ne_zero _ (spanR_pos _).ne')

theorem wind_sh (e) : Shadows ((lamp P e).day.wind 0) (windR e.1) := by
  rw [Dial.wind, sub_zero, one_mul]
  exact (h.pole_sh e).add (h.equator_sh e)

theorem bundle {f : Side → K} {g : Chamber → ℝ} (s : ∀ e, Shadows (f e) (g e.1)) :
    Shadows (∑ e, f e * mass X e) (book.factor * ∑ i, book.m i * g i) := by
  have a : Shadows (∑ e, f e * mass X e) (∑ e : Side, g e.1 * allot e) :=
    .sum (fun e _ => (s e).mul (h.mass_sh e))
  rw [sum_allot] at a; exact a

theorem north_sh : Shadows (north P X) (book.factor * book.pole) := h.bundle h.pole_sh
theorem middle_sh : Shadows (middle P X) (book.factor * book.equator) := h.bundle h.equator_sh
theorem grade_sh (b) : Shadows (grade P X b) (gradeR b) := h.bundle (h.cusp_sh b)

theorem land_plain (e) :
    (lamp P e).day.plain 0 0 = Primary.pair (-P.T e.1) (Pose.beta e) := by
  rw [(h.day e).plain_zero, Dial.cusp, day_u, Beacon.land_N, Primary.pair, neg_sq]
  have t : (lamp P e).τ = P.T e.1 := rfl
  have v : (lamp P e).β = Pose.beta e := rfl
  have m : (lamp P e).day.mark = 0-1 := rfl
  rw [t,v,m]; karith

theorem sea_plain (e) : (dial P .sea e).plain 0 0 = 1/2 := by
  rw [(h.ok .sea e).plain_zero, dial, Beacon.sea_N, Beacon.sea_cusp, sub_zero, mul_one,
    show (4:K) = 2^2 by norm_num, K.log_pow, Nat.cast_ofNat]
  have m : (lamp P e).sea.mark = -1/2 := rfl
  rw [m]; karith

theorem level_land : level0 P X .land = Primary.level P :=
  Finset.sum_congr rfl (fun e _ => by rw [dial, h.land_plain, h.energy, mul_comm])

theorem level_sea : Shadows (level0 P X .sea) (book.factor * book.total / 2) := by
  have k (e) : Shadows ((dial P .sea e).plain 0 0) (1/2) := by
    rw [h.sea_plain]; exact Shadows.one.div (.ofNat _) (by norm_num)
  have a := h.bundle (g:=fun _ => 1/2) k
  rw [← Finset.sum_mul, ← mul_assoc, mul_one_div] at a
  exact a

theorem level_bound (b) : Limited (level0 P X b) := by
  cases b
  · let g i := -Real.log (spanR i) / 2 + cuspR .land i + (Real.log 2 - 1)
    refine (h.bundle (g:=g) (fun e => ?_)).limited
    rw [dial, h.land_plain, Primary.pair, neg_sq, beta_sq, ← span]
    have u := h.valid.span_sh e.1
    have n := (spanR_pos e.1).ne'
    exact ((((u.log n).neg.div (.ofNat _) (by norm_num)).add
      (((h.valid.time_sh e.1).pow 2).div u n)).add
        (((Shadows.ofNat _).log (by norm_num)).sub Shadows.one))
  · exact h.level_sea.limited

theorem limited (b n) : Limited (picture X b n) := by
  have z : Limited (n.1 2) := Limited.one.of_abs_le (by rw [abs_one]; exact n.abs_le_one 2)
  have a := (h.focus.ridge b).lead n
  have g := (a.high scale_pos).shadows.limited.add
    ((h.level_bound b).sub ((h.grade_sh b).limited.mul z.abs))
  rwa [sub_add_cancel] at g

end Display

/-! ## The equatorial slope -/

def stroke := 2 / K.sqrt K.pi

def tap (P : Pose) (e : Side) :=
  share e * (stroke / Primary.width P e.1)

theorem stroke_eq : stroke = K.real (2 / Real.sqrt Real.pi) := by
  rw [stroke, map_div₀, map_ofNat, ← K.sqrt_real]; rfl

def riff (P : Pose) (X : Sheaf) (b : Coast) (g : Side → K) (t : K) :=
  ∑ e, g e * (dial P b e).hum (slide P X e) t

def blow0 (P : Pose) (e : Side) :=
  ratio * (lamp P e).day.wind 0

theorem flow_eq (P : Pose) (X : Sheaf) :
    flowLine P X = riff P X .land (blow0 P) := by
  funext t; simp only [flowLine, riff, blow0, mul_assoc, ← Finset.mul_sum, dial]

variable [RotateTheory] [TransferTheory]

namespace Display

variable {P : Pose} {X : Sheaf} (h : Display P X)
include h

theorem riff_iter (b g t n) :
    iterZ n (riff P X b g) t 1 =
      ∑ e, g e * iterZ n ((dial P b e).hum (slide P X e)) t 1 := by
  have k (e) : HolAt ((dial P b e).hum (slide P X e)) t := ⟨_,(h.ok b e).hum_hol t⟩
  unfold riff
  rw [HolAt.iterZ_sum (fun e _ => (HolAt.const _).mul (k e))]
  exact Finset.sum_congr rfl fun e _ => (k e).iterZ_const_smul ..

theorem scaled (i) :
    (lamp P (major i)).day.wind 0 * K.real (book.m i) = Primary.kick P i := by
  rw [(h.day _).wind_zero, Dial.cusp, Dial.pole, day_u, day_N, span, Primary.kick]
  change (P.T i ^ 2 / _) * (2 * (-P.T i / _)) * _ = _
  rw [show (major i).1 = i from rfl, div_eq_mul_inv _ (_ ^ 2), ← inv_pow]; ring

theorem powered (i) :
    blow0 P (major i) * share (major i) = Primary.kick P i / K.real target := by
  rw [← h.scaled, blow0, ratio, share_major, Pose.mass, map_mul, map_mul]
  have f := (Shadows.real _).ne_zero factor_pos.ne'
  have t := (Shadows.real _).ne_zero target_pos.ne'
  field_simp

theorem tap_sum : ∑ e, blow0 P e * tap P e = Primary.belt P := by
  rw [side_sum, Primary.belt, Finset.mul_sum, map_div₀, ← stroke_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tap, tap, share_minor, zero_mul, mul_zero, add_zero,
    ← mul_assoc, h.powered, show (major i).1 = i from rfl]
  ring

theorem blow_bound (e) : blow0 P e ≲ₖ 1 :=
  mild.mp (ratio_sh.mul (h.wind_sh e)).limited

variable [GaugeBook]

theorem tap_precision (e) :
    difZ ((lamp P e).day.hum (slide P X e)) 0 1 - tap P e ≲ₖ slipRoot := by
  let i := e.1
  have p : Price 0 (share e) := (Shadows.real _).price
  have f := (book_good.width_pos i).ne'
  have a := (h.width_sh i).exactPrice f
  have b := (h.valid.primary_width i).exactPrice f
  have s : Price 0 stroke := by rw [stroke_eq]; exact (Shadows.real _).price
  have t : Price scale (share e * (stroke / width P .land i) - tap P e) := by
    rw [tap, ← mul_sub, div_sub_div _ _ a.ne_zero b.ne_zero,
      mul_comm _ stroke, ← mul_sub]
    exact pml p ((pml s (h.width_err i).sub_symm).div
      (show Low 0 (_ * _) by simpa using (a.mul b).low) |>.mono (by rw [sub_zero]))
  rw [← sub_add_sub_cancel _ (share e * (stroke / width P .land i))]
  exact (h.clear .land e).center.add (KBound.of_abs_le ((t.high scale_pos).abs_lt delta_price.low).le)

theorem precision :
    difZ (flowLine P X) 0 1 - Primary.belt P ≲ₖ slipRoot := by
  have g := h.riff_iter .land (blow0 P) 0 1
  simp only [iterZ_one, Pi.one_apply] at g
  rw [flow_eq, g, ← h.tap_sum, ← Finset.sum_sub_distrib]
  refine KBound.sum fun e _ => ?_
  rw [← mul_sub,dial]
  simpa only [one_mul] using (h.blow_bound e).mul (h.tap_precision e)

theorem slope :
    Shadows ((plume * slopeAt X - Primary.belt P) / Pose.haze^2) 0 := by
  have s := KBound.of_abs_le (b:=.base) ((h.focus.slope.high scale_pos).abs_lt delta_price.low).le

  have a := s.add h.precision
  rw [sub_add_sub_cancel] at a
  exact tiny.mpr (by kgrow [a,delta_haze])

theorem solution :
    Price 0.8 (air X (mer 0) - Primary.level P) ∧
    Shadows (Through.val 0 (budρ 0 X) (mer 0)) (book.factor * book.total / 2) ∧
    Shadows ((plume * slopeAt X - Primary.belt P) / Pose.haze^2) 0 ∧
    ∀ n, Limited (compensator X n) := by
  rw [← h.level_land]
  exact ⟨(h.focus.ridge .land).mer_center.mono (by unfold scale; eprice []),
    vanish ((h.focus.ridge .sea).mer_center.high scale_pos) h.level_sea,
    h.slope, fun n => (h.limited .sea n).sub (h.limited .land n)⟩

end Display

theorem weather [GaugeBook] [Preset] [PresetOK] : WeatherTheory where
  air_even := Lit.even
  wind_reg := Lit.reg
  wind_odd := Lit.odd
  air_axial := Lit.axial
  wind_spin := Lit.spin
  cost h hp := Lit.cost_both h hp
  phase := Lit.phase_both
  arc h _ := Lit.arc_both h
  joint h hp _ := Lit.lifts_both h hp
  fine := Focus.fine
  cancel := Focus.cancel
  move h hp hs ha := Moving.move ⟨h,hp,hs,ha⟩
  solution hp hs := (Display.posed hp (PresetOK.posed hp hs)).solution

/-! ## Radial limits -/

def rateR (z : ℝ) := book.factor * (book.equator + (book.pole - book.equator) * z)
def outR (z : ℝ) := (book.pole + book.equator + (book.pole - book.equator) * z) / target

namespace Display

variable [GaugeBook] {P : Pose} {X : Sheaf} (h : Display P X)
include h

theorem rateLine_sh {s : K} {z : ℝ} (hs : Shadows s z) :
    Shadows (rateLine P X s) (rateR z) := by
  rw [rateR, mul_add, ← mul_assoc, mul_sub]
  exact h.middle_sh.add ((h.north_sh.sub h.middle_sh).mul hs)

theorem rate {n : KS2} {z : ℝ} (hz : Shadows (n.1 2) z) :
    Shadows (afWind X n ⬝ᵥ n.1) (rateR |z|) :=
  vanish ((h.focus.rate n).high scale_pos) (h.rateLine_sh hz.abs)

theorem out_sh {s : K} {z : ℝ} (hs : Shadows s z) :
    Shadows (ratio * (north P X + rateLine P X s)) (outR z) := by
  have g := ratio_sh.mul (h.north_sh.add (h.rateLine_sh hs))
  have t := target_pos.ne'
  have f := factor_pos.ne'
  convert g using 1
  rw [outR, rateR]
  field_simp
  ring

theorem zero_out (e) : (lamp P e).day.wind 0 = (lamp P e).day.pole + (lamp P e).day.rate 0 := by
  rw [Dial.wind, Dial.rate, mul_zero, add_zero, sub_zero, one_mul]

theorem huge {t : K} (ht : 0 ≤ t) (hu : ¬ Limited t) :
    Shadows (flowLine P X t) (outR 0) := by
  refine repaint (h.out_sh Shadows.zero) (tiny.mp ?_)
  rw [flowLine, ← mul_sub, north, line_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [← add_mul, ← h.zero_out, ← mul_sub]
  have k (e) := (h.clear .land e).huge (Shadows.real (allot e)) (h.width_sh _).limited delta_tiny ht hu
  have s := ratio_sh.mul (Shadows.sum (s:=Finset.univ)
    fun e _ => (h.wind_sh e).mul ((k e).sub (h.mass_sh e)))
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at s
  exact s

theorem tilt_half {n : KS2} {z : ℝ} (h₀ : 0 ≤ n.1 2) (h₁ : n.1 2 < 1)
    (hu : ¬ Limited (n.1 2/plume)) (hz : Shadows (n.1 2) z) :
    Shadows (aftilt X n / (1 - n.1 2)) (outR z) := by
  by_cases hp : Price scale (n.1 2)
  · have e := hz.uniq (hp.high scale_pos).shadows
    subst z
    have t := vanish ((h.focus.tilt_in hp).high scale_pos)
      (h.huge (div_nonneg h₀ plume_pos.le) hu)
    simpa only [sub_zero, div_one] using t.div (Shadows.one.sub hz) (by norm_num)
  exact vanish ((h.focus.tilt_out ⟨h₀,hp⟩ h₁).high scale_pos) (h.out_sh hz)

theorem outside {n : KS2} {z : ℝ} (h₀ : 0 ≤ n.1 2) (h₁ : n.1 2 < 1)
    (hu : ¬ Limited (n.1 2/plume)) (hz : Shadows (n.1 2) z) :
    Shadows (aftilt X n / (1 - n.1 2 ^ 2))
      ((book.pole + book.equator + (book.pole - book.equator) * z) / (1 + z) / target) := by
  rw [div_right_comm, ← outR]
  have s := (h.tilt_half h₀ h₁ hu hz).div (Shadows.one.add hz)
    (add_pos_of_pos_of_nonneg zero_lt_one (hz.nonneg h₀)).ne'
  rwa [div_div, mul_comm, ← sq_sub_sq, one_pow] at s

theorem kick_sh (i) : Shadows (Primary.kick P i) (book.kick i) :=
  (((Shadows.ofNat _).mul (.real _)).mul ((h.valid.time_sh i).neg.pow _)).div
    ((h.valid.span_sh i).pow 2) (pow_ne_zero _ (spanR_pos _).ne')

def blowR (e : Side) := (book.factor * target)⁻¹ * windR e.1

theorem blow_sh (e) : Shadows (blow0 P e) (blowR e) :=
  ratio_sh.mul (h.wind_sh e)

theorem blow_scale (i) :
    blowR (major i) * allot (major i) = book.kick i / target := by
  have s := (h.blow_sh (major i)).mul (.real (allot (major i)))
  rw [← share, h.powered] at s
  exact s.uniq ((h.kick_sh i).div (.real _) target_pos.ne')

theorem finite {t : K} {y : ℝ} (ht : Shadows t y) (j : ℕ) :
    Shadows (iterZ j (flowLine P X) t 1)
      (∑ i, book.kick i / target * iteratedDeriv j (fun x => erf (x / book.width i)) y) := by
  rw [flow_eq, h.riff_iter]
  have s := Shadows.sum (s:=Finset.univ) (fun e _ =>
    (h.blow_sh e).mul ((h.clear .land e).finite (.real _) (h.width_sh _)
      (book_good.width_pos _) delta_tiny ht j))
  convert s using 1
  rw [side_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [allot_minor, zero_mul, mul_zero, add_zero, ← h.blow_scale i, mul_assoc]
  rfl

theorem inside (j : ℕ) {t : K} {y : ℝ} (ht : Shadows t y) :
    Shadows (iterZ j (fun x => aftilt X (mer (plume*x))) t 1)
      (iteratedDeriv j (fun x => ∑ i, book.kick i / target * erf (x / book.width i)) y) := by
  have k (i) : ContDiffAt ℝ (j : WithTop ℕ∞) (fun x => erf (x / book.width i)) y :=
    ((contDiff_infty.mp contDiff_erf j).comp (contDiff_id.div_const _)).contDiffAt
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul (k i))]
  simp only [iteratedDeriv_const_mul _ (k _)]
  exact vanish ((h.focus.tilt_iter j ht.price).high scale_pos) (h.finite ht j)

end Display

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
