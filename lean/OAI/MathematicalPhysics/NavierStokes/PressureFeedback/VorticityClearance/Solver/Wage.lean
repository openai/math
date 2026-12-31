module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Hotel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.Analysis.AsymptoticField.MovingDomain.HigherDerivativeBounds


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

/-! ## Gauge prices

Charge length in stage labels with an extra factor d³ on the height.
The bar matrix (geometric frame normalised to physical units)
then acts with a d⁻¹.
-/

section
open Geo

section
variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable [ModelVectorSpace E E₀]

lemma lineExtensionBound_smul_iff {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : MovingDomain.Sheet X} {u : X → E}
    (A : ℝ) (c : 𝓡) (hc : c ≠ 0) :
    MovingDomain.LineExtensionBound S (fun x => c • u x) A ↔
      MovingDomain.LineExtensionBound S u (A / ‖c‖) := by
  constructor
  · intro j
    simpa [smul_smul, hc, div_eq_inv_mul] using (LineExtensionBound.const S c⁻¹).smul j
  · intro j
    simpa [mul_div_cancel₀, hc] using (LineExtensionBound.const S c).smul j

end

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : MovingDomain.Sheet X}
variable {D A B : ℝ} {v : X → AsymptoticVector3} {F : X → AsymptoticMatrix3}

/-- The two-gauge part of the allowance (price and height price). -/
structure Pocket (S : MovingDomain.Sheet X) (D : ℝ) (v : X → AsymptoticVector3) (A : ℝ) : Prop where
  full : MovingDomain.LineExtensionBound S v A
  height : MovingDomain.LineExtensionBound S (fun x => v x 2) (A / D ^ 3)

namespace Pocket

theorem mono (h : Pocket S D v A) (hd : 0 < D) (le : A ≤ B) : Pocket S D v B :=
  ⟨h.full.mono le, h.height.mono (by gcongr)⟩

theorem scaled (h : Pocket S D v A) (hd : 0 < D) :
    MovingDomain.LineExtensionBound S (fun x => (scale D)⁻¹ *ᵥ v x) (A / D) := by
  rw [scale_inverse]
  have hA := h.full.nonneg
  have col (i) := ((LineExtensionBound.const S (rod D)⁻¹).mul (h.full.apply i)).mono
    (show _ ≤ A / D by rw [norm_inv, norm_rod hd]; field_simp; exact le_rfl)
  refine LineExtensionBound.pi (by positivity) fun i => ?_
  simp only [Matrix.mulVec_diagonal]
  fin_cases i
  · exact col 0
  · exact col 1
  · exact ((LineExtensionBound.const S (rod D ^ 2)).mul h.height).mono
      (by rw [norm_pow, norm_rod hd]; field_simp; exact le_rfl)

theorem scale_by (hd : 1 ≤ D) (h : MovingDomain.LineExtensionBound S v A) :
    Pocket S D (fun x => scale D *ᵥ v x) (D * A) := by
  have hp : 0 < D := zero_lt_one.trans_le hd
  constructor
  · exact ((LineExtensionBound.const S _).mono (norm_scale_le hd)).mulVec h
  · simp only [scale, Matrix.mulVec_diagonal]
    exact ((LineExtensionBound.const S (rod D ^ 2)⁻¹).mul (h.apply 2)).mono
      (by rw [norm_inv, norm_pow, norm_rod hp]; field_simp; exact le_rfl)

theorem mulVec (hv : Pocket S D v A) (hd : 0 < D)
    (hf : MovingDomain.LineExtensionBound S (fun x => bar D (F x)) B) :
    MovingDomain.LineExtensionBound S (fun x => F x *ᵥ v x) (B * (A / D)) :=
  (hf.mulVec (hv.scaled hd)).congr fun _ _ => by simp only [Matrix.mulVec_mulVec, bar_unscale]

end Pocket

/-- Bar prices are column prices. -/
theorem bar_fee (hd : 0 < D) :
    MovingDomain.LineExtensionBound S (fun x => bar D (F x)) A ↔
    ∀ i, MovingDomain.LineExtensionBound S (fun x => (F x).col i)
      (A * if i = 2 then D ^ 2 else D⁻¹) := by
  let a : Fin 3 → 𝓡 := ![rod D, rod D, (rod D ^ 2)⁻¹]
  have col (i) : MovingDomain.LineExtensionBound S (fun x => (bar D (F x)).col i) A ↔
      MovingDomain.LineExtensionBound S (fun x => (F x).col i)
        (A * if i = 2 then D ^ 2 else D⁻¹) := by
    have c : a i ≠ 0 := by fin_cases i <;> simp [a, rod_ne]
    have u : ‖a i‖⁻¹ = if i = 2 then D ^ 2 else D⁻¹ := by
      fin_cases i <;> simp [a, norm_rod hd]
    rw [← u, ← div_eq_mul_inv, ← lineExtensionBound_smul_iff _ _ c]
    refine iff_of_eq (congrArg (fun g => MovingDomain.LineExtensionBound S g A) ?_)
    funext x j
    simp [bar, scale, a, mul_comm]
  simp_rw [← col]
  exact ⟨fun h => h.col, fun h => LineExtensionBound.of_entry
    (h 0).nonneg fun i j => (h j).apply i⟩

end

/-! ## Four charges for displacement -/

section
variable [Scale] [Params] [HarmonicTransfer.Material.Farm]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]

/-- Vertical section derivative. -/
def zed (f : Vec) : Vec := dirDerivWithin univ (0, asymptoticUnitVec 2) f

/-- Vertical rate used to do the calculation. -/
structure Stock where
  Z : ℝ
  tall : slim ≤ Z

def low : Stock := ⟨slim, le_rfl⟩

/-- Anchor for a day. -/
structure Hour where
  t : 𝓡
  time : t ∈ J

namespace Stock

abbrev ledger (l : Stock) := lodge.book l.Z
abbrev lines (l : Stock) := (lodge.page l.Z).lines
abbrev day (l : Stock) (h : Hour) := l.lines.day h.t

end Stock

/-- Rougher price for horizontal displacement differentiated vertically
(compared with the vertical displacement differentiated vertically). -/
abbrev rough := carat 0.94

/-- Allowance on one day. Pays four charges: price, height price,
vertical derivative price, vertical-of-height price. Slope fees,
propagation and the divergence trick in the graph analysis will
particularly make use of the stronger fourth charge. -/
structure Allowance (l : Stock) (h : Hour) (f : Vec) (A : ℝ) : Prop
    extends Pocket (l.day h) (depthProfile h.t) f A where
  shift : MovingDomain.LineExtensionBound (l.day h) (zed f) (rough * A)
  vertical : MovingDomain.LineExtensionBound (l.day h) (fun p => zed f p 2) A

variable [RP.BannerID]

/-- Wage (also used for rates and entries). -/
structure Wage (l : Stock) (f : Film) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  fresh : Fresh RP.banner l.ledger f
  day (h σ) : Allowance l h (f σ) A

-- Work in the common J booking setting throughout the day calculus.

wvariable Booking
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {l : Stock} {h : Hour} {A B : ℝ}

namespace Stock

variable (l h)

theorem studio : lodge.Studio incumbent.Y l.Z :=
  Booking.studio l.tall

theorem record : Recording RP.banner (lodge.page l.Z) := l.studio.record

theorem ok : l.lines.OK := l.record.lines

theorem book : ReelBook RP.banner (lodge.page l.Z) E := l.record.book

theorem dayOK : (l.day h).OK := l.ok.day h.time

theorem daySheet : (l.day h).sheet.OK := (l.dayOK h).sheet

theorem openDay : IsOpen (l.day h).dom := (l.dayOK h).open_dom

end Stock

theorem dayAt {f : ST → E} (w : MovingDomain.LineExtensionBound (l.day h) f A)
    {p} (hp : p ∈ (l.day h).dom) :
    RegularAt f p :=
  (w.reg (l.daySheet h)).regAt ((l.openDay h).mem_nhds hp)

theorem depth_pos (t) : 0 < depthProfile t := zero_lt_one.trans_le (Booking.one t)

omit [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] in
/-- Hourly extraction; constant vertical rate here. -/
theorem ofDay {f : ST → E} {a : 𝓡 → ℝ}
    (h : ∀ h, MovingDomain.LineExtensionBound (l.day h) f (a h.t)) :
    Hourly f a :=
  fun t ht _ hx _ hw => (h ⟨t, ht⟩).time_fare (l.dayOK _)
    (l.ok.day_mem (p := (t, _)) ⟨ht, hx⟩) hw

namespace Allowance
variable {f g : Vec}

theorem mono (w : Allowance l h f A) (hab : A ≤ B) :
    Allowance l h f B :=
  ⟨w.toPocket.mono (depth_pos _) hab,
    w.shift.mono (mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le), w.vertical.mono hab⟩

omit [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
theorem of_shift {z : Vec} (w : MovingDomain.LineExtensionBound (l.day h) f A)
    (height : MovingDomain.LineExtensionBound (l.day h) (fun p => f p 2) (A / depthProfile h.t ^ 3))
    (eq : EqOn (zed f) z (l.day h).dom)
    (shift : MovingDomain.LineExtensionBound (l.day h) z (rough * A))
    (vertical : MovingDomain.LineExtensionBound (l.day h) (fun p => z p 2) A) :
    Allowance l h f A :=
  ⟨⟨w, height⟩, shift.congr eq, vertical.congr (fun _ hp => congrFun (eq hp) 2)⟩

theorem congr (w : Allowance l h f A) (eq : EqOn g f (l.day h).dom) :
    Allowance l h g A :=
  of_shift (w.full.congr eq) (w.height.congr (fun _ hp => congrFun (eq hp) 2))
    (fun _ hp => dirDerivWithin_congr_open (l.openDay h) hp eq _) w.shift w.vertical

omit [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
theorem zero : Allowance l h 0 0 := by
  refine of_shift (LineExtensionBound.zero _) ?_ (z := 0)
    (fun _ _ => dirDerivWithin_const 0 _) ?_ (LineExtensionBound.zero _)
  · rw [zero_div]
    exact LineExtensionBound.zero _
  · rw [mul_zero]
    exact LineExtensionBound.zero _

theorem add (w : Allowance l h f A) (v : Allowance l h g A) :
    Allowance l h (f + g) A :=
  of_shift (w.full.add_same v.full) (w.height.add_same v.height)
    (fun _ hp => (dayAt w.full hp).cdr.dirDerivWithin_add (dayAt v.full hp).cdr _)
    (w.shift.add_same v.shift) (w.vertical.add_same v.vertical)

theorem smul (w : Allowance l h f A) (c : 𝓡) :
    Allowance l h (c • f) (‖c‖ * A) := by
  have k := LineExtensionBound.const (l.day h).sheet c
  refine of_shift (z := c • zed f) (k.smul w.full) ?_ ?_ ?_ (k.smul w.vertical)
  · rw [mul_div_assoc]
    exact k.smul w.height
  · exact fun _ hp => (dayAt w.full hp).cdr.dirDerivWithin_const_smul c _
  · rw [mul_left_comm]
    exact k.smul w.shift

/-- Uniform closure at varying cost. Vertical derivatives pass to
the limit by interpolation on this one day. -/
theorem close {u} {a : ℕ → ℝ} (w : ∀ n, Allowance l h (u n) (a n))
    (lim : TendstoUniformlyOn u f atTop (l.day h).dom)
    (cap : Tendsto a atTop (𝓝 A)) : Allowance l h f A := by
  have shift : TendstoUniformlyOn (fun n => zed (u n)) (zed f) atTop (l.day h).dom :=
    let ⟨_, upper⟩ := cap.bddAbove_range
    (regularOn_limit_cjet (l.openDay h) (l.ok.dirs_nhds h.time) (l.ok.thick_day h.time).step
      (fun n => (w n).full.reg (l.daySheet h))
      (fun n _ => ((w n).full.mono (upper (mem_range_self n))).cjet_day l.ok h.time)
      lim).2.2 [(0, asymptoticUnitVec 2)]
  have p : UniformContinuous (fun x : AsymptoticVector3 => x 2) := Pi.uniformContinuous_proj _ 2
  exact {
    full := .close (.of_forall fun n => (w n).full) lim cap
    height := .close (.of_forall fun n => (w n).height)
      (p.comp_tendstoUniformlyOn lim) (cap.div_const _)
    shift := .close (.of_forall fun n => (w n).shift) shift (cap.const_mul _)
    vertical := .close (.of_forall fun n => (w n).vertical)
      (p.comp_tendstoUniformlyOn shift) cap
  }

end Allowance

namespace Wage

variable {f g : Film}

theorem bound (w : Wage l f A) (σ) {p} (hp : p ∈ lodge.S) : ‖f σ p‖ ≤ A :=
  (w.day ⟨p.1, hp.1⟩ σ).full.bound (l.ok.day_mem hp)

theorem mono (w : Wage l f A) (hab : A ≤ B) : Wage l f B :=
  ⟨w.nonneg.trans hab, w.fresh, fun h σ => (w.day h σ).mono hab⟩

theorem congr (w : Wage l f A) (eq : ∀ σ, EqOn (g σ) (f σ) lodge.S) :
    Wage l g A :=
  ⟨w.nonneg, w.fresh.congr eq, fun h σ => (w.day h σ).congr fun _ hp => eq σ hp.1⟩

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
theorem zero : Wage l 0 0 :=
  ⟨le_rfl, Fresh.const 0, fun _ _ => .zero⟩

theorem add (w : Wage l f A) (v : Wage l g A) : Wage l (f + g) A :=
  ⟨w.nonneg, w.fresh.add v.fresh, fun h σ => (w.day h σ).add (v.day h σ)⟩

theorem smul (w : Wage l f A) (c : 𝓡) : Wage l (c • f) (‖c‖ * A) :=
  ⟨mul_nonneg (norm_nonneg _) w.nonneg, w.fresh.const_smul c, fun h σ => (w.day h σ).smul c⟩

end Wage

end


variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

inductive Dir | time | height

abbrev Dir.step [Params] : Dir → ST
  | .time => (1, 0)
  | .height => (Geo.rod rough)⁻¹ • (0, asymptoticUnitVec 2)

variable {f : ST → E} {A : ℝ}

section

variable [ModelVectorSpace E E₀]

lemma rough_dir [Params] {S : MovingDomain.Sheet ST} :
    MovingDomain.LineExtensionBound S (dirDerivWithin univ Dir.height.step f) A ↔
    MovingDomain.LineExtensionBound S
      (dirDerivWithin univ (0, asymptoticUnitVec 2) f) (rough * A) := by
  rw [show dirDerivWithin univ Dir.height.step f = fun p => _ from
    funext (fun p => dirDerivWithin_smul_dir _ f _ _),
      lineExtensionBound_smul_iff _ _ (inv_ne_zero (Geo.rod_ne _))]
  rw [norm_inv, Geo.norm_rod (show 0 < rough from Real.exp_pos _), div_inv_eq_mul, mul_comm]

end

wvariable Booking

/-- A day price, paying the same after one extra derivative. -/
abbrev Paid (l : Stock) (h : Hour) (v : Dir) (f : ST → E) (A : ℝ) :=
  MovingDomain.Duty (l.daySheet h) {fun _ => v.step} f A

namespace Paid

variable {l : Stock} {h : Hour} {v : Dir}

lemma of (a : MovingDomain.LineExtensionBound (l.day h) f A)
    (b : MovingDomain.LineExtensionBound (l.day h) (dirDerivWithin univ v.step f) A) :
    Paid l h v f A :=
  ⟨a, by rintro _ rfl; exact b⟩

lemma extra (a : Paid l h v f A) : MovingDomain.LineExtensionBound (l.day h)
    (dirDerivWithin univ v.step f) A := a.rate _ rfl

lemma of_dot (a : MovingDomain.LineExtensionBound (l.day h) f A)
    (b : MovingDomain.LineExtensionBound (l.day h) (MovingDomain.dot f) A) :
    Paid l h .time f A := of a b

lemma time (a : Paid l h .time f A) : MovingDomain.LineExtensionBound
    (l.day h) (MovingDomain.dot f) A := a.extra

variable {F : ST → AsymptoticMatrix3}

lemma close (a : Paid l h v (fun p => F p - 1) A) (ha : A ≤ 1) : Paid l h v F 1 :=
  ((a.add (.const 1)).mono (by simpa)).congr fun _ _ => (sub_add_cancel ..).symm

end Paid

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
