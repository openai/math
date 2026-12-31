module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.EstimateThroughOneTiltedStroke
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcVariation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Tilt geometry, and pricing through a pair

We need both:

* Fare prices on temporal arcs;
* prices on pairs, with an extra factor ε on differences.

Rather than duplicate the tilt calculations, interpolate the pairs
so the same Fare calculations apply at a TwinFare price. The interpolants
need not satisfy the geometry throughout (e.g. determinant one).

`TiltedPathEstimates` and `ArcBill` are our working price envelopes. Here we pay for
the instantaneous leading formula, including all necessary tilt
geometry for its denominator.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

open scoped FastMatrix

/-- Prices: depth r, column loss Y, pose price c, tilt scale b
and final allowance k (much larger than c). -/
structure Chart where
  r : ℝ
  Y : ℝ
  c : ℝ
  b : ℝ
  k : ℝ

namespace Chart

variable (g : Chart)

/-- Tilt leverage. -/
def m := M g.b g.r

structure OK : Prop where
  base : 1 ≤ g.r ∧ 1 ≤ g.c ∧ g.c^1000000 ≤ g.k ∧ g.c^1000000 < g.b
  column : g.r^3 ≤ g.Y ∧ g.Y ≤ rise (g.b^2) g.r

lemma ok_m : 1 ≤ g.m := le_max_left ..

lemma OK.leverage {g : Chart} (h : g.OK) :
    g.Y / g.b^3 ≤ g.m := by
  unfold m
  trop [h.base, h.column]

/-- To within losses, q and D normalized by m/r and 1/r.
We use normalized sizes also for Q and r of the moving pole. -/
abbrev pace := (g.r / g.m)^2

abbrev gap := g.r^3 / g.m^2

abbrev slope := g.Y / g.m

end Chart

variable [Scale]

variable {g : Chart}
variable {b R c ε C : ℝ}

/-! ## Geometric prices -/

def area (f : GramTriple) (F : AsymptoticMatrix3) := (F *ᵥ f.d) ⨯₃ (F *ᵥ f.x)

/-- Extension used on our interpolants for the frequency leg. -/
def hook (f : GramTriple) := asymptoticUnitVec 2 - f.x 2 • f.kx

section
variable {f : GramTriple} {F : AsymptoticMatrix3}

lemma Tilt.hook (hf : Tilt f b c) : hook f = f.ky := by
  simpa [LeadingFrame.hook, sub_eq_iff_eq_add, hf.y, hf.d, asymptoticUnitVec, add_comm] using
    (hf.valid.expansion_dual (asymptoticUnitVec 2)).symm

lemma ky_area (f : GramTriple) (hd : F.det = 1) :
    (f.push F).ky = f.Ω • area f F := by
  rw [GramTriple.ky, GramTriple.push_Ω, hd, one_mul]; rfl

lemma area_ky (hf : f.Valid) (hd : F.det = 1) :
    area f F = f.Ω • (F⁻¹ᵀ *ᵥ f.ky) := by
  rw [← hf.push_ky hd, ky_area _ hd, smul_smul, hf.Ω_mul, one_smul]

lemma area_ne (hf : f.Valid) (hd : F.det = 1) : area f F ≠ 0 := by
  intro h
  apply (hf.push hd).ky_ne
  rw [ky_area _ hd, h, smul_zero]

end

lemma Tilt.x_le {f} (hf : Tilt f b c) : ‖f.x‖ ≤ c :=
  (norm_fst_le _).trans ((norm_fst_le _).trans hf.size)

lemma Tilt.d_le {f} (hf : Tilt f b c) : ‖f.d‖ ≤ c :=
  (norm_snd_le _).trans hf.size

/-- Pointwise prices. -/
structure Sits (g : Chart) (f : GramTriple) (F : AsymptoticMatrix3) : Prop where
  ok : g.OK
  tilt : Tilt f g.b g.c
  det : F.det = 1
  shape : Shape g.r g.Y g.c g.c F

/-- Tilted leg prices on an arc. -/
structure Slant (g : Chart) (ε : ℝ) (f : 𝓡 → GramTriple) : Prop where
  x : TwinFare ε (fun z => (f z).x) g.c
  d : TwinFare ε (fun z => (f z).d) g.c
  fixed (z : 𝓡) (hz : z ∈ slit) :
    (f z).y = asymptoticUnitVec 2 ∧ (f z).d 2 = 0 ∧
      (f z).x 2 = (f 0).x 2

/-- Tilted path prices. -/
structure TiltedPathEstimates (g : Chart) (ε : ℝ) (f : 𝓡 → GramTriple) (F : 𝓡 → AsymptoticMatrix3) : Prop where
  sits : Sits g (f 0) (F 0)
  basis : Slant g ε f
  hor (i) (hi : i ≠ 2) : TwinFare ε (fun z => F z *ᵥ asymptoticUnitVec i) (g.c / g.r)
  ver : TwinFare ε (fun z => F z *ᵥ asymptoticUnitVec 2) (g.c * g.Y / g.r)

/-- Prices needed inside the arc calculation (finite power losses). -/
structure Detail (g : Chart) (v : GramTriple) : Prop where
  d : 1 / (g.r * g.c^1000) ≤ ‖v.D‖ ∧ ‖v.D‖ ≤ g.c^1000 / g.r
  q : g.m / (g.r * g.c^1000) ≤ ‖v.q‖ ∧ ‖v.q‖ ≤ g.c^1000 * g.m / g.r

lemma Sits.valid {f : GramTriple} {F : AsymptoticMatrix3} (h : Sits g f F) : (f.push F).Valid :=
  h.tilt.valid.push h.det

lemma Slant.const {f : GramTriple} (h : Tilt f g.b g.c) :
    Slant g ε (fun _ => f) :=
  ⟨(TwinFare.const ..).mono h.x_le, (TwinFare.const ..).mono h.d_le, fun _ _ => ⟨h.y, h.d, rfl⟩⟩

lemma Sits.const {f : GramTriple} {F : AsymptoticMatrix3} (h : Sits g f F) :
    TiltedPathEstimates g 0 (fun _ => f) (fun _ => F) :=
  ⟨h, Slant.const h.tilt, fun i hi => (TwinFare.const 0 _).mono (h.shape.hor i hi),
    (TwinFare.const 0 _).mono h.shape.ver⟩

namespace TiltedPathEstimates

variable {f : 𝓡 → GramTriple} {F : 𝓡 → AsymptoticMatrix3} (h : TiltedPathEstimates g ε f F)
local notation "R" z:max => GramTriple.push (f z) (F z)
include h

private lemma horizontal {v : 𝓡 → AsymptoticVector3} (hv : TwinFare ε v g.c) :
    TwinFare ε (fun z => F z *ᵥ v z - (v z 2) • (F z *ᵥ asymptoticUnitVec 2)) (g.c^2 / g.r) := by
  have b (i) hi := (hv.apply i).smul (h.hor i hi)
  refine (((b 0 (by decide)).add (b 1 (by decide))).mono ?_).congr ?_
  · rw [max_self, sq, ← mul_div_assoc]
  · intro z _
    dsimp only
    rw [sub_eq_iff_eq_add, mulVec_eq_sum, Fin.sum_univ_three]
    simp only [mulVec_asymptoticUnitVec, op_smul_eq_smul]

lemma d : TwinFare ε (fun z => (R z).d) (g.c^2 / g.r) :=
  (h.horizontal h.basis.d).congr fun z hz => by
    dsimp only
    rw [(h.basis.fixed z hz).2.1, zero_smul, sub_zero]
    rfl

lemma y : TwinFare ε (fun z => (R z).y) (g.c * g.Y / g.r) :=
  h.ver.congr fun z hz =>
    show F z *ᵥ _ = _ by rw [(h.basis.fixed z hz).1]

lemma shear : TwinFare ε (fun z => (R z).x - ((f 0).x 2) • (R z).y) (g.c^2 / g.r) :=
  (h.horizontal h.basis.x).congr fun z hz =>
    show F z *ᵥ _ - _ • (F z *ᵥ _) = F z *ᵥ _ - (f z).x 2 • _ by
      rw [(h.basis.fixed z hz).1, (h.basis.fixed z hz).2.2]

lemma x : TwinFare ε (fun z => (R z).x) (g.c^2 * (g.m / g.r)) := by
  have a := h.shear
  have b := (TwinFare.const ε ((f 0).x 2)).smul h.y
  refine ((a.add b).mono ?_).congr (fun _ _ => (sub_add_cancel ..).symm)
  trop [h.sits.tilt.x, h.sits.ok.base, h.sits.ok.column.1, h.sits.ok.leverage, g.ok_m]

end TiltedPathEstimates

namespace Sits
variable {f : GramTriple} {F : AsymptoticMatrix3} (h : Sits g f F)
local notation "R" => GramTriple.push f F
include h

/-- The tilted dual vector cannot be too short. -/
private lemma sturdy : M g.b g.r / (g.c^4 * g.r^2) ≤ ‖(R).ky‖ := by
  -- test on the high leg and on the horizontal part of the x leg
  have a := norm_dotProduct_le (R).ky (R).y
  have p := norm_dotProduct_le (R).ky ((R).x - f.x 2 • (R).y)
  rw [h.valid.ky_y, norm_one] at a
  rw [dotProduct_sub, dotProduct_smul, GramTriple.ky_x, h.valid.ky_y, smul_eq_mul, mul_one, zero_sub,
    norm_neg, h.tilt.x] at p
  -- at shallow depth, it is also almost the horizontal wedge
  have weak := h.shape.wedge
  rw [← upright_col h.det, sub_eq_iff_eq_add.mp h.tilt.hook, mulVec_add, mulVec_smul,
    ← h.tilt.valid.push_kx h.det, ← h.tilt.valid.push_ky h.det] at weak
  have size : ‖(R).kx‖ ≤ g.c^3 * g.Y / g.r^2 := by
    rw [GramTriple.kx, norm_smul, h.valid.norm_Ω]
    trop [norm_crossProduct_le (R).y (R).d, h.const.y.center,
      h.const.d.center, h.ok.base, h.ok.column]
  trop [weak, h.tilt.x, size, a, p, h.const.y.center, h.const.shear.center, h.ok.base, h.ok.column]

private lemma floor : M g.b g.r / (g.c^4 * g.r^2) ≤ ‖area f F‖ := by
  simpa [ky_area _ h.det, norm_smul, h.tilt.valid.norm_Ω] using h.sturdy

lemma detail : Detail g R := by
  have n := h.valid.norm_ky
  have a := h.sturdy
  change g.m / _ ≤ _ at a
  have u : ‖(R).X‖ ≤ g.c^2 * (g.m / g.r) := by
    have d : 0 < ‖(R).d‖ := norm_pos_iff.mpr h.valid.d_ne
    rw [GramTriple.ky, norm_smul, h.valid.norm_Ω] at n
    trop [d, norm_crossProduct_le (R).d (R).x, h.const.x.center, n]
  constructor
  · rw [GramTriple.norm_D]
    exact ⟨by trop [u, n, a, h.ok.base, g.ok_m], by trop [h.const.d.center, h.ok.base]⟩
  · rw [GramTriple.norm_q]
    constructor <;> trop [h.const.d.center, u, n, a, h.ok.base, g.ok_m]

end Sits

/-! ## The leading formula -/

def reciprocal (u : AsymptoticVector3) := (u ⬝ᵥ u)⁻¹

lemma price_reciprocal {u : 𝓡 → AsymptoticVector3}
    (he : ε ∈ Ico 0 1) (hu : TwinExact ε u) (hne : u 0 ≠ 0) :
    TwinFare ε (fun z => reciprocal (u z)) (‖u 0‖^2)⁻¹ := by
  have x : TwinExact ε (fun z => u z ⬝ᵥ u z) := by
    simp only [TwinExact, norm_dotProduct_self, sq]
    exact hu.dot hu
  simpa [TwinExact, reciprocal, norm_dotProduct_self] using
    x.inv he.1 he.2 (asymptoticVector_dot_self_pos hne).ne'

def blade (f : GramTriple) (F : AsymptoticMatrix3) :=
  (F *ᵥ f.d ⬝ᵥ F *ᵥ f.d) • f.x - (F *ᵥ f.d ⬝ᵥ F *ᵥ f.x) • f.d

def bevel (f : GramTriple) (F : AsymptoticMatrix3) (σ : 𝓡) :=
  (σ * reciprocal (area f F)) • vecMulVec (blade f F) (hook f)

def pointFee (b R : ℝ) (i : Fin 3) :=
  if i = 2 then (b^3)⁻¹ * R^2 / M b R ^ 2 else R^2 / M b R

def hookFee (b : ℝ) (i : Fin 3) :=
  if i = 2 then 1 else (b^3)⁻¹

omit [Scale] in
lemma fees_pos (hb : 1 ≤ b) (hR : 1 ≤ R) (i j) : 0 < pointFee b R i ∧ 0 < hookFee b j := by
  constructor
  · unfold pointFee; split <;> trop
  · unfold hookFee; split <;> trop

namespace TiltedPathEstimates
variable {f : 𝓡 → GramTriple} {F : 𝓡 → AsymptoticMatrix3} (h : TiltedPathEstimates g ε f F)
include h

lemma vert : TwinFare ε (fun z => (f z).x 2) (g.b^3)⁻¹ :=
  h.sits.tilt.x ▸ (TwinFare.const ..).congr (fun z hz => (h.basis.fixed z hz).2.2)

lemma high : TwinFare ε (fun z => area (f z) (F z)) (g.c^4 * M g.b g.r / g.r^2) :=
  (h.d.cross h.x).mono (by unfold Chart.m; trop [h.sits.ok.base])

lemma quiet (he : 0 ≤ ε) (hk : ε * g.c^8 < 1) :
    TwinExact (ε * g.c^8) (fun z => area (f z) (F z)) :=
  h.high.exact_at he (by positivity) hk.le (by trop [h.sits.floor, he, h.sits.ok.base])

private lemma blade_fee (i) :
    TwinFare ε (fun z => blade (f z) (F z) i)
      (g.c^5 * M g.b g.r ^ 2 / g.r^4 * pointFee g.b g.r i) := by
  simp only [blade, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pointFee]
  split
  · subst i
    refine (((h.d.dot h.d).mul h.vert).mono (by trop [h.sits.ok.base])).congr ?_
    intro z hz
    dsimp only
    rw [(h.basis.fixed z hz).2.1, mul_zero, sub_zero]
    rfl
  · exact (((h.d.dot h.d).mul (h.basis.x.apply i)).sub
      ((h.d.dot h.x).mul (h.basis.d.apply i))).mono (by unfold Chart.m; trop [h.sits.ok.base])

lemma hook_fee (i) : TwinFare ε (fun z => hook (f z) i) (g.c^3 * hookFee g.b i) := by
  have k : TwinFare ε (fun z => (f z).kx) (g.c^3) := by
    have yy : TwinFare ε (fun z => (f z).y) ‖(asymptoticUnitVec 2 : AsymptoticVector3)‖ :=
      (TwinFare.const ..).congr (fun z hz => (h.basis.fixed z hz).1)
    have y := yy.cross h.basis.d
    exact ((h.basis.x.dot y).smul y).mono (by rw [norm_asymptoticUnitVec]; trop [h.sits.ok.base])
  simp only [hook, Pi.sub_apply, Pi.smul_apply, asymptoticUnitVec, Pi.single_apply, hookFee]
  split <;> exact ((TwinFare.const ..).sub (h.vert.mul (k.apply i))).mono
    (by trop [h.sits.ok.base])

/-- Price the leading formula through an arc or a pair.
The denominator is handled by relative stability of area. -/
theorem price {σ : 𝓡 → 𝓡} (hs : TwinFare ε σ C)
    (he : 0 ≤ ε) {δ} (hd : δ ∈ Ico 0 1) (hk : δ ≤ ε * g.c^8)
    (ha : TwinExact δ (fun z => area (f z) (F z))) (i j) :
    TwinFare ε (fun z => bevel (f z) (F z) (σ z) i j)
      (g.c^40 * C * pointFee g.b g.r i * hookFee g.b j) := by
  have v : TwinFare ε (fun z => reciprocal (area (f z) (F z)))
      (g.c^16 * g.r^4 / M g.b g.r^2) := by
    have r := price_reciprocal hd ha (area_ne h.sits.tilt.valid h.sits.det)
    exact .of_pos he (r.fare.mono (by trop [h.sits.floor, h.sits.ok.base]))
      ((r.diff hd.1).mono (by trop [h.sits.floor, h.sits.ok.base, hk, hd.1, he]))
  have p := h.blade_fee i
  have q := h.hook_fee j
  have hb : 1 ≤ g.b := by trop [h.sits.ok.base]
  exact ((hs.mul v).mul (p.mul q)).mono
    (by trop [fees_pos hb h.sits.ok.base.1 i j, h.sits.ok.base, hs.nonneg])

end TiltedPathEstimates

/-! ## Pair interpolation -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

def bridge (x y : X) (z : 𝓡) := x + (2 * z) • (y - x)

@[simp] theorem bridge_center (x y : X) : bridge x y 0 = x := by simp [bridge]

@[simp] theorem bridge_half (x y : X) : bridge x y (2⁻¹) = y := by simp [bridge]

variable {X₀ : ℕ → Type} [Model X X₀]

theorem duo_gap {f : 𝓡 → X} (hf : TwinFare ε f C) (he : 0 ≤ ε) :
    ‖f (2⁻¹) - f 0‖ ≤ ε * C :=
  (hf.diff he).bound ⟨(↑(2 : ℕ))⁻¹, by norm_num, by rw [fixed_inv, fixed_natCast]; norm_num⟩

theorem bridge_fee [ModelVectorSpace X X₀] (he : ε ∈ Icc 0 1) {x y : X} (hx : ‖x‖ ≤ C)
    (hy : ‖y - x‖ ≤ ε * C) : TwinFare ε (bridge x y) C := by
  apply TwinFare.of_offset (by simpa) _ he.1 he.2
  simp [bridge]
  jets
  simpa

end

/-! ## Column pricing -/

lemma twin_columns {F : 𝓡 → AsymptoticMatrix3} {x : 𝓡 → AsymptoticVector3} {a b : Fin 3 → ℝ}
    (hF : ∀ i, TwinFare ε (fun z => F z *ᵥ asymptoticUnitVec i) (a i))
    (hx : ∀ i, TwinFare ε (fun z => x z i) (b i))
    (hb : ∀ i, b i * a i ≤ C) :
    TwinFare ε (fun z => F z *ᵥ x z) C := by
  have pos := (mul_nonneg (hx 0).nonneg (hF 0).nonneg).trans (hb 0)
  have step i := ((hx i).smul (hF i)).mono (hb i)
  simp only [asymptoticUnitVec, mulVec_single_one] at step
  simp only [mulVec_eq_sum, op_smul_eq_smul]
  exact TwinFare.sum pos (fun i _ => step i)

lemma fare_columns {F : 𝓡 → AsymptoticMatrix3} {x : 𝓡 → AsymptoticVector3} {a b : Fin 3 → ℝ}
    (hF : ∀ i, Fare (fun z => F z *ᵥ asymptoticUnitVec i) (a i))
    (hx : ∀ i, Fare (fun z => x z i) (b i))
    (hb : ∀ i, b i * a i ≤ C) :
    Fare (fun z => F z *ᵥ x z) C :=
  (twin_columns (fun i => .of_fare (hF i)) (fun i => .of_fare (hx i)) hb).fare

def ArcBill (b R ε : ℝ) (F : 𝓡 → AsymptoticMatrix3) (c : ℝ) : Prop :=
  ∀ i, TwinFare ε (fun z => F z *ᵥ asymptoticUnitVec i) (colFee b R c i)

theorem bridge_arcBill {F G} (he : ε ∈ Icc 0 1) (hc : 1 ≤ c) (hR : 1 ≤ R)
    (hx : Bill R (rise (b^2) R) c c F)
    (hy : Bill R (rise (b^2) R) ε ε (G - F)) :
    ArcBill b R ε (bridge F G) c := by
  intro i
  simp only [bridge, add_mulVec, smul_mulVec, sub_mulVec]
  apply bridge_fee he (bill_col.mp hx i)
  rw [← sub_mulVec]
  exact (bill_col.mp hy i).trans (by trop [hc, hR, fee_range (b := b) hR i, he.1])

variable {F : 𝓡 → AsymptoticMatrix3}

abbrev fullChart (b R c : ℝ) : Chart := ⟨R, rise (b^2) R, c, b, b⟩

omit [Scale] in
lemma fullChart_ok (hR : 1 ≤ R) (hc : 1 ≤ c) (gap : c^1000000 < b) :
    (fullChart b R c).OK :=
  ⟨⟨hR, hc, gap.le, gap⟩, le_max_left .., le_rfl⟩

lemma ArcBill.lot {f} (h : ArcBill b R ε F c)
    (hs : Sits (fullChart b R c) (f 0) (F 0))
    (ht : Slant (fullChart b R c) ε f) :
    TiltedPathEstimates (fullChart b R c) ε f F :=
  ⟨hs, ht, fun i hi => by simpa [colFee, liftCost, hi] using h i, h 2⟩

theorem lot_bridge {f g} {F G} (hR : 1 ≤ R) (hc : 1 ≤ c) (gap : c^1000000 < b)
    (hf : Tilt f b c) (hg : Tilt g b c)
    (shape : Shape R (rise (b^2) R) c c F) (hd : F.det = 1)
    (he : ε ∈ Icc 0 1) (hm : ‖g - f‖ ≤ ε) (hx : g.x 2 = f.x 2)
    (near : Bill R (rise (b^2) R) ε ε (G - F)) :
    TiltedPathEstimates (fullChart b R c) ε (bridge f g) (bridge F G) := by
  have m := hm.trans (le_mul_of_one_le_right he.1 hc)
  refine (bridge_arcBill he hc hR shape.toBill near).lot ?_ ?_
  · rw [bridge_center, bridge_center]
    exact ⟨fullChart_ok hR hc gap, hf, hd, shape⟩
  refine ⟨bridge_fee he hf.x_le ((norm_fst_le _).trans ((norm_fst_le _).trans m)),
    bridge_fee he hf.d_le ((norm_snd_le _).trans m),
    fun z _ => ⟨?_, ?_, ?_⟩⟩
  · change bridge f.y g.y z = _
    simp [bridge, hf.y, hg.y]
  · change bridge f.d g.d z 2 = _
    simp [bridge, hf.d, hg.d]
  · rw [bridge_center]
    change bridge f.x g.x z 2 = _
    simp [bridge, hx]

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
