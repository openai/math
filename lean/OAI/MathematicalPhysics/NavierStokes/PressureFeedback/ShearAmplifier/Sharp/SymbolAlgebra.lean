module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap

/-!
# Through-stroke column bounds

* Triangular estimates for normalized frame columns and their duals.
* Deep regime: stroke slips cost little in relative change.
* Short path: panels, including varying strengths, give relative control
  across small spatial displacements.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set Matrix GramTriple Loom
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Estimates Rules

set_option autoImplicit false

/-!
## Triangular estimates

Switching between mounted columns and duals. Also isolate the estimate
needed for the final static projection, as a test (`Runs`) on the clock
and columns.

Later, apply to all times via deep bounds or via panel estimates (short
trajectory). `Low.address` also tidies phase-normal comparison when the
frame changes little and the angle varies by at most κ^−.03.
-/

section Box
variable [Scale]

/-- Norms of the images of EW, vertical, axis. -/
abbrev H (e : AsymptoticVector2) (F : AsymptoticMatrix3) := ‖F *ᵥ EW e‖
abbrev Y (F : AsymptoticMatrix3) := ‖F *ᵥ asymptoticUnitVec 2‖
abbrev D (e : AsymptoticVector2) (F : AsymptoticMatrix3) := ‖F *ᵥ axis e‖
abbrev normalOf (F : AsymptoticMatrix3) (k : AsymptoticVector3) := F⁻¹ᵀ *ᵥ k

structure Boxed (e : AsymptoticVector2) (F : AsymptoticMatrix3) : Prop where
  unit : e ⬝ᵥ e = 1
  det : F.det = 1

namespace Boxed

variable {e : AsymptoticVector2} {F : AsymptoticMatrix3} (b : Boxed e F)
include b

lemma ratio {G : AsymptoticMatrix3} {c : ℝ}
    (x : H e G * Y F * D e F ≤ c)
    (y : Y G * H e F * D e F ≤ c)
    (d : D e G * H e F * Y F ≤ c) : ‖G * F⁻¹‖ ≤ c := by
  apply Ellipse.matrix_le ((mount_valid b.unit 0).push b.det)
  · rw [push_x, mulVec_mulVec, rel_mul b.det]; exact x
  · rw [push_y, mulVec_mulVec, rel_mul b.det]; exact y
  · rw [push_d, mulVec_mulVec, rel_mul b.det]; exact d

lemma lower (k v) : ‖k ⬝ᵥ v‖ ≤ ‖normalOf F k‖ * ‖F *ᵥ v‖ := by
  rw [← duality b.det]; trop []

lemma x_le : ‖normalOf F (EW e)‖ ≤ Y F * D e F := by
  have h := mount_valid b.unit 0
  have w := Ellipse.kx_le (h.push b.det)
  rw [h.push_kx b.det, mount_kx b.unit] at w
  exact w

lemma z_le : ‖normalOf F (asymptoticUnitVec 2)‖ ≤ H e F * D e F := by
  have h := mount_valid b.unit 0
  have w := Ellipse.ky_le (h.push b.det)
  rw [h.push_ky b.det, mount_ky b.unit, zero_smul, sub_zero] at w
  exact w

lemma z_ge : 1 ≤ ‖normalOf F (asymptoticUnitVec 2)‖ * Y F := by
  simpa [asymptoticUnitVec, Y] using b.lower (asymptoticUnitVec 2) (asymptoticUnitVec 2)

variable [p : Params]

lemma k_ge (q : Address) (i) :
    ‖hor (q.k e i)‖ ≤ ‖normalOf F (q.k e i)‖ * H e F := by
  rw [← q.kEW b.unit]
  exact b.lower ..

lemma end_ge : ‖α₂‖ ≤ ‖normalOf F (final e)‖ * H e F := by
  have w := b.lower (final e) (EW e)
  simpa [final, smul_dotProduct, b.unit] using w

lemma final_ge : 1 ≤ ‖normalOf F (final e)‖ * Y F := by
  simpa [asymptoticUnitVec, Y, final] using b.lower (final e) (asymptoticUnitVec 2)

lemma k_le (q : Address) (i) :
    ‖normalOf F (q.k e i)‖ ≤
      max (‖hor (q.k e i)‖ * Y F) (‖q.k e i 2‖ * H e F) * D e F := by
  have exp := (mount_valid b.unit 0).expansion_dual (q.k e i)
  rw [q.k_d, zero_smul, add_zero, mount_kx b.unit, mount_ky b.unit,
    zero_smul, sub_zero, mount_x, mount_y,
    show q.k e i ⬝ᵥ asymptoticUnitVec 2 = q.k e i 2 by simp [asymptoticUnitVec]] at exp
  conv_lhs =>
    unfold normalOf
    rw [← exp, mulVec_add, mulVec_smul, mulVec_smul]
  trop [b.x_le, b.z_le, q.kEW b.unit i]

/-- Cost to change from vertical normal to final-slot normal. -/
lemma ratio_probe :
    ‖normalOf F (final e)‖ ≤ max 1 (‖α₂‖ * Y F ^ 2 * D e F) * ‖normalOf F (asymptoticUnitVec 2)‖ := by
  rw [normalOf, final_sub, mulVec_sub, mulVec_smul]
  trop [b.x_le, b.z_ge]

lemma Q : ‖(figure (mount2 e) F).Q‖ = (D e F / ‖normalOf F (final e)‖) ^ 2 := by
  have h := flag_valid b.unit
  rw [figure, Ellipse.norm_Q (h.push b.det), h.push_ky b.det, final_ky b.unit,
    push_d, mount_axis, D, normalOf]

lemma offset :
    let s := figure (mount2 e) F
    ‖normalOf F (final e)‖ * max ‖s.r‖ ‖s.η - α₂⁻¹‖ =
      ‖α₂‖⁻¹ * ‖normalOf F (asymptoticUnitVec 2)‖ := by
  have id : side (mount2 e) α₂⁻¹ = α₂⁻¹ • asymptoticUnitVec 2 := by
    rw [side, mount_kx b.unit, mount_ky b.unit, smul_sub, inv_smul_smul₀ α₂_pos.ne']
    abel
  have h := flag_valid b.unit
  have w := Ellipse.norm_side (h.push b.det) α₂⁻¹
  rw [h.push_ky b.det, final_ky b.unit, Ellipse.push_side h b.det, id,
    mulVec_smul, norm_smul, norm_inv] at w
  exact w.symm

end Boxed

section Last
variable [p : Params] {q : Address} {e : AsymptoticVector2} {a t : 𝓡} {U : Set 𝓡} {F : Path}

/-- Final-slip projection onto EW (before applying probe). -/
lemma Address.projection (q : Address) (he : e ⬝ᵥ e = 1) (hf : PathOK F a U) (ht : t ∈ U) :
    EW e ⬝ᵥ (q.stroke e a F 14).l a t = q.dose 14 * (q.focus e a F t).T := by
  let s := q.stroke e a F 14
  have ky : s.k = (mount2 e).ky := (final_ky he).symm
  have ax := load_axis he (q.dose 14)
  rw [← ky] at ax
  have w := ax.coeff_l (s := s) (hf.stroke e q 14) (fun _ _ => rfl) hf.mem ht
  rw [mount_kx he, load_x] at w
  exact w

omit p in
lemma child_normal {s : Stroke} (g : s.Good U) (ha : a ∈ U) (ht : t ∈ U) (k : AsymptoticVector3) :
    normalOf (s.child a t) k =
      normalOf (s.F t) k - (k ⬝ᵥ s.l a t) • s.K t := by
  have test : (s.H a t)ᵀ *ᵥ k = k + (k ⬝ᵥ s.l a t) • s.k := by
    rw [Stroke.H, transpose_add, transpose_one, add_mulVec, one_mulVec,
      transpose_vecMulVec, outer_mulVec, dotProduct_comm]
  rw [eq_sub_iff_add_eq, ← g.child_K ha ht, normalOf, ← mulVec_smul, ← mulVec_add, ← test,
    mulVec_mulVec, ← transpose_mul, Stroke.child, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mi (g.H_det ha ht), one_mul]

structure Runs (e : AsymptoticVector2) (P : AsymptoticMatrix3) (T : 𝓡) : Prop where
  scale : ‖T‖ ≤ cap 731 * bp ^ 2
  loaded : ‖T‖ * ‖α₂‖ * Y P ^ 2 * D e P ≤ cap 750 * bp ^ 2

namespace Address
variable [Separated p] (he : e ⬝ᵥ e = 1) (hq : q.Ordinary)
  (hf : PathOK F a U) (ht : t ∈ U)
include he hq hf ht

/-- Cost of the projected final slip: `Runs` pays for both terms
in `ratio_probe`. -/
lemma bill (runs : q.dose 14 ≠ 0 → Runs e (q.film e a F 14 t) (q.focus e a F t).T) :
    let s := q.stroke e a F 14
    let normal := normalOf (s.F t) (asymptoticUnitVec 2)
    let price := ‖probe * (EW e ⬝ᵥ s.l a t)‖
    price * ‖s.K t‖ ≤ cap 760 * ‖normal‖ := by
  dsimp only
  rw [q.projection he hf ht]
  by_cases z : q.dose 14 = 0
  · rw [z]; trop []
  let P := q.film e a F 14 t
  change _ * ‖normalOf P (final e)‖ ≤ cap 760 * ‖normalOf P (asymptoticUnitVec 2)‖
  have b : Boxed e P := ⟨he, (hf.film e q 14).det t ht⟩
  trop [hq.dose 14, (runs z).loaded, (runs z).scale, b.ratio_probe]

lemma tilted
    (clock : ‖(q.focus e a F t).T‖ ≤ cap 731 * bp ^ 2)
    (late : Y (q.film e a F 14 t) ^ 2 * D e (q.film e a F 14 t) ≤ cap 750 * bp ^ 2) :
    ∀ n ∈ ({14, 15} : Set (Fin 16)),
      ‖probe‖ * ‖normalOf (q.film e a F n t) (EW e)‖ ≤
        cap 795 * ‖normalOf (q.film e a F n t) (final e)‖ := by
  let s := q.stroke e a F 14
  have g := hf.stroke e q 14
  have pre : ‖probe‖ * ‖normalOf (q.film e a F 14 t) (EW e)‖ ≤
      cap 795 * ‖normalOf (q.film e a F 14 t) (final e)‖ := by
    have b : Boxed e (q.film e a F 14 t) := ⟨he, (hf.film e q 14).det t ht⟩
    trop [b.x_le, b.final_ge, late]
  rintro n (rfl | h)
  · exact pre
  rw [show n = (14 : I).succ from h, q.film_succ]
  have knew : normalOf (s.child a t) (final e) = s.K t := g.child_K hf.mem ht
  rw [knew, child_normal g hf.mem ht, q.projection he hf ht]
  change ‖probe‖ * ‖normalOf (s.F t) _ - _ • s.K t‖ ≤ _
  change ‖probe‖ * ‖normalOf (s.F t) _‖ ≤ _ * ‖s.K t‖ at pre
  trop [hq.dose 14, clock, pre]

end Address
end Last

end Box

/-!
## Through the deep prefix

A stroke makes a tiny relative change everywhere deep. The phase
normal at each time has norm comparable to the depth times the
horizontal carrier norm. Transporting the stroke impulse over time
can lose a depth ratio, but preserves the desired smallness thanks
to this normal bound and the small axial length.
-/

section Deep
variable [Scale] [p : Params] [Separated p]

namespace Arena

/-- The deep columns. -/
structure High (e : AsymptoticVector2) (F : AsymptoticMatrix3) (r : ℝ) : Prop extends Boxed e F where
  h : H e F ≤ cap 799 / r
  y : Y F ≤ cap 799 * r ^ 2
  d : D e F ≤ cap 799 / r
  floor : kp 0.548 ≤ r

namespace High
variable {e : AsymptoticVector2} {F G : AsymptoticMatrix3} {r s : ℝ} (f : High e F r)
include f

omit [Separated p] in
lemma firm {δ} (a : Firm F G δ) : High e G r :=
  ⟨⟨f.unit, a.g⟩, (a.column _).trans_le f.h, (a.column _).trans_le f.y,
    (a.column _).trans_le f.d, f.floor⟩

lemma crossing (g : High e G s) (earlier : r ≤ cap 799 * s) :
    ‖F * G⁻¹‖ ≤ cap 799.1 * s / r := by
  apply g.ratio
  · trop [f.h, g.y, g.d, f.floor, g.floor]
  · trop [f.y, g.h, g.d, f.floor, g.floor, earlier]
  · trop [f.d, g.h, g.y, f.floor, g.floor]

lemma normal {q : Address} (hq : q.Ordinary) (i) :
    ‖normalOf F (q.k e i)‖ ≤ ‖hor (q.k e i)‖ * cap 799.1 * r := by
  trop [f.h, f.y, f.d, f.floor, hq.steep f.unit i, f.k_le q i]

/-- From `G` (earlier, depth `s`) to `F` (depth `r`): matrix transport
can cost `s/r`, but the ratio of phase normals gains `r/s`. -/
lemma transported {q : Address} (hq : q.Ordinary) (i) (g : High e G s)
    (earlier : r ≤ cap 799 * s) (n : AsymptoticVector3)
    (fee : ‖G *ᵥ n‖ * ‖normalOf G (q.k e i)‖ ≤ ‖q.dose i‖ * D e G) :
    ‖F *ᵥ n‖ * ‖normalOf F (q.k e i)‖ ≤ kp (-0.5) := by
  have mv := norm_mulVec_le (F * G⁻¹) (G *ᵥ n)
  rw [mulVec_mulVec, rel_mul g.det] at mv
  trop [mv, f.normal hq i, g.k_ge q i, g.h, g.d, f.floor, g.floor, fee, hq.dose i,
    f.crossing g earlier, earlier]

lemma qbound : ‖(figure (mount2 e) F).Q‖ ≤ cap 799.1 / (‖α₂‖ * r ^ 2) ^ 2 := by
  trop [f.Q, f.d, f.h, f.end_ge, f.floor]

lemma sun (hr : cap 810 ≤ r) :
    max ‖(figure (mount2 e) F).r‖ ‖(figure (mount2 e) F).η - α₂⁻¹‖ ≤ kp (-10) := by
  trop [f.offset, f.z_le, f.h, f.d, hr, f.end_ge]

end High

variable {w : Arena} {x : AsymptoticVector3} (a : w.Ready) (hx : x ∈ w.patch)
variable {t : 𝓡}

namespace Ready

include a hx

lemma high_V (ht : t ∈ w.deep) : High w.e (w.V x t) (w.rV t) := by
  obtain ⟨hor, y⟩ := a.deepBounds x hx t ht
  refine ⟨⟨a.unit, (a.long_ok hx).det t (a.deep ht)⟩, ?_, y,
    (a.span x hx t (a.deep ht)).trans (by trop [(a.earlier t ht).1]), (a.earlier t ht).1⟩
  simpa [H, EW, norm_unit a.unit] using Geo.Tang.upper' (u := EW w.e) hor rfl

variable {q : Address} (hq : q.Ordinary)
include hq

/-- If the parent has remained deep then stroke slip here is cheap. -/
private lemma slip_of_high (ht : t ∈ w.deep) (i : I)
    (g : ∀ u ∈ w.deep,
      High w.e (q.film w.e w.c.a (w.V x) i.castSucc u) (w.rV u)) :
    let s := q.stroke w.e w.c.a (w.V x) i
    ‖s.F t *ᵥ s.l w.c.a t‖ * ‖s.K t‖ ≤ kp (-0.5) := by
  intro s
  have f := a.long_ok hx
  have gn : s.Good w.c.U := f.stroke w.e q i
  have span := f.span (a.deep ht)
  have k : 0 < ‖s.K t‖ := norm_pos_iff.mpr
    (co_nonzero (g t ht).det (q.k_ne a.unit i))
  rw [Stroke.l, ← intervalIntegral_const_mulVec (gn.nreg.ni.mono span), ← le_div_iff₀ k]
  apply norm_intervalIntegral_le_short
    ((NearlyInternalOn.const _).mulVec (gn.nreg.ni.mono span)) (a.long t (a.deep ht))
  intro u hu
  obtain ⟨deep, early⟩ := (a.earlier t ht).2 u hu
  rw [le_div_iff₀ k]
  apply (g t ht).transported hq i (g u deep) early
  rw [D, q.film_axis]
  exact q.impulse_le a.unit (g u deep).det

lemma deep_firm (n) : ∀ t ∈ w.deep,
    Firm (w.V x t) (q.film w.e w.c.a (w.V x) n t) (kp (-0.5)) := by
  induction n using Fin.induction with
  | zero =>
    rw [Address.film_zero]
    exact fun _ ht => Firm.refl (a.high_V hx ht).det ⟨by tfast, by tfast⟩
  | succ i ih =>
    intro t ht
    let s := q.stroke w.e w.c.a (w.V x) i
    have d : (s.F t).det = 1 := (ih t ht).g
    refine (ih t ht).trans ⟨d, a.long_det hx q i.succ t (a.deep ht), (ih t ht).small, ?_⟩
    rw [Address.film_succ]
    change ‖s.child w.c.a t * (s.F t)⁻¹ - 1‖ ≤ _
    rw [Stroke.child, Stroke.H, Matrix.mul_add, mul_one, Matrix.add_mul, mi d,
      add_sub_cancel_left, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]
    exact (Rules.outer ..).trans (a.slip_of_high hx hq ht i
      (fun u hu => (a.high_V hx hu).firm (ih u hu)))

lemma high (n) (ht : t ∈ w.deep) :
    High w.e (q.film w.e w.c.a (w.V x) n t) (w.rV t) :=
  (a.high_V hx ht).firm (a.deep_firm hx hq n t ht)

lemma deep_slip (ht : t ∈ w.deep) :
    let s := q.stroke w.e w.c.a (w.V x) 14
    ‖s.F t *ᵥ s.l w.c.a t‖ * ‖s.K t‖ ≤ (cap 703)⁻¹ :=
  (a.slip_of_high hx hq ht 14 (fun _ hu => a.high hx hq _ hu)).trans (by tfast)

lemma high_clock (ht : t ∈ w.deep) :
    ‖(q.focus w.e w.c.a (w.V x) t).T‖ ≤ cap 799.2 / (‖α₂‖ * w.rV t ^ 2) ^ 2 := by
  apply ((a.long_ok hx).film w.e q 14).clock a.unit (a.deep ht) (a.long t (a.deep ht))
  intro u hu
  obtain ⟨deep, early⟩ := (a.earlier t ht).2 u hu
  have f := a.high hx hq 14 deep
  exact f.qbound.trans (by trop [f.floor, early, (a.earlier t ht).1])

lemma deep_clock (ht : t ∈ w.deep) :
    ‖(q.focus w.e w.c.a (w.V x) t).T‖ ≤ bp ^ 2 / cap 792 := by
  trop [a.high_clock hx hq ht, (a.earlier t ht).1]

lemma deep_runs (ht : t ∈ w.deep) :
    Runs w.e (q.film w.e w.c.a (w.V x) 14 t) (q.focus w.e w.c.a (w.V x) t).T := by
  refine ⟨(a.deep_clock hx hq ht).trans (by tfast), ?_⟩
  have f := a.high hx hq 14 ht
  trop [f.y, f.d, f.floor, a.high_clock hx hq ht]

lemma sunk (ht : t ∈ w.sun) :
    let s := q.focus w.e w.c.a (w.V x) t
    ‖s.r‖ ≤ kp (-10) ∧ ‖s.T‖ ≤ kp (-10) ∧ ‖s.η - α₂⁻¹‖ ≤ kp (-10) :=
  let ⟨d, l⟩ := a.sun t ht
  let ⟨m, y⟩ := max_le_iff.mp ((a.high hx hq 14 d).sun l)
  ⟨m, (a.high_clock hx hq d).trans (by trop [l]), y⟩

lemma deep_couple {u y} {q' : Address} (hy : y ∈ w.patch) (hq' : q'.Ordinary)
    (ht : t ∈ w.deep) (hu : u ∈ w.deep) (near : ‖w.V y u * (w.V x t)⁻¹‖ ≤ 1) (n) :
    Firm (q.film w.e w.c.a (w.V x) n t) (q'.film w.e w.c.a (w.V y) n u) 1 :=
  have f := a.deep_firm hx hq n t ht
  have g := a.deep_firm hy hq' n u hu
  ((f.mono f.small le_rfl).symm.trans (.of_near f.f g.f near)).trans (g.mono g.small le_rfl)

end Ready
end Arena

end Deep

/-!
## Surface of the short-path panels

At short-path depths, products of lengths (one of each column,
at possibly different panels or positions but same depth) cost at
most κ^.84. Since the panel has disc regularity on
our wide shifts, smaller displacements put two frames within
κ^−.04 of each other (in relative error). Also allow variation in
a strength parameter: here the frame is affine.

Clock test in two regimes: Q bounded over all short depths; if
reading the clock high enough into the turn, Q is substantially
smaller all the way from the short initial time.
-/

section Skin
variable [Scale] [p : Params] [Separated p]

structure Low (e : AsymptoticVector2) (F : AsymptoticMatrix3)
    (r : ℝ) : Prop extends Boxed e F, Columns e F r where
  depth : r ∈ Icc 1 (kp 0.551)

namespace Low
variable {e : AsymptoticVector2} {F G : AsymptoticMatrix3} {r : ℝ} (f : Low e F r)
include f

omit [Separated p] in
lemma firm {δ} (a : Firm F G δ) : Low e G r :=
  ⟨⟨f.unit, a.g⟩, ⟨(a.column _).trans_le f.x, (a.column _).trans_le f.y,
    (a.column _).trans_le f.d⟩, f.depth⟩

lemma crossing (g : Columns e G r) : ‖G * F⁻¹‖ ≤ kp 0.84 := by
  apply f.ratio
  · trop [g.x, f.y, f.d, f.depth.1, f.depth.2]
  · trop [g.y, f.x, f.d, f.depth.1, f.depth.2]
  · trop [g.d, f.x, f.y, f.depth.1, f.depth.2]

lemma qbound : ‖(figure (mount2 e) F).Q‖ ≤ cap 731 * bp ^ 2 := by
  trop [f.Q, f.y, f.d, f.final_ge, f.depth.1, f.depth.2]

lemma qturn (h : kp 0.17 ≤ r) : ‖(figure (mount2 e) F).Q‖ ≤ kp 1.2 := by
  trop [f.Q, f.y, f.d, f.final_ge, h, f.depth.2]

lemma runs {T : 𝓡} (h : ‖T‖ ≤ cap 731 * bp ^ 2)
    (k : kp 0.502 ≤ r → ‖T‖ ≤ kp 1.2) : Runs e F T := by
  refine ⟨h, ?_⟩
  rcases le_total (kp 0.502) r with l | l
  · trop [k l, f.y, f.d, l, f.depth.2]
  · trop [h, f.y, f.d, f.depth.1, l]

lemma late (h : r ≤ cap 701) :
    Y F ^ 2 * D e F ≤ cap 750 * bp ^ 2 ∧ Y F ≤ kp 0.9 := by
  constructor <;> trop [f.y, f.d, f.depth.1, h]

private lemma angle {a b : 𝓡} (close : ‖mk3 e b - mk3 e a‖ ≤ kp (-0.03)) :
    ‖normalOf F (mk3 e b)‖ = ‖normalOf F (mk3 e a)‖ := by
  have lo : 1 ≤ ‖normalOf F (mk3 e a)‖ * H e F := by
    simpa [H, f.unit] using f.lower (mk3 e a) (EW e)
  have ez : mk3 e b - mk3 e a = (b - a) • asymptoticUnitVec 2 := by
    rw [add_height b, add_height a, add_sub_add_left_eq_sub, sub_smul]
  rw [ez] at close
  suffices ‖normalOf F (mk3 e b) - normalOf F (mk3 e a)‖ < ‖normalOf F (mk3 e a)‖ by
    trop [this]
  rw [← mulVec_sub, ez, mulVec_smul]
  trop [f.x, f.d, f.z_le, f.depth.1, f.depth.2, lo, close]

lemma address {δ} (a : Firm F G δ) {q q' : Address} {i}
    (close : ‖q'.k e i - q.k e i‖ ≤ kp (-0.03)) :
    ‖normalOf G (q'.k e i)‖ = ‖normalOf F (q.k e i)‖ := by
  refine (a.co _).trans ?_
  induction i using Fin.lastCases with
  | last =>
    exact congrArg (fun k => ‖normalOf F k‖) (q'.k_last.trans q.k_last.symm)
  | cast i =>
    rw [Address.k_cast, Address.k_cast] at close ⊢
    exact f.angle close

end Low

structure Hop (x y : AsymptoticVector3) : Prop where
  h : ‖hor (y - x)‖ ≤ kp (-0.978)
  v : ‖(y - x) 2‖ ≤ (cap 801.8)⁻¹

lemma Close.hop {z z'} (h : Close z z') : Hop z.1 z'.1 :=
  ⟨h.1.trans (by tfast), h.2.1.trans (by tfast)⟩

variable {w : Arena} {x y : AsymptoticVector3} {t : 𝓡}

lemma Hop.wide (h : Hop x y) : y - x ∈ Arena.wide :=
  ⟨h.h.trans (by tfast), h.v.trans (by tfast)⟩

namespace Arena.Ready
variable (a : w.Ready) (hx : x ∈ w.patch)
include a hx

lemma hop_patch (h : Hop x y) : y ∈ w.patch := by
  simpa using a.edge x hx _ h.wide

omit [Separated p] in
private lemma wide_patch {v : AsymptoticVector3} (hv : v ∈ wide) {z : 𝓡} (hz : ‖z‖ < 1) :
    x + z • v ∈ w.patch := by
  refine a.edge x hx _ ⟨?_, ?_⟩
  · rw [map_smul]; trop [hv.1, hz]
  · rw [Pi.smul_apply]; trop [hv.2, hz]

variable (h : Hop x y) (ht : t ∈ w.c.U') {F : AsymptoticVector3 → Path}
include h ht

omit [Separated p] h in
lemma low_panel (g : w.Panel F) (d : (F x t).det = 1) :
    Low w.e (F x t) (w.r t) :=
  ⟨⟨a.unit, d⟩, g.columns x hx t ht, a.r t ht⟩

-- Disc pricing on the wide shifts buys κ^−.9 on our hop; even after
-- paying κ^.84 to relativize, this suffices.
private lemma panel_fee (g : w.Panel F) (d : (F x t).det = 1) :
    ‖F y t * (F x t)⁻¹ - 1‖ ≤ kp (-0.04) := by
  have u : DiscMap 𝓡 w.patch wide (fun z => F z t * (F x t)⁻¹) (kp 0.84) :=
    fun z hz v hv => ((g.disc z hz t ht v hv).matMul (.const _)).bdisc fun _ hs =>
      (a.low_panel hx ht g d).crossing (g.columns _ (a.wide_patch hz hv hs) t ht)
  let ε := cpowN (Expo.κ * (-0.9))
  have n : ‖ε‖ = kp (-0.9) := norm_cpowN _
  have hv : ε⁻¹ • (y - x) ∈ wide := by
    constructor
    · rw [map_smul]; trop [n, h.h]
    · rw [Pi.smul_apply]; trop [n, h.v]
  let : CompleteSpace AsymptoticMatrix3 := inferInstanceAs (CompleteSpace (Fin 3 → Fin 3 → 𝓡))
  have k := u.norm_sub_le hx ε (cpowN_pos _).ne' (by rw [n]; tfast) hv
  rw [mi d, n] at k
  exact k.trans (by tfast)

lemma firm_panel (g : w.Panel F) (d : (F x t).det = 1) (e : (F y t).det = 1) :
    Firm (F x t) (F y t) (kp (-0.04)) :=
  ⟨d, e, by tfast, a.panel_fee hx h ht g d⟩

lemma firm_family {G : 𝓡 → AsymptoticVector3 → Path} {m n : 𝓡} {M : ℝ}
    {A B : AsymptoticMatrix3} (d : A.det = 1) (e : B.det = 1)
    (panels : ∀ m, ‖m‖ ≤ M → w.Panel (G m))
    (affine : ∀ u, G u y t = G 0 y t + u • (G 1 y t - G 0 y t))
    (left : A = G m x t) (right : B = G n y t)
    (le : 1 ≤ M) (hm : ‖m‖ ≤ M) (close : ‖n - m‖ ≤ kp (-0.9)) :
    Firm A B (kp (-0.04)) := by
  subst A B
  refine ⟨d, e, by tfast, ?_⟩
  have cr (u) (hu : ‖u‖ ≤ 1) :=
    (a.low_panel hx ht (panels m hm) d).crossing
      ((panels u (hu.trans le)).columns _ (a.hop_patch hx h) t ht)
  have dif : G n y t - G m y t = (n - m) • (G 1 y t - G 0 y t) := by
    rw [affine n, affine m, add_sub_add_left_eq_sub, sub_smul]
  rw [← sub_add_sub_cancel _ (G m y t * (G m x t)⁻¹),
    ← Matrix.sub_mul, dif, smul_mul_assoc, Matrix.sub_mul]
  trop [a.panel_fee hx h ht (panels m hm) d, close, cr 0 (by simp), cr 1 (by simp)]

end Arena.Ready

end Skin

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
