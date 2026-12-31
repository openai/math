module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear

-- internal

/-!
# Estimates for operations respecting arcs

We use power balls, `B.Bd a x` corresponding to `‖x‖ ≤ K^a` for pricing
purposes. A Lipschitz estimate holds, with constant given just by the
cost bound on the image (adjusting for domain radius). We also give a
chord estimate: the affine-linearity error on a segment is quadratic in
its length (for image balls respecting coefficient extraction). Thus
on a smaller ball we can bound homogeneity and additivity
errors, assuming the operation cheap at zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section

variable {K : Scale}
variable {E : ℋ (Type*)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℝ E]
variable {F : ℋ (Type*)} [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℝ F]

/-- Arc in a given ball. -/
structure Arc (B : PowerBall K E) (a : ℝ) (f : ℋ (ℝ → E)) : Prop where
  bd (t : ℋ ℝ) : K.Bd 0 t → B.Bd a (f t)
  plot : B.Plot .arc f

/-- Sends ball `a` to ball `b` and preserves arcs there. -/
structure On (B : PowerBall K E) (D : PowerBall K F) (a b : ℝ) (g : ℋ (E → F)) : Prop where
  bd {x : ℋ E} : B.Bd a x → D.Bd b (g x)
  plot {f : ℋ (ℝ → E)} : B.Arc a f → D.Plot .arc (fun t => g (f t))

variable {B : PowerBall K E} {D : PowerBall K F} {a b q : ℝ} {x y : ℋ E}
  {f f' : ℋ (ℝ → E)} {g : ℋ (E → F)}

lemma Arc.const (h : B.Bd a x) : B.Arc a (fun _ => x) := /-impl-/
  ⟨fun _ _ => h, .const_bd h⟩

lemma Arc.add (hf : B.Arc a f) (hf' : B.Arc a f') :
    B.Arc a (fun t => f t + f' t) := /-impl-/
  ⟨fun t ht => (hf.bd t ht).add (hf'.bd t ht), hf.plot.add hf'.plot⟩

lemma Arc.line (hx : B.Bd a x) (hy : B.Bd a y) : B.Arc a (fun t => x + t • y) := /-impl-/
  ⟨fun _ ht => hx.add (hy.smul_zero ht),
    (Plot.const_bd hx).add ((Plot.const_bd hy).smul (Scale.plot_id ..))⟩

lemma Arc.mono (hf : B.Arc a f) (h : a ≤ b) : B.Arc b f := /-impl-/
  ⟨fun t ht => (hf.bd t ht).mono h, hf.plot⟩

lemma On.arc (hg : B.On D a b g) (hf : B.Arc a f) :
    D.Arc b (fun t => g (f t)) := /-impl-/
  ⟨fun t ht => hg.bd (hf.bd t ht), hg.plot hf⟩

variable {c : ℋ ℝ} {r : ℝ}

lemma Arc.const_smul (hf : B.Arc a f) (hc : K.Bd r c) :
    B.Arc (r + a) (fun t => c • f t) := /-impl-/
  ⟨fun t ht => (hf.bd t ht).smul hc, hf.plot.smul (.const_bd hc)⟩

namespace On

variable (hg : B.On D a b g)
include hg

lemma pre_smul (hc : K.Bd r c) : B.On D (a - r) b (fun x => g (c • x)) := /-impl-/ by
  have e : r + (a - r) ≤ a := by linarith only
  exact ⟨fun hx => hg.bd ((hx.smul hc).mono e),
    fun hf => hg.plot ((hf.const_smul hc).mono e)⟩

lemma smul (hc : K.Bd r c) : B.On D a (r + b) (fun x => c • g x) := /-impl-/
  ⟨fun hx => (hg.bd hx).smul hc,
    fun hf => ((hg.arc hf).const_smul hc).plot⟩

/-! ### Estimates -/

-- begin internal

/-- Enlarge the segment to an arc in the domain, hence in the image ball. -/
private lemma stretch (hx : B.Bd a x) (h : B.Bd q (y - x)) :
    ∃ f : ℋ (ℝ → F), D.Arc b f ∧ Ev (f 0 = g x ∧ f (K.val ^ (q - a)) = g y ∧
      ∀ c, f (c * K.val ^ (q - a)) = g (x + c • (y - x))) := by
  have u := K.pow_mag (q - a)
  refine ⟨_, hg.arc (Arc.line hx ((h.smul u.inv.bd).mono (by linarith only))), ?_⟩
  evt [u.lo.ne_zero] with hn
  simp [← mul_smul, hn]

-- end internal

lemma lip (hx : B.Bd a x) (hy : B.Bd a y)
    (h : B.Bd q (x - y)) : D.Bd (b + (q - a)) (g x - g y) := /-impl-/ by
  rcases le_total a q with ha | ha
  · exact ((hg.bd hx).sub (hg.bd hy)).mono (by linarith only [ha])
  obtain ⟨f, l, he⟩ := hg.stretch hy h
  have v := (K.pow_mag (q - a)).bd
  refine (l.plot.lip l.bd (v.mono (sub_nonpos.mpr ha)) Scale.Bd.zero (v.sub .zero)).congr ?_
  evt [he]
  rw [he.1, he.2.1]

lemma lip_zero (hx : B.Bd q x) (hq : q ≤ a) :
    D.Bd (b + (q - a)) (g x - g 0) := /-impl-/
  hg.lip (hx.mono hq) .zero (hx.sub .zero)

variable (hD : D.HandlesPCoeff) (hq : q ≤ a)
include hD hq

lemma chord (hx : B.Bd a x) (h : B.Bd q (y - x)) (hc : K.Bd 0 c) :
    D.Bd (b + 2 * (q - a))
      (g (x + c • (y - x)) - g x - c • (g y - g x)) := /-impl-/ by
  obtain ⟨f, l, he⟩ := hg.stretch hx h
  have v := (K.pow_mag (q - a)).bd
  have cv := hc.mul v
  rw [zero_add] at cv
  have h₁ := (l.plot.linear hD l.bd v (sub_nonpos.mpr hq)).smul_zero hc
  refine ((l.plot.linear hD l.bd cv (sub_nonpos.mpr hq)).sub h₁).congr ?_
  evt [he]
  rw [he.1, he.2.1, he.2.2, smul_sub _ (_ - _), smul_smul, sub_sub_sub_cancel_right]

/-- Linear approximation on a segment. -/
lemma linear (hx : B.Bd a x) (hy : B.Bd q y) :
    D.Bd (b + 2 * (q - a))
      (g (x + y) - g x - K.pcoeff .arc (fun t => g (x + t • y)) 1) := /-impl-/ by
  have h : B.Bd q (x + y - x) := by simpa using hy
  have hd := hD .arc _ (fun t => g (x + t • y) - g x - t • (g (x + y) - g x))
    (fun _ ht => by simpa using hg.chord hD hq hx h ht) 1
  simpa [Scale.pcoeff_sub, Scale.pcoeff_const, Scale.pcoeff_arc_smul] using hd.neg

variable (hr : b + 2 * (q - a) ≤ r) (hz : D.Bd r (g 0))
include hr hz

lemma smul_error (hx : B.Bd q x) (hc : K.Bd 0 c) :
    D.Bd r (g (c • x) - c • g x) := /-impl-/ by
  have hm := (hg.chord hD hq Bd.zero (hx.sub .zero) hc).mono hr
  refine (hm.add (hz.sub (hz.smul_zero hc))).congr ?_
  evt []
  rw [sub_zero, zero_add, smul_sub]
  abel

lemma add_error (hx : B.Bd q x) (hy : B.Bd q y) :
    D.Bd r (g (x + y) - (g x + g y)) := /-impl-/ by
  have hc := K.const_bd (1/2 : ℝ)
  have hm := (hg.chord hD hq (hx.mono hq) (hy.sub hx) hc).mono hr
  have hs := hg.smul_error hD hq hr hz (hx.add hy) hc
  refine ((hm.sub hs).smul_zero (K.const_bd (2 : ℝ))).congr ?_
  evt []
  rw [show x + (1/2 : ℝ) • (y - x) = (1/2 : ℝ) • (x + y) by module]
  module

end On

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall
