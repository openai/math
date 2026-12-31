module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShaped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser

/-!
# The shape gauges on a chamber: analytic toolbox

See `shapeR` (real coefficients), `shape` (fields with a Floquet twist).
Both gauges obey the same rules `ShapeRules`. For purposes of estimates,
`Purse` says the period and its inverse are affordable; `Fund` includes
the twist and its inverse too. We work with ordinary finite Sobolev orders
(as high as necessary); all estimates here allow polynomial losses, so
there is no issue of sharp powers in embedding or in multiplication.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PRS.Outward.Exact
open scoped FilterAll

open Storm Ground Ultra MeasureTheory Set
open scoped ContDiff

structure Purse (B : Budget) (P : Hy ℝ) : Prop where
  pos : Ev (0 < P)
  upper : P ≲[B] 1
  lower : 1 ≲[B] P

structure Fund (B : Budget) (P : Hy ℝ) (z : Hy ℂ) : Prop extends Purse B P where
  ne : Ev (z ≠ 0)
  zupper : ‖z‖ ≲[B] 1
  zlower : 1 ≲[B] ‖z‖

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalent norm for classical fields, using the full Cartesian jet. -/
def shapeL2 (P : ℝ) (s : ℕ) (u : Ground E) : ℝ :=
  √(∫ x in cell P, jnorm s u.uncurry x ^ 2)

structure ShapeRules (wind : Ground E → Prop)
    (χ : ℕ → Gauge (Ground E)) : Prop where
  separated {s} : (χ s).Separated
  per {s} {u} : (χ s).mem u → u.Per univ
  turn {s} {u} : (χ s).mem u → wind u
  cd {s} {u} : (χ s).mem u → u.Class (s - 3) univ
  mem {s} {u} : wind u → u.Per univ → u.Class s univ → (χ s).mem u
  compact {s a} : 3 ≤ s → IsCompact {u : Ground E | χ s u a}
  complete {s} : 3 ≤ s → (χ s).Complete
  approx {s} {u} : 3 ≤ s → (χ s).mem u →
    ∃ v : ℕ → Ground E, (χ s).Tendsto v Filter.atTop u ∧
      ∀ n, (χ s).mem (v n) ∧ ContDiff ℝ ∞ (v n).uncurry
  approx_ball {r : ℝ} {s} {u} : r ∈ Icc 0.11 0.14 →
    3 ≤ s → (χ s).mem u → InBall r u →
    ∃ v : ℕ → Ground E, (χ s).Tendsto v Filter.atTop u ∧
      ∀ n, (χ s).mem (v n) ∧ InBall r (v n) ∧ ContDiff ℝ ∞ (v n).uncurry

structure ShapeCost (R : Hy ℝ → Hy ℝ → Prop) (P : Hy ℝ) (wind : Hy (Ground E → Prop))
    (χ : Hy (ℕ → Gauge (Ground E))) : Prop where
  jet {s : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    GBound R (χ s) u A → Ev (u.Class s univ) → R (shapeL2 P s u) A
  of_jet {s : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    R (shapeL2 P s u) A → Ev (wind u) → Ev (u.Per univ) → Ev (u.Class s univ) →
    GBound R (χ s) u A
  iso {s j : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    GBound R (χ s) u A → j + 3 ≤ s → GBound R (Iso j (Icc 0 P)) u A
  of_iso {s : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    GBound R (Iso s (Icc 0 P)) u A → Ev (wind u) → Ev (u.Per univ) →
    Ev (u.Class s univ) → GBound R (χ s) u A
  deriv {s : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    GBound R (χ (s + 1)) u A → Ev (u.Class 1 univ) →
    ∀ i : Fin 4, GBound R (χ s) (curry (pd i u.uncurry)) A
  of_deriv {s : ℕ} {u : Hy (Ground E)} {A : Hy ℝ} :
    GBound R (χ s) u A → Ev (u.Class 1 univ) →
    (∀ i : Fin 4, GBound R (χ s) (curry (pd i u.uncurry)) A) →
    GBound R (χ (s + 1)) u A

class ShapeAPI : Prop where
  shapeR_rules {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ} : 0 < P →
    ShapeRules (fun u => Function.Periodic u P) (shapeR (E := E) P)
  shape_rules {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {P : ℝ} {z : ℂ} : 0 < P → z ≠ 0 →
    ShapeRules (Twist P z) (shape (E := E) P z)
  purse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R B} [GRel R B] {P : Hy ℝ} :
    Purse B P → ShapeCost R P (fun u => Function.Periodic u P) (shapeR (E := E) P)
  fund {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {R B} [GRel R B] {P : Hy ℝ} {z : Hy ℂ} :
    Fund B P z → ShapeCost R P (Twist P z) (shape (E := E) P z)

export ShapeAPI (shapeR_rules shape_rules)

variable [FiniteDimensional ℝ E] {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {P : Hy ℝ} {z : Hy ℂ}

theorem Purse.cost [ShapeAPI] (h : Purse B P) :
    ShapeCost R P (fun u => Function.Periodic u P) (shapeR (E := E) P) :=
  ShapeAPI.purse h

theorem Fund.cost [ShapeAPI] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (h : Fund B P z) :
    ShapeCost R P (Twist P z) (shape (E := E) P z) :=
  ShapeAPI.fund h

section Products

open Micro

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [TorBoxAPI] {u : Hy (Ground E)} {v : Hy (Ground F)} {a d : Hy ℝ} {s j : ℕ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shapeR_bilin
    (hu : GBound R (shapeR P s) u a) (hv : v ≲g[B, shapeR P j] d)
    (hs : 3 ≤ s) (hj : j ≤ s) (L : E →L[ℝ] F →L[ℝ] G) :
    GBound R (shapeR P j) (fun t x => L (u t x) (v t x)) (a * d) := by
  let f : Hy (V 4 → E) := fun x => u (P * x 0) (sp x)
  let g : Hy (V 4 → F) := fun x => v (P * x 0) (sp x)
  have : SobProd 4 s j j :=
    Or.inl ⟨by positivity, by exact_mod_cast hj, le_rfl, by
      push_cast
      linarith [show (3 : ℝ) ≤ s by exact_mod_cast hs]⟩
  exact GBound.tor_bilin (f := f) (g := g) hu hv L this

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shapeR_bilin_right
    (hu : u ≲g[B, shapeR P s] a) (hv : GBound R (shapeR P j) v d)
    (hs : 3 ≤ s) (hj : j ≤ s) (L : E →L[ℝ] F →L[ℝ] G) :
    GBound R (shapeR P j) (fun t x => L (u t x) (v t x)) (a * d) := by
  obtain ⟨_, hv, h⟩ := hv
  exact (hu.shapeR_bilin (.of_ball hv) hs hj L).trans_rel (GRel.mul_right .rfl h)

variable [NormedSpace ℂ F] [NormedSpace ℂ G]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shape_bilin
    (hu : GBound R (shapeR P s) u a) (hv : v ≲g[B, shape P z j] d)
    (hs : 3 ≤ s) (hj : j ≤ s) (L : E →L[ℝ] F →L[ℝ] G)
    (hL : ∀ (c : ℂ) x y, L x (c • y) = c • L x y) :
    GBound R (shape P z j) (fun t x => L (u t x) (v t x)) (a * d) := by
  let w : Hy (Ground F) := fun t x => Complex.exp (-↑(t / P) * Complex.log z) • v t x
  obtain ⟨b, hb, hb'⟩ := hu.shapeR_bilin (v := w) hv hs hj L
  refine ⟨b, hb.mono ?_, hb'⟩
  simp only [w, hL, shape, Gauge.pull, imp_self, implies_true]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shape_bilin_right
    (hu : u ≲g[B, shapeR P s] a) (hv : GBound R (shape P z j) v d)
    (hs : 3 ≤ s) (hj : j ≤ s) (L : E →L[ℝ] F →L[ℝ] G)
    (hL : ∀ (c : ℂ) x y, L x (c • y) = c • L x y) :
    GBound R (shape P z j) (fun t x => L (u t x) (v t x)) (a * d) := by
  obtain ⟨_, hv, h⟩ := hv
  exact (hu.shape_bilin (.of_ball hv) hs hj L hL).trans_rel (GRel.mul_right .rfl h)

end Products

section

variable {s : ℕ} {u : Hy (Ground E)}

open Micro

omit [FiniteDimensional ℝ E]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shapeR_middle
    (h : GBound R (shapeR P 0) u 1) (h' : u ≲g[B, shapeR P (2 * s)] 1) :
    GBound R (shapeR P s) u 1 := by
  let f : Hy (V 4 → E) := fun x => u (P * x 0) (sp x)
  have hh : GBound R (torGauge (sob (0 : ℕ))) f 1 := h
  have hh' : f ≲g[B, torGauge (sob (2 * s:ℕ))] 1 := h'
  have q := hh.tor_interp hh' (θ := 1 / 2) (by constructor <;> norm_num)
  change GBound R (torGauge (sob s)) f 1
  simpa [← mul_assoc] using q

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shape_middle [NormedSpace ℂ E]
    (h : GBound R (shape P z 0) u 1) (h' : u ≲g[B, shape P z (2 * s)] 1) :
    GBound R (shape P z s) u 1 :=
  GBound.shapeR_middle (u := fun t x => Complex.exp (-↑(t / P) * Complex.log z) • u t x) h h'

theorem shapeL2_zero (P : ℝ) (u : Ground E) :
    shapeL2 P 0 u = dn (cell P) 1 u.uncurry := by
  simp [dn, shapeL2, jnorm_zero]

end

variable [ShapeAPI] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

section
variable {p r : ℝ} {ζ : ℂ} {s : ℕ}

theorem shaped_separated (hp : 0 < p) (hz : ζ ≠ 0) :
    (shaped (E := E) p ζ r s).Separated :=
  fun _ h => (shape_rules hp hz).separated h.2

theorem shaped_compact (hp : 0 < p) (hz : ζ ≠ 0) (hs : 3 ≤ s) (a : ℝ) :
    IsCompact {u : Ground E | shaped p ζ r s u a} := by
  have : IsClosed {u : Ground E | InBall r u} := by
    simp only [InBall, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact ((shape_rules hp hz).compact hs).inter_left this

theorem shaped_complete (hp : 0 < p) (hz : ζ ≠ 0) (hs : 3 ≤ s) :
    (shaped (E := E) p ζ r s).Complete :=
  shaped_valid.complete_of_compact (shaped_compact hp hz hs)

theorem shaped_approx (hp : 0 < p) (hz : ζ ≠ 0) (hr : r ∈ Icc 0.11 0.14) (hs : 3 ≤ s)
    {u : Ground E} (hu : (shaped p ζ r s).mem u) :
    ∃ v : ℕ → Ground E, (shaped p ζ r s).Tendsto v Filter.atTop u ∧
      ∀ n, (shaped p ζ r s).mem (v n) ∧ ContDiff ℝ ∞ (v n).uncurry := by
  obtain ⟨b, h⟩ := shaped_mem.mp hu
  obtain ⟨v, hv, hv'⟩ := (shape_rules hp hz).approx_ball hr hs h b
  refine ⟨v, fun ε he => (hv ε he).mono fun n hn => ⟨(hv' n).2.1.sub b, hn⟩, fun n => ?_⟩
  exact ⟨shaped_mem.mpr ⟨(hv' n).2.1, (hv' n).1⟩, (hv' n).2.2⟩

end

variable {u : Hy (Ground E)} {s : ℕ} {r : Hy ℝ} {a : Hy ℝ}

theorem Fund.rules (h : Fund B P z) :
    Ev (ShapeRules (Twist P z) (shape (E := E) P z)) :=
  filter_all _ => shape_rules ¡(h.pos) ¡(h.ne)

theorem Fund.shape_cd (h : Fund B P z) (hu : Ev ((shape P z s).mem u)) :
    Ev (u.Class (s - 3) univ) :=
  filter_all _ => (¡(h.rules)).cd ¡hu

theorem Fund.shape_per (h : Fund B P z) (hu : Ev ((shape P z s).mem u)) :
    Ev (u.Per univ) :=
  filter_all _ => (¡(h.rules)).per ¡hu

theorem Fund.shape_turn (h : Fund B P z) (hu : Ev ((shape P z s).mem u)) :
    Ev (Twist P z u) :=
  filter_all _ => (¡(h.rules)).turn ¡hu

theorem Fund.dn_iff (h : Fund B P z) (hu : Ev ((shape P z 0).mem u)) :
    R (dn (cell P) 1 u.uncurry) a ↔ GBound R (shape P z 0) u a := by
  simp only [← shapeL2_zero]
  exact ⟨fun hd => h.cost.of_jet hd (h.shape_turn hu) (h.shape_per hu) (h.shape_cd hu),
    fun hd => h.cost.jet hd (h.shape_cd hu)⟩

theorem Fund.shaped_sep (h : Fund B P z) :
    Ev (shaped (E := E) P z r s).Separated :=
  filter_all _ => shaped_separated ¡(h.pos) ¡(h.ne)

theorem Fund.complete (h : Fund B P z) (hs : 3 ≤ s) :
    Ev (shaped (E := E) P z r s).Complete :=
  filter_all _ => shaped_complete ¡(h.pos) ¡(h.ne) hs

end PRS.Outward.Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
