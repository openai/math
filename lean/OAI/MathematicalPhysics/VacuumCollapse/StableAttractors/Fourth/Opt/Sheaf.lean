module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.Warp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra

/-!
# Estimates seen from a straight host box

EOpt.3 'Initial component bounds'.

Germ analysis of a field with carrier and edge on such a box; we verify
the bounds that go into the exact optical graph solution. The crucial
weights include two small factors in the generator-generator slot and
the trace cancellation in the carrier.

* Polarization lemma `Light.Reading.signal`.
* Box metric depth accounting (`Sheaf`) for such estimates, supplying
  graph input rates through panels (`Poised.ready`, `Poised.coarse`).

The polarization hypothesis at a jet is simply that what we see is the pullback,
from some approximately null frame with a specified alignment at this point, of a
perturbation with the component structure coming out of the ribbon.
(The pullback may itself have some small error.)

Application of these calculations in the tape neighborhoods -- including
verifying this hypothesis on the apparent polarization, by matching of axes
through the *whole* ribbon -- is left to other files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Est Ledger

open Opt.Frame ER Axial
open scoped Accelerate

namespace Ledger.Ink

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {B : Ledger} {n i j d e f : ℕ} {x : ℋ E} {c : ℋ (ι → ℝ)}
  {s s' : ℋ ℝ}

@[est] theorem mm {A : ℋ (E → Mat d e)} {G : ℋ (E → Mat e f)}
    (h : B.Ink n i A x c s) (h' : B.Ink n j G x c s') :
    B.Ink n (max i j + 1) (fun z => (A z).mm (G z)) x c (s * s') :=
  pi fun k => pi fun l => sum _ fun r _ =>
    ((h.apply k).apply r).mul ((h'.apply r).apply l)

@[est] theorem tp {A : ℋ (E → Mat d e)} (h : B.Ink n i A x c s) :
    B.Ink n i (fun z => (A z).tp) x c s :=
  pi fun k => pi fun l => (h.apply l).apply k

@[est] theorem pull {A : ℋ (E → Mat d)} {G : ℋ (E → Mat d e)}
    (h : B.Ink n i A x c s) (h' : B.Ink n j G x c s') :
    B.Ink n (max j (max i j + 1) + 1) (fun z => (A z).pull (G z)) x c (s' * (s * s')) :=
  h'.tp.mm (h.mm h')

end Ledger.Ink

/-! ## Screen symbol calculation -/

namespace Light

/-- The null frame metric, ordered e,A,n (non-generator, screen pair, generator). -/
def form : Mat 4 :=
  ![![0, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0]]

/-- Screen block on the box side. -/
def band (q : Mat 4) : Mat 2 := fun i j => q (screen i) (screen j)

/-- Numerator of the apparent screen trace of h with metric q. -/
def co (q h : Mat 2) :=
  q 1 1 * h 0 0 - q 0 1 * h 0 1 - q 1 0 * h 1 0 + q 0 0 * h 1 1

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

section
variable (B : Ledger) (x : ℋ E) (c : ℋ (ι → ℝ))
  (G H J A q : ℋ (E → Mat 4)) (a z v : ℋ ℝ)

/-- Incident structure. `z` is angular smallness, `a` the amplitude;
`v` extra gain off ee (available for the edge). -/
structure Incident : Prop where
  all : B.Ink 34 900 q x c a
  off (i j) : ¬ (i = 0 ∧ j = 0) → B.Ink 34 900 (fun w => q w i j) x c (a * v)
  n (i j) : (i = 3 ∧ j ≠ 0 ∨ j = 3 ∧ i ≠ 0) →
    B.Ink 34 900 (fun w => q w i j) x c (a * z)
  nn : B.Ink 34 900 (fun w => q w 3 3) x c (a * z^2)
  trace : B.Ink 34 900 (fun w => q w 1 1 + q w 2 2) x c (a * z)

/-- Polarization observed via approximate frame with small angle.
Intended meanings (all as functions on the extended domain):

* G: host metric in cylinder slots
* H: perturbation envelope in those slots
* J: matrix mapping the scaled optical coordinate basis to cylinder components
* A: ribbon coframe in cylinder
* q: incident perturbation components (giving H up to error) -/
structure Lit : Prop where
  incident : Incident B x c q a z v
  ok : B.Ink 34 900 A x c 1
  wave : B.Ink 34 900 (fun w => H w - (q w).pull (A w)) x c (a * z^2)
  frame : B.Ink 34 900 (fun w => G w - form.pull (A w)) x c (z^2)
  angle (i) : i ≠ 0 → B.Ink 34 900 (fun w => (A w).mm (J w) 0 i) x c z
  tilt (i) : i ≠ 3 → B.Ink 34 900 (fun w => (A w).mm (J w) i 1) x c z

/-- Wave is very small or exhibits this polarization. -/
def Reading : Prop :=
  B.Ink 34 900 H x c (a * z^2) ∨
  ∃ A q : ℋ (E → Mat 4), Lit B x c G H J A q a z v

/-- Regular background and null generator. -/
structure Calm : Prop where
  metric : B.Ink 34 900 G x c 1
  jac : B.Ink 34 900 J x c 1
  null : B.Ink 34 900 (fun w => (G w).pull (J w) 1 1) x c 0

/-- What the pulled perturbation looks like (before dividing by depth). -/
structure Signal (tick : ℕ) : Prop where
  raw : B.Ink 34 tick H x c a
  all : B.Ink 34 tick (fun w => (H w).pull (J w)) x c a
  off (i j) : j ≠ 0 → B.Ink 34 tick (fun w => (H w).pull (J w) i j) x c (a * v)
  screen (j) : j ≠ 0 → B.Ink 34 tick (fun w => (H w).pull (J w) 1 j) x c (a * z)
  tt : B.Ink 34 tick (fun w => (H w).pull (J w) 1 1) x c (a * z^2)
  co : B.Ink 34 tick
    (fun w => co (band ((G w).pull (J w))) (band ((H w).pull (J w)))) x c (a * z)

end

theorem co_trace (r q : Mat 2) :
    r.trace q = r.det⁻¹ * co r q := by
  simp only [Mat.trace, Mat.inv, Matrix.inv_def, Matrix.adjugate_fin_two, Fin.sum_univ_two,
    Matrix.smul_apply, Ring.inverse_eq_inv, Mat.det, Mat.toMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, co]
  ring

theorem co_scale (r q : Mat 2) (s : ℝ) :
    co (s • r) (s • q) = s^2 * co r q := by
  simp only [co, Pi.smul_apply, smul_eq_mul]
  ring

private theorem co_sub (r q a b : Mat 2) :
    co r q = co (r - a) q + co a (q - b) + co a b := by
  simp only [co, Pi.sub_apply]
  ring

private theorem det_eq (M : Mat 2) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two _

private def screenPart (q : Mat 4) : Mat 2 := fun i j => q (i.castSucc.succ) (j.castSucc.succ)
private def screenMap (L : Mat 4) : Mat 2 := fun i j => L (i.castSucc.succ) (screen j)

private theorem co_square (q : Mat 4) (M : Mat 2) :
    co ((Mat.one 2).pull M) ((screenPart q).pull M) = M.det^2 * (q 1 1 + q 2 2) := by
  change _ = _ * (screenPart q 0 0 + screenPart q 1 1)
  simp only [co, det_eq, Mat.pull_apply, Fin.sum_univ_two, Mat.one, zero_ne_one, one_ne_zero,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem band_error (q L : Mat 4) (i j) :
    (band (q.pull L) - (screenPart q).pull (screenMap L)) i j =
    ∑ r, ∑ s, if r = 0 ∨ s = 0 ∨ (r = 3 ∧ s ≠ 0 ∨ s = 3 ∧ r ≠ 0) then
      L r (screen i) * L s (screen j) * q r s else 0 := by
  simp only [Pi.sub_apply, band, Mat.pull_apply, screenPart, screenMap]
  suffices ∀ f : Mat 4, (∑ a, ∑ b, f a b) -
      ∑ a : Fin 2, ∑ b : Fin 2, f a.castSucc.succ b.castSucc.succ =
      ∑ r, ∑ s, if r = 0 ∨ s = 0 ∨ (r = 3 ∧ s ≠ 0 ∨ s = 3 ∧ r ≠ 0) then f r s else 0 from
    this fun r s => L r (screen i) * L s (screen j) * q r s
  intro f
  simp +decide only [Fin.sum_univ_four, Fin.sum_univ_two, ↓reduceIte]
  abel!

private theorem form_tt (L : Mat 4) :
    L 0 1 * L 3 1 =
    ((L 1 1)^2 + (L 2 1)^2 - form.pull L 1 1) * 0.5 := by
  simp only [form, Mat.pull_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add]
  ring

variable {B : Ledger} {x : ℋ E} {c : ℋ (ι → ℝ)}
  {G H J A q : ℋ (E → Mat 4)} {a z v : ℋ ℝ}

section
variable {r r' : ℋ (E → Mat 2)} {i j : ℕ}

private theorem co_ink (h : B.Ink 34 i r x c a) (h' : B.Ink 34 j r' x c v) :
    B.Ink 34 (max i j + 1) (fun w => co (r w) (r' w)) x c (a * v) := by
  unfold co
  simp only [sub_eq_add_neg]
  refine Ledger.Ink.add (.add (.add ?_ (.neg ?_)) (.neg ?_)) ?_ <;> stain

private theorem band_ink (h : B.Ink 34 i q x c a) :
    B.Ink 34 i (fun w => band (q w)) x c a :=
  .pi fun _ => .pi fun _ => (h.apply _).apply _

private theorem map_ink (h : B.Ink 34 i q x c a) :
    B.Ink 34 i (fun w => screenMap (q w)) x c a :=
  .pi fun _ => .pi fun _ => (h.apply _).apply _

private theorem det_ink (h : B.Ink 34 i r x c a) :
    B.Ink 34 (max i i + 1) (fun w => (r w).det) x c (a * a) := by
  simp only [det_eq, sub_eq_add_neg]
  refine Ledger.Ink.add ?_ (.neg ?_) <;> stain

end
attribute [local est] co_ink band_ink map_ink det_ink

/-- In the apparent screen block, keep just the incident screens.
Works for the background as well as the perturbation. -/
private theorem band_est {L : ℋ (E → Mat 4)}
    (hL : B.Ink 34 901 L x c 1)
    (ang : ∀ i, i ≠ 0 → B.Ink 34 900 (fun w => L w 0 i) x c z)
    (hq : B.Ink 34 900 q x c a)
    (hn : ∀ r s, (r = 3 ∧ s ≠ 0 ∨ s = 3 ∧ r ≠ 0) →
      B.Ink 34 900 (fun w => q w r s) x c (a * z))
    (he : B.Ink 34 910 (fun w => H w - (q w).pull (L w)) x c (a * z)) :
    B.Ink 34 910 (fun w =>
      band (H w) - (screenPart (q w)).pull (screenMap (L w))) x c (a * z) := by
  conv => arg 4; intro u w; rw [← sub_add_sub_cancel (band (H w)) (band ((q w).pull (L w)))]
  refine .add (band_ink he) ?_
  refine .pi fun i => .pi fun j => ?_
  simp only [band_error]
  refine .sum _ fun r _ => .sum _ fun s _ => ?_
  split
  next h =>
    rcases h with rfl | rfl | h
    · clear hn; stain [ang _ (screen.ne_zero i)]
    · clear hn; stain [ang _ (screen.ne_zero j)]
    · stain [hn r s h]
  next => stain

private theorem form_part : screenPart form = Mat.one 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem form_zero (r s) (h : r = 3 ∧ s ≠ 0 ∨ s = 3 ∧ r ≠ 0) :
    form r s = 0 := by
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · fin_cases s <;> first | rfl | contradiction
  · fin_cases r <;> first | rfl | contradiction

/-- Already on the box side: G and H, box slots before dividing by
depth; L, incident coframe on box basis vectors. -/
private theorem trace_gain {L : ℋ (E → Mat 4)}
    (h : Incident B x c q a z v) (hz : B.g.Dom z 1)
    (hL : B.Ink 34 901 L x c 1)
    (ang : ∀ i, i ≠ 0 → B.Ink 34 900 (fun w => L w 0 i) x c z)
    (reg : B.Ink 34 910 H x c a)
    (bg : B.Ink 34 904 (fun w => G w - form.pull (L w)) x c (z^2))
    (wave : B.Ink 34 904 (fun w => H w - (q w).pull (L w)) x c (a * z^2)) :
    B.Ink 34 920 (fun w => co (band (G w)) (band (H w))) x c (a * z) := by
  have e₁ := band_est (H := H) hL ang h.all h.n (by stain using [hz])
  have e₂ := band_est (q := fun _ => form) (a := 1) (H := G) hL ang (by stain)
    (fun r s t => by rw [form_zero _ _ t]; stain) (by stain using [hz])
  simp only [form_part] at e₂

  conv =>
    arg 4; intro u w
    rw [co_sub _ _ ((Mat.one 2).pull (screenMap (L w)))
      ((screenPart (q w)).pull (screenMap (L w))), co_square]
  refine .add (.add ?_ ?_) ?_
  · stain
  · stain
  · stain [h.trace]

private theorem pull_error (hj : B.Ink 34 900 J x c 1)
    (he : B.Ink 34 900 (fun w => H w - (q w).pull (A w)) x c a) :
    B.Ink 34 904 (fun w => (H w).pull (J w) - (q w).pull ((A w).mm (J w))) x c a := by
  simp only [Mat.pull_mm, ← Mat.sub_pull]
  stain

private theorem via {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {P R : ℋ (E → F)}
    (e : B.Ink 34 n (fun w => P w - R w) x c a) (r : B.Ink 34 n R x c a) :
    B.Ink 34 n P x c a := by
  simpa only [sub_add_cancel] using e.add r

/-- Polarization lemma: apparent structure in the straight chart,
including trace numerator and double generator gain. -/
theorem Reading.signal
    (reading : Reading B x c G H J a z v)
    (bg : Calm B x c G J) (hz : B.g.Dom z 1) (zv : B.g.Dom z v) :
    Signal B x c G H J a z v 920 := by
  rcases bg with ⟨metric, jac, null⟩
  rcases reading with tiny | ⟨A, q, lit⟩
  · have : B.Ink 34 904 (fun w => (H w).pull (J w)) x c (a * z^2) := by stain
    constructor <;> stain using [hz, zv]

  -- Observed polarization
  have hall := lit.incident.all
  have wave := lit.wave
  have ok := lit.ok
  have raw : B.Ink 34 904 H x c a :=
    via (R := fun w => (q w).pull (A w)) (by stain using [hz]) (by stain)

  have hL : B.Ink 34 901 (fun w => (A w).mm (J w)) x c 1 := by stain
  have metric_err := pull_error (q := fun _ => form) jac lit.frame
  have error := pull_error jac wave

  -- To get a slot estimate in box units, just estimate individual incident terms.
  have slot {i j} {b : ℋ ℝ} (hs : B.g.Dom (a * z^2) b)
      (main : ∀ r s, B.Ink 34 920 (fun w =>
        (A w).mm (J w) r i * (A w).mm (J w) s j * q w r s) x c b) :
      B.Ink 34 920 (fun w => (H w).pull (J w) i j) x c b := by
    refine via (R := fun w => (q w).pull ((A w).mm (J w)) i j)
      ((((error.apply i).apply j).tick (by decide)).mono hs) ?_
    simp only [Mat.pull_apply]
    exact .sum _ fun r _ => .sum _ fun s _ => main r s

  constructor
  · exact raw.tick (by decide)
  · stain

  -- Second slot tangent, gain v: spread from ee via angle z ≤ v in gauge
  · intro i j hj
    refine slot (by dominance only [zv, hz]) fun r s => ?_
    by_cases e : r = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := e
      stain [lit.angle _ hj] using [zv]
    · stain [lit.incident.off _ _ e]

  -- Gain z in generator-tangent: only n row matters, only e column dangerous there
  · intro j hj
    refine slot (by dominance only [hz]) fun r s => ?_
    by_cases hr : r = 3
    · by_cases hs : s = 0
      · subst s; stain [lit.angle _ hj]
      · stain [lit.incident.n _ _ (.inl ⟨hr, hs⟩)]
    · stain [lit.tilt _ hr]

  -- Double gain in generator-generator. In column 1 of A·J, nullity
  -- suppresses the product of e and n components (he). For term r,s:
  -- nn direct, n paired with e via he, n with screen via incident gain
  -- and one tilt, neither n via two tilts.
  · have hform : B.Ink 34 904 (fun w => form.pull ((A w).mm (J w)) 1 1) x c (z^2) := by
      refine via (R := fun w => (G w).pull (J w) 1 1) ?_ (by stain)
      simpa only [Pi.sub_apply, neg_sub] using ((metric_err.apply 1).apply 1).neg
    have he : B.Ink 34 910 (fun w => (A w).mm (J w) 0 1 * (A w).mm (J w) 3 1) x c (z^2) := by
      simp only [form_tt]
      stain [lit.tilt 1 (by decide), lit.tilt 2 (by decide)]
    refine slot .refl fun r s => ?_
    by_cases hr : r = 3
    · by_cases hs : s = 3
      · subst r s; stain [lit.incident.nn]
      by_cases e : s = 0
      · subst r s
        conv => arg 4; intro u w; lhs; rw [mul_comm]
        stain
      · stain [lit.incident.n _ _ (.inl ⟨hr, e⟩), lit.tilt _ hs]
    · by_cases hs : s = 3
      · by_cases e : r = 0
        · subst r s; stain
        · stain [lit.incident.n _ _ (.inr ⟨hs, e⟩), lit.tilt _ hr]
      · stain [lit.tilt _ hr, lit.tilt _ hs]

  -- trace: computed as if the map on screens were the only
  -- transformation. Its determinant appears by a polynomial identity,
  -- and the errors and original screen trace are suitably small.
  · exact trace_gain lit.incident hz hL lit.angle (by stain) metric_err error

end Light

/-! ## Envelopes on the straight panel -/

open Warp Set Filter Topology

namespace Sheaf

abbrev Y := X 4 × ℝ
abbrev Key := Fin 4 ⊕ Unit

inductive Mode
  | side
  | tone

/-- Sing a field on the box by two envelopes, on extended domain with a
phase coordinate. One (tone, for carrier) periodic, one (side, slow)
absolutely independent of phase. -/
structure Sings {F : Type} [AddCommGroup F]
    (p : Panel) (f : X 4 → F) (H : Mode → Y → F) : Prop where
  side (x) : x ∈ p.dom → ∀ θ, H .side (x, θ) = H .side (x, 0)
  tone (x) : x ∈ p.dom → ∀ θ, H .tone (x, θ + 2 * Real.pi) = H .tone (x, θ)
  core (x) : x ∈ p.dom → p.R * p.ℓ < b p x → ∀ θ, H .tone (x, θ) = 0
  val (x) : x ∈ p.dom → f x = H .side (x, 0) + H .tone (x, p.Ω * x 0)

section
variable (p : Panel)

/-- Nominal differentiated costs at output (screen derivatives cost
inverse b). Not including ledger loss. -/
def fee (x : X 4) (i : Fin 4) : ℝ := if i.val < 2 then 1 else (b p x)⁻¹
def key (x : X 4) : Key → ℝ := Sum.elim (fee p x) fun _ => 1

/-- Nominal amplitude. -/
def amp : Mode → ℝ
  | .side => p.ℓ
  | .tone => p.ℓ * Real.sqrt p.ℓ

/-- Width. -/
def span (x : X 4) : Mode → ℝ
  | .side => b p x
  | .tone => p.ℓ

/-- Permitted angular error. -/
def ang (x : X 4) (l : Mode) : ℝ := min 1 (span p x l / p.d x ^ 20)

/-- Off-slot gain v. -/
def weight (x : X 4) : Mode → ℝ
  | .side => ang p x .side
  | .tone => 1

/-- Extra room to pay for depth factors. -/
def fund (x : X 4) (l : Mode) : ℝ := p.d x ^ 60 * amp p l
def stock (x : X 4) (l : Mode) : ℝ := fund p x l * p.d x ^ 40

/-- Costs at input: screen derivatives have the above price when
taken with the frame units. -/
def note (x : X 4) (i : Fin 4) : ℝ := fee p x i / Frame.unit p i x
def clef (x : X 4) : Key → ℝ := Sum.elim (note p x) fun _ => 1

def G (x : X 4) := tensor p.host.g (p.host.y x)
def diff (x : X 4) := tensor p.act.g (p.act.y x) - G p x
def jac (x : X 4) : Mat 4 := fun i j => Frame.J p p.host i j x
def hostm (x : X 4) : Mat 4 := fun i j => m p p.host i j x

end

section
variable (B : Ledger) (p : ℋ Panel)

/-- Local host bounds in optical coordinates. -/
structure Base (x : ℋ (X 4)) : Prop where
  mild : Frame.Mild B.g p x
  budget : B.g.Dom (p.d x) (p.host.depth x)
  unit (i) : B.Ink 34 600 (Frame.unit p i) x (fun _ => 1) (Frame.unit p i x)
  depth : B.Ink 34 600 p.host.depth x (fun _ => 1) (p.host.depth x)
  g : B.Ink 34 600 (G p) x (fun _ => 1) 1
  aux : B.Ink 34 600 (fun y => p.host.a (p.host.y y)) x (fun _ => 1) 1
  dg (i j) : B.Ink 34 600 (Frame.dg i j p.host) x (fun _ => 1) 1
  da (i j) : B.Ink 34 600 (Frame.daux i j p.host) x (fun _ => 1) 1
  jac : B.Ink 34 600 (jac p) x (fun _ => 1) 1
  jacInv : B.Ink 34 600 (fun y => (p.host.J y).inv) x (fun _ => 1) ((p.d x)⁻¹ ^ 4)
  m : B.Ink 34 600 (hostm p) x (fun _ => 1) 1

/-- Seeing through to incident structure: metric difference in cylinder
slots, in both modes. Ask for readings on full extended domain, input costs
(`clef`) and stock. -/
structure Seeing (H : ℋ (Mode → Y → Mat 4)) : Prop where
  song : Ev (Sings p (diff p) H)
  read (x : ℋ (X 4)) : Ev (x ∈ p.dom) → ∀ (l : Mode) (θ : ℋ ℝ),
    Light.Reading B (x, θ) (clef p x)
      (fun z => G p z.1) (H l) (fun z => jac p z.1)
      (stock p x l) (ang p x l) (weight p x l)

/-- Financial and background conditions; inputs besides seeing. -/
structure Poised : Prop where
  valid : Ev (Valid p)
  r : ¬ B.g.Dom p.R 1
  reserve : B.g.Dom (B.loss .sharp 980) p.R
  duration (x : ℋ (X 4)) : Ev (x ∈ p.target) → B.g.Dom (x 1 - p.start) 1
  phase : B.g.Dom (p.Ω * p.ℓ ^ 2) (B.loss .sharp 600)
  rough (x : ℋ (X 4)) : Ev (x ∈ p.dom) → B.g.Dom (p.d x)⁻¹ (B.loss .coarse 920)
  short (x : ℋ (X 4)) : Ev (x ∈ p.dom) → B.full → ∀ j, B.g.Dom (Frame.unit p j x)⁻¹ 1
  gain (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    B.g.Dom (p.d x) 1 ∧ ∀ i, B.g.Dom (p.d x) (p.χ i * p.T (x 1) i) ∧
      B.g.Dom (p.χ i) 1 ∧ B.g.Dom (p.T (x 1) i) 1
  prior (x u : ℋ (X 4)) : Ev (x ∈ p.target) → Ev (u ∈ service p x) →
    B.g.Dom (p.d u) (p.d x)
  base (x : ℋ (X 4)) : Ev (x ∈ p.dom) → Base B p x

end

section
variable {p : Panel}

private theorem Sings.pi {ι : Type} {f : ι → X 4 → ℝ} {F : ι → Mode → Y → ℝ}
    (s : ∀ i, Sings p (f i) (F i)) :
    Sings p (fun x i => f i x) (fun l z i => F i l z) where
  side _ h _ := funext fun i => (s i).side _ h _
  tone _ h _ := funext fun i => (s i).tone _ h _
  core _ h b _ := funext fun i => (s i).core _ h b _
  val _ h := funext fun i => (s i).val _ h

private theorem Sings.map {F M : Type} [AddCommGroup F] [AddCommGroup M]
    {f : X 4 → F} {H : Mode → Y → F}
    (s : Sings p f H) (L : X 4 → F → M)
    {g : X 4 → M} (ha : ∀ x a b, L x (a + b) = L x a + L x b)
    (hg : ∀ x ∈ p.dom, g x = L x (f x)) :
    Sings p g (fun l z => L z.1 (H l z)) where
  side _ hx _ := congrArg _ (s.side _ hx _)
  tone _ hx _ := congrArg _ (s.tone _ hx _)
  core x hx h θ := by
    rw [s.core _ hx h]
    exact add_left_cancel ((ha x 0 0).symm.trans (by rw [add_zero, add_zero]))
  val x hx := by rw [hg x hx, s.val x hx, ha]

/-- Normalized slots (for the box metric). -/
def slot (p : Panel) (x : X 4) (h : Mat 4) : Mat 4 :=
  (p.host.depth x)⁻¹ • h.pull (jac p x)

private theorem slot_box (b : Box) (hy : b.y = p.host.y)
    (hd : b.depth = p.host.depth) (x i j) :
    slot p x (tensor b.g (b.y x)) i j = m p b i j x := by
  have h : b.J x = p.host.J x := by unfold Box.J; rw [hy]
  simp only [slot, m, Box.metric, Pi.smul_apply, smul_eq_mul, Mat.pull_apply, jac, J,
    hd, h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem slot_host (p : Panel) (x) : slot p x (G p x) = hostm p x :=
  funext fun i => funext fun j => slot_box _ rfl rfl x i j

private theorem shot (h : Valid p) (x i j) :
    slot p x (diff p x) i j = m p p.act i j x - m p p.host i j x := by
  rw [← slot_box _ h.same.2.1 h.same.2.2.2.2, ← slot_box p.host rfl rfl]
  simp only [slot, diff, G, Mat.sub_pull, smul_sub, Pi.sub_apply]

private def trace (p : Panel) (x : X 4) (h : Mat 4) :=
  (cut p p.host x).trace (Light.band (slot p x h))

private theorem trace_co (p : Panel) (x h) :
    trace p x h = (cut p p.host x).det⁻¹ * ((p.host.depth x)⁻¹ ^ 2 *
      Light.co (Light.band ((G p x).pull (jac p x))) (Light.band (h.pull (jac p x)))) := by
  rw [trace, Light.co_trace, ← Light.co_scale]
  have : (p.host.depth x)⁻¹ • Light.band ((G p x).pull (jac p x)) = cut p p.host x :=
    congrArg Light.band (slot_host _ _)
  rw [this]
  rfl

private theorem null_pull (h : Valid p) (x) (hx : x ∈ p.dom) :
    (G p x).pull (jac p x) 1 1 = 0 := by
  have ht : (p.host.depth x)⁻¹ * (G p x).pull (jac p x) 1 1 = 0 :=
    (slot_box p.host rfl rfl _ _ _).trans ((h.flat x hx).2.1 0)
  have hd := h.host.depth_pos x (by rw [h.same.1]; exact hx)
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero hd.ne')

private theorem song_slot (h : Valid p) {H} (s : Sings p (diff p) H) (i j) :
    Sings p (m p p.act i j - m p p.host i j)
      (fun l z => slot p z.1 (H l z) i j) :=
  s.map (fun x h => slot p x h i j)
    (by intros; simp only [slot, Mat.add_pull, smul_add, Pi.add_apply])
    (fun _ _ => (shot h ..).symm)

private theorem song_trace (h : Valid p) {H} (s : Sings p (diff p) H) :
    Sings p (tr p p.act - tr p p.host)
      (fun l z => trace p z.1 (H l z)) := by
  apply s.map (trace p)
  · intro x a b; unfold trace slot; rw [Mat.add_pull, smul_add, ← Mat.trace_add]; rfl
  intro x _
  rw [Pi.sub_apply, tr, tr, ← Mat.trace_sub]
  unfold trace
  apply congrArg
  exact funext fun i => funext fun j => (shot h ..).symm

private theorem continuous_b (p : Panel) : Continuous (b p) := by
  unfold b X.tail
  fun_prop

end

variable {B : Ledger} {p : ℋ Panel} {x : ℋ (X 4)} {H : ℋ (Mode → Y → Mat 4)}

namespace Poised

theorem ell (h : Poised B p) : Ev (0 < p.ℓ) :=
  h.valid.mono fun e => e.pos.1

theorem ell_small (h : Poised B p) : B.g.Dom p.ℓ 1 := by
  dominance only [h.ell, show Ev (p.ℓ ≤ 1) from h.valid.mono fun e => e.pos.2.1]

theorem b_floor (h : Poised B p) (x : ℋ (X 4)) : Ev (p.ℓ ≤ b p x) :=
  h.valid.mono fun e => le_min e.pos.2.1 (le_add_of_nonneg_right (norm_nonneg _))

theorem b_pos (h : Poised B p) (x : ℋ (X 4)) : Ev (0 < b p x) := by
  evt [h.ell, h.b_floor x] with h₁ h₂
  exact h₁.trans_le h₂

theorem b_small (h : Poised B p) (x : ℋ (X 4)) : B.g.Dom (b p x) 1 := by
  have : Ev (b p x ≤ 1) := Ev.all (min_le_left ..)
  dominance only [this, h.b_pos x]

theorem fee_lo (h : Poised B p) (x : ℋ (X 4)) i : B.g.Dom (1 : ℋ ℝ) (fee p x i) := by
  by_cases e : i.val < 2
  · simp only [Sheaf.fee, ite_eq_left e]; exact .refl
  · simp only [Sheaf.fee, ite_eq_right e]
    dominance only [h.b_small x, h.b_pos x]

theorem fee_hi (h : Poised B p) (x : ℋ (X 4)) i : B.g.Dom (fee p x i) (b p x)⁻¹ := by
  by_cases e : i.val < 2
  · simp only [fee, ite_eq_left e]
    dominance only [h.b_small x, h.b_pos x]
  · simp only [fee, ite_eq_right e]; exact .refl

theorem dpos (h : Poised B p) (hx : Ev (x ∈ p.dom)) : Ev (0 < p.d x) := by
  evt [h.valid, hx] with e hx
  exact (e.scales x hx).2.2

theorem angle (h : Poised B p) (_hx : Ev (x ∈ p.dom)) (l) :
    B.g.Dom (ang p x l) 1 ∧ B.g.Dom (p.d x ^ 20 * ang p x l) (span p x l) := by
  have : Ev (0 < span p x l) := by
    cases l
    · exact h.b_pos x
    · exact h.ell
  unfold ang
  constructor <;> dominance only [this]

theorem lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Poised B p) {f : ℋ (X 4 → F)} {i n : ℕ} {a : ℋ ℝ}
    (θ : ℋ ℝ) (hf : B.Ink n i f x (fun _ => 1) a) :
    B.Ink n i (fun z : Y => f z.1) (x, θ) (key p x) a := by
  intro t
  refine (((hf.cost (h.fee_lo x) t).liftLeft (d := fun _ => B.loss t i * 1)).mask
    (fun _ _ => trivial)).cost ?_
  rintro (j | j) <;> exact .refl

theorem unit_ok (h : Poised B p) (hx : Ev (x ∈ p.dom)) (j) :
    B.g.Dom (Frame.unit p j x) 1 ∧ B.g.Dom (p.d x) (Frame.unit p j x) := by
  obtain ⟨hd, he⟩ := h.gain x hx
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · exact ⟨.refl, hd⟩
  · exact ⟨.refl, hd⟩
  · simp only [Frame.unit, X.cons, Fin.cons_succ]
    exact ⟨(he i).2.2,
      (he i).1.trans (((he i).2.1.mul_right (p.T (x 1) i)).congr_right (Ev.all (one_mul _)))⟩

theorem key_le_clef (h : Poised B p) (hx : Ev (x ∈ p.dom)) (j) :
    B.g.Dom (key p x j) (clef p x j) := by
  cases j
  case inl i =>
    change B.g.Dom (fee p x i) (fee p x i / Frame.unit p i x)
    dominance only [h.dpos hx, h.unit_ok hx i]
  case inr => exact .refl

/-- In the sharp finite tier we buy larger widths using the extra stock.
In the sharp all-orders tier these widths cost nothing.
In the coarse tier we just put them on the tab. -/
private theorem buy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Poised B p) (hx : Ev (x ∈ p.dom)) {θ : ℋ ℝ}
    {f : ℋ (Y → F)} {a c : ℋ ℝ}
    (hf : B.Ink 34 920 f (x, θ) (clef p x) a)
    (ha : B.g.Dom a (c * p.d x ^ 40)) :
    B.Ink 34 921 f (x, θ) (key p x) c := by
  intro t
  have hd := (h.gain x hx).1
  have hp := h.dpos hx
  have bw := B.growth t (by decide : 920 ≤ 921)
  have ck j : B.g.Dom (clef p x j) ((p.d x)⁻¹ * key p x j) := by
    cases j with
    | inl i =>
      simp only [clef, key, note, Sum.elim_inl]
      dominance only [hp, (h.unit_ok hx i).2]
    | inr =>
      simp only [clef, key, Sum.elim_inr]
      dominance only [hd, hp]
  by_cases small : B.full ∨ t = .coarse
  · refine ((hf t).cost (fun j => ?_)).mono (by dominance only [ha, hd, bw])
    rcases small with full | rfl
    · cases j with
      | inl i =>
        simp only [clef, key, note, Sum.elim_inl]
        dominance only [bw, h.short x hx full i]
      | inr => exact bw.mul_right _
    · dominance +defeq only [ck j, h.rough x hx, B.paid .coarse 920, B.wide .coarse 920]
  refine ⟨(hf t).uc, fun w hw hm => ?_⟩
  have lw : w.length ≤ 34 := by
    rw [Ledger.order, ite_eq_right small] at hw
    exact_mod_cast hw
  refine ((hf t).cost (c' := fun i => (p.d x)⁻¹ * (B.loss t 921 * key p x i))
    (fun i => by dominance only [bw, ck i]) |>.bound w hw hm).trans ?_
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate]
  dominance only [ha, hd, hp, bw, lw]

/-- See the polarization gains at output derivative widths, releasing
40 depth powers. -/
theorem signal (h : Poised B p) (see : Seeing B p H)
    (hx : Ev (x ∈ p.dom)) (l) (θ : ℋ ℝ) :
    Light.Signal B (x, θ) (key p x) (fun z => G p z.1) (H l) (fun z => jac p z.1)
      (fund p x l) (ang p x l) (weight p x l) 921 := by
  suffices Light.Signal B (x, θ) (clef p x) (fun z => G p z.1) (H l) (fun z => jac p z.1)
      (stock p x l) (ang p x l) (weight p x l) 920 by
    refine ⟨h.buy hx this.raw .refl, h.buy hx this.all .refl,
      fun i j ne => h.buy hx (this.off i j ne) ?_,
      fun j ne => h.buy hx (this.screen j ne) ?_,
      h.buy hx this.tt ?_, h.buy hx this.co ?_⟩ <;>
      unfold stock <;> dominance only
  refine (see.read x hx l θ).signal ?_ (h.angle hx l).1 ?_
  · refine ⟨((h.lift θ (h.base x hx).g).cost (h.key_le_clef hx)).tick (by decide),
      ((h.lift θ (h.base x hx).jac).cost (h.key_le_clef hx)).tick (by decide), ?_⟩
    refine Ledger.Ink.congr (f := fun _ => 0) (by stain) ?_
    evt [h.valid, hx] with e hx
    have hop : IsOpen p.dom := e.act.open_dom
    filter_upwards [continuous_fst.continuousAt.eventually (hop.eventually_mem hx)]
      with z hz using null_pull e z.1 hz
  · cases l
    · exact .refl
    · exact (h.angle hx _).1

private theorem depth_inv (h : Poised B p) (hx : Ev (x ∈ p.dom)) :
    B.Ink 34 900 (fun y => (p.host.depth y)⁻¹) x (fun _ => 1) (p.d x)⁻¹ := by
  stain [(h.base x hx).depth] using [(h.base x hx).budget, h.dpos hx]

private theorem detinv (h : Poised B p) (hx : Ev (x ∈ p.dom)) :
    B.Ink 34 900 (fun y => (cut p p.host y).det⁻¹) x (fun _ => 1) 1 := by
  have hm : B.Ink 34 600 (cut p p.host) x (fun _ => 1) 1 :=
    Light.band_ink (h.base x hx).m
  stain [Light.det_ink hm] using [(h.base x hx).mild.cutdet]

private abbrev Priced (B : Ledger) (p : ℋ Panel) (x : ℋ (X 4)) (θ : ℋ ℝ)
    (f : ℋ (Y → ℝ)) (a : ℋ ℝ) :=
  B.Ink 33 960 f (x, θ) (key p x) (p.d x ^ 2 * a)

private def choose : Mode → ℝ → ℝ → ℝ
  | .side, s, _ => s
  | .tone, _, t => t

/-- After widths, pay for alignment-depth losses and the metric slot
normalization. Four sizes (depend on mode), besides the retained d². -/
private structure Tally (B : Ledger) (p : ℋ Panel) (x : ℋ (X 4)) (θ : ℋ ℝ)
    (M : ℋ (Y → Mat 4)) (a e s t : ℋ ℝ) : Prop where
  raw (i j) : Priced B p x θ (fun z => M z i j) a
  all (i j) : Priced B p x θ (fun z => slot p z.1 (M z) i j) a
  off (i j) : j ≠ 0 → Priced B p x θ (fun z => slot p z.1 (M z) i j) e
  screen (j) : j ≠ 0 → Priced B p x θ (fun z => slot p z.1 (M z) 1 j) s
  tt : Priced B p x θ (fun z => slot p z.1 (M z) 1 1) t
  trace : Priced B p x θ (fun z => trace p z.1 (M z)) s

private theorem tally (h : Poised B p) (see : Seeing B p H)
    (hx : Ev (x ∈ p.dom)) (l) (θ : ℋ ℝ) :
    Tally B p x θ (H l)
      (choose l p.ℓ (p.ℓ * Real.sqrt p.ℓ))
      (choose l (p.ℓ * b p x) (p.ℓ * Real.sqrt p.ℓ))
      (choose l (p.ℓ * b p x) (p.ℓ ^ 2 * Real.sqrt p.ℓ))
      (choose l (p.ℓ * b p x ^ 2) (p.ℓ ^ 3 * Real.sqrt p.ℓ)) := by
  have hd := (h.gain x hx).1
  have hp := h.dpos hx
  suffices ∀ a e s t : ℋ ℝ,
      B.g.Dom (fund p x l) (p.d x ^ 4 * a) →
      B.g.Dom (fund p x l * weight p x l) (p.d x ^ 4 * e) →
      B.g.Dom (fund p x l * ang p x l) (p.d x ^ 4 * s) →
      B.g.Dom (fund p x l * ang p x l ^ 2) (p.d x ^ 4 * t) →
      Tally B p x θ (H l) a e s t by
    have hz := (h.angle hx l).2
    apply this <;> cases l <;> simp only [fund, choose, amp, weight, span] at hz ⊢ <;>
      dominance only [hz, hd, hp]
  have dep := h.lift θ (h.depth_inv hx)
  have bill {i j} {m n : ℋ ℝ}
      (main : B.Ink 34 921 (fun z => (H l z).pull (jac p z.1) i j) (x, θ) (key p x) m)
      (price : B.g.Dom m (p.d x ^ 4 * n)) :
      Priced B p x θ (fun z => slot p z.1 (H l z) i j) n := by
    simp only [Priced, slot, Pi.smul_apply, smul_eq_mul]
    stain using [price, hd, hp]
  intro a e s t pa pe ps pt
  have sig := h.signal see hx l θ
  constructor
  · intro i j
    simp only [Priced]
    stain [sig.raw] using [pa, hd]
  · exact fun i j => bill ((sig.all.apply i).apply j) pa
  · exact fun i j ne => bill (sig.off i j ne) pe
  · exact fun j ne => bill (sig.screen j ne) ps
  · exact bill sig.tt pt
  · simp only [Priced, trace_co]
    stain [h.lift θ (h.detinv hx), sig.co] using [ps, hd, hp]

end Poised

/-! ### Cylinder partials

Differentiate the song, recovering a cylinder derivative via inverse
Jacobian from chart derivatives. In tone pay frequency for one derivative.
-/

private def slope (p : Panel) (k : Fin 4) (H : Mode → Y → ℝ) : Mode → Y → ℝ
  | .side => pd (.inl k) (H .side)
  | .tone => fun z => pd (.inl k) (H .tone) z +
      p.Ω * axis (X 4) k 0 * pd (.inr ()) (H .tone) z

section
variable {p : Panel}

private def diagonal (p : Panel) : X 4 →L[ℝ] Y :=
  (ContinuousLinearMap.id ℝ (X 4)).prod (p.Ω • ContinuousLinearMap.proj 0)

private theorem slope_tone (x : X 4) k (H : Mode → Y → ℝ)
    (hd : DifferentiableAt ℝ (H .tone) (x, p.Ω * x 0)) :
    pd k (fun y => H .tone (y, p.Ω * y 0)) x = slope p k H .tone (x, p.Ω * x 0) := by
  let L := diagonal p
  change pd k (fun y => H .tone (L y)) x = _
  change DifferentiableAt ℝ _ (L x) at hd
  rw [pd_chain k hd L.differentiableAt, pd_of k L.hasFDerivAt]
  have ht : L (axis (X 4) k) = axis Y (.inl k) + (p.Ω * axis (X 4) k 0) • axis Y (.inr ()) := by
    apply Prod.ext
    · change _ = axis (X 4) k + _ • 0; rw [smul_zero, add_zero]; rfl
    · change _ = 0 + _ • (1 : ℝ); rw [zero_add, smul_eq_mul, mul_one]; rfl
  rw [ht, map_add, map_smul]
  rfl

private theorem Sings.slope_pd {f : X 4 → ℝ} {H}
    (s : Sings p f H) (op : IsOpen p.dom)
    (hd : ∀ l x, x ∈ p.dom → ∀ t, DifferentiableAt ℝ (H l) (x, t)) k :
    Sings p (pd k f) (slope p k H) where
  side x hx θ := by
    simp only [slope]
    rw [pd_inl _ (hd _ _ hx θ), pd_inl _ (hd _ _ hx 0)]
    exact pd_congr k ((op.eventually_mem hx).mono fun y hy => s.side y hy θ)
  tone x hx θ := by
    have hz : (x, θ + 2 * Real.pi) = (x, θ) + (0, 2 * Real.pi) :=
      Prod.ext (add_zero x).symm rfl
    have he : (fun y => H .tone (y + (0, 2 * Real.pi))) =ᶠ[𝓝 (x, θ)] H .tone := by
      filter_upwards [continuous_fst.continuousAt.eventually (op.eventually_mem hx)] with y hy
      rw [Prod.mk_add_mk, add_zero]
      exact s.tone _ hy y.2
    rw [hz]
    simp only [slope, pd]
    rw [← fderiv_comp_add_right, he.fderiv_eq]
  core x hx h θ := by
    have he : H .tone =ᶠ[𝓝 (x, θ)] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually
        ((op.eventually_mem hx).and ((continuous_b p).continuousAt.eventually (lt_mem_nhds h)))]
        with y hy
      exact s.core _ hy.1 hy.2 y.2
    simp only [slope]
    rw [pd_congr _ he, pd_congr _ he, pd_const, pd_const, mul_zero, add_zero]
  val x hx := by
    have he : f =ᶠ[𝓝 x] (fun y => H .side (y, 0) + H .tone (y, p.Ω * y 0)) :=
      (op.eventually_mem hx).mono fun y hy => s.val y hy
    rw [pd_congr _ he, pd_add, slope_tone _ _ _ (hd _ _ hx _),
        ← pd_inl _ (hd _ _ hx _)]
    · rfl
    · exact (hd _ _ hx _).comp x (f := fun y => (y, 0)) (by fun_prop)
    · exact (hd _ _ hx _).comp x (diagonal p).differentiableAt

private theorem in_box {F : X 4 → ℝ} {x : X 4}
    (hp : Valid p) (hx : x ∈ p.dom)
    (hF : DifferentiableAt ℝ F (p.host.y x)) i :
    pd i F (p.host.y x) = ∑ k, (p.host.J x).inv k i *
      pd k (fun y => F (p.host.y y)) x := by
  have hz : x ∈ p.host.dom := by rw [hp.same.1]; exact hx
  simp only [pd_comp _ hF ((hp.host.smooth_y x hz).diff le_top)]
  change _ = (p.host.J x).inv.tp.mv ((p.host.J x).tp.mv fun j => pd j F (p.host.y x)) i
  rw [← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv (hp.host.det_J _ hz), Mat.tp_one, Mat.one_mv]

private theorem dg_eq (hp : Valid p) {x} (hx : x ∈ p.dom) i j t :
    (dg i s(j, t) p.act - dg i s(j, t) p.host) x = ∑ k, (p.host.J x).inv k i *
      pd k (fun y => diff p y j t) x := by
  have hd₁ : DifferentiableAt ℝ p.act.g (p.host.y x) := by
    rw [← hp.same.2.1]
    exact (hp.act.smooth_g _ ⟨x, hx, rfl⟩).diff le_top
  have hd₂ := (hp.host.smooth_g (p.host.y x)
    ⟨x, by rw [hp.same.1]; exact hx, rfl⟩).diff le_top
  simp only [diff, G, tensor, unpack, dg, Pi.sub_apply, hp.same.2.1]
  have h := hd₁.fun_sub hd₂
  rw [← Pi.sub_apply, ← pd_sub i hd₁ hd₂, ← pd_apply i h]
  exact in_box hp hx (differentiableAt_pi.mp h s(j, t)) i

private theorem scalarSong {H} (s : Sings p (diff p) H) i j :
    Sings p (CF.g s(i, j) p.act - CF.g s(i, j) p.host)
      (fun l z => H l z i j) :=
  s.map (fun _ m => m i j) (fun _ _ _ => rfl) fun _ _ => rfl

private def dgEnv (p : Panel) (H : Mode → Y → Mat 4) i j t (l : Mode) (z : Y) :=
  ∑ k, (p.host.J z.1).inv k i * slope p k (fun l y => H l y j t) l z

private theorem song_dg (hp : Valid p) {H} (s : Sings p (diff p) H) i j t
    (hd : ∀ l x, x ∈ p.dom → ∀ θ, DifferentiableAt ℝ (fun y => H l y j t) (x, θ)) :
    Sings p (dg i s(j, t) p.act - dg i s(j, t) p.host) (dgEnv p H i j t) := by
  have r := Sings.pi ((scalarSong s j t).slope_pd hp.act.open_dom hd)
  refine r.map (fun x v => ∑ k, (p.host.J x).inv k i * v k) ?_ (fun x hx => dg_eq hp hx i j t)
  intros
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

end

namespace Poised

private theorem ω (h : Poised B p) (x : ℋ (X 4)) (θ : ℋ ℝ) :
    B.Ink 33 900 (fun _ => p.Ω) (x, θ) (key p x) (p.ℓ⁻¹ ^ 2) := by
  refine (Ledger.Ink.const (i := 600) ?_).tick (by decide)
  dominance only [h.phase, h.ell]

private theorem dgEnv_price (h : Poised B p) (see : Seeing B p H)
    (hx : Ev (x ∈ p.dom)) (l) (θ : ℋ ℝ) (i j t) :
    Priced B p x θ (dgEnv p H i j t l)
      (choose l (p.ℓ / b p x) (Real.sqrt p.ℓ)⁻¹) := by
  have r := (h.signal see hx l θ).raw
  have ij := h.lift θ (h.base x hx).jacInv
  refine .sum _ fun k _ => ?_
  cases l with
  | side =>
    simp only [choose, slope]
    stain
    simp only [fund, amp, key, Sum.elim_inl]
    dominance only [h.fee_hi x k, (h.gain x hx).1]
  | tone =>
    simp only [choose, slope]
    stain [h.ω x θ]
    simp only [fund, amp, key, Sum.elim_inl, Sum.elim_inr]
    dominance only [h.fee_hi x k, (h.gain x hx).1, h.ell, h.b_floor x, h.ell_small]

private theorem dgEnv_song (h : Poised B p) (see : Seeing B p H) (i j t) :
    Ev (Sings p (dg i s(j, t) p.act - dg i s(j, t) p.host) (dgEnv p H i j t)) := by
  have hd (l : Mode) :
      Ev (∀ x, x ∈ p.dom → ∀ θ, DifferentiableAt ℝ (fun y => H l y j t) (x, θ)) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.forall_iff.mpr fun θ =>
      ((h.tally see hx l θ).raw j t).uc.diff le_top
  evt [h.valid, see.song, hd .side, hd .tone] with hp s d e
  refine song_dg hp s i j t ?_
  rintro (_ | _) <;> assumption

/-! ### Supply to the graph theorem -/

variable {K : Scale}

private theorem edge (h : Poised B p) (align : B.g = K.g)
    {f : ℋ (X 4 → ℝ)} {fH : ℋ (Mode → Y → ℝ)} {s : ℋ (X 4 → ℝ)} {a : ℋ ℝ}
    (song : Ev (Sings p f fH))
    (prices : ∀ x : ℋ (X 4), Ev (x ∈ p.dom) → ∀ l θ,
      Priced B p x θ (fH l) (choose l (s x) a)) :
    Edge K p (B.order .sharp 33) f s a := by
  refine ⟨(fun x => fH .side (x, 0)), fH .tone,
    song.mono (fun e x hx => ⟨e.val x hx, e.tone x hx, e.core x hx⟩), fun x hx => ?_⟩
  rw [← align]
  have both (l : Mode) (θ : ℋ ℝ) :
      B.g.Sym (B.order .sharp 33) (fH l) (x, θ)
        (Sum.elim (Warp.cap p x) (fun _ => p.R)) (p.R * p.d x ^ 2 * choose l (s x) a) := by
    refine (((prices x hx l θ).tick (j := 980) (by decide) .sharp).mono
      (by dominance only [h.reserve])).cost ?_
    rintro (i | i)
    · by_cases e : i.val < 2 <;>
        simp only [key, fee, Warp.cap, Sum.elim_inl, e, ↓reduceIte] <;>
        dominance only [h.reserve]
    · exact (h.reserve.mul_right (1 : ℋ ℝ)).congr_right (Ev.all (mul_one _))
  exact ⟨(both .side 0).curryLeft (fun _ _ => trivial), both .tone⟩

private theorem host_sharp (h : Poised B p) (align : B.g = K.g)
    {f : ℋ (X 4 → ℝ)} {s : ℋ ℝ}
    (hf : B.Ink 34 600 f x (fun _ => 1) s) :
    K.g.Sym (B.order .sharp 33) f x (fun _ => p.R) (p.R * s) := by
  rw [← align]
  exact (((hf.lower (by decide)).tick (by decide) .sharp).mono (h.reserve.mul_right s)).cost
    fun _ => (h.reserve.mul_right (1 : ℋ ℝ)).congr_right (Ev.all (mul_one _))

private theorem host_one (h : Poised B p) (align : B.g = K.g)
    {f : ℋ (X 4 → ℝ)} (hf : B.Ink 34 600 f x (fun _ => 1) 1) :
    K.g.Sym (B.order .sharp 33) f x (fun _ => p.R) p.R := by
  simpa only [mul_one] using h.host_sharp align hf

private theorem song (h : Poised B p) (see : Seeing B p H) i j :
    Ev (Sings p (m p p.act i j - m p p.host i j)
      (fun l z => slot p z.1 (H l z) i j)) :=
  (h.valid.and see.song).mono fun e => song_slot e.1 e.2 _ _

/-- Poised + seeing suffice for all sharp input rates. -/
theorem ready (h : Poised B p) (see : Seeing B p H) (align : B.g = K.g) :
    Ready K p (B.order .sharp 33) where
  valid := h.valid
  r := align ▸ h.r
  duration := align ▸ h.duration
  phase := align ▸ h.phase.trans ((B.growth _ (by decide)).trans h.reserve)
  gain := align ▸ h.gain
  prior := align ▸ h.prior
  mild x hx := align ▸ (h.base x hx).mild
  unit i x hx := h.host_sharp align ((h.base x hx).unit i)
  depth x hx := h.host_sharp align (h.base x hx).depth
  g i := Sym2.inductionOn i fun u v x hx =>
    h.host_one align (((h.base x hx).g.apply u).apply v)
  a i := fun x hx => h.host_one align ((h.base x hx).aux.apply i)
  dg i j := fun x hx => h.host_one align ((h.base x hx).dg i j)
  da i j := fun x hx => h.host_one align ((h.base x hx).da i j)
  J i j := fun x hx => h.host_one align (((h.base x hx).jac.apply i).apply j)
  m_host i j := fun x hx => h.host_one align (((h.base x hx).m.apply i).apply j)
  gact i := Sym2.inductionOn i fun u v =>
    h.edge align (see.song.mono fun e => scalarSong e u v)
      (fun _ hx l θ => (h.tally see hx l θ).raw u v)
  dgact i j := Sym2.inductionOn j fun u v =>
    h.edge align (h.dgEnv_song see i u v)
      (fun _ hx l θ => h.dgEnv_price see hx l θ i u v)
  m00 := h.edge align (h.song see ..) fun _ hx l θ => (h.tally see hx l θ).all _ _
  m0 i := h.edge align (h.song see ..) fun _ hx l θ =>
    (h.tally see hx l θ).off _ _ (Fin.succ_ne_zero i)
  m11 := h.edge align (h.song see ..) fun _ hx l θ => (h.tally see hx l θ).tt
  m1 i := h.edge align (h.song see ..) fun _ hx l θ =>
    (h.tally see hx l θ).screen _ (screen.ne_zero _)
  scr i j := h.edge align (h.song see ..) fun _ hx l θ =>
    (h.tally see hx l θ).off _ _ (screen.ne_zero _)
  trace := h.edge align ((h.valid.and see.song).mono fun e => song_trace e.1 e.2)
    fun _ hx l θ => (h.tally see hx l θ).trace

/-! ### A coarser budget in the case of long propagation -/

end Poised

/-- Extra budgetary conditions used in paying the rough invoice. -/
structure Extra (B : Ledger) (p : ℋ Panel) : Prop where
  pos : Ev (1 < B.loss .coarse 980)
  big : ¬ B.g.Dom (B.loss .coarse 980) 1
  ell : B.g.Dom p.ℓ⁻¹ (B.loss .coarse 960)
  /-- Also follows given Poised (its rough bound). -/
  cost (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    B.g.Dom (p.d x)⁻¹ (B.loss .coarse 960)
  sigma (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    B.g.Sym ⊤ p.act.σ x (fun _ => B.loss .coarse 980) (B.loss .coarse 980) ∧
    B.g.Dom (p.act.σ x)⁻¹ (B.loss .coarse 980)

namespace Poised

private abbrev High {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Ledger) (x : ℋ (X 4)) (f : ℋ (X 4 → F)) :=
  B.g.Sym ⊤ f x (fun _ => B.loss .coarse 980) (B.loss .coarse 980)

theorem jac_full (h : Poised B p) (hx : Ev (x ∈ p.dom)) :
    B.Ink 34 890 p.host.J x (fun _ => 1) (p.d x)⁻¹ := by
  refine .pi fun i => .pi fun j => Ledger.Ink.congr
    (f := fun y => jac p y i j / Frame.unit p j y) ?_ ?_
  · stain [(h.base x hx).jac, (h.base x hx).unit j] using
      [(h.unit_ok hx j).2, h.dpos hx]
  have hn : Ev (Frame.unit p j x ≠ 0) := by dominance only [(h.unit_ok hx j).2, h.dpos hx]
  evt [hn, ((h.base x hx).unit j).uc.continuous] with hn hc
  exact (hc.eventually_ne hn).mono fun y hy => (mul_div_cancel_right₀ _ hy).symm

private theorem growth (B : Ledger) :
    B.g.Dom (B.loss .coarse 960 ^ 100) (B.loss .coarse 980) :=
  (B.wide _ 960).trans (B.growth _ (by decide))

private theorem high {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {s : ℋ ℝ} {i}
    (hf : B.Ink 34 i f x (fun _ => 1) s) (hi : i ≤ 960)
    (hs : B.g.Dom s (B.loss .coarse 960)) : High B x f := by
  have ht := hf.tick hi .coarse
  rw [B.order_coarse] at ht
  refine (ht.mono ?_).cost ?_
  · dominance only [hs, B.paid .coarse 960, growth B]
  · exact fun _ => (B.growth _ (by decide)).congr (Ev.all (mul_one _).symm)

private theorem fitted (h : Poised B p) (e : Extra B p) (x : ℋ (X 4)) :
    B.g.Fits ⊤ (fun y => (y, p.Ω * y 0)) x (fun _ => B.loss .coarse 980)
      (fun k => B.loss .coarse 960 * key p x k) := by
  refine Gauge.Fits.of_linear (diagonal p) ?_
  have ht := h.phase.trans ((B.rich .coarse 600).trans (B.growth _ (by decide : 600 ≤ 960)))
  have hp := B.paid .coarse 960
  rintro i (j | j)
  · change B.g.Dom (B.loss .coarse 960 * fee p x j * axis (X 4) i j) _
    dominance only [hp, growth B, e.ell, h.fee_hi x j, h.b_floor x, h.ell]
  · change B.g.Dom (B.loss .coarse 960 * 1 * (p.Ω * axis (X 4) i 0)) _
    dominance only [hp, growth B, ht, e.ell, h.ell]

private theorem both_high (h : Poised B p) (e : Extra B p)
    (hx : Ev (x ∈ p.dom))
    {f g : ℋ (X 4 → ℝ)} (hg : High B x g)
    {L : ℋ (Mode → Y → ℝ)} (s : Ev (Sings p (f - g) L))
    (hn : ∀ l θ, Priced B p x θ (L l) (choose l p.ℓ (p.ℓ * Real.sqrt p.ℓ))) : High B x f := by
  have hh (l) : High B x (fun y => L l (y, p.Ω * y 0)) := by
    have hz := hn l (p.Ω * x 0) .coarse
    rw [B.order_coarse] at hz
    refine (hz.comp (f := fun y : X 4 => (y, p.Ω * y 0)) (h.fitted e x)).mono ?_
    cases l <;> simp only [choose] <;>
      dominance only [h.ell, h.ell_small, (h.gain x hx).1, B.growth .coarse (by decide : 960 ≤ 980)]
  refine (((hh .side).add (hh .tone)).add hg).congr ?_
  evt [s, hx, h.valid] with s hx hp
  have hop : IsOpen p.dom := hp.act.open_dom
  filter_upwards [hop.eventually_mem hx] with y hy
  rw [s.side _ hy]
  exact sub_eq_iff_eq_add.mp (s.val y hy)

/-- With extra budget, also get the high-order input bounds, including
on-diagonal reevaluation. -/
theorem coarse {K : Scale} (h : Poised B p) (see : Seeing B p H)
    (e : Extra B p) (align : B.g = K.g) :
    Coarse K p (B.loss .coarse 980) := by
  have hp := B.paid .coarse 960
  have hm := B.growth .coarse (by decide : 960 ≤ 980)
  refine ⟨e.pos, align ▸ e.ell.trans hm, fun x hx => ?_⟩
  have bg := h.base x hx
  constructor
  · have gg : High B x (p.host.g ∘ p.host.y) :=
      .pi (fun i => Sym2.inductionOn i fun j k =>
        high ((bg.g.apply j).apply k) (by decide) hp)
    constructor <;> rw [← align]
    · exact e.big
    · refine ⟨gg, .pi (fun i => Sym2.inductionOn i ?_)⟩
      intro j k
      exact h.both_high e hx (gg.apply _) (see.song.mono fun s => scalarSong s j k)
        (fun _ _ => (h.tally see hx _ _).raw j k)
    · refine (high bg.aux (by decide) hp).congr ?_
      evt [h.valid] with hv
      rw [hv.same.2.1, hv.same.2.2.1]
      rfl
    · have hj := high (h.jac_full hx) (by decide) (e.cost x hx)
      refine ⟨hj, hj.congr ?_⟩
      evt [h.valid] with hv
      unfold Box.J; rw [hv.same.2.1]
    · exact high bg.depth (by decide) (bg.mild.depth_bound.trans hp)
    · exact (e.sigma x hx).1
    · dominance only [bg.budget, h.dpos hx, e.cost x hx, hm]
    · exact (e.sigma x hx).2
    · intro i
      exact ⟨high (bg.unit i) (by decide) ((h.unit_ok hx i).1.trans hp),
             by dominance only [(h.unit_ok hx i).2, h.dpos hx, e.cost x hx, hm]⟩
  · intro i j
    rw [← align]
    exact h.both_high e hx (high ((bg.m.apply i).apply j) (by decide) hp)
      (h.song see i j) (fun _ _ => (h.tally see hx _ _).all i j)

end Poised
end Sheaf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
