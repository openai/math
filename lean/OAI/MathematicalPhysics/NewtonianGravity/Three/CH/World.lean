module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Panel
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Seed
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
public import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Nominal
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Analytic realization: setting, comparison and single blocks (§CH)

We interpret the kit in a model, with calibrated seeds and adequate
precision budgets. We set up the letter semantics and frame.
Versions related by filter reindexing will also be needed.

We prove the general BCH comparison theorem `World.Logged.gap`,
including control of projection-kernel errors under narrow tests.
We use it to verify execution guarantees for single blocks (the second
use, for schedules of shots, will be later).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter CHwords Cal PolyHam
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι : Type} {l : Filter ι}
  {M : Machine D k}

/-- Hypotheses for analytic execution. `π` specializes the coefficient
algebra of the kit; `seeds` supplies calibrated bounds at the generators;
`mult` implements the unit correction. Carry separate-theorem hypotheses
along as fields as well. -/
structure World (M : Machine D k) (l : Filter ι) extends Site D k l where
  meter : Meter M.toKit k
  π : M.R →+* NGerm D l ℝ
  seeds : toModel.Realizes M.c π (ε k)
  eta_eq : π M.c.eta = AGerm.const toSite.eta
  mult : (NGerm D l ℝ)ˣ
  inv_mult : mult⁻¹.val = π M.T.d3
  unitless_mult : toModel.Unitless 0 mult.val
  bch : BCH.Results
  virtual : VirtualTheorem

namespace World

variable (W : World M l)
variable {κ : Type} {u : Filter κ} {ρ : κ → ι}

def reindex (h : Tendsto ρ u l) : World M u where
  toSite := W.toSite.reindex h
  meter := W.meter
  π := (AGerm.reidxHom h).toRingHom.comp W.π
  seeds := W.seeds.reidx h
  eta_eq := (congrArg (AGerm.reidx h) W.eta_eq).trans (AGerm.reidx_const ..)
  mult := Units.map (AlgHom.toMonoidHom' (AGerm.reidxHom h)) W.mult
  inv_mult := congrArg (AGerm.reidx h) W.inv_mult
  unitless_mult := W.unitless_mult.reidx h
  bch := W.bch
  virtual := W.virtual

def ham : M.Ham →+* NHam D l :=
  MvPolynomial.map W.π

abbrev Field (D : Dim) {ι : Type} (l : Filter ι) := LGerm l D.phaseDom D.NPhase

/-- Specialize a kit Hamiltonian then take its vector field. -/
def Φ : M.Ham →+ Field D l :=
  W.field.toAddMonoidHom.comp W.ham.toAddMonoidHom

theorem phi (A) : W.Φ A = W.field (W.ham A) := rfl

/-- Time-one of the specialized Hamiltonian. As usual, to use its
meaning one must ensure completeness. This follows e.g. on the
positive-weight part by smallness. -/
def E (A : M.Ham) : (Test D l)ˣ := flowExp (W.Φ A)

theorem ham_pb (A B) :
    letI := W.tensor.poisson
    W.ham (pb A B) = pb (W.ham A) (W.ham B) := by
  let := W.tensor.poisson
  exact map_pb W.π W.seeds.pb A B

theorem ham_rat (q : ℚ) (A) : W.ham (q • A) = q • W.ham A :=
  map_rat_smul ..

theorem ham_reidx (h : Tendsto ρ u l) (A) :
    (W.ham A).reidx h = (W.reindex h).ham A :=
  MvPolynomial.map_map ..

theorem phi_reidx (h : Tendsto ρ u l) (A) :
    (W.Φ A).reidx h = (W.reindex h).Φ A := by
  rw [phi, W.field_reidx, ham_reidx]; rfl

theorem E_reidx (h : Tendsto ρ u l) (A) (hc : GComplete (W.Φ A)) :
    (W.E A).val.reidx h = ((W.reindex h).E A).val := by
  rw [E, hc.exp_reidx, phi_reidx]; rfl

private theorem ext {W W' : World M l} (hs : W.toSite = W'.toSite)
    (hp : W.π = W'.π) (hm : W.mult = W'.mult) : W = W' := by
  cases W; cases W'; cases hs; cases hp; cases hm; rfl

theorem reindex_comp {ν : Type} {v : Filter ν} {p : ν → κ} (h : Tendsto ρ u l)
    (g : Tendsto p v u) : (W.reindex h).reindex g = W.reindex (h.comp g) :=
  ext rfl (RingHom.ext fun x => AGerm.reidx_comp h g (W.π x))
    (Units.ext (AGerm.reidx_comp h g W.mult.val))

theorem reindex_id : W.reindex tendsto_id = W :=
  ext rfl (RingHom.ext fun x => AGerm.reidx_id (W.π x))
    (Units.ext (AGerm.reidx_id W.mult.val))

variable {A : M.Ham}

theorem weight (ha : A ∈ M.pos) :
    W.Weight (-ε k) (W.ham A) := by
  simpa only [ham, Nat.cast_one, mul_one] using W.seeds.W1 ha

theorem weight0 (ha : A ∈ M.c.W D.d 0 1) :
    W.Weight (-0.0009) (W.ham A) := by
  simpa only [ham, Nat.cast_one, mul_one] using W.seeds.W0 ha

theorem gap_exp {X : Field D l} {p} (h : Est W.scale p X) (hp : p < 0) :
    Gap W.scale p (flowExp X).val 1 :=
  flow_near_one (h.small hp).complete h

theorem phi_est (ha : A ∈ M.pos) :
    Est W.scale (-ε k) (W.Φ A) := (W.weight ha).field

theorem phi_small (ha : A ∈ M.pos) : GSmall (W.Φ A) :=
  (W.phi_est ha).small (neg_neg_of_pos (ε_pos k))

theorem E_neg (ha : A ∈ M.pos) : W.E (-A) = (W.E A)⁻¹ := by
  rw [E, map_neg, (W.phi_small ha).complete.exp_neg]; rfl

theorem E_zero : W.E 0 = 1 := by rw [E, map_zero, flowExp_zero]

theorem E_gap (ha : A ∈ M.pos) : Gap W.scale (-ε k) (W.E A).val 1 :=
  W.gap_exp (W.phi_est ha) (neg_neg_of_pos (ε_pos k))

theorem drift_weight : W.Weight (-0.0009) (W.ham M.drift) := by
  rw [ham, Kit.drift, MvPolynomial.map_C]
  exact ((W.seeds.drift M.valid).mono (by norm_num)).weight_C

end World

namespace Machine

variable (M : Machine D k)

theorem frame_pos : M.T.frame ∈ M.pos :=
  Seed.W_mono (Nat.zero_le 1) M.valid.bounds.frame

theorem err_pos (a) : M.I.err a ∈ M.pos :=
  Seed.W_mono (Nat.zero_le 1) (M.I.err_mem a)

end Machine

/-! ## Epoch drift and frame -/

namespace World

variable (W : World M l)
variable {κ : Type} {u : Filter κ} {ρ : κ → ι}

variable {e f : ι → ℕ}

def wind (e : ι → ℕ) : NHam D l :=
  (W.ham M.drift).scale (fun i => (e i : ℝ))

def travel (e : ι → ℕ) := W.exp (W.wind e)

/-- Embedding at a block boundary into shared-letter coordinates,
from processor coordinates still in the ordinary offset unit.
Apply drift flow, then undo straightening. -/
def frame (e : ι → ℕ) := W.E (-M.T.frame) * W.travel e

theorem wind_base (e) : ∃ f, W.wind e = MvPolynomial.C f := by
  rw [wind, scale_eq_C_mul, ham, Kit.drift, MvPolynomial.map_C, ← map_mul]
  exact ⟨_, rfl⟩

theorem wind_weight (he : W.Time e) : W.Weight (-0.0002) (W.wind e) :=
  (W.drift_weight.scale he.size.big).mono (by est [W.rates.rules])

theorem wind_complete (he : W.Time e) : GComplete (W.field (W.wind e)) :=
  (W.wind_weight he).complete (by est)

theorem travel_gap (he : W.Time e) : Gap W.scale (-0.0002) (W.travel e).val 1 :=
  W.gap_exp (W.wind_weight he).field (by est)

theorem travel_succ (he : W.Time e) :
    W.travel (fun i => e i + 1) = W.E M.drift * W.travel e := by
  let := W.tensor.poisson
  have add : W.wind (fun i => e i + 1) = W.ham M.drift + W.wind e := by
    unfold wind
    rw [add_comm]
    simp only [Nat.cast_add, Nat.cast_one]
    exact (add_scale (fun i => (e i : ℝ)) 1 _).trans (by rw [one_scale])
  rw [travel, Model.exp, add, map_add]
  have hc : GComplete (W.field (W.ham M.drift)) := (W.phi_small M.drift_pos).complete
  refine (flow_add_of_comm hc (W.wind_complete he) ?_).2
  rw [← sub_eq_zero, ← AGerm.vb_apply, ← fieldPh_pb W.tensor W.s]
  rw [wind, pb_scale, Poisson.pb_self, scale_zero, map_zero]

theorem gauge (he : W.Time e) : W.Gauge (W.frame e) :=
  Model.Gauge.mul
    (.exp ((W.weight0 ((M.c.W ..).neg_mem M.valid.bounds.frame)).mono (by est)))
    (.exp (W.wind_weight he))

theorem frame_congr (hef : e =ᶠ[l] f) : W.frame e = W.frame f := by
  have h : W.wind e = W.wind f :=
    scale_congr _ (hef.mono fun _ hi => congrArg Nat.cast hi)
  unfold frame travel
  rw [h]

theorem travel_reidx (he : W.Time e) (h : Tendsto ρ u l) :
    (W.travel e).val.reidx h = ((W.reindex h).travel (e ∘ ρ)).val := by
  rw [travel, Model.reidx_exp (W.wind_complete he), wind, reidx_scale, ham_reidx]
  rfl

theorem reidx_mul (h : Tendsto ρ u l) (x y : Test D l) :
    (x * y).reidx h = x.reidx h * y.reidx h :=
  LMap.reidx_comp h x y

theorem frame_reidx (he : W.Time e) (h : Tendsto ρ u l) :
    (W.frame e).val.reidx h = ((W.reindex h).frame (e ∘ ρ)).val := by
  rw [frame, Units.val_mul, reidx_mul, travel_reidx _ he,
    E_reidx _ _ _ (W.phi_small (M.pos.neg_mem M.frame_pos)).complete]
  rfl

/-- Common raw frame family for all epochs. -/
def chart (i : ι) (n : ℕ) : D.NPhase → D.NPhase :=
  (W.E (-M.T.frame)).val.rep i ∘
    (analyticField (fun x => (n : ℝ) • (W.Φ M.drift).rep i x)).flow 1

theorem chart_rep (h : Tendsto ρ u l) {t} (ht : (W.reindex h).Time t) :
    ((W.reindex h).frame t).val.Rep (fun i => W.chart (ρ i) (t i)) := by
  rw [frame, Units.val_mul,
    ← W.E_reidx h _ (W.phi_small (M.pos.neg_mem M.frame_pos)).complete]
  refine LMap.Rep.mul ((W.E _).val.rep_ok.reidx h)
    (((W.reindex h).wind_complete ht).exp_rep ?_)
  rw [wind, (W.reindex h).field_scale, ← phi, ← phi_reidx]
  exact (AGerm.const_rep _).smul ((W.Φ _).rep_ok.reidx h)

/-! ## Model words -/

theorem ham_nominal (a) :
    W.ham (nominal M.c a) =
      a.shape.ham W.s (AGerm.const (fun _ => a.time (0 : ℝ))) := by
  rw [ham, nominal, Shape.map_ham, W.seeds.s, Letter.map_time, map_zero, AGerm.const_const,
    Letter.map_time, map_zero]

theorem nominal_complete (a) :
    GComplete (W.Φ (nominal M.c a)) := by
  rw [phi, ham_nominal]
  exact Shape.complete _ W.complete_action (Asymptotics.isBigO_const_one ℝ _ l)

/-- Each model step factors into a nominal action following two
positive-weight exponentials: calibrated letter error and possibly
a small translation (applied in that order). -/
def step : Steps l D.phaseDom D.d where
  model a :=
    (W.E (nominal M.c a)).val * ((W.E (small M.c a)).val * (W.E (M.I.err a)).val)
  err i := scaleL (W.n i) ^ (-k.letter)

theorem model_reidx (h : Tendsto ρ u l) (a) :
    (W.step.model a).reidx h = (W.reindex h).step.model a := by
  simp only [step]
  rw [reidx_mul, reidx_mul, E_reidx _ _ _ (W.nominal_complete a),
    E_reidx _ _ _ (W.phi_small (small_pos a)).complete,
    E_reidx _ _ _ (W.phi_small (M.err_pos a)).complete]

theorem step_reindex (h : Tendsto ρ u l) :
    W.step.reindex h = (W.reindex h).step :=
  congrArg (fun f => Steps.mk f _) (funext (W.model_reidx h))

theorem step_err : O W.scale (err k) W.step.err := by
  refine (O.self ..).of_le (.of_forall fun i => ?_)
  rw [W.err_eq]
  have h : 1 ≤ scaleL (W.n i) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [step, Real.norm_of_nonneg
    (Real.rpow_nonneg (zero_le_one.trans h) _)]
  exact Real.rpow_le_rpow_of_exponent_le h (neg_le_neg W.rates.letter)

def word (w : List (Letter D.d)) : Test D l :=
  (w.reverse.map W.step.model).prod

/-! ## Framed execution -/

/-- Can implement on the indicated test input.
Quadratic, cubic, etc., subroutines advance the epoch by
their block count, but it is convenient to take epochs at both ends
as parameters. -/
def Run (w : ι → List (Letter D.d)) (e f : ι → ℕ) (x y : Test D l) (p : ℝ) : Prop :=
  W.step.Can w ((W.frame e).val * x) ((W.frame f).val * y) (W.w p)

/-- Accepting noisy inputs. -/
def Sends (w : ι → List (Letter D.d)) (e f : ι → ℕ) (x y : Test D l) (p q : ℝ) : Prop :=
  ∀ x', Gap W.scale p x' x → W.Run w e f x' y q

variable {W} {g : ι → ℕ} {w w' : ι → List (Letter D.d)}
  {x y z : Test D l} {p q r : ℝ}

namespace Run

theorem can (h : W.Run w e f x y p) :
    W.step.Can w ((W.frame e).val * x) ((W.frame f).val * y) (W.w p) := h

theorem of_fixed (v : List (Letter D.d))
    (h : Gap W.scale (err k) (W.word v * ((W.frame e).val * x)) ((W.frame f).val * y)) :
    W.Run (fun _ => v) e f x y (err k) := by
  have a := (Steps.Can.fixed W.step v).pre ((W.frame e).val * x)
  rw [one_mul] at a
  exact (a.mono W.step_err.big).replace h

theorem nil : W.Run (fun _ => []) e e x x p :=
  Steps.Can.nil

theorem append (h : W.Run w e f x y p) (k : W.Sends w' f g y z p q) :
    W.Run (fun i => w i ++ w' i) e g x z q :=
  h.can.connect k

theorem mono (h : W.Run w e f x y p) (hp : p ≤ q) :
    W.Run w e f x y q := h.can.mono (W.big hp)

theorem replace (h : W.Run w e f x y p) (hz : Gap W.scale p y z) :
    W.Run w e f x z p :=
  h.can.replace ((Gap.refl _).mul hz)

theorem congr (h : W.Run w e f x y p) (hw : w =ᶠ[l] w') (hf : f =ᶠ[l] g) :
    W.Run w' e g x y p := by
  rw [Run, ← W.frame_congr hf]
  exact h.can.congr hw

end Run

namespace Sends

theorem append (h : W.Sends w e f x y p q) (k : W.Sends w' f g y z q r) :
    W.Sends (fun i => w i ++ w' i) e g x z p r :=
  fun x' hx => (h x' hx).append k

theorem run (h : W.Sends w e f x y p q) : W.Run w e f x y q :=
  h x (.refl _)

end Sends

/-- Implementing a near-identity map on a working region.
So long as the error fits the working region (`p ≤ b`), chaining
finitely many of these guarantees incurs no loss in exponent. -/
structure Performs (W : World M l) (w : ι → List (Letter D.d)) (e f : ι → ℕ)
    (P : (Test D l)ˣ) (b p : ℝ) : Prop where
  stable : Gap W.scale b P.val 1
  run (x : Test D l) : Width W.scale b x → W.Run w e f x (P.val * x) p

namespace Performs

variable {P Q : (Test D l)ˣ} {b : ℝ}

theorem nil : W.Performs (fun _ => []) e e 1 b p := by
  refine ⟨Gap.refl _, fun x _ => ?_⟩
  rw [Units.val_one, one_mul]
  exact .nil

theorem sends (h : W.Performs w e f P b p) (hx : Width W.scale b x)
    (hp : p ≤ q) (hq : q ≤ b) :
    W.Sends w e f x (P.val * x) q q := fun x' hx' =>
  ((h.run x' (hx.transfer (hx'.mono hq))).mono hp).replace ((Gap.refl _).mul hx')

theorem append (h : W.Performs w e f P b p) (k : W.Performs w' f g Q b p)
    (hp : p ≤ b) :
    W.Performs (fun i => w i ++ w' i) e g (Q * P) b p := by
  have st := k.stable.mul h.stable
  rw [one_mul] at st
  refine ⟨st, fun x hx => ?_⟩
  rw [Units.val_mul, mul_assoc]
  exact (h.run x hx).append (k.sends (hx.stable h.stable) le_rfl hp)

theorem replace (h : W.Performs w e f P b p) (hs : Gap W.scale b Q.val 1)
    (hg : ∀ x, Width W.scale b x → Gap W.scale p (P.val * x) (Q.val * x)) :
    W.Performs w e f Q b p :=
  ⟨hs, fun x hx => (h.run x hx).replace (hg x hx)⟩

end Performs

end World

/-!
## Comparing short products

When the kit certifies an equality of small-exponent products, we have
analytic near-equality, after testing with a narrow offset. In particular,
we can do this with varying scalar factors allowed some growth.

To see this, take the discrepancy product, and its (truncated) log.
Its projection to the cut algebra is zero for each choice of rational
inputs. Informally, only terms tiny by weight or degree should survive.
To justify this despite pointwise cancellations, we use linear algebra.
Lift a basis of the cut algebra and linearly interpolate: this gives a
'canonical' lift (after choices), which can also be evaluated on families. Each term
differs from the canonical lift by an amount tiny on narrow tests.
This also holds for terms of high bracket order (where scalar
factors can have grown significantly but the projection is automatically
zero), because of overriding decay by weight. When sum of projections
is zero, sum of canonical lifts is zero, so the total log is tiny as needed.
-/

namespace World

variable (W : World M l)
open BCH

abbrev Narrow (x : Test D l) := Width W.scale (-(ε k / 8)) x

private def Tiny (A : NHam D l) : Prop :=
  ∀ ⦃x⦄, W.Narrow x → Est W.scale (err k) ((W.field A).pre x)

variable {W}

private theorem Tiny.add {A B} (ha : W.Tiny A) (hb : W.Tiny B) : W.Tiny (A + B) := by
  intro x hx
  have : (W.field (A + B)).pre x = (W.field A).pre x + (W.field B).pre x := by
    rw [map_add]
    exact map_add (AGerm.pullL x.into) ..
  rw [this]
  exact (ha hx).add (hb hx)

variable (W)

private theorem high_scaled {A : M.Ham} {r : ι → ℝ} {n m : ℕ}
    (h : A ∈ M.c.W D.d 1 n) (hn : M.h ≤ n) (hm : m ≤ n)
    (hr : O W.scale (ε k / 100 * m) r) :
    Est W.scale (err k) (W.field ((W.ham A).scale r)) := by
  have en : (M.h : ℝ) ≤ n := Nat.cast_le.mpr hn
  have em : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  exact ((W.seeds.W1 h).scale hr.big).field.mono
    (by est [W.meter.h_deep, ε_pos k, en, em])

theorem high {A : M.Ham} (h : A ∈ M.c.W D.d 1 (M.h + 1)) :
    Est W.scale (err k) (W.Φ A) := by
  rw [phi, ← one_scale (W.ham A)]
  refine W.high_scaled h (Nat.le_succ _) (Nat.zero_le _) ?_
  rw [Nat.cast_zero, mul_zero]
  exact O.const 1

theorem ham_nmono (m : Index D.d) (a) :
    W.ham (nmono M.c.s m a) = nmono W.s m (W.π a) := by
  rw [ham, map_nmono, W.seeds.s]

theorem scale_nmono (m : Index D.d) (a r) :
    (nmono W.s m a).scale r = nmono W.s m (AGerm.const r * a) :=
  (map_smul (nmono W.s m) _ _).symm

-- Kernel lift of a single summand, for growth allowed up through order h.
-- Low degree: forced to have high weight. High degree: use narrowness on
-- the normalized monomial (room even for a derivative loss and the scalar).
private theorem tiny_discard {A : M.Ham} (ha : A ∈ M.c.discard D.d M.cut)
    {n : ℕ} (hn : n ≤ M.h) {r} (hr : O W.scale (ε k / 100 * n) r) :
    W.Tiny ((W.ham A).scale r) := by
  have high' {A : M.Ham} (h : A ∈ M.c.W D.d 1 (M.h + 1)) : W.Tiny ((W.ham A).scale r) :=
    fun x _ => (W.high_scaled h (Nat.le_succ _) (hn.trans (Nat.le_succ _)) hr).pre x
  refine space_induction (mot := fun A => W.Tiny ((W.ham A).scale r)) ha
    (fun _ hb => high' (Seed.C_mem_W hb)) ?_ ?_
  · intro m a ha
    rcases le_or_gt m.degree M.h with lo | hi
    · rw [M.cut.atDeg_eq rfl lo] at ha
      exact high' (Seed.nmono_mem_W _ ha)
    rw [ham_nmono, W.scale_nmono]
    intro x hx
    have b : (M.h : ℝ) ≤ ↑(m.degree - 1) := Nat.cast_le.mpr (by omega)
    exact (((W.seeds.A1 ha).scale hr.big).field_nmono_pre m hx (by est [ε_pos k])).mono
      (by est [b, Nat.cast_le (α := ℝ) |>.mpr hn, W.meter.h_deep, ε_pos k])
  · intro A B h g; rw [map_add, scale_add]; exact h.add g

/-! ### The correspondence of logs -/

/-- Finite sums of formal Hamiltonians with variable scalar coefficients,
retaining their projection and evaluation.
A summand is a possibly growing rational factor times a fixed Hamiltonian
of weight n. Charge growth against n for closure under brackets. -/
inductive Fits : (ι → M.J.L) → NHam D l → Prop
  | piece {n : ℕ} {A : M.Ham} (r : ι → ℚ) (hn : 1 ≤ n) (ha : A ∈ M.c.W D.d 1 n)
      (hr : O W.scale (ε k / 100 * n) (fun i => (r i : ℝ))) :
      Fits (fun i => r i • M.J.proj A) ((W.ham A).scale (fun i => (r i : ℝ)))
  | add {f g X Y} : Fits f X → Fits g Y → Fits (f + g) (X + Y)

variable {W} {f g : ι → M.J.L} {X Y : NHam D l}

namespace Fits

theorem atom {A : M.Ham} (ha : A ∈ M.pos) (r : ι → ℚ)
    (hr : O W.scale (ε k / 100) (fun i => (r i : ℝ))) :
    W.Fits (fun i => r i • M.J.proj A) ((W.ham A).scale (fun i => (r i : ℝ))) :=
  .piece r le_rfl ha (by rw [Nat.cast_one, mul_one]; exact hr)

theorem const {A : M.Ham} (ha : A ∈ M.pos) : W.Fits (fun _ => M.J.proj A) (W.ham A) := by
  have h := atom (W := W) ha (fun _ => 1) ((O.const _).mono (by est [ε_pos k]))
  simp only [one_smul, Rat.cast_one] at h
  rwa [show (fun _ : ι => (1 : ℝ)) = 1 from rfl, one_scale] at h

theorem zero : W.Fits 0 0 := by
  have h := const (W := W) M.pos.zero_mem
  rw [map_zero, map_zero] at h
  exact h

theorem rat_smul (h : W.Fits f X) (q : ℚ) : W.Fits (q • f) (q • X) := by
  induction h with
  | @piece n A r hn ha hr =>
    have h := piece (W := W) r hn ((M.c.W ..).smul_mem q ha) hr
    rw [map_smul, ham_rat, scale_rat_smul] at h
    convert h using 1
    exact funext fun i => smul_comm q (r i) _
  | add _ _ ih jh =>
    rw [smul_add, smul_add]; exact ih.add jh

theorem neg (h : W.Fits f X) : W.Fits (-f) (-X) := by
  simpa only [neg_one_smul] using h.rat_smul (-1)

theorem sum {α : Type} (s : Finset α) (u : α → ι → M.J.L) (V : α → NHam D l)
    (h : ∀ a, W.Fits (u a) (V a)) :
    W.Fits (∑ a ∈ s, u a) (∑ a ∈ s, V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih

theorem bracket (h : W.Fits f X) (k' : W.Fits g Y) :
    letI := W.tensor.poisson
    W.Fits (fun i => ⁅f i, g i⁆) (pb X Y) := by
  let := W.tensor.poisson
  induction h with
  | add _ _ ih jh =>
    simp only [Pi.add_apply, add_lie, Poisson.add_pb]
    exact ih.add jh
  | @piece n A r hn ha hr =>
    induction k' with
    | add _ _ ih jh =>
      simp only [Pi.add_apply, lie_add, Poisson.pb_add]
      exact ih.add jh
    | @piece m B s hm hb hs =>
      have h := piece (W := W) (fun i => r i * s i) (show 1 ≤ n + m by omega)
        (Seed.pb_mem_W ha hb)
        (by simp only [Rat.cast_mul, Nat.cast_add, mul_add]; exact hr.mul hs)
      rw [M.J.bracket (Seed.W_anti hn ha) (Seed.W_anti hm hb), W.ham_pb] at h
      simp only [Rat.cast_mul, mul_smul] at h
      rw [scale_pb, pb_scale, ← mul_scale]
      simp only [smul_lie]
      simp only [lie_smul]
      exact h

theorem weight (h : W.Fits f X) : W.Weight (-(ε k / 2)) X := by
  induction h with
  | @piece n A r hn ha hr =>
    have en : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact ((W.seeds.W1 ha).scale hr.big).mono (by est [en, ε_pos k])
  | add _ _ ih jh => exact ih.add jh

theorem complete (h : W.Fits f X) : GComplete (W.field X) :=
  h.weight.complete (by est [ε_pos k])

theorem pair (h : W.Fits f X) (k' : W.Fits g Y) (n : ℕ) :
    letI := W.tensor.poisson
    W.Fits (fun i => BCH.trunc n [f i, g i]) (pbTrunc n [X, Y]) := by
  let := W.tensor.poisson
  exact trunc_pointwise (R := Poisson.AsLie (NHam D l)) W.Fits zero add bracket
    (fun q {_ _} h => h.rat_smul q) n h k'

end Fits

private theorem kernel_basis {N : Type} [Fintype N] (b : Module.Basis N ℚ M.J.L)
    (h : W.Fits 0 X) : W.Tiny X := by
  choose v pos projects using fun i => M.J.surj (b i)
  let canon : (ι → M.J.L) →+ NHam D l :=
    { toFun := fun f => ∑ j, (W.ham (v j)).scale (fun i => (b.equivFun (f i) j : ℝ))
      map_zero' := by
        exact Finset.sum_eq_zero fun j _ => by
          simp only [Pi.zero_apply, map_zero, Rat.cast_zero]; exact PolyHam.zero_scale _
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          simp only [Pi.add_apply, map_add, Rat.cast_add]
          rw [← add_scale]; rfl }
  let lift (x : M.J.L) := ∑ j, b.equivFun x j • v j
  have pos' (x) : lift x ∈ M.pos :=
    M.pos.sum_mem fun j _ => M.pos.smul_mem _ (pos j)
  have proj (x) : M.J.proj (lift x) = x := by
    simp only [lift, map_sum, map_smul, projects, b.sum_equivFun]
  have eval (r : ι → ℚ) (x : M.J.L) :
      canon (fun i => r i • x) = (W.ham (lift x)).scale (fun i => (r i : ℝ)) := by
    simp only [canon, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lift, map_smul, Pi.smul_apply,
      smul_eq_mul, Rat.cast_mul, map_sum, scale_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ham_rat, ← Rat.cast_smul_eq_qsmul ℝ, ← scale_const, ← mul_scale]
    rfl
  have aux {f Y} (hy : W.Fits f Y) : W.Tiny (Y - canon f) := by
    induction hy with
    | add _ _ ih jh =>
      rw [map_add, add_sub_add_comm]
      exact ih.add jh
    | @piece n A r hn ha hr =>
      rcases le_or_gt n M.h with hn' | hn'
      · rw [eval, ← scale_sub, ← map_sub]
        exact W.tiny_discard ((M.J.eq_iff (Seed.W_anti hn ha) (pos' _)).mp (proj _).symm) hn' hr
      · have zero : M.J.proj A = 0 := M.J.high_zero (Seed.W_anti hn' ha)
        rw [zero, show (fun i => r i • (0 : M.J.L)) = 0 from funext fun _ => smul_zero _,
          map_zero, sub_zero]
        exact fun x _ => (W.high_scaled ha hn'.le le_rfl hr).pre x
  simpa only [map_zero, sub_zero] using aux h

private theorem Fits.kernel (h : W.Fits 0 X) : W.Tiny X := by
  let := M.J.finiteDimensional rfl
  exact kernel_basis (Module.finBasis ℚ _) h

/-! ### Products -/

theorem realize (W : World M l) (xs : List (Field D l))
    (hx : ∀ x ∈ xs, Est W.scale (-(ε k / 2)) x) :
    Gap W.scale (err k) (xs.map flowExp).prod.val (flowExp (vecTrunc M.h xs)).val := by
  have h : Gap W.scale (-(ε k / 2) * (M.h + 1 : ℕ)) (xs.map flowExp).prod.val
      (flowExp (vecTrunc M.h xs)).val := by
    rw [Gap, W.w_mul_nat]
    exact W.bch.realize _ _ (.of_forall (W.w_pos _)) (W.tendsto_w_neg (by est [ε_pos k])) hx
  exact h.mono (by push_cast; est [W.meter.h_deep, ε_pos k])

theorem Gap_inv {P Q : (Test D l)ˣ} {p} (h : Gap W.scale p P.val Q.val) :
    Gap W.scale p P⁻¹.val Q⁻¹.val := by
  have b := ((Gap.refl P⁻¹.val).mul h.symm).mul (Gap.refl Q⁻¹.val)
  rw [Units.inv_mul, one_mul, Units.mul_inv_cancel_right] at b
  exact b

/-- Correspondence between product calculations in cut algebra
(`g`, possibly varying) and analytic germs (`P`). `mul`, `inv` and `gap`
are the key rules. -/
def Logged (W : World M l) (g : ι → G M.J.L) (P : (Test D l)ˣ) : Prop :=
  ∃ A, W.Fits (fun i => (g i).log) A ∧ Gap W.scale (err k) P.val (W.exp A).val

namespace Logged

variable {u v : ι → G M.J.L} {P Q : (Test D l)ˣ}

theorem ofFits (h : W.Fits f X) : W.Logged (fun i => exp (f i)) (W.exp X) :=
  ⟨X, h, .refl _⟩

theorem fixed {A : M.Ham} (ha : A ∈ M.pos) :
    W.Logged (fun _ => exp (M.J.proj A)) (W.E A) :=
  ofFits (.const ha)

theorem one : W.Logged (fun _ => 1) 1 := by
  have h := fixed (W := W) M.pos.zero_mem
  rwa [map_zero, exp_zero, E_zero] at h

theorem mul (h : W.Logged u P) (k' : W.Logged v Q) :
    W.Logged (fun i => u i * v i) (P * Q) := by
  obtain ⟨A, ha, ea⟩ := h
  obtain ⟨B, hb, eb⟩ := k'
  let := W.tensor.poisson
  refine ⟨pbTrunc M.h [A, B], ?_, (ea.mul eb).trans ?_⟩
  · simp only [log_mul M.J.lower_nil]
    exact ha.pair hb _
  have h := W.realize [W.field A, W.field B] (by
    rw [List.forall_mem_cons, List.forall_mem_singleton]
    exact ⟨ha.weight.field, hb.weight.field⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [Model.exp, Model.exp, Model.exp, Model.field, fieldPh_pbTrunc]
  exact h

theorem inv (h : W.Logged u P) : W.Logged (fun i => (u i)⁻¹) P⁻¹ := by
  obtain ⟨A, ha, ea⟩ := h
  refine ⟨-A, ?_, ?_⟩
  · simp only [log_inv]
    exact ha.neg
  · rw [Model.exp_neg ha.complete]; exact Gap_inv ea

/-- Comparison on narrow inputs. -/
theorem gap (h : W.Logged u P) (k' : W.Logged v Q) (eq : ∀ i, u i = v i)
    {x} (hx : W.Narrow x) :
    Gap W.scale (err k) (P.val * x) (Q.val * x) := by
  obtain ⟨A, ha, ea⟩ := k'.inv.mul h
  have e : Gap W.scale (err k) ((Q⁻¹ * P).val * x) x := by
    refine (ea.mul (Gap.refl x)).trans ?_
    apply flow_near_one_at ha.complete
    have zero : W.Fits 0 A := by
      simp only [eq, inv_mul_cancel, log_one] at ha
      exact ha
    exact zero.kernel hx
  have r := (Gap.refl Q.val).mul e
  rwa [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] at r

end Logged

end World

/-!
## Single blocks

A block's symbolic certificate is checked in three phases:

* Nominal lift identities are exact for analytic maps.
* Letter error transport and positive residual accumulation have tiny errors
  (even without narrow tests).
* Block exit comparison uses cut projection and narrow testing.

Finally the epoch change of coordinates eliminates the per-block drift.
-/

namespace World

open BCH
variable (W : World M l)

private def plain : List (Letter D.d) → Test D l
  | [] => 1
  | a :: w => plain w * (W.E (nominal M.c a)).val

private theorem lift_cons (a : Letter D.d) (w) :
    liftWord (a :: w) = liftWord w * (a.elem 0).lift := by
  simp [liftWord]

private theorem lift_exact (w : List (Letter D.d)) : (liftWord w).Exact := by
  induction w with
  | nil => exact .one
  | cons a w ih => rw [lift_cons]; exact ih.mul (.shape ..)

private theorem plain_rep {C} (hC : W.complete_action.path.Rep C) (w) :
    (W.plain w).Rep (fun i x => (C i ((liftWord w).k x.2, x.1), (liftWord w).f x.2)) := by
  induction w with
  | nil =>
    rw [plain]
    refine LMap.one_rep.congr ?_
    exact ((ph_tendsto D.d).eventually (W.complete_action.path_zero hC)).mono
      fun _ h => Prod.ext h.symm rfl
  | cons a w ih =>
    let A := (a.elem (0 : ℝ)).lift
    have ha : (W.E (nominal M.c a)).val.Rep (fun i x => (C i (A.k x.2, x.1), A.f x.2)) := by
      rw [E, phi, ham_nominal]
      exact Shape.flowExp_rep _ _ hC (Asymptotics.isBigO_const_one ℝ _ l)
    let z (x : D.NPhase) := (((liftWord w).k (A.f x.2), A.k x.2), x.1)
    have hA : A.Exact := .shape ..
    have hc : Continuous z :=
      (((lift_exact w).k.continuous.comp (hA.f.continuous.comp continuous_snd)).prodMk
        (hA.k.continuous.comp continuous_snd)).prodMk continuous_fst
    have hm : Set.MapsTo z D.phaseDom (Set.univ ×ˢ D.nbDom) :=
      fun _ h => ⟨Set.mem_univ _, h.1⟩
    rw [plain, lift_cons]
    refine (ih.mul ha).congr ?_
    filter_upwards [(ADom.tendsto_local_map tendsto_id (fun _ _ => hc.continuousAt) hm).eventually
      (W.complete_action.path_add hC)] with x h
    rw [Lift.k_mul, add_comm]
    exact Prod.ext h.symm rfl

private theorem plain_lin {w S} (e : liftWord w = Lift.linear S) (x : Test D l) :
    Lin (fun _ => S.clm) x (W.plain w * x) := by
  have y := W.plain_rep W.complete_action.path.rep_ok w
  rw [e] at y
  have lin : Lin (fun _ => S.clm) 1 (W.plain w) := by
    refine Lin.of_rep LMap.one_rep (y.congr ?_)
    exact ((ph_tendsto D.d).eventually
      (W.complete_action.path_zero W.complete_action.path.rep_ok)).mono
      fun _ h => Prod.ext h rfl
  simpa only [one_mul] using lin.pre x

/-! ### Residual accumulation -/

private def phiLie : Poisson.AsLie M.Ham →ₗ⁅ℚ⁆ AGerm.Vec (.local l D.phaseDom) :=
  letI := W.tensor.poisson
  let f : Poisson.AsLie M.Ham →ₗ⁅ℚ⁆ Poisson.AsLie (NHam D l) := {
    toFun := W.ham
    map_add' := map_add W.ham
    map_smul' := W.ham_rat
    map_lie' := fun {x y} => W.ham_pb x y
  }
  (fieldPhLie W.tensor W.s).comp f

private theorem phi_trunc (n : ℕ) (xs) :
    W.Φ (pbTrunc n xs) = vecTrunc n (xs.map W.Φ) :=
  lieHom_trunc W.phiLie n xs

private theorem phi_pbExp (n : ℕ) (A B) :
    W.Φ (pbExp n A B) = vecExp n (W.Φ A) (W.Φ B) :=
  lieHom_cut W.phiLie A B n

private theorem phi_iter (n : ℕ) (A B) :
    W.Φ (pbIter n A B) = vecIter n (W.Φ A) (W.Φ B) :=
  lieHom_ad_pow W.phiLie A B n

private theorem transport (n : ℕ) (a : Letter D.d) {p} (hp : p ∈ M.pos)
    (tail : pbIter n (-nominal M.c a) p ∈ M.c.W D.d 1 (M.h + 1)) :
    Gap W.scale (err k)
      ((W.E p).val * (W.E (nominal M.c a)).val)
      ((W.E (nominal M.c a)).val * (W.E (pbExp n (-nominal M.c a) p)).val) := by
  simp only [E, phi_pbExp, map_neg]
  apply W.bch.transport (W.phi_small hp) (W.nominal_complete a)
  rw [← map_neg, ← phi_iter]
  exact W.high tail

private theorem triple {x y z} (hx : x ∈ M.pos) (hy : y ∈ M.pos) (hz : z ∈ M.pos) :
    Gap W.scale (err k)
      ((W.E x).val * ((W.E y).val * (W.E z).val))
      (W.E (pbTrunc M.h [x, y, z])).val := by
  have small' {A} (ha : A ∈ M.pos) : Est W.scale (-(ε k / 2)) (W.Φ A) :=
    (W.phi_est ha).mono (by est [ε_pos k])
  have g := W.realize [W.Φ x, W.Φ y, W.Φ z] (by
    rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
    exact ⟨small' hx, small' hy, small' hz⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at g
  simp only [E, phi_trunc]
  exact g

private theorem word_cons (a w) :
    W.word (a :: w) = W.word w * W.step.model a := by
  simp [word]

private theorem residual {w p} (h : Residual M.I M.T.frame M.h w p) :
    Gap W.scale (err k)
      ((W.E M.T.frame).val * W.word w)
      (W.plain w * (W.E p).val) := by
  induction h with
  | nil =>
    simp only [plain, word, List.reverse_nil, List.map_nil, List.prod_nil, mul_one, one_mul]
    exact .refl _
  | @cons w a p y _ pos n _ tail transport ypos ih =>
    rw [word_cons, ← mul_assoc]
    refine (ih.mul (Gap.refl _)).trans ?_
    have t := W.transport n a pos tail
    rw [← transport] at t
    rw [plain, mul_assoc, mul_assoc]
    refine (Gap.refl (W.plain w)).mul ?_
    simp only [step]
    rw [← mul_assoc]
    refine (t.mul (Gap.refl _)).trans ?_
    rw [mul_assoc]
    exact (Gap.refl _).mul (W.triple ypos (small_pos a) (M.err_pos a))

/-! ### Framed action -/

private theorem formal_pair {x y : M.Ham} (hx : x ∈ M.pos) (hy : y ∈ M.pos) :
    exp (M.J.proj x) * exp (M.J.proj y) = exp (M.J.proj (pbTrunc M.h [x, y])) := by
  rw [M.J.proj_pbTrunc]
  · exact exp_mul_exp M.J.lower_nil _ _
  · rw [List.forall_mem_cons, List.forall_mem_singleton]
    exact ⟨hx, hy⟩

private theorem compare {p q s t} (hp : p ∈ M.pos) (hq : q ∈ M.pos)
    (hs : s ∈ M.pos) (ht : t ∈ M.pos)
    (diff : pbTrunc M.h [p, q] - pbTrunc M.h [s, t] ∈ M.c.discard D.d M.cut)
    {x} (hx : W.Narrow x) :
    Gap W.scale (err k)
      ((W.E p).val * ((W.E q).val * x))
      ((W.E s).val * ((W.E t).val * x)) := by
  have eq := M.J.zero diff
  rw [map_sub, sub_eq_zero] at eq
  have b := ((Logged.fixed hp).mul (Logged.fixed hq)).gap
    ((Logged.fixed hs).mul (Logged.fixed ht))
    (fun _ => by rw [formal_pair hp hq, formal_pair hs ht, eq]) hx
  rwa [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc] at b

variable {x : Test D l} {w : List (Letter D.d)} {S : Sp D.d ℝ} {A : M.Ham}

private theorem straight (h : M.Block w S A) (hx : W.Narrow x) :
    Gap W.scale (err k)
      (W.word w * ((W.E (-M.T.frame)).val * x))
      ((W.E (-M.T.frame)).val * (W.plain w * ((W.E M.drift).val * ((W.E A).val * x)))) := by
  obtain ⟨_, p, u, hp, diff⟩ := h.cert
  have g := (W.residual u).mul (Gap.refl ((W.E (-M.T.frame)).val * x))
  rw [mul_assoc, mul_assoc (W.plain _)] at g
  have r := g.trans ((Gap.refl _).mul
    (W.compare hp (M.pos.neg_mem M.frame_pos) M.drift_pos h.positive diff hx))
  have z := (Gap.refl (W.E (-M.T.frame)).val).mul r
  rwa [W.E_neg M.frame_pos, Units.inv_mul_cancel_left, ← W.E_neg M.frame_pos] at z

variable {y : Test D l} {e : ι → ℕ}

theorem travel_lin (he : W.Time e) {L : ι → Sp D.d ℝ}
    (h : Lin (fun i => (L i).clm) x y) :
    Lin (fun i => (L i).clm) ((W.travel e).val * x) ((W.travel e).val * y) := by
  obtain ⟨f, eq⟩ := W.wind_base e
  have c := W.wind_complete he
  rw [eq] at c
  rw [travel, eq]
  exact (W.virtual W.toSite).1.base L f c c h

theorem travel_inv_lin (he : W.Time e) {L : ι → Sp D.d ℝ}
    (h : Lin (fun i => (L i).clm) x y) :
    Lin (fun i => (L i).clm) ((W.travel e)⁻¹.val * x) ((W.travel e)⁻¹.val * y) := by
  have c := W.wind_complete he
  rw [travel, Model.exp, ← c.exp_neg]
  obtain ⟨f, eq⟩ := W.wind_base e
  have u : -(W.field (W.wind e)) = W.field (MvPolynomial.C (-f)) := by
    rw [eq, map_neg, map_neg]
  have c' := c.neg
  rw [u] at c' ⊢
  exact (W.virtual W.toSite).1.base L (-f) c' c' h

/-- Expression of a straight pulse at given epoch in processor coordinates. -/
def atTime (e : ι → ℕ) (P : (Test D l)ˣ) :=
  (W.travel e)⁻¹ * P * W.travel e

theorem atTime_gap {P : (Test D l)ˣ} {p} (h : Gap W.scale p P.val 1) (e : ι → ℕ) :
    Gap W.scale p (W.atTime e P).val 1 := by
  have g := ((Gap.refl (W.travel e)⁻¹.val).mul h).mul (Gap.refl (W.travel e).val)
  rw [mul_one, Units.inv_mul] at g
  exact g

private theorem shifted (he : W.Time e) (A : M.Ham) (x : Test D l) :
    (W.travel (fun i => e i + 1)).val * ((W.atTime e (W.E A)).val * x) =
      (W.E M.drift).val * ((W.E A).val * ((W.travel e).val * x)) := by
  rw [atTime, W.travel_succ he]
  simp only [Units.val_mul, mul_assoc]
  rw [Units.mul_inv_cancel_left]

/-- Block execution rule: in processor coordinates apply the timed
pulse, then the linear; also advance the epoch by one. -/
theorem block (h : M.Block w S A) (he : W.Time e) (hx : W.Narrow x)
    (lin : Lin (fun _ => S.clm) ((W.atTime e (W.E A)).val * x) y) :
    W.Run (fun _ => w) e (fun i => e i + 1) x y (err k) := by
  apply Run.of_fixed
  rw [frame, frame, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]
  have hv : W.Time (fun i => e i + 1) := he.add (.const _)
  have eq := (W.travel_lin hv (L := fun _ => S) lin).unique (W.plain_lin h.cert.1 _)
  rw [eq, W.shifted he]
  exact W.straight h (hx.stable ((W.travel_gap he).mono (by est [W.rates.rules])))

theorem block_linear (h : M.Block w S 0) (he : W.Time e) (hx : W.Narrow x)
    (lin : Lin (fun _ => S.clm) x y) :
    W.Run (fun _ => w) e (fun i => e i + 1) x y (err k) :=
  W.block h he hx (by
    rw [W.E_zero, atTime, mul_one, inv_mul_cancel, Units.val_one, one_mul]
    exact lin)

theorem block_pulse (h : M.Block w 1 A) (he : W.Time e) :
    W.Performs (fun _ => w) e (fun i => e i + 1) (W.atTime e (W.E A))
      (-(ε k / 8)) (err k) where
  stable := (W.atTime_gap (W.E_gap h.positive) e).mono (by est [ε_pos k])
  run _ hx := W.block h he hx (Lin.one _)

end World

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
