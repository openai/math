module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mask costs: exact estimates

This file isolates the cost rules for networks at fixed parameters, then
develops their use with the nonstandard bounds. The "exact" here refers
to exact representation by the networks (or by operators with the
resulting costs), as opposed to representations accurate to high powers
only; of course one can charge for errors in this version too, by directly
finding bounds for them.

We use this particularly in Rf and (as the basis of the tariff bounds
for `masked`) in V.D.

* `MaskTheory` collects the rules. These are ordinary analytic statements,
  i.e. here they are not asymptotic estimates. A useful feature is that
  factors and wires can be infinite dimensional.
* For fixed *hyperparameters*, use `MaskOBd`. This is essentially the same
  as `OBd`, just specifying which indices are outputs.
* For adaptable bounds use `Open`. Parameters can be chosen as a function
  of noise, for instance. It's equivalent to a uniform bound on the norms
  if all slots are outputs, but for scalar readout against Wick products,
  we will use the (much stronger) all-input bound.
* `OpenOp`: open bounds on array operators.
* `VertexOBd`: a bound in **one** orientation as can be obtained from `MaskPrice`.

Each has lemmas in its namespace, for use with dot notation.

* For tensor calculus see e.g. `Open.wire`, `.contract`, `.map`.
* For building and reading costs see e.g. `MaskOBd.const`, `Open.fix`,
  `.of_output`, `MaskOBd.of_ball` (generic HS to any orientation).
* Open costs are convex; see e.g. `Open.add`, `.hsum`, `.intervalIntegral`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Micro Ultra MeasureTheory

/-- Operator open gauge, including continuity of all operators. -/
def facOpGauge {P I J : Type} (rev : Bool) : Gauge (P → Op I J) where
  ball := FacOp rev

/-! ## Cost rules -/

/-- API for exact cost bounds.

`Fac` can be seen as a norm (possibly infinite) on families of tensors.
The calculus in particular concerns its stability under composing
networks in acyclic orientations.
-/
class MaskTheory : Prop where
  -- The costs are gauges.
  maskGauge_valid {I : Type} (m : Mask I) : (maskGauge m).Valid
  facGauge_valid {P I : Type} (m : Mask I) : (facGauge (P := P) m).Valid
  facOpGauge_valid {P I J : Type} (rev : Bool) :
    (facOpGauge (P := P) (I := I) (J := J) rev).Valid

  -- Closedness for coordinatewise convergence.
  isClosed_mask {I : Type} (m : Mask I) (c : ℝ) : IsClosed {f : Arr I | MaskBd m f c}
  isClosed_fac {P I : Type} (m : Mask I) (c : ℝ) :
    IsClosed {f : P → Arr I | Fac m f c}

  -- Checking any split is enough; the bound is just the norm
  -- of a vector in the one-port case; we can reverse all arrows.
  split {I R C : Type} {m : Mask I} {f : Arr I} {c : ℝ} (e : R × C ≃ I)
      (he : m.Splits e) :
    MaskBd m f c ↔ Bd 1 1 (liftK (fun r s => f (e (r,s)))) c
  single {I : Type} {f : Arr I} {c : ℝ} {x : Bool} :
    MaskBd (mask x) f c ↔ Ball 1 f c
  vec {I J : Type} {T : Op I J} {c : ℝ} (hm : Maps 1 1 T) :
    MaskBd (mask2 true false) (vecOp T) c ↔ Bd 1 1 T c
  flip {I : Type} {m : Mask I} {f : Arr I} {c : ℝ} :
    MaskBd m f c → MaskBd m.flip f c

  -- Closing and opening parameters.
  fix {P I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} (p : P) :
    Fac m f c → MaskBd m (f p) c
  const {P I : Type} {m : Mask I} {f : Arr I} {c : ℝ} :
    MaskBd m f c → Fac m (fun _ : P => f) c
  output {P I : Type} {f : P → Arr I} {c : ℝ} :
    0 ≤ c → (∀ p, Ball 1 (f p) c) → Fac (mask true) f c
  -- Weakening from an HS bound even with the parameter port open.
  forget {P I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} :
    Fac (mask false) f c → Fac m f c

  -- Structural rules.
  restrict {P Q I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} (u : Q → P) :
    Fac m f c → Fac m (fun q => f (u q)) c
  pull {P I J : Type} {m : Mask I} {m' : Mask J} {f : P → Arr I} {c : ℝ} (u : J → I) :
    Function.Injective u →
    (∀ j k, u (m'.mix j k) = m.mix (u j) (u k)) →
    Fac m f c →
    Fac m' (fun p j => f p (u j)) c
  conj {P I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} :
    Fac m f c → Fac m (star f) c

  -- Convexity, including a version with adaptive weights.
  smul {P I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} (a : ℂ) :
    Fac m f c → Fac m (a • f) (‖a‖ * c)
  l2_sum {P I J : Type} {m : Mask I} {f : J → P → Arr I} (s : Finset J)
      (c : J → ℝ) (w : P → J → ℂ) {d : ℝ} :
    (∀ j ∈ s, Fac m (f j) (c j)) →
    0 ≤ d → (∀ p, ∑ j ∈ s, ‖w p j‖^2 ≤ d^2) →
    Fac m (fun p => ∑ j ∈ s, w p j • f j p) (d * Real.sqrt (∑ j ∈ s, c j ^ 2))
  integral_interval {P I : Type} {m : Mask I} {a b : ℝ} {f : ℝ → P → Arr I} (c : ℝ → ℝ) :
    IntervalIntegrable c volume a b →
    (∀ p i, IntervalIntegrable (fun t => f t p i) volume a b) →
    (∀ t ∈ Set.uIcc a b, Fac m (f t) (c t)) →
    Fac m (fun p i => ∫ t in a..b, f t p i) |∫ t in a..b, c t|

  -- Composition along a shared edge.
  contract {P I J C : Type} {m : Mask I} {n : Mask J} {x : Bool}
      {f : P → Arr (I × C)} {g : P → Arr (J × C)} {a b : ℝ} :
    Fac (m.prod (mask x)) f a →
    Fac (n.prod (mask (!x))) g b →
    Fac (m.prod n) (fun p k => ∑' c, f p (k.1,c) * g p (k.2,c)) (a * b)
  -- Some specific forms.
  move {P I X : Type} {m : Mask I} {x y : Bool} {f : P → Arr (I × X)} {c : ℝ}
      (s : Finset X) :
    Fac (m.prod (mask x)) f c →
    (∀ p i k, k ∉ s → f p (i,k) = 0) →
    Fac (m.prod (mask y)) f (c * Real.sqrt s.card)
  -- Action on a slot by a family of operators, with appropriate orientation.
  map {P I X Y : Type} {m : Mask I} {x : Bool} {f : P → Arr (I × X)}
      {T : P → Op X Y} {a b : ℝ} :
    Fac (m.prod (mask x)) f a →
    FacOp (!x) T b →
    Fac (m.prod (mask x)) (fun p k => T p (fun i => f p (k.1,i)) k.2) (b * a)
  comp {P I J K : Type} {rev : Bool} {T : P → Op J K} {S : P → Op I J} {a b : ℝ} :
    FacOp rev T a → FacOp rev S b →
    FacOp rev (fun p => T p ∘ₗ S p) (a * b)
  -- Plugging a family of vectors into a vertex.
  plug {P X Y Z : Type} {rev x : Bool} {u : P → Arr X} {T : Vertex X Y Z} {a b : ℝ} :
    Fac (mask x) u a →
    MaskBd (mask3 (!rev) (!x) rev) (vecOp T) b →
    Maps 1 1 T →
    FacOp rev (fun p => fire T (u p)) (b * a)

  -- Wire two tensors with a (possibly parameter-dependent) vertex.
  wire {P I J K C X Y Z : Type} [Fintype C]
      {m : Mask I} {n : Mask J} {r : Mask K} {x y z : Bool}
      {f : P → Arr (I × X)} {g : P → Arr (J × Y)}
      {T : P → Vertex X Y Z} {a b c : ℝ}
      (w : Wire I J K C) :
    Fac (m.prod (mask x)) f a →
    Fac (n.prod (mask y)) g b →
    Fac (mask3 z (!x) (!y)) (fun p => vecOp (T p)) c →
    (∀ p, Maps 1 1 (T p)) →
    w.Oriented m n r x y →
    Fac (r.prod (mask z)) (fun p k => w.run (fun i j =>
      fire (T p) (fun l => f p (i,l)) (fun l => g p (j,l))) k.1 k.2) (c * a * b)

  -- Scalar bound in any orientation.
  fire_ball {X Y Z : Type} {x y z : Bool} {T : Vertex X Y Z}
      {u : Arr X} {v : Arr Y} {a b c : ℝ} :
    MaskBd (mask3 z x y) (vecOp T) c →
    Maps 1 1 T →
    Ball 1 u a →
    Ball 1 v b →
    Ball 1 (fire T u v) (c * a * b)

  -- Crude bounds.
  crude {P I : Type} {m : Mask I} {f : P → Arr I} {c : ℝ} (s : Finset I) :
    0 ≤ c →
    (∀ p i, i ∉ s → f p i = 0) →
    (∀ p i, ‖f p i‖ ≤ c) →
    Fac m f (s.card * c)
  crude_spatial {P I X : Type} {m : Mask I} {f : P → Arr (I × X)} {c : ℝ}
      (s : Finset I) :
    0 ≤ c →
    (∀ p i, i ∉ s → ∀ x, f p (i,x) = 0) →
    (∀ p i, Ball 1 (fun x => f p (i,x)) c) →
    Fac (m.prod (mask true)) f (s.card * c)

/-! ## Asymptotic estimates -/

variable {P Q I J K C X Y Z : Hy Type}
variable {b b' : Budget} {A B D : Hy ℝ}
variable {m : Family (Mask I)} {n : Family (Mask J)} {r : Family (Mask K)}
variable {x y z rev : Bool}

/-- Cost of a vertex in one orientation. The bits `x y z` are as seen at
the vertex: `true` outbound. Thus a tensor feeding into the first port
needs its spatial orientation `!x`. -/
def VertexOBd (b : Budget) (x y z : Bool)
    (T : Family (Vertex X Y Z)) (A : Hy ℝ) : Prop :=
  MaskOBd b (mask3 z x y) (vecOp T) A ∧ Ev (Maps 1 1 T)

section
variable [MaskTheory]

theorem mask_evValid (m : Family (Mask I)) : EvValid (maskGauge m) :=
  Ev.of_forall (MaskTheory.maskGauge_valid m)

theorem fac_evValid (m : Family (Mask I)) : EvValid (facGauge (P := P) m) :=
  Ev.of_forall (MaskTheory.facGauge_valid m)

theorem facOp_evValid (rev : Bool) :
    EvValid (facOpGauge (P := P) (I := I) (J := J) rev) :=
  Ev.of_forall (MaskTheory.facOpGauge_valid rev)

end

/-! ## Fixed-parameter bounds -/

namespace MaskOBd

variable {f g : Family (Arr I)}

theorem trans (h : MaskOBd b m f A) (h' : A ≲[b] B) : MaskOBd b m f B :=
  GBound.trans h h'

theorem mono (h : MaskOBd b m f A) (hb : b ≤ b') : MaskOBd b' m f A :=
  GBound.mono h hb

theorem congr (h : MaskOBd b m f A) (he : Ev (f = g)) : MaskOBd b m g A :=
  GBound.congr h he

variable [MaskTheory]

theorem zero : MaskOBd b m 0 A :=
  (mask_evValid m).zero

theorem add (h : MaskOBd b m f A) (h' : MaskOBd b m g A) :
    MaskOBd b m (f + g) A :=
  (mask_evValid m).add h h'

theorem neg (h : MaskOBd b m f A) : MaskOBd b m (-f) A :=
  (mask_evValid m).neg h

theorem sub (h : MaskOBd b m f A) (h' : MaskOBd b m g A) :
    MaskOBd b m (f - g) A :=
  (mask_evValid m).sub h h'

theorem rsmul (h : MaskOBd b m f A) {a : Hy ℝ} (ha : a ≲[b] B) :
    MaskOBd b m (a • f) (B * A) :=
  (mask_evValid m).smul ha h

theorem sum {ι : Type*} {s : Finset ι} {g : Family (ι → Arr I)}
    (h : ∀ i ∈ s, MaskOBd b m (g i) A) :
    MaskOBd b m (∑ i ∈ s, g i) A :=
  (mask_evValid m).sum h

theorem const (h : MaskOBd b m f A) :
    Open b m (fun _ : P => f) A :=
  GBound.map h (.of_forall fun _ => MaskTheory.const)

theorem split_iff (e : Family (J × K ≃ I)) (he : Ev (m.Splits e)) :
    MaskOBd b m f A ↔ OBd b 1 1 (liftK (fun j k => f (e (j,k)))) A :=
  ⟨fun h => GBound.map h (he.mono fun he _ => (MaskTheory.split e he).mp),
   fun h => GBound.map h (he.mono fun he _ => (MaskTheory.split e he).mpr)⟩

theorem single_iff : MaskOBd b (mask x) f A ↔ OBall b 1 f A :=
  ⟨fun h => GBound.map h (.of_forall fun _ => MaskTheory.single.mp),
   fun h => GBound.map h (.of_forall fun _ => MaskTheory.single.mpr)⟩

theorem ball (h : MaskOBd b (mask x) f A) : OBall b 1 f A :=
  single_iff.mp h

theorem vec_iff {T : Family (Op I J)} (hm : Ev (Maps 1 1 T)) :
    MaskOBd b (mask2 true false) (vecOp T) A ↔ OBd b 1 1 T A :=
  ⟨fun h => GBound.map h (hm.mono fun hm _ => (MaskTheory.vec hm).mp),
   fun h => GBound.map h (hm.mono fun hm _ => (MaskTheory.vec hm).mpr)⟩

theorem vec {T : Family (Op I J)} (h : OBd b 1 1 T A) :
    MaskOBd b (mask2 true false) (vecOp T) A :=
  (vec_iff h.maps).mpr h

theorem flip (h : MaskOBd b m f A) : MaskOBd b m.flip f A :=
  GBound.map h (.of_forall fun _ => MaskTheory.flip)

theorem mat_iff {f : Family (Arr (I × J))} :
    MaskOBd b (mask2 true false) f A ↔ OBd b 1 1 (liftK (fun i j => f (i,j))) A :=
  split_iff (Equiv.refl _) (.of_forall rfl)

end MaskOBd

/-! ## Open bounds -/

namespace Open
variable {f g : Family (P → Arr I)}

theorem trans (h : Open b m f A) (h' : A ≲[b] B) : Open b m f B :=
  GBound.trans h h'

theorem mono (h : Open b m f A) (hb : b ≤ b') : Open b' m f A :=
  GBound.mono h hb

theorem congr (h : Open b m f A) (he : Ev (f = g)) : Open b m g A :=
  GBound.congr h he

theorem congr_mask {n : Family (Mask I)} (h : Open b m f A) (he : Ev (m = n)) :
    Open b n f A :=
  GBound.map h (he.mono fun he _ h => show Fac n f _ from he ▸ h)

theorem of_fac (h : Ev (Fac m f A)) : Open b m f A :=
  ⟨_, h, .refl _⟩

variable [MaskTheory]

theorem out (h : Open b m f A) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (Fac m f (C * |A|)) :=
  (fac_evValid m).out h

theorem zero : Open (P := P) b m 0 A :=
  (fac_evValid m).zero

theorem add (h : Open b m f A) (h' : Open b m g A) : Open b m (f + g) A :=
  (fac_evValid m).add h h'

theorem neg (h : Open b m f A) : Open b m (-f) A :=
  (fac_evValid m).neg h

theorem sub (h : Open b m f A) (h' : Open b m g A) : Open b m (f - g) A :=
  (fac_evValid m).sub h h'

theorem rsmul (h : Open b m f A) {a : Hy ℝ} (ha : a ≲[b] B) :
    Open b m (a • f) (B * A) :=
  (fac_evValid m).smul ha h

theorem smul (h : Open b m f A) {a : Hy ℂ} (ha : ‖a‖ ≲[b] B) :
    Open b m (a • f) (B * A) :=
  let ⟨r, h, hr⟩ := h
  ⟨‖a‖ * r, h.mono fun h => MaskTheory.smul a h, ha.mul hr⟩

theorem conj (h : Open b m f A) : Open b m (star f) A :=
  GBound.map h (.of_forall fun _ => MaskTheory.conj)

theorem sum {ι : Type*} {s : Finset ι} {g : Family (ι → P → Arr I)}
    (h : ∀ i ∈ s, Open b m (g i) A) :
    Open b m (∑ i ∈ s, g i) A :=
  (fac_evValid m).sum h

theorem fix (h : Open b m f A) (p : Family P) :
    MaskOBd b m (f p) A :=
  GBound.map h (.of_forall fun _ => MaskTheory.fix p)

theorem restrict (h : Open b m f A) (u : Family (Q → P)) :
    Open b m (fun q => f (u q)) A :=
  GBound.map h (.of_forall fun _ => MaskTheory.restrict u)

theorem forget (h : Open b (mask false) f A) :
    Open b m f A :=
  GBound.map h (.of_forall fun _ => MaskTheory.forget)

/-- The pulling map may combine reshaping and restricting slots. -/
theorem pull (h : Open b m f A) (u : Family (J → I))
    (hinj : Ev (Function.Injective u))
    (hmix : Ev (∀ j k, u (n.mix j k) = m.mix (u j) (u k))) :
    Open b n (fun p j => f p (u j)) A :=
  GBound.map h (filter_all _i => fun _ => MaskTheory.pull u ¡hinj ¡hmix)

theorem reindex (h : Open b m f A) (e : Family (J ≃ I)) :
    Open b (m.pull e) (fun p j => f p (e j)) A :=
  h.pull _ (.of_forall fun h => e.injective h) (.of_forall fun _ _ => e.apply_symm_apply _)

/-- Take a slice. -/
theorem slice {f : Family (P → Arr (I × J))} (h : Open b (m.prod n) f A)
    (i : Family I) :
    Open b n (fun p j => f p (i,j)) A :=
  h.pull (fun j => (i,j))
    (.of_forall fun h => congrArg Prod.snd h)
    (.of_forall fun _ _ => Prod.ext (m.self i).symm rfl)

/-- Swap the slots. -/
theorem swap {f : Family (P → Arr (I × J))} (h : Open b (m.prod n) f A) :
    Open b (n.prod m) (fun p k => f p (k.2,k.1)) A :=
  h.reindex (Equiv.prodComm _ _)

theorem move {f : Family (P → Arr (I × X))}
    (h : Open b (m.prod (mask x)) f A) (s : Family (Finset X))
    (hs : Ev (∀ p i k, k ∉ s → f p (i,k) = 0)) :
    Open b (m.prod (mask y)) f (A * Real.sqrt s.card) :=
  let ⟨r, h, hr⟩ := h
  ⟨r * Real.sqrt s.card, filter_all _i => MaskTheory.move s ¡h ¡hs, hr.mul (.refl _)⟩

theorem contract {f : Family (P → Arr (I × C))} {g : Family (P → Arr (J × C))}
    (h : Open b (m.prod (mask x)) f A)
    (h' : Open b (n.prod (mask (!x))) g B) :
    Open b (m.prod n) (fun p k => ∑' c, f p (k.1,c) * g p (k.2,c)) (A * B) :=
  let ⟨r, h, hr⟩ := h
  let ⟨s, h', hs⟩ := h'
  ⟨r * s, filter_all _i => MaskTheory.contract ¡h ¡h', hr.mul hs⟩

/-- Contract down a slot. -/
theorem test {f : Family (P → Arr (I × C))} {g : Family (P → Arr C)}
    (h : Open b (m.prod (mask x)) f A)
    (h' : Open b (mask (!x)) g B) :
    Open b m (fun p i => ∑' c, f p (i,c) * g p c) (A * B) := by
  have h₂ : Open b (mask2 (!x) (!x)) (fun p (k : Unit × C) => g p k.2) B :=
    h'.pull Prod.snd (.of_forall fun h => Prod.ext (Subsingleton.elim ..) h)
      (.of_forall fun _ _ => rfl)
  exact (h.contract (n := mask (!x)) h₂).swap.slice ()

/-- Tensor product. -/
theorem outer {f : Family (P → Arr I)} {g : Family (P → Arr J)}
    (h : Open b m f A) (h' : Open b n g B) :
    Open b (m.prod n) (fun p => Micro.outer (f p) (g p)) (A * B) := by
  have h₁ : Open b (m.prod (mask true)) (fun p (k : I × Unit) => f p k.1) A :=
    h.pull Prod.fst (.of_forall fun h => Prod.ext h (Subsingleton.elim ..))
      (.of_forall fun _ _ => rfl)
  have h₂ : Open b (n.prod (mask false)) (fun p (k : J × Unit) => g p k.1) B :=
    h'.pull Prod.fst (.of_forall fun h => Prod.ext h (Subsingleton.elim ..))
      (.of_forall fun _ _ => rfl)
  apply (h₁.contract h₂).congr
  exact .of_forall (funext fun p => funext fun k => by
    simp [tsum_fintype, outer_apply])

end Open

namespace MaskOBd

variable [MaskTheory] {f : Family (Arr I)}
theorem of_ball (h : OBall b 1 f A) :
    MaskOBd b m f A :=
  (single_iff (x := false) |>.mpr h).const.forget.fix ()

theorem pull (h : MaskOBd b m f A) (u : Family (J → I))
    (hinj : Ev (Function.Injective u))
    (hmix : Ev (∀ j k, u (n.mix j k) = m.mix (u j) (u k))) :
    MaskOBd b n (fun j => f (u j)) A :=
  (h.const.pull u hinj hmix).fix ()

theorem swap {f : Family (Arr (I × J))} (h : MaskOBd b (m.prod n) f A) :
    MaskOBd b (n.prod m) (fun k => f (k.2,k.1)) A :=
  h.const.swap.fix ()

theorem slice {f : Family (Arr (I × J))} (h : MaskOBd b (m.prod n) f A)
    (i : Family I) :
    MaskOBd b n (fun j => f (i,j)) A :=
  (h.const.slice i).fix ()

theorem coord (h : MaskOBd b m f A) (i : Family I) :
    ‖f i‖ ≲[b] A := by
  have h₁ : MaskOBd b (mask true) (fun _ : Unit => f i) A :=
    h.pull (fun _ => i) (.of_forall fun _ => Subsingleton.elim ..)
      (.of_forall fun _ _ => (m.self _).symm)
  simpa only [Wt.one_apply, one_mul] using h₁.ball.coord ()

theorem conj (h : MaskOBd b m f A) :
    MaskOBd b m (star f) A :=
  h.const.conj.fix ()

theorem smul (h : MaskOBd b m f A) {a : Hy ℂ} (ha : ‖a‖ ≲[b] B) :
    MaskOBd b m (a • f) (B * A) :=
  (h.const.smul ha).fix ()

theorem move {f : Family (Arr (I × X))}
    (h : MaskOBd b (m.prod (mask x)) f A) (s : Family (Finset X))
    (hs : Ev (∀ i k, k ∉ s → f (i,k) = 0)) :
    MaskOBd b (m.prod (mask y)) f (A * Real.sqrt s.card) :=
  (h.const.move s (hs.mono fun h _ => h)).fix ()

theorem contract {f : Family (Arr (I × C))} {g : Family (Arr (J × C))}
    (h : MaskOBd b (m.prod (mask x)) f A)
    (h' : MaskOBd b (n.prod (mask (!x))) g B) :
    MaskOBd b (m.prod n) (fun k => ∑' c, f (k.1,c) * g (k.2,c)) (A * B) :=
  (h.const.contract h'.const).fix ()

theorem outer {g : Family (Arr J)}
    (h : MaskOBd b m f A) (h' : MaskOBd b n g B) :
    MaskOBd b (m.prod n) (Micro.outer f g) (A * B) :=
  (h.const.outer h'.const).fix ()

theorem test {f : Family (Arr (I × C))} {g : Family (Arr C)}
    (h : MaskOBd b (m.prod (mask x)) f A)
    (h' : OBall b 1 g B) :
    MaskOBd b m (fun i => ∑' c, f (i,c) * g c) (A * B) :=
  (h.const.test (of_ball h').const).fix ()

/-- Test a slot by a unit vector (or one with another cost): finite version,
pairing out of the first slot. -/
theorem test_sum {f : Family (Arr (I × J))} [∀ [UIdx], Fintype I] {g : Family (Arr I)}
    (h : MaskOBd b ((mask x).prod n) f A) (h' : OBall b 1 g B) :
    MaskOBd b n (∑ i, g i • fun j => f (i,j)) (A * B) := by
  apply (h.swap.test h').congr
  refine .of_forall (funext fun j => ?_)
  rw [Finset.sum_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end MaskOBd

/-! ## Operators with open bounds -/

namespace OpenOp

variable {T S : Family (P → Op I J)}

theorem trans (h : OpenOp b rev T A) (h' : A ≲[b] B) :
    OpenOp b rev T B :=
  ⟨h.1.trans h', h.2⟩

theorem mono (h : OpenOp b rev T A) (hb : b ≤ b') :
    OpenOp b' rev T A :=
  ⟨h.1.mono hb, h.2⟩

theorem congr (h : OpenOp b rev T A) (he : Ev (T = S)) :
    OpenOp b rev S A :=
  ⟨h.1.congr (he.mono fun e => funext fun p => congrArg vecOp (congrFun e p)),
    filter_all _i => fun p => show Maps 1 1 (S p) from (congrFun ¡he p) ▸ (¡(h.2)) p⟩

theorem iff : OpenOp b rev T A ↔ GBound b.Bound (facOpGauge rev) T A :=
  ⟨fun ⟨⟨r, h, hr⟩, e⟩ => ⟨r, filter_all _i => ⟨¡h, ¡e⟩, hr⟩,
   fun ⟨r, h, hr⟩ => ⟨⟨r, h.mono fun h => h.1, hr⟩, h.mono fun h => h.2⟩⟩

theorem of_facOp (h : Ev (FacOp rev T A)) : OpenOp b rev T A :=
  iff.mpr ⟨_, h, .refl _⟩

variable [MaskTheory]

theorem zero : OpenOp (I := I) (X := J) (P := P) b rev 0 A :=
  iff.mpr (facOp_evValid rev).zero

theorem add (h : OpenOp b rev T A) (h' : OpenOp b rev S A) :
    OpenOp b rev (T + S) A :=
  iff.mpr ((facOp_evValid rev).add (iff.mp h) (iff.mp h'))

theorem neg (h : OpenOp b rev T A) : OpenOp b rev (-T) A :=
  iff.mpr ((facOp_evValid rev).neg (iff.mp h))

theorem sub (h : OpenOp b rev T A) (h' : OpenOp b rev S A) :
    OpenOp b rev (T - S) A :=
  iff.mpr ((facOp_evValid rev).sub (iff.mp h) (iff.mp h'))

theorem rsmul (h : OpenOp b rev T A) {a : Hy ℝ} (ha : a ≲[b] B) :
    OpenOp b rev (a • T) (B * A) :=
  iff.mpr ((facOp_evValid rev).smul ha (iff.mp h))

theorem smul (h : OpenOp b rev T A) {a : Hy ℂ} (ha : ‖a‖ ≲[b] B) :
    OpenOp b rev (a • T) (B * A) :=
  ⟨h.1.smul ha, h.2.mono fun h p => (h p).smul a⟩

theorem sum {ι : Type*} {s : Finset ι} {U : Family (ι → P → Op I J)}
    (h : ∀ i ∈ s, OpenOp b rev (U i) A) :
    OpenOp b rev (∑ i ∈ s, U i) A :=
  iff.mpr ((facOp_evValid rev).sum fun i hi => iff.mp (h i hi))

theorem restrict (h : OpenOp b rev T A) (u : Family (Q → P)) :
    OpenOp b rev (fun q => T (u q)) A :=
  ⟨h.1.restrict u, h.2.mono fun h q => h (u q)⟩

theorem fix (h : OpenOp b rev T A) (p : Family P) :
    OBd b 1 1 (T p) A := by
  refine (MaskOBd.vec_iff (h.2.mono fun h => h p)).mp ?_
  cases rev
  · exact h.1.fix p
  · exact (h.1.fix p).flip

theorem const {T : Family (Op I J)} (h : OBd b 1 1 T A) :
    OpenOp b rev (fun _ : P => T) A := by
  refine ⟨?_, h.maps.mono fun h _ => h⟩
  cases rev
  · exact (MaskOBd.vec h).const
  · exact (MaskOBd.vec h).flip.const

theorem comp {S : Family (P → Op K I)} (h : OpenOp b rev T A) (h' : OpenOp b rev S B) :
    OpenOp b rev (fun p => T p ∘ₗ S p) (A * B) :=
  let ⟨r, h, hr⟩ := iff.mp h
  let ⟨s, h', hs⟩ := iff.mp h'
  iff.mpr ⟨r * s, filter_all _i => MaskTheory.comp ¡h ¡h', hr.mul hs⟩

end OpenOp

namespace Open

variable [MaskTheory] {f : Family (P → Arr (I × X))}

/-- Apply a parameter-dependent operator on the last slot. Reverse orientation
of the operator if the slot is input. -/
theorem map (h : Open b (m.prod (mask x)) f A)
    {T : Family (P → Op X Y)} (hT : OpenOp b (!x) T B) :
    Open b (m.prod (mask x)) (fun p k => T p (fun i => f p (k.1,i)) k.2) (B * A) :=
  let ⟨r, h, hr⟩ := h
  let ⟨s, hT, hs⟩ := OpenOp.iff.mp hT
  ⟨s * r, filter_all _i => MaskTheory.map ¡h ¡hT, hs.mul hr⟩

theorem map_const (h : Open b (m.prod (mask x)) f A)
    {T : Family (Op X Y)} (hT : OBd b 1 1 T B) :
    Open b (m.prod (mask x)) (fun p k => T (fun i => f p (k.1,i)) k.2) (B * A) :=
  h.map (.const hT)

end Open

theorem MaskOBd.map [MaskTheory] {f : Family (Arr (I × X))}
    (h : MaskOBd b (m.prod (mask x)) f A)
    {T : Family (Op X Y)} (hT : OBd b 1 1 T B) :
    MaskOBd b (m.prod (mask x)) (fun k => T (fun i => f (k.1,i)) k.2) (B * A) :=
  (h.const.map_const hT).fix ()

/-! ## Vertex cost -/

theorem mask_flip {ι : Type} (x : Bool) : (mask x).flip = (mask (!x) : Mask ι) := by
  cases x <;> rfl

theorem Mask.prod_flip {ι κ : Type} (u : Mask ι) (v : Mask κ) :
    (u.prod v).flip = u.flip.prod v.flip := rfl

namespace VertexOBd

variable {T : Family (Vertex X Y Z)}

theorem trans (h : VertexOBd b x y z T A) (h' : A ≲[b] B) :
    VertexOBd b x y z T B :=
  ⟨h.1.trans h', h.2⟩

theorem mono (h : VertexOBd b x y z T A) (hb : b ≤ b') :
    VertexOBd b' x y z T A :=
  ⟨h.1.mono hb, h.2⟩

theorem congr {S : Family (Vertex X Y Z)} (h : VertexOBd b x y z T A) (he : Ev (T = S)) :
    VertexOBd b x y z S A :=
  ⟨h.1.congr (he.mono fun e => congrArg vecOp e),
    filter_all _i => show Maps 1 1 S from ¡he ▸ ¡(h.2)⟩

variable [MaskTheory]

theorem flip (h : VertexOBd b x y z T A) :
    VertexOBd b (!x) (!y) (!z) T A := by
  refine ⟨?_, h.2⟩
  simpa only [mask3, mask2, Mask.prod_flip, mask_flip] using h.1.flip

theorem of_fwd (h : OBd b 1 1 T A) :
    VertexOBd b false false true T A :=
  ⟨MaskOBd.vec h, h.maps⟩

theorem of_left (h : OBd b 1 1 (rotL T) A) (hm : Ev (Maps 1 1 T)) :
    VertexOBd b true false false T A := by
  refine ⟨?_, hm⟩
  apply ((MaskOBd.vec h).pull (fun k : Z × X × Y => (k.2.1, k.2.2, k.1)) ?_ ?_).congr
  · exact .of_forall (funext fun k => mat_rotL T k.2.1 (k.2.2, k.1))
  · exact .of_forall fun e => congrArg (fun k : X × Y × Z => (k.2.2,k.1,k.2.1)) e
  · exact .of_forall fun _ _ => rfl

theorem of_right (h : OBd b 1 1 (rotR T) A) (hm : Ev (Maps 1 1 T)) :
    VertexOBd b false true false T A := by
  refine ⟨?_, hm⟩
  apply ((MaskOBd.vec h).pull (fun k : Z × X × Y => (k.2.2, k.1, k.2.1)) ?_ ?_).congr
  · exact .of_forall (funext fun k => mat_rotR T k.2.2 (k.1, k.2.1))
  · exact .of_forall fun e => congrArg (fun k : Y × Z × X => (k.2.1,k.2.2,k.1)) e
  · exact .of_forall fun _ _ => rfl

theorem apply {u : Family (Arr X)} {v : Family (Arr Y)}
    (h : VertexOBd b x y z T D) (hu : OBall b 1 u A) (hv : OBall b 1 v B) :
    OBall b 1 (fire T u v) (D * A * B) :=
  let ⟨⟨d, h, hd⟩, hm⟩ := h
  let ⟨s, hu, hs⟩ := hu
  let ⟨t, hv, ht⟩ := hv
  ⟨d * s * t, filter_all _i => MaskTheory.fire_ball ¡h ¡hm ¡hu ¡hv, (hd.mul hs).mul ht⟩

end VertexOBd

namespace Open
variable [MaskTheory] {T : Family (Vertex X Y Z)}

/-- Plugging into a vertex obtains an open family of operators. -/
theorem plug {u : Family (P → Arr X)}
    (hu : Open b (mask x) u A)
    (h : VertexOBd b (!x) rev (!rev) T B) :
    OpenOp b rev (fun p => fire T (u p)) (B * A) :=
  let ⟨⟨d, h, hd⟩, hm⟩ := h
  let ⟨s, hu, hs⟩ := hu
  OpenOp.iff.mpr ⟨d * s, filter_all _i => MaskTheory.plug ¡hu ¡h ¡hm, hd.mul hs⟩

variable [∀ [UIdx], Fintype C] {w : Family (Wire I J K C)}
variable {f : Family (P → Arr (I × X))} {g : Family (P → Arr (J × Y))}

/-- Wiring with a possibly parameter-dependent vertex. -/
@[elab_without_expected_type]
theorem wire' {T : Family (P → Vertex X Y Z)}
    (hf : Open b (m.prod (mask x)) f A)
    (hg : Open b (n.prod (mask y)) g B)
    (h : Open b (mask3 z (!x) (!y)) (fun p => vecOp (T p)) D)
    (hm : Ev (∀ p, Maps 1 1 (T p)))
    (hw : Ev (w.Oriented m n r x y)) :
    Open b (r.prod (mask z)) (fun p k => w.run (fun i j =>
      fire (T p) (fun l => f p (i,l)) (fun l => g p (j,l))) k.1 k.2) (D * A * B) :=
  let ⟨s, hf, hs⟩ := hf
  let ⟨t, hg, ht⟩ := hg
  let ⟨d, h, hd⟩ := h
  ⟨d * s * t, filter_all _i => MaskTheory.wire w ¡hf ¡hg ¡h ¡hm ¡hw, (hd.mul hs).mul ht⟩

/-- The central wiring estimate. -/
@[elab_without_expected_type]
theorem wire (hf : Open b (m.prod (mask x)) f A)
    (hg : Open b (n.prod (mask y)) g B)
    (h : VertexOBd b (!x) (!y) z T D)
    (hw : Ev (w.Oriented m n r x y)) :
    Open b (r.prod (mask z)) (fun p k => w.run (fun i j =>
      fire T (fun l => f p (i,l)) (fun l => g p (j,l))) k.1 k.2) (D * A * B) :=
  hf.wire' (T := fun _ => T) hg h.1.const (h.2.mono fun h _ => h) hw

end Open

@[elab_without_expected_type]
theorem MaskOBd.wire [MaskTheory] [∀ [UIdx], Fintype C] {w : Family (Wire I J K C)}
    {f : Family (Arr (I × X))} {g : Family (Arr (J × Y))} {T : Family (Vertex X Y Z)}
    (hf : MaskOBd b (m.prod (mask x)) f A)
    (hg : MaskOBd b (n.prod (mask y)) g B)
    (h : VertexOBd b (!x) (!y) z T D)
    (hw : Ev (w.Oriented m n r x y)) :
    MaskOBd b (r.prod (mask z)) (fun k => w.run (fun i j =>
      fire T (fun l => f (i,l)) (fun l => g (j,l))) k.1 k.2) (D * A * B) :=
  (hf.const.wire hg.const h hw).fix ()

namespace MaskPrice
variable [MaskTheory] {p q r : Hy ℝ} {T : Family (Vertex X Y Z)}

theorem mask_fwd (h : MaskPrice b p q r T A) :
    VertexOBd b false false true T (A * bern (min p q)) :=
  .of_fwd h.fwd

theorem mask_left (h : MaskPrice b p q r T A) :
    VertexOBd b true false false T (A * bern (min q r)) :=
  .of_left h.left h.fwd.maps

theorem mask_right (h : MaskPrice b p q r T A) :
    VertexOBd b false true false T (A * bern (min r p)) :=
  .of_right h.right h.fwd.maps

end MaskPrice

/-- Witness for an affordable orientation: two like ports, one unlike,
the Bernstein factor within the given allowance. -/
def CanPay (b : Budget) (p q r : Hy ℝ) (x y z : Bool) (L : Hy ℝ) : Prop :=
  (x = y ∧ y ≠ z ∧ bern (min p q) ≲[b] L) ∨
  (y = z ∧ z ≠ x ∧ bern (min q r) ≲[b] L) ∨
  (z = x ∧ x ≠ y ∧ bern (min r p) ≲[b] L)

section
variable {p q r L : Hy ℝ}

theorem CanPay.trans (h : CanPay b p q r x y z L) (hl : L ≲[b] B) :
    CanPay b p q r x y z B :=
  h.imp (fun a => ⟨a.1, a.2.1, a.2.2.trans hl⟩)
    (fun a => a.imp (fun a => ⟨a.1, a.2.1, a.2.2.trans hl⟩)
      (fun a => ⟨a.1, a.2.1, a.2.2.trans hl⟩))

theorem CanPay.roll (h : CanPay b p q r x y z L) :
    CanPay b q r p y z x L :=
  h.elim (fun a => .inr (.inr a)) (fun a => a.imp_right Or.inl)

theorem CanPay.flip (h : CanPay b p q r x y z L) :
    CanPay b p q r (!x) (!y) (!z) L := by
  simpa [CanPay] using h

theorem MaskPrice.pay [MaskTheory] {T : Family (Vertex X Y Z)}
    (h : MaskPrice b p q r T A) (w : CanPay b p q r x y z L) :
    VertexOBd b x y z T (A * L) := by
  rcases w with ⟨rfl, he, hl⟩ | ⟨rfl, he, hl⟩ | ⟨rfl, he, hl⟩
  · have h := h.mask_fwd.trans (.mul .rfl hl)
    cases x <;> cases z <;> try contradiction
    · exact h
    · exact h.flip
  · have h := h.mask_left.trans (.mul .rfl hl)
    cases y <;> cases x <;> try contradiction
    · exact h
    · exact h.flip
  · have h := h.mask_right.trans (.mul .rfl hl)
    cases z <;> cases y <;> try contradiction
    · exact h
    · exact h.flip

end

/-! ## Uniformity, crude estimates, summation -/

section
variable {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]
  {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  {p : Family (Gauge E)} [Testable J]
include rel

/-- Uniform estimate with testability (instead of everywhere-nonempty). -/
theorem uniform_gauge (hp : EvValid p) (s : Family (J → Prop))
    (x : Family (J → E)) (w : Family (J → ℝ))
    (h : ∀ j : Family J, Ev (s j) → GBound R p (x j) (w j)) :
    ∃ c : Hy ℝ, R c 1 ∧ Ev (0 ≤ c) ∧ Ev (∀ j, s j → p (x j) (c * |w j|)) := by
  rcases Testable.cases' (ι := J) with hJ | hJ
  · obtain ⟨_, h, hc, e⟩ := hp.uniform s x w h
    exact ⟨_, h, hc.mono fun hc => hc.le, e⟩
  · exact ⟨0, GRel.zero, .of_forall le_rfl, hJ.mono fun _ j => isEmptyElim j⟩

theorem uniform_gauge_const (hp : EvValid p) (x : Family (J → E)) (A : Hy ℝ)
    (h : ∀ j : Family J, GBound R p (x j) A) :
    ∃ c : Hy ℝ, R c A ∧ Ev (0 ≤ c) ∧ Ev (∀ j, p (x j) c) :=
  let ⟨_, hc, hn, h⟩ := uniform_gauge hp (fun _ => True) x (fun _ => A) (fun j _ => h j)
  ⟨_, GRel.scale hc A, hn.mono fun h => mul_nonneg h (abs_nonneg _),
    h.mono fun h j => h j trivial⟩

theorem uniform_scalar_const (x : Family (J → ℝ)) (A : Hy ℝ)
    (h : ∀ j : Family J, R (x j) A) :
    ∃ c : Hy ℝ, R c A ∧ Ev (0 ≤ c) ∧ Ev (∀ j, x j ≤ c) :=
  let ⟨_, hc, hn, h⟩ := Testable.uniform x (fun _ => A) h
  ⟨_, GRel.scale hc A, hn.mono fun h => mul_nonneg h (abs_nonneg _),
    h.mono fun h j => (le_abs_self _).trans (h j)⟩
end

namespace Open
variable [MaskTheory] {f : Family (P → Arr I)}

theorem of_output [Testable P] (h : ∀ p : Family P, OBall b 1 (f p) A) :
    Open b (mask true) f A :=
  let ⟨c, hc, hn, h⟩ := uniform_gauge_const (wg_evValid 1) f A h
  ⟨c, filter_all _i => MaskTheory.output ¡hn ¡h, hc⟩

theorem output_iff [Testable P] :
    Open b (mask true) f A ↔ ∀ p : Family P, OBall b 1 (f p) A :=
  ⟨fun h p => (h.fix p).ball, of_output⟩

theorem crude [Testable (P × I)] (s : Family (Finset I))
    (hs : Ev (∀ p i, i ∉ s → f p i = 0))
    (h : ∀ (p : Family P) (i : Family I), ‖f p i‖ ≲[b] A) :
    Open b m f (s.card * A) :=
  let ⟨c, hc, hn, h⟩ := uniform_scalar_const (J := P × I)
    (fun k => ‖f k.1 k.2‖) A (fun k => h k.1 k.2)
  ⟨s.card * c, filter_all _i => MaskTheory.crude s ¡hn ¡hs (fun p i => (¡h) (p,i)),
    .mul (.refl _) hc⟩

theorem crude_spatial [Testable (P × I)] {f : Family (P → Arr (I × X))}
    (s : Family (Finset I))
    (hs : Ev (∀ p i, i ∉ s → ∀ x, f p (i,x) = 0))
    (h : ∀ (p : Family P) (i : Family I), OBall b 1 (fun x => f p (i,x)) A) :
    Open b (m.prod (mask true)) f (s.card * A) :=
  let ⟨c, hc, hn, h⟩ := uniform_gauge_const (J := P × I) (wg_evValid 1)
    (fun k x => f k.1 (k.2,x)) A (fun k => h k.1 k.2)
  ⟨s.card * c, filter_all _i => MaskTheory.crude_spatial s ¡hn ¡hs (fun p i => (¡h) (p,i)),
    .mul (.refl _) hc⟩

theorem intervalIntegral {f : Family (ℝ → P → Arr I)} {s t : Hy ℝ} (a : Hy (ℝ → ℝ))
    (ha : Ev (∀ u ∈ Set.uIcc s t, 0 ≤ a u))
    (hi : Ev (IntervalIntegrable a volume s t))
    (hi' : Ev (∀ p i, IntervalIntegrable (fun u => f u p i) volume s t))
    (h : ∀ u : Hy ℝ, Ev (u ∈ Set.uIcc s t) → Open b m (f u) (a u)) :
    Open b m (fun p i => ∫ u in s..t, f u p i) (∫ u in s..t, a u) := by
  obtain ⟨c, hc, -, h⟩ := (fac_evValid m).uniform (fun u => u ∈ Set.uIcc s t) f a h
  refine ⟨|c * ∫ u in s..t, a u|, ?_, (hc.mul_left .rfl).abs⟩
  filter_upwards [ha, hi, hi', h] with _ ha hi hi' h
  rw [← intervalIntegral.integral_const_mul]
  exact MaskTheory.integral_interval _ (hi.const_mul c) hi' fun u hu => by
    have h := h u hu
    rw [abs_of_nonneg (ha u hu)] at h
    exact h

theorem intervalIntegral_const {f : Family (ℝ → P → Arr I)} {s t : Hy ℝ}
    (hi : Ev (∀ p i, IntervalIntegrable (fun u => f u p i) volume s t))
    (h : ∀ u : Hy ℝ, Ev (u ∈ Set.uIcc s t) → Open b m (f u) A) :
    Open b m (fun p i => ∫ u in s..t, f u p i) ((t - s) * A) := by
  refine (intervalIntegral (fun _ => |A|) (.of_forall fun _ _ => abs_nonneg _)
    (.of_forall intervalIntegrable_const) hi
    (fun u hu => (h u hu).trans (b.of_bound (abs_same _).2))).trans ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact .mul .rfl (.abs .rfl)

/-- ℓ² summation with adaptive scalars. -/
theorem l2_sum [Testable J] [Testable P] {f : Family (J → P → Arr I)}
    (s : Family (Finset J)) (a : Family (J → ℝ)) (w : Family (P → J → ℂ))
    (h : ∀ j : Family J, Ev (j ∈ s) → Open b m (f j) (a j))
    (hw : ∀ p : Family P, Real.sqrt (∑ j ∈ s, ‖w p j‖^2) ≲[b] A) :
    Open b m (fun p => ∑ j ∈ s, w p j • f j p) (A * Real.sqrt (∑ j ∈ s, a j ^ 2)) := by
  obtain ⟨c, hc, hn, h⟩ := uniform_gauge (fac_evValid m) (fun j => j ∈ s) f a h
  obtain ⟨d, hd, hd', hw⟩ := uniform_scalar_const
    (fun p => Real.sqrt (∑ j ∈ s, ‖w p j‖^2)) A hw
  refine ⟨d * (c * Real.sqrt (∑ j ∈ s, a j ^ 2)), ?_, hd.mul (hc.mul_left .rfl)⟩
  filter_upwards [hn, h, hd', hw] with _ hn h hd hw
  have he : Real.sqrt (∑ j ∈ s, (c * |a j|)^2) = c * Real.sqrt (∑ j ∈ s, a j ^ 2) := by
    simp only [mul_pow, sq_abs, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn]
  rw [← he]
  exact MaskTheory.l2_sum s (fun j => c * |a j|) w h hd fun p =>
    (Real.sqrt_le_iff.mp (hw p)).2

theorem param_smul [Testable P] (h : Open b m f A) (w : Family (P → ℂ))
    (hw : ∀ p : Family P, ‖w p‖ ≲[b] B) :
    Open b m (fun p => w p • f p) (B * A) := by
  have h' := l2_sum (f := fun _ => f) {()} (fun _ => A) (fun p _ => w p)
    (fun _ _ => h) (A := B) fun p => by
      simpa only [Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)] using hw p
  simp only [Finset.sum_singleton, Real.sqrt_sq_eq_abs] at h'
  exact h'.trans (.mul .rfl (.abs .rfl))

end Open

theorem OpenOp.l2_sum [MaskTheory] [Testable J] [Testable P]
    {T : Family (J → P → Op X Y)}
    (s : Family (Finset J)) (a : Family (J → ℝ)) (w : Family (P → J → ℂ))
    (h : ∀ j : Family J, Ev (j ∈ s) → OpenOp b rev (T j) (a j))
    (hw : ∀ p : Family P, Real.sqrt (∑ j ∈ s, ‖w p j‖^2) ≲[b] A) :
    OpenOp b rev (fun p => ∑ j ∈ s, w p j • T j p) (A * Real.sqrt (∑ j ∈ s, a j ^ 2)) := by
  constructor
  · simp only [map_sum, map_smul]
    exact Open.l2_sum (f := fun j p => vecOp (T j p)) s a w (fun j hj => (h j hj).1) hw
  · have he : Ev (∀ j ∈ s, ∀ p, Maps 1 1 (T j p)) :=
      Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj).2
    exact he.mono fun he p => Maps.sum fun j hj => (he j hj p).smul _

section
variable [MaskTheory] {L : Hy (Type*)} [Testable L] {s : Family (Finset L)} {w : Family (L → ℝ)}

theorem MaskOBd.hsum {f : Family (L → Arr I)}
    (h : ∀ j : Family L, Ev (j ∈ s) → MaskOBd b m (f j) (w j)) :
    MaskOBd b m (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  (mask_evValid m).hsum h

theorem MaskOBd.hsum_const {f : Family (L → Arr I)}
    (h : ∀ j : Family L, Ev (j ∈ s) → MaskOBd b m (f j) A) :
    MaskOBd b m (∑ j ∈ s, f j) (s.card * A) :=
  (mask_evValid m).hsum_const h

theorem Open.hsum {f : Family (L → P → Arr I)}
    (h : ∀ j : Family L, Ev (j ∈ s) → Open b m (f j) (w j)) :
    Open b m (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  (fac_evValid m).hsum h

theorem Open.hsum_const {f : Family (L → P → Arr I)}
    (h : ∀ j : Family L, Ev (j ∈ s) → Open b m (f j) A) :
    Open b m (∑ j ∈ s, f j) (s.card * A) :=
  (fac_evValid m).hsum_const h

theorem OpenOp.hsum {f : Family (L → P → Op X Y)}
    (h : ∀ j : Family L, Ev (j ∈ s) → OpenOp b rev (f j) (w j)) :
    OpenOp b rev (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  OpenOp.iff.mpr ((facOp_evValid rev).hsum fun j hj => OpenOp.iff.mp (h j hj))

theorem OpenOp.hsum_const {f : Family (L → P → Op X Y)}
    (h : ∀ j : Family L, Ev (j ∈ s) → OpenOp b rev (f j) A) :
    OpenOp b rev (∑ j ∈ s, f j) (s.card * A) :=
  OpenOp.iff.mpr ((facOp_evValid rev).hsum_const fun j hj => OpenOp.iff.mp (h j hj))
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
