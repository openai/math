module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.DispatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Theorem

/-!
# The virtual machine (§CH)

After layout is fixed, we still have to specify runtime data, which can
depend on settings. These include the processor frame within the shared
letter coordinates, and the observations available through the sensor
gates. We include their pure drift and multichannel blank source for use
by the decoding theorem.

This file specifies *correctness* for runtime data, given layout and
shared letters.
-/

@[expose] public section
noncomputable section

/-! ## Pulse correctness for one virtual gate (§CH)

In processor coordinates, at the boundaries the gate operates on virtual
inputs. Meanwhile each letter-step has its own effect on the shared letter
coordinates.

We use abstract **traces**. A trace comes with a composable relation
between pairs of states at two indices. Think e.g. "there is a physical
passage of the prescribed cost" (or more precisely: if inputs are
physical, there is such a passage, outputs are physical, and symmetry
of a pair of inputs is carried to symmetry of outputs). Our correctness
theorem concatenates these relations and approximates the final effect,
assuming the step realizations uniformly approximate the letters.
This way the gate analysis need not directly track the physical meaning
of a state or propagate in virtual coordinates during the letter sequence.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter CJ
open scoped FastCore

/-- Relation from step index i to j, acting on pairs of states ('twins').
Applications can include the condition i ≤ j in the relation. -/
structure Trace (E : Type) where
  rel : ℕ → ℕ → E × E → E × E → Prop
  refl : ∀ i x, rel i i x x
  trans : ∀ {i j k x y z}, rel i j x y → rel j k y z → rel i k x z

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {S : Set E} {d : ℕ}

/-- Passage on pairs of points in a germ domain. -/
def twin (l : Filter ι) (S : Set E)
    (r : ι → Trace E) (a b : ι → ℕ) (x y : ι → E → E) : Prop :=
  ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter,
    (r z.1).rel (a z.1) (b z.1)
      (x z.1 z.2.1, x z.1 z.2.2) (y z.1 z.2.1, y z.1 z.2.2)

/-- Realization of every letter-step in a word, uniformly: we allow any
reindexing to select a step (where the letter is constant). This includes
in particular indexing over *all* occurrences of the given letter. -/
def steps (model : Letter d → LGEnd l S) (ε : ι → ℝ)
    (r : ι → Trace E) (w : ι → List (Letter d)) : Prop :=
  ∀ ⦃κ : Type⦄ ⦃u : Filter κ⦄ ⦃p : κ → ι⦄ (h : Tendsto p u l)
    (j : κ → ℕ) (a : Letter d),
    (∀ᶠ i in u, (w (p i))[j i]? = some a) →
    ∃ y : LGEnd u S, y.Near (ε ∘ p) ((model a).reidx h) ∧
      twin u S (r ∘ p) j (fun i => j i + 1) (fun _ => id) y.rep

/-- Scale the virtual coordinates. -/
def rescale (H : ℝ) (x : State d E) : State d E :=
  (x.1, H • x.2)

/-- A single requested gate realized on inputs of offset scale H.
`enter`, `exit` specify raw frames from virtual coordinates at the gate
boundaries to the shared letter-coordinates. The actual map F in virtual
coordinates can output on scale H².

* After these offset rescalings on input and output we have a bounded local map.
* With input so rescaled, the error (measured in virtual coordinates) is of order ε.
* In the frames, the trace goes through from input to output.
-/
def realizes (l : Filter ι) (S : Set E)
    (m : ι → Model d E) (H ε : ι → ℝ)
    (g : ι → VGate d)
    (r : ι → Trace (State d E)) (len : ι → ℕ)
    (enter exit : ι → State d E → State d E) : Prop :=
  ∃ F : ι → State d E → State d E,
    (∃ f : LGEnd l (ph S d),
      f.Rep (fun i => rescale ((H i ^ 2)⁻¹) ∘ F i ∘ rescale (H i))) ∧
    (∀ x ∈ ph S d, AEst l (fun _ => x) 1
      (fun i => (F i - (m i).eval (g i)) ∘ rescale (H i)) ε) ∧
    twin l (ph S d) r 0 len
      (fun i => enter i ∘ rescale (H i))
      (fun i => exit i ∘ F i ∘ rescale (H i))

/-- Analytic guarantee for the scheduler, allowing arbitrary reindexing to
run it at a gate index. -/
def Sound (k : Knobs) (c : Compiler d) (n : ι → ℕ)
    (model : Letter d → LGEnd l (ph S d))
    (m : ι → Model d E) (frame : ι → ℕ → State d E → State d E) : Prop :=
  ∀ ⦃κ : Type⦄ ⦃u : Filter κ⦄ ⦃p : κ → ι⦄ (h : Tendsto p u l)
    (j : κ → ℕ) (g : κ → VGate d) (r : κ → Trace (State d E)),
    (∀ᶠ i in u, j i < k.pulses (n (p i)) ∧ (g i).Small) →
    let w i := c (n (p i)) (j i) (g i)
    let L i := (2 : ℝ) ^ (n (p i))
    steps (fun a => (model a).reidx h) (fun i => L i ^ (-k.letter)) r w →
    realizes u S (m ∘ p) (fun i => L i ^ k.sch)
      (fun i => L i ^ (-k.gate - 1))
      g r (fun i => (w i).length)
      (fun i => frame (p i) (j i)) (fun i => frame (p i) (j i + 1))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-! ## Processor frames and observables -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter NC
open scoped FastCore

variable {ι : Type}

/-- Data for virtual computation, at fixed compilation parameters and
settings context. -/
structure Runtime (D : Dim) (k : Knobs) (C : Ctx ι) (M : Cal.Model D C.l) where
  drift : NGerm D C.l ℝ
  f : Axis D.d → NGerm D C.l ℝ
  /-- Unit correction: inverse of d₃. -/
  mult : NGerm D C.l ℝ
  /-- Gauge at each gate index (also at the end). -/
  gauge : ι → ℕ → D.NPhase → D.NPhase
  shift : ι → ℝ → D.NB → D.NB
  sensor : ι → D.Sensor → Bool → D.NPhase → D.NPhase

namespace Runtime

variable {D : Dim} {k : Knobs} {C : Ctx ι} {M : Cal.Model D C.l}
  (R : Runtime D k C M)

abbrev problem := CI.problem k C M R.drift R.f

abbrev obs := R.problem.obs

def model (i : ι) : CJ.Model D.d D.NB where
  C := R.shift i
  M j := R.sensor i (D.sensor j)
  obs j := (R.obs (D.sensor j)).rep i

def ratio (i : ι) (p : D.NB) : ℝ :=
  k.rv (C.n i) * R.mult.rep i p

/-- Virtual offset unit. -/
def s (i : ι) (p : D.NB) : ℝ :=
  M.sFun i p * R.ratio i p

/-- Virtual action unit. -/
def S (i : ι) (p : D.NB) : ℝ := R.s i p ^ 2

/-- Embedding of virtual coordinates at a gate boundary into letter coordinates.
First change units; then apply the gauge (including the epoch drift).
All formulas use the particular raw representatives specified, on germ domains. -/
def frame (i : ι) (j : ℕ) (x : D.NPhase) : D.NPhase :=
  R.gauge i j (x.1, R.ratio i x.1 • x.2)

/-- Runtime correctness. `nominal` describes the ideal gates; `sound`
the effect of a single gate's compilation. -/
structure OK (c : Compiler D.d) (letters : Letter D.d → LGEnd C.l D.phaseDom) : Prop where
  input : CI.Input M R.drift R.f
  close : Cal.Est M.scale (-0.0009) (R.mult - 1)
  invariant : NB.Invariant 0 R.mult
  gauge {κ : Type} {l : Filter κ} {p : κ → ι} (h : Tendsto p l C.l) (j : κ → ℕ) :
    (∀ᶠ i in l, j i ≤ k.pulses (C.n (p i))) →
    ∃ g, (M.reindex h).Gauge g ∧ g.val.Rep (fun i => R.gauge (p i) (j i))
  nominal : ND.Nominal C.l M.nb R.S R.model (fun i => scaleL (C.n i) ^ k.sch) D.sensorCount
  sound : Sound k c C.n letters R.model R.frame

/-- Prediction budget at terminal and for the CI decoder. -/
structure Pred : Prop where
  obs : ∀ a, GPred C (k.lo 23000) (k.hi 23000) (R.obs a)
  aux : GPred C (k.lo 23000) (k.hi 23000) R.problem.aux
  mult : GPred C (k.lo 23000) (k.hi 23000) R.mult
  ends (b : Bool) : GPred C (k.lo 23000) (k.hi 23000)
    (AGerm.safe (fun i => R.gauge i (if b then k.pulses (C.n i) else 0))
      : LGerm C.l D.phaseDom D.NPhase)

theorem Pred.problem {R : Runtime D k C M} (h : R.Pred) (nb : NBScale.Precise C M.nb) :
    R.problem.Pred :=
  ⟨nb, h.obs, h.aux⟩

end Runtime
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

end

/-!
## Virtual gate compilation theorem: specification (§CH)

*Assume* a set of shared letters, as supplied by the masking theorem.
Each model letter follows a small calibrated Hamiltonian error by a
nominal action. We can use those letters to implement virtual gates.
In particular:

* The same easy layout works with every suitable letter set.
* We get processor frames and virtual units.
* Ideal gates have specific sensor behavior on measurements available to
  the observation-decoding theorem.
* We have prediction guarantees at terminal budgets.
* We have an analytic implementation guarantee (`Sound`), stable under
  letter-step errors. It is phrased with abstract trace relations for use
  with physical passages.

All at fixed sufficiently good choices in the hierarchy; no dependence
of early exponents on late ones is needed.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter NC

/-- Single layout works for all applications. -/
structure Works (D : Dim) (k : Knobs) (c : Compiler D.d) : Prop where
  easy : c.Easy k
  runtime {ι : Type} (C : Ctx ι) (M : Cal.Model D C.l) (t : CG.Letters D C.l) :
    M.Accurate C k → t.Good C k M →
    ∃ R : Runtime D k C M, R.OK c (t.map M (k.eta ∘ C.n)) ∧ R.Pred

def Contract : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy, ∃ c, Works D k c

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-!
## Traces through offset tests

An input **test** x is a local map into phase space in ordinary units.
On this test we wish to realize an output y, also in ordinary units,
while composing the given trace relations. This ability (`Can`) includes
a precision specification and a word to be run.

Here are combinators to assemble such certificates for larger and larger
words: from letter to block to sandwich to virtual gate. The generality of
the test is important: it can zoom or skew coordinates (we need to work
with different offset scales at different stages), while also allowing
precomposition by previous stages for ease of propagation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter

variable {ι E : Type} {l : Filter ι} {S : Set E}
  {r : ι → Trace E} {a b a' b' c : ι → ℕ} {d : ℕ}
  {κ : Type} {u : Filter κ} {p : κ → ι}

/-- Use a trace starting later. -/
def Trace.shift (r : Trace E) (n : ℕ) : Trace E where
  rel i j := r.rel (n + i) (n + j)
  refl _ := r.refl _
  trans := r.trans

variable [NormedAddCommGroup E]

namespace twin

variable {X Y Z : ι → E → E}

theorem refl : twin l S r a a X X :=
  Eventually.of_forall fun _ => Trace.refl ..

theorem trans (h : twin l S r a b X Y) (h' : twin l S r b c Y Z) :
    twin l S r a c X Z :=
  (Eventually.and h h').mono fun _ e => Trace.trans _ e.1 e.2

theorem indices (h : twin l S r a b X Y) (ea : a =ᶠ[l] a') (eb : b =ᶠ[l] b') :
    twin l S r a' b' X Y := by
  filter_upwards [h, ADom.tendsto_local_fst.eventually ea, ADom.tendsto_local_fst.eventually eb]
    with z hz ea eb
  rwa [← ea, ← eb]

theorem congr {X' Y'} (h : twin l S r a b X Y)
    (e : ∀ᶠ z in (ADom.local l S).filter,
      X z.1 z.2 = X' z.1 z.2 ∧ Y z.1 z.2 = Y' z.1 z.2) :
    twin l S r a b X' Y' := by
  have p := ADom.tendsto_local_map (S := S ×ˢ S) (T := S) (g := Prod.fst) (l := l)
    tendsto_id (fun _ _ => continuous_fst.continuousAt) (fun _ hx => hx.1)
  have q := ADom.tendsto_local_map (S := S ×ˢ S) (T := S) (g := Prod.snd) (l := l)
    tendsto_id (fun _ _ => continuous_snd.continuousAt) (fun _ hx => hx.2)
  filter_upwards [h, p.eventually e, q.eventually e] with z hz ep eq
  simp only [Prod.map_fst, id_eq, Prod.map_snd] at ep eq
  rwa [← ep.1, ← ep.2, ← eq.1, ← eq.2]

theorem reindex (h : twin l S r a b X Y) (hp : Tendsto p u l) :
    twin u S (r ∘ p) (a ∘ p) (b ∘ p) (X ∘ p) (Y ∘ p) :=
  (ADom.tendsto_local_reindex hp).eventually h

theorem pre [NormedSpace ℝ E] [CompleteSpace E] (h : twin l S r a b X Y)
    {z : LGEnd l S} (hz : z.Rep Z) :
    twin l S r a b (fun i => X i ∘ Z i) (fun i => Y i ∘ Z i) := by
  have hp := (hz.comp (LMap.fst_rep (T := S))).pair (hz.comp LMap.snd_rep)
  exact (hp.into_iff.mp (LMap.into _)).eventually h

end twin

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Assumed model of a letter step. -/
structure Steps (l : Filter ι) (S : Set E) (d : ℕ) where
  model : Letter d → LGEnd l S
  err : ι → ℝ

namespace Steps

variable {M : Steps l S d}
  {x y : LGEnd l S} {w w' : ι → List (Letter d)}

def reindex (M : Steps l S d) (h : Tendsto p u l) : Steps u S d where
  model i := (M.model i).reidx h
  err := M.err ∘ p

/-- The trace relations hold for every step. -/
def Allows (M : Steps l S d) (r : ι → Trace E) (w : ι → List (Letter d)) : Prop :=
  steps M.model M.err r w

theorem Allows.reindex (hw : M.Allows r w) (h : Tendsto p u l) :
    (M.reindex h).Allows (r ∘ p) (w ∘ p) := by
  intro _ _ _ k j a hj
  obtain ⟨y, near, t⟩ := hw (h.comp k) j a hj
  have eq : ((M.reindex h).model a).reidx k = (M.model a).reidx (h.comp k) :=
    (((M.model a).rep_ok.reidx h).reidx k).eq' ((M.model a).rep_ok.reidx (h.comp k))
  refine ⟨y, ?_, t⟩
  rw [eq]; exact near

private lemma onPrefix {A : Type} {xs ys : List A} {i : ℕ} {x : A}
    (h : xs <+: ys) (e : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp e
  rwa [List.getElem?_append_left hi]

theorem Allows.prefix (hw : M.Allows r w) (h : ∀ᶠ i in l, w' i <+: w i) :
    M.Allows r w' := by
  intro _ _ _ k j a hj
  apply hw k
  filter_upwards [hj, k.eventually h] with i hi e
  exact onPrefix e hi

theorem Allows.segment (hw : M.Allows r w) (n : ι → ℕ)
    (h : ∀ᶠ i in l, ∃ u, u.length = n i ∧ u ++ w' i <+: w i) :
    M.Allows (fun i => (r i).shift (n i)) w' := by
  intro _ _ p k j a hj
  apply hw k (fun i => n (p i) + j i)
  filter_upwards [hj, k.eventually h] with i hi h
  obtain ⟨u, e, t⟩ := h
  apply onPrefix t
  rw [← e, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, hi]

/-- Run a word on an input test with given output target and tolerance. -/
def Can (M : Steps l S d) (w : ι → List (Letter d)) (x y : LGEnd l S) (ε : ι → ℝ) : Prop :=
  ∀ r : ι → Trace E, M.Allows r w →
    ∃ z : LGEnd l S, z.Near ε y ∧ twin l S r 0 (fun i => (w i).length) x.rep z.rep

namespace Can
variable {ε δ : ι → ℝ}

theorem nil : M.Can (fun _ => []) x x ε :=
  fun _ _ => ⟨x, LMap.Near.refl _ _, twin.refl⟩

theorem replace {z} (h : M.Can w x y ε) (e : y.Near ε z) : M.Can w x z ε :=
  fun r hr =>
    let ⟨_, n, t⟩ := h r hr
    ⟨_, n.trans e, t⟩

theorem mono (h : M.Can w x y ε) (e : ε =O[l] δ) : M.Can w x y δ :=
  fun r hr =>
    let ⟨_, n, t⟩ := h r hr
    ⟨_, n.mono e, t⟩

theorem congr (h : M.Can w x y ε) (e : w =ᶠ[l] w') : M.Can w' x y ε := by
  intro r hr
  obtain ⟨z, n, t⟩ := h r (hr.prefix (e.mono fun _ h => h ▸ by simp))
  exact ⟨z, n, t.indices EventuallyEq.rfl (e.mono fun _ => congrArg _)⟩

theorem pre (h : M.Can w x y ε) (f : LGEnd l S) : M.Can w (x * f) (y * f) ε := by
  intro r hr
  obtain ⟨z, n, t⟩ := h r hr
  refine ⟨z * f, n.mul (LMap.Near.refl _ _), (t.pre f.rep_ok).congr ?_⟩
  exact ((x.rep_ok.mul f.rep_ok).eventually (x * f).rep_ok).and
    ((z.rep_ok.mul f.rep_ok).eventually (z * f).rep_ok)

/-- Compose. The continuation must allow for the first run's output error. -/
theorem append {z} (h : M.Can w x y ε) (k : ∀ y', y'.Near ε y → M.Can w' y' z δ) :
    M.Can (fun i => w i ++ w' i) x z δ := by
  intro r hr
  let n i := (w i).length
  obtain ⟨u, near, t⟩ := h r (hr.prefix (.of_forall fun _ => List.prefix_append ..))
  obtain ⟨v, near', t'⟩ := k u near _ (hr.segment n (.of_forall fun i =>
    ⟨w i, rfl, by simp⟩))
  change twin l S r n (fun i => n i + (w' i).length) _ _ at t'
  exact ⟨v, near', (t.trans t').indices EventuallyEq.rfl (.of_forall fun _ =>
    (List.length_append ..).symm)⟩

theorem single (M : Steps l S d) (a : Letter d) :
    M.Can (fun _ => [a]) 1 (M.model a) M.err := by
  intro r hr
  obtain ⟨y, near, t⟩ := hr (p := id) tendsto_id (fun _ => 0) a (.of_forall fun _ => rfl)
  have e : (M.model a).reidx tendsto_id = M.model a :=
    ((M.model a).rep_ok.reidx tendsto_id).eq' (M.model a).rep_ok
  rw [e] at near
  exact ⟨y, near, t.congr ((LMap.one_rep.eventually
    (1 : LGEnd l S).rep_ok).mono fun _ h => ⟨h, rfl⟩)⟩

theorem map_append (h : M.Can w 1 x ε) (k : M.Can w' 1 y ε) :
    M.Can (fun i => w i ++ w' i) 1 (y * x) ε := by
  refine h.append fun x' e => ?_
  have k' := k.pre x'
  rw [one_mul] at k'
  exact k'.replace ((LMap.Near.refl _ y).mul e)

theorem fixed (M : Steps l S d) (v : List (Letter d)) :
    M.Can (fun _ => v) 1 (v.reverse.map M.model).prod M.err := by
  induction v with
  | nil => exact nil
  | cons a v ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    exact (single M a).map_append ih

end Can

/-- Composition when the intermediate point is described in a frame b. -/
theorem Can.connect {ε δ : ι → ℝ} {b : (LGEnd l S)ˣ} {z}
    (h : M.Can w x (b.val * y) ε)
    (k : ∀ y', y'.Near ε y → M.Can w' (b.val * y') z δ) :
    M.Can (fun i => w i ++ w' i) x z δ := by
  refine h.append fun u e => ?_
  have n := (LMap.Near.refl ε b⁻¹.val).mul e
  rw [Units.inv_mul_cancel_left] at n
  simpa only [Units.mul_inv_cancel_left] using k _ n

end Steps

/-! ### Splitting into finitely many cases -/

theorem Steps.Can.of_parts {α : Type} [Finite α] (σ : ι → α)
    {M : Steps l S d} {x y : LGEnd l S} {w ε}
    (h : ∀ i, (M.reindex (tendsto_part σ i)).Can w
      (x.reidx (tendsto_part σ i)) (y.reidx (tendsto_part σ i)) ε) :
    M.Can w x y ε := by
  intro r hr
  choose z n t using fun i => h i r (hr.reindex (tendsto_part σ i))
  obtain ⟨f, hf⟩ := LMap.glue_parts σ z
  refine ⟨f, LMap.Near.of_parts σ fun i => by rw [hf i]; exact n i, ?_⟩
  refine local_of_parts σ fun i => ?_
  change twin (part l σ i) S r 0 (fun i => (w i).length) x.rep f.rep
  have ex := x.rep_ok.reidx (tendsto_part σ i)
  have ef := f.rep_ok.reidx (tendsto_part σ i)
  rw [hf i] at ef
  exact (t i).congr (ex.rep_eq.and ef.rep_eq)

open scoped FastCore

omit [CompleteSpace E] in
private theorem aest_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : ι → E → F} {x r w} (h : AEst l x r X w) (e : X =ᶠ[l] Y) :
    AEst l x r Y w := by
  obtain ⟨hp, d, hd, C, hC, hb⟩ := h
  refine ⟨hp, d, hd, C, hC, ?_⟩
  filter_upwards [hb, e] with i hi he
  rwa [← he]

theorem realizes.of_parts {α : Type} [Finite α] (σ : ι → α)
    {m : ι → CJ.Model d E} {H ε g r len enter exit}
    (h : ∀ i, realizes (part l σ i) S m H ε g r len enter exit) :
    realizes l S m H ε g r len enter exit := by
  choose F hF ha t using h
  choose f hf using hF
  obtain ⟨z, hz⟩ := LMap.glue_parts σ f
  refine ⟨fun j => F (σ j) j, ⟨z, ?_⟩, fun x hx => aest_of_parts σ fun i => ?_, local_of_parts σ ?_⟩
  · refine AGerm.rep_of_parts σ fun i => ?_
    have hi := hf i
    rw [← hz i] at hi
    exact hi.congr ((ADom.tendsto_local_fst.eventually part_eq).mono fun y e => by rw [← e])
  · exact aest_congr (ha i x hx) (part_eq.mono fun j e => by rw [← e])
  · intro i
    filter_upwards [t i, ADom.tendsto_local_fst.eventually part_eq] with y hy e
    rwa [e]

/-! ### A chain of blocks -/

namespace Chain

open LMap
open scoped Topology

variable {n : ι → ℕ}

abbrev Tape (l : Filter ι) (S : Set E) (n : ι → ℕ) :=
  LGEnd (widenFin l (fun i => n i + 1)) S

abbrev first (n) (x : Tape l S n) := x.pick (fun _ => 0)
abbrev last (n) (x : Tape l S n) := x.pick (fun _ => Fin.last _)
abbrev before (n) (x : Tape l S n) : LGEnd (widenFin l n) S := x.cols (fun _ => Fin.castSucc)
abbrev after (n) (x : Tape l S n) : LGEnd (widenFin l n) S := x.cols (fun _ => Fin.succ)

/-- Read in chronological order. -/
private theorem product {f : LGEnd (widenFin l n) S} {ε} (hf : Short n ε f) :
    ∃ t : Tape l S n,
      first n t = 1 ∧ after n t = f * before n t ∧
      Near (fun i => n i * ε i) (last n t) 1 := by
  let g : LGEnd (widenFin l n) S := f.cols (fun _ => Fin.rev)
  have hg : Short n ε g := hf.cols _ (.of_forall fun _ => le_rfl)
  let p := tape n g
  let t : Tape l S n := p.cols (fun _ => Fin.rev)
  have ht : t.Rep (fun z => p.rep ⟨z.1, z.2.rev⟩) := p.rep_ok.cols _
  refine ⟨t, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hg.taped.isTape.last
    exact (ht.pick _).eq (p.rep_ok.pick _) (.of_forall fun _ => by rw [Fin.rev_zero])
  · apply (ht.cols _).eq (f.rep_ok.mul (ht.cols _))
    apply ADom.eventually_local_widen.mpr
    filter_upwards [hg.taped.isTape.runs (f.rep_ok.cols _) p.rep_ok] with z hz j
    rw [Fin.rev_succ, Fin.rev_castSucc, hz.2, Fin.rev_rev]
    rfl
  · have e : last n t = vprod n g :=
      (ht.pick _).eq (p.rep_ok.pick _) (.of_forall fun _ => by rw [Fin.rev_last])
    rw [e]; exact hg.near_vprod_one

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem stitch {z : (Σ i : ι, Fin (n i + 1)) → E → E} {k : ℕ}
    (h : twin (widenFin l n) S (fun j => (r j.1).shift (j.2.val * k))
      0 (fun _ => k)
      (fun j => z ⟨j.1, j.2.castSucc⟩) (fun j => z ⟨j.1, j.2.succ⟩)) :
    twin l S r 0 (fun i => n i * k)
      (fun i => z ⟨i, 0⟩) (fun i => z ⟨i, Fin.last _⟩) := by
  filter_upwards [ADom.eventually_local_widen.mp h] with x hx
  let F (j : Fin (n x.1 + 1)) := (z ⟨x.1, j⟩ x.2.1, z ⟨x.1, j⟩ x.2.2)
  suffices ∀ j : Fin (n x.1 + 1), (r x.1).rel 0 (j.val * k) (F 0) (F j) from this (Fin.last _)
  intro j
  induction j using Fin.induction with
  | zero => rw [Fin.val_zero, zero_mul]; exact Trace.refl ..
  | succ j ih =>
    rw [Fin.val_succ, Nat.succ_mul]
    exact Trace.trans _ ih (hx j)

/-- Iterate with charts at block boundaries. We assume that a nearby
test at an output boundary can be factored back through the chart with
cost δ; errors are accumulated only at that cost per block.
-/
theorem can
    {M : Steps l S d} (n : ι → ℕ) (k : ℕ) (x : Tape l S n)
    (blocks : (Σ i, Fin (n i)) → List (Letter d)) {w}
    (len : ∀ i, (w i).length = n i * k)
    (segments : ∀ j, (blocks j).length = k ∧
      ∃ u, u.length = j.2.val * k ∧ u ++ blocks j <+: w j.1)
    {ε} (step : (M.reindex tendsto_widen_fst).Can blocks (before n x) (after n x) ε)
    {δ : ι → ℝ}
    (factor : ∀ y, Near ε y (after n x) →
      ∃ f, Near (δ ∘ Sigma.fst) f 1 ∧ y = after n x * f)
    (small : Tendsto (fun i => n i * δ i) l (𝓝 0)) :
    M.Can w (first n x) (last n x) (fun i => n i * δ i) := by
  intro r hr
  let offset (j : Σ i, Fin (n i)) := j.2.val * k
  obtain ⟨y, hy, rel⟩ := step _ ((hr.reindex tendsto_widen_fst).segment offset
    (.of_forall fun j => (segments j).2))
  -- Pull each witnessed error back through the output chart; then accumulate
  -- by short product. At boundary j the actual test will be xⱼ ∘ tⱼ.
  obtain ⟨f, hf, ey⟩ := factor _ hy
  obtain ⟨t, h0, ht, hn⟩ := product (show Short n δ f from ⟨hf, small⟩)
  refine ⟨last n x * last n t, ?_, ?_⟩
  · simpa only [mul_one] using (Near.refl _ (last n x)).mul hn
  have eq : after n x * after n t = y * before n t := by rw [ht, ey, mul_assoc]
  let z j := x.rep j ∘ t.rep j
  have end0 : (first n x).Rep (fun i => z ⟨i, 0⟩) := by
    have q : (first n x * first n t).Rep (fun i => z ⟨i, 0⟩) :=
      (x.rep_ok.pick _).mul (t.rep_ok.pick _)
    rwa [h0, mul_one] at q
  have end1 : (last n x * last n t).Rep (fun i => z ⟨i, Fin.last _⟩) :=
    (x.rep_ok.pick _).mul (t.rep_ok.pick _)
  refine ((stitch (z := z) (k := k) ?_).indices EventuallyEq.rfl
    (.of_forall fun i => (len i).symm)).congr
      ((end0.eventually (rep_ok _)).and (end1.eventually (rep_ok _)))
  have z0 : (before n x * before n t).Rep (fun j => z ⟨j.1, j.2.castSucc⟩) :=
    (x.rep_ok.cols _).mul (t.rep_ok.cols _)
  have z1 : (after n x * after n t).Rep (fun j => z ⟨j.1, j.2.succ⟩) :=
    (x.rep_ok.cols _).mul (t.rep_ok.cols _)
  rw [eq] at z1
  exact ((rel.indices EventuallyEq.rfl (.of_forall fun j => (segments j).1)).pre
    (before n t).rep_ok).congr ((((before n x).rep_ok.mul (before n t).rep_ok).eventually z0).and
      ((y.rep_ok.mul (before n t).rep_ok).eventually z1))

end Chain
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
