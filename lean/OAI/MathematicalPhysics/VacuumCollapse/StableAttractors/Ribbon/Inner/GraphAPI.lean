module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverBallAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Taking the ribbon fixed point

The public results here feed the main external statements,
and this file also implements Solver.Patch.

Using invariance of a ball of trial states for one step of
the iteration, take a fixed point in plot estimates. Our public notion of
solution `Graph` doesn't mention auxiliary variables or the full ball
norm: in terms of estimates, it asks only for control of errors w.r.t. a sequence of
approximations, in a simpler and more forgiving norm (`Bounds`).
Nevertheless each realization can be lifted to a full fixed point
(`graph_FP`, errors smaller than any power in the ball norm). This
lift keeps even the *exact* fields (rather than just their classes),
so equation estimates for the latter notion will apply directly to
the former.

* `Co`, `Probe`: the different components of estimates `Bounds`
  and `Close`, so we can prove the contraction estimate simultaneously
  on all components; `forget` and `replace_fields` compare the norms.
* Angular cleanliness; patching of representatives.
* Closure properties needed of the plot hypotheses (particularly
  geometry). Restriction to slices; adding a parameter; dependence
  only on germs.
* `contract`: a path through trial states converts invariance of
  the ball (including improvement over its radius) into contraction,
  using the squarefree parameter estimates.
* `Tracks` the iteration to a given order; saturation supplies limits,
  also a uniform selector.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.GraphAPI

set_option autoImplicit false

open scoped Accelerate FastAdditive

open ER Filter Topology Test

open scoped Dominance Sat.Tactic

/-! ## The two systems of estimates

"Coordinates" (`Co` on fields, `Probe` on states) are linear observables, one
for each estimate. They are functions on the tube with or without angle; see
the two `slot` tables for what each coordinate actually reads. To each is
attached a radius (`rad`).
`Co.rad` accepts a loss allowance: in the ball norm `Close` this is `Co.loss`;
in the output norm `Bounds` it is relaxed to `10^30`.
-/

/-- Coordinates fall into three families (caps, decay and domain). -/
inductive Sector
  | wave | edge | slow

namespace Sector

structure Input where
  Y : Type
  I : Type
  [group : NormedAddCommGroup Y]
  [space : NormedSpace ℝ Y]
  [axes : Axes Y I]
  [finite : Fintype I]

def dom : Sector → Input
  | .wave => .mk (X 4 × ℝ) (Fin 4 ⊕ Unit)
  | .edge | .slow => .mk (X 4) (Fin 4)

abbrev Y (d : Sector) := d.dom.Y
abbrev I (d : Sector) := d.dom.I

def pt (x : X 4) (ψ : ℝ) : (d : Sector) → d.Y
  | .wave => (x, ψ)
  | .edge | .slow => x

def cap (s : Span) (R : ℝ) (x : X 4) : (d : Sector) → d.I → ℝ
  | .wave => ang (s.core R)
  | .edge => s.edge R x
  | .slow => s.slow R x

def decay (s : Span) (x : X 4) (j : ℕ) : Sector → ℝ
  | .wave => (s.rc x * s.rh x)^j
  | .edge | .slow => s.rc x ^ j

end Sector

attribute [local instance] Sector.Input.group Sector.Input.space Sector.Input.axes
  Sector.Input.finite

/-- An observable of vector data: read one coordinate. -/
structure Slot (Data : Type) where
  sect : Sector
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  get : Data → sect.Y → E

attribute [local instance] Slot.group Slot.space

/-- Field coordinates. -/
inductive Co
  | wave | defect | nn | edge (i : IdS) | accel
  deriving Fintype

namespace Co

def slot : Co → Slot Fields
  | .wave => .mk .wave (Ten ℝ) Fields.h
  | .defect => .mk .wave (X 4) fun F y => Ribbon.defect (F.h y)
  | .nn => .mk .wave ℝ fun F y => F.h y s(3, 3)
  | .edge i => .mk .edge ℝ fun F x => F.p x i
  | .accel => .mk .slow (Ten ℝ) Fields.η

def loss : Co → ℝ
  | .wave => 10^10
  | .defect => 10^11
  | .nn => 10^12
  | .edge _ | .accel => 10^16

def rad {ι : Type} (T : Test ι) [Cur] (l : ℝ) (x : X 4) : Co → ℝ
  | .wave => carrier T 1.5 l x
  | .defect => carrier T 2.5 l x
  | .nn => carrier T 3.5 l x
  | .edge i => Inner.edge T 1.6 l x / T.s.W T.R x ^ band i
  | .accel => Inner.edge T 1.6 l x

lemma diff (c : Co) (F G : Fields) (y) :
    c.slot.get (F - G) y = c.slot.get F y - c.slot.get G y := by
  cases c <;> try rfl
  exact defect_linear.map_sub (F.h y) (G.h y)

end Co

/-- Iteration coordinates. -/
inductive Probe
  | fld (c : Co) | tt | tension | rhs (i : Fin 3)
  deriving Fintype

namespace Probe

def slot : Probe → Slot State
  | .fld c => { c.slot with get := fun q => c.slot.get q.toFields }
  | .tt => .mk .wave ℂ fun q y => Ribbon.tt (q.h y)
  | .tension => .mk .wave (X 4) State.c
  | .rhs i => .mk .edge (Ten ℝ) fun q x => cut i (q.y x)

def rad {ι : Type} (T : Test ι) [Cur] (x : X 4) : Probe → ℝ
  | .fld c => c.rad T c.loss x
  | .tt => carrier T 2.5 (10^22) x
  | .tension => carrier T 1.5 (10^11) x
  | .rhs i => yRadius T i x

end Probe

/-! ### Coordinate characterization -/

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {Q F G : ℋ (P → Fields)} {q r w : ℋ (P → State)} {z u : ℋ ℝ}

lemma read (h : T.Bounds p Q z) (c : Co) (x : ℋ (X 4)) (hx : T.In x)
    (ψ : ℋ ℝ) (j : ℕ) :
    T.J p (fun v => c.slot.get (Q v)) (c.slot.sect.pt x ψ) (x 3) (c.slot.sect.cap T.s T.R x)
      (z * c.rad T (10^30) x * c.slot.sect.decay T.s x j) := by
  cases c
  · exact h.h x hx ψ j
  · exact h.defect_h x hx ψ j
  · exact h.nn_h x hx ψ j
  · rename_i i
    simp only [Co.rad, ← mul_div_assoc]
    exact h.p i x hx j
  · exact h.η x hx j

lemma bound (h : ∀ (c : Co) (x : ℋ (X 4)), T.In x → ∀ (ψ : ℋ ℝ) (j : ℕ),
    T.J p (fun v => c.slot.get (Q v)) (c.slot.sect.pt x ψ) (x 3) (c.slot.sect.cap T.s T.R x)
      (z * c.rad T (10^30) x * c.slot.sect.decay T.s x j)) :
    T.Bounds p Q z where
  h := h .wave
  defect_h := h .defect
  nn_h := h .nn
  p i x hx j := by
    simp only [mul_div_assoc]
    exact h (.edge i) x hx 0 j
  η x hx j := h .accel x hx 0 j

lemma close_iff : Close T p q r z ↔
    ∀ (c : Probe) (x : ℋ (X 4)), T.In x → ∀ (ψ : ℋ ℝ) (j : ℕ),
      T.J p (fun v y => c.slot.get (q v) y - c.slot.get (r v) y)
        (c.slot.sect.pt x ψ) (x 3) (c.slot.sect.cap T.s T.R x)
        (z * c.rad T x * c.slot.sect.decay T.s x j) := by
  constructor
  · intro h c x hx ψ j
    cases c with
    | fld c =>
      cases c
      · exact h.h x hx ψ j
      · exact h.defect x hx ψ j
      · exact h.nn x hx ψ j
      · rename_i i
        simp only [Probe.rad, Co.rad, ← mul_div_assoc]
        exact h.p i x hx j
      · exact h.η x hx j
    | tt => exact h.tt x hx ψ j
    | tension => exact h.c x hx ψ j
    | rhs i => exact h.y i x hx j
  · intro h
    exact {
      h := h (.fld .wave)
      tt := h .tt
      defect := h (.fld .defect)
      nn := h (.fld .nn)
      p i x hx j := by
        simp only [mul_div_assoc]
        exact h (.fld (.edge i)) x hx 0 j
      η x hx j := h (.fld .accel) x hx 0 j
      c := h .tension
      y i x hx j := h (.rhs i) x hx 0 j }

/-! ### Simple manipulations -/

public lemma weaken {z' : ℋ ℝ} (h : T.Bounds p Q z) (le : T.K.g.Dom z z') : T.Bounds p Q z' :=
  bound fun c x hx ψ j => (read h c x hx ψ j).mono ((le.mul .refl).mul .refl)

public lemma perturb (h : T.Bounds p Q z) (h' : T.Bounds p (fun v => Q v - F v) z) :
    T.Bounds p F z := by
  refine bound fun c x hx ψ j => ((read h c x hx ψ j).sub (read h' c x hx ψ j)).congr ?_
  exact .all (Eventually.of_forall fun _ => by simp only [Co.diff, sub_sub_cancel])

public lemma bounds_self (T : Test ι) (p : ℋ P) (Q : ℋ (P → Fields)) (z : ℋ ℝ) :
    T.Bounds p (fun v => Q v - Q v) z := by
  refine bound fun c x hx ψ j => ?_
  simp only [J, Co.diff, sub_self]
  exact Gauge.Sym.zero

lemma tight (h : Close T p q r z) (le : T.K.g.Dom z u) : Close T p q r u :=
  close_iff.mpr fun c x hx ψ j =>
    (close_iff.mp h c x hx ψ j).mono ((le.mul .refl).mul .refl)

lemma same : Close T p q q z := by
  apply close_iff.mpr
  intros
  simp only [sub_self]
  exact Gauge.Sym.zero

lemma rev (h : Close T p q r z) : Close T p r q z :=
  close_iff.mpr fun c x hx ψ j => (close_iff.mp h c x hx ψ j).neg.congr
    (.all (Eventually.of_forall fun _ => (neg_sub ..).symm))

lemma via (h : Close T p q r z) (h' : Close T p r w z) : Close T p q w z :=
  close_iff.mpr fun c x hx ψ j =>
    ((close_iff.mp h c x hx ψ j).add (close_iff.mp h' c x hx ψ j)).congr
      (.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

/-! ### Passing between the two radii scales -/

lemma charge {a b : ℝ} (c : Co) (x : ℋ (X 4)) (h : T.K.g.Dom (z*T.R^a) (u*T.R^b)) :
    T.K.g.Dom (z * c.rad T a x) (u * c.rad T b x) := by
  cases c <;> simp only [Co.rad, carrier, edge] <;> dominance only [h]

lemma loss_bounded (c : Co) : 0 ≤ c.loss ∧ c.loss ≤ 10^30 := by
  cases c <;> norm_num [Co.loss]

/-- Bound field differences from the iteration norm. -/
lemma forget (h : Close T p q r z) (v : T.Valid) :
    T.Bounds p (fun a => (q a).toFields - (r a).toFields) z :=
  bound fun c x hx ψ j => by
    simp only [J, Co.diff]
    apply (close_iff.mp h (.fld c) x hx ψ j).mono
    refine (charge c x ?_).mul .refl
    dominance only [v.sep, loss_bounded c]

/-! ### Geometric decay -/

/-- The geometric error schedule can absorb any moderate factor, by taking more steps. -/
lemma err_pay (v : T.Valid) (hz : T.K.Modt z) (n : ℕ) :
    ∃ m, T.K.g.Dom (T.s.err m * z) (T.s.err n) := by
  have base : ¬ T.K.Lo 0 (T.s.R0 ^ (-0.01 : ℝ)) := by dominance only [v.sep]
  obtain ⟨a, ha, bound⟩ := Scale.not_lo_iff.mp base
  obtain ⟨b, hb⟩ := hz
  obtain ⟨m, hm⟩ := Archimedean.arch b (neg_pos.mpr ha)
  rw [nsmul_eq_mul] at hm
  have w := ((bound.pow m).mul hb).mono (show _ ≤ 0 by linarith only [hm])
  refine ⟨n+m, ?_⟩
  simp only [Span.err, pow_add]
  dominance only [w]

lemma err_deep (v : T.Valid) (n : ℕ) :
    ∃ m, T.K.g.Dom (T.s.err m) (T.K.val ^ (-(n : ℤ))) := by
  obtain ⟨m, h⟩ := err_pay v (z := T.K.val ^ n) (by dominance) 0
  refine ⟨m, ?_⟩
  simp only [Span.err, pow_zero] at h ⊢
  dominance only [h]

lemma graph_diff_err (h : T.Graph p g b Q) (h' : T.Graph p g b F) (n : ℕ) :
    T.Bounds p (fun a => Q a - F a) (T.s.err n) := by
  refine bound fun c x hx ψ j =>
    ((read (h.close n) c x hx ψ j).sub (read (h'.close n) c x hx ψ j)).congr ?_
  exact .all (Eventually.of_forall fun _ => by simp only [Co.diff, sub_sub_sub_cancel_right])

/-- Uniqueness in powers. -/
public lemma graph_unique (h : T.Graph p g b Q) (h' : T.Graph p g b F) (v : T.Valid)
    (n : ℕ) : T.Bounds p (fun a => Q a - F a) (T.K.val ^ (-(n : ℤ))) := by
  obtain ⟨m, hm⟩ := err_deep v n
  exact weaken (graph_diff_err h h' m) hm

/-- Replacing fields while preserving auxiliary data. Radius comparison in
the other direction: all losses fit in two powers of ℓ⁻¹. -/
lemma replace_fields (v : T.Valid)
    (h : ∀ m, T.Bounds p (fun a => Q a - (q a).toFields) (T.s.err m)) (n : ℕ) :
    Close T p (fun a => { q a with toFields := Q a }) q (T.s.err n) := by
  obtain ⟨m, hm⟩ := err_pay v (z := T.s.ℓ⁻¹ ^ 2) (by dominance only [v.sep]) n
  apply close_iff.mpr
  intro c x hx ψ j
  cases c with
  | tension => exact close_iff.mp (same (q := q)) .tension x hx ψ j
  | rhs i => exact close_iff.mp (same (q := q)) (.rhs i) x hx ψ j
  | fld c =>
    have a := read (h m) c x hx ψ j
    simp only [J, Co.diff] at a
    apply a.mono
    apply Gauge.Dom.mul _ .refl
    exact charge c x (by dominance only [hm, v.sep, loss_bounded c])
  | tt =>
    have a := ((h m).h x hx ψ j).clm (asCLM tt)
    have hh (F G : Fields) (y) : (F-G).h y = F.h y - G.h y := rfl
    simp only [tt_asCLM, hh, tt_linear.map_sub] at a
    apply a.mono
    apply Gauge.Dom.mul _ .refl
    simp only [Probe.rad, carrier, hRad]
    dominance! only [v.sep, hm]

/-! ### Base iteration -/

abbrev seq (T : Test ι) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming)) (n : ℕ) :
    ℋ (P → State) :=
  fun a => iterate T.s (g a) (b a) n

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] in
lemma seq_succ (n : ℕ) :
    @seq P ι T g b (n+1) = @nextState P ι T g b (seq T g b n) := by
  funext i a
  exact Function.iterate_succ_apply' ..

section
variable [Fintype ι]

lemma trial_seq (k : Kit T p g b) (n : ℕ) : Trial T p g b (seq T g b n) := by
  induction n with
  | zero => exact ⟨center_clean k, same (q := center T g b)⟩
  | succ n ih =>
    rw [seq_succ]
    obtain ⟨clean, close⟩ := one_step k ih
    exact ⟨clean, tight close (by dominance only [k.valid.sep])⟩

public lemma bounds_trial (k : Kit T p g b) (h : Trial T p g b q) :
    T.Bounds p (fun v => (q v).toFields) :=
  perturb (center_bounds k) (forget (rev h.close) k.valid)

public lemma bounds_approx (v : T.Valid) (hg : T.Geometry p g) (hb : T.IncomingOK p b)
    (n : ℕ) : T.Bounds p (fun a => approx n T.s (g a) (b a)) := by
  have k : Kit T p g b := ⟨v, hg, hb⟩
  simp only [approx_eq]
  exact bounds_trial k (trial_seq k n)

end

/-! ### Exact angular mean-zero

We interpolate/patch by affine combination then subtract off the mean.
This gives exact cleanliness globally; it does not affect the symbols
being estimated since on their domains there is angular integrability,
even in a neighborhood.
-/

open Cyc (Tone)

variable {x : ℋ (X 4)}

lemma trial_tone (h : Trial T p g b q) (hx : T.In x) :
    Ev (∀ᶠ z in 𝓝 (p, x), Tone (q z.1).h z.2 ∧ Tone (q z.1).c z.2) := by
  have a := tone_near_of_h h.close.h (fun v x => initial_continuous _ _ _ x)
    (h.clean.mono fun k v => (k v).mean) hx
  have c := tone_near_of_h h.close.c (fun _ _ => continuous_const)
    (h.clean.mono fun k v => (k v).c_mean) hx
  evt [a, c]
  exact a.and c

lemma graph_tone (h : T.Graph p g b Q) (hx : T.In x) :
    Ev (∀ᶠ z in 𝓝 (p, x), Tone (Q z.1).h z.2) :=
  tone_near_of_h (f := fun u => (Q u).h) (d := fun u => (approx 0 T.s (g u) (b u)).h)
    (h.close 0).h (fun _ x => by rw [approx_eq]; exact initial_continuous _ _ _ x) h.mean hx

def Sector.loc : (d : Sector) → d.Y → X 4
  | .wave => Prod.fst
  | .edge | .slow => id

lemma Sector.loc_tendsto (d : Sector) (x : X 4) (ψ : ℝ) :
    Tendsto d.loc (𝓝 (d.pt x ψ)) (𝓝 x) := by
  cases d
  · exact continuousAt_fst (p := (x, ψ))
  · exact tendsto_id (x := 𝓝 x)
  · exact tendsto_id (x := 𝓝 x)

def clean (F : Fields) : Fields := { F with h := Cyc.osc F.h }

lemma Co.clean_get (c : Co) (F : Fields) (y : c.slot.sect.Y)
    (h : Tone F.h (c.slot.sect.loc y)) : c.slot.get (clean F) y = c.slot.get F y := by
  cases c
  · exact h.osc_eq y.2
  · exact congrArg Ribbon.defect (h.osc_eq y.2)
  · exact congrFun (h.osc_eq y.2) s(3, 3)
  · rfl
  · rfl

/-! ### Patching -/

def scale (t : ℝ) (F : Fields) : Fields := ⟨t • F.h, t • F.p, t • F.η⟩

lemma Co.scale_get (c : Co) (t : ℝ) (F : Fields) (y) :
    c.slot.get (scale t F) y = t • c.slot.get F y := by
  cases c <;> try rfl
  exact defect_linear.map_smul t (F.h y)

lemma scale_one (F : Fields) : scale 1 F = F := by simp [scale]

variable {g' : ℋ (P → Tube)} {b' : ℋ (P → Incoming)}

/-- Subtract a controlled multiple of a difference of representatives (see
also Solver.Patch). The difference is negligible through all plot derivatives. -/
lemma patch_scaled (hQ : T.Graph p g b Q) (v : T.Valid)
    (hF : T.Graph p g' b' F) (hG : T.Graph p g' b' G)
    {a : ℋ (P → ℝ)}
    (ha : ∃ n : ℕ, ∀ t : ℋ ℝ, T.At t →
      T.K.g.Sym ⊤ a p (T.w t) (T.K.val ^ n) Mask.simple) :
    T.Graph p g b (fun u => clean (Q u - scale (a u) (F u - G u))) where
  per := by
    evt [hQ.per, hF.per, hG.per] with h i j
    intro u
    refine Cyc.Per.osc ?_
    change Cyc.Per ((Q u).h - a u • ((F u).h - (G u).h))
    intro x ψ; simp only [Pi.sub_apply, Pi.smul_apply, h u x, i u x, j u x]
  mean := .all (fun _ => Cyc.mean_osc _)
  close n := by
    obtain ⟨k, hk⟩ := ha
    -- Estimate difference to precision m, allowing multiplier to consume k powers.
    obtain ⟨m, hm⟩ := err_pay v (z := T.K.val ^ k) (by dominance) n
    refine bound fun c x hx ψ j => ?_
    have l := read (graph_diff_err hF hG m) c x hx ψ j
    apply ((read (hQ.close n) c x hx ψ j).sub
      (((hk _ hx.time).liftLeft.smul l).mono ?_)).congr
    · evt [graph_tone hQ hx, graph_tone hF hx, graph_tone hG hx] with one two three
      have ht : Tendsto (fun z => (z.1, c.slot.sect.loc z.2)) (𝓝 (p, c.slot.sect.pt x ψ)) (𝓝 (p, x)) :=
        continuousAt_fst.prodMk_nhds ((c.slot.sect.loc_tendsto x ψ).comp continuousAt_snd)
      filter_upwards [ht.eventually (one.and (two.and three))] with y hy
      rw [Co.diff, Co.clean_get, Co.diff, Co.scale_get, sub_right_comm, ← Co.diff]
      exact hy.1.sub ((hy.2.1.sub hy.2.2).smul _)
    · dominance only [hm]

public lemma graph_patch (hQ : T.Graph p g b Q) (v : T.Valid)
    (hF : T.Graph p g' b' F) (hG : T.Graph p g' b' G) :
    T.Graph p g b (fun u =>
      let w := Q u - (F u - G u)
      { w with h := Cyc.osc w.h }) := by
  simpa only [scale_one, clean] using patch_scaled hQ v hF hG (a := fun _ => 1)
    ⟨0, fun _ _ => by simp only [pow_zero]; exact Gauge.Sym.fixed _⟩

/-! ## Restricting the estimates

Hard work is one-step invariance (BallAPI), which assumes the whole kit:
geometry, incoming bounds, test validity. To use this with an extra parameter,
we'll want stability under pullback by projection. More generally pull back
by a `Slice`:

* Affine map of plot spaces mapping axes to axes or to zero, respecting
  squarefree masks and derivative costs.
* Allow shortening time prefix and relaxing caps/taper.

Also need a germ-local version for geometry. -/

section
open scoped EvRW
variable {P' κ : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [Axes P' κ]
  {S : Test κ} {p' : ℋ P'} {f : ℋ (P' → P)} {j : κ → Option ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y I]

/-- The slice's axis tag, extended to keep axes for spatial variables. -/
def tag (j : κ → Option ι) : κ ⊕ I → Option (ι ⊕ I) :=
  Sum.elim (fun i => (j i).map Sum.inl) (some ∘ Sum.inr)

lemma affine_axis {a : P' → P} (m : P' →L[ℝ] P) (t : P)
    (eq : ∀ u, a u = t + m u)
    (ax : ∀ i, m (axis P' i) = ((j i).map (axis P)).getD 0) :
    AxisMap (tag j) (fun z : P' × Y => (a z.1, z.2)) := by
  let l := m.prodMap (.id ℝ Y)
  have e : (fun z : P' × Y => (a z.1, z.2)) = (fun z => l z + (t, 0)) := by
    funext z
    change (a z.1, z.2) = (m z.1 + t, z.2 + 0)
    rw [eq, add_comm, add_zero]
  rw [e]
  refine (AxisMap.of_linear l ?_).add_const _
  rintro (i|i)
  · change (m (axis P' i), 0) = Option.elim ((j i).map Sum.inl) 0 _
    rw [ax]
    cases j i <;> rfl
  · change (m 0, _) = _
    rw [map_zero]
    rfl

lemma axis_tag (hs : T.Slice S f j) :
    Ev (AxisMap (tag j) (fun z : P' × Y => (f z.1, z.2))) :=
  hs.affine.mono fun ⟨m, eq, ax⟩ => affine_axis m _ eq ax

def leftTag : ι ⊕ I → Option ι := Sum.elim some (fun _ => none)

lemma tags (w : List (κ ⊕ I)) :
    (w.filterMap (tag j)).filterMap leftTag = (w.filterMap leftTag).filterMap j := by
  rw [List.filterMap_filterMap, List.filterMap_filterMap]
  apply congrArg (fun f => w.filterMap f)
  funext x
  cases x with
  | inr => rfl
  | inl i =>
    change ((j i).map Sum.inl).bind leftTag = j i
    cases j i <;> rfl

/-- Pullback of the basic symbol estimate at given cost. -/
lemma pull (hs : T.Slice S f j) (hp : Ev (f p' = p))
    {a : ℋ (P → Y → E)} {y : ℋ Y} {t : ℋ ℝ} {d d' : ℋ (I → ℝ)}
    (h : T.J p a y t d z) (ht : S.At t)
    (hc : ∀ i, T.K.g.Dom (d i) (d' i)) :
    S.J p' (fun v => a (f v)) y t d' z := by
  unfold J at *
  rw [← hs.scale]
  evrw [← hp] at h
  refine h.pullAxes (x := (p', y)) (A := fun z => (f z.1, z.2)) (tag j) (axis_tag hs) ?_ ?_
  · rintro (i|i) k
    · simp only [tag, Sum.elim_inl, Option.map_eq_some_iff]
      rintro ⟨l, e, rfl⟩
      exact hs.cost t ht _ _ e
    · rintro ⟨⟩; exact hc _
  · intro w hw _
    change ((w.filterMap (tag j)).filterMap leftTag).Nodup
    rw [tags]
    exact List.Nodup.filterMap (fun _ _ _ => hs.injective) hw

end

lemma inside (hs : T.Slice S f j) (hx : S.In x) : T.In x := by
  obtain ⟨hx, n, h⟩ := hx
  refine ⟨?_, n, ?_⟩
  · evrw [hs.span]; exact hx
  · evrw [hs.span]
    evt [h, hs.hi] with h l
    exact ⟨h.1, h.2.trans (by gcongr)⟩

section
variable (v : T.Valid) (v' : S.Valid) (hs : T.Slice S f j)

include hs in
lemma core_cap (i) : T.K.g.Dom (T.s.core T.R i) (S.s.core S.R i) := by
  evrw [hs.span]
  fin_cases i <;> first | exact hs.cap | exact .refl

include v v' hs

/-- As R increases, W increases, but at most proportionally. -/
lemma compare_W (x : ℋ (X 4)) :
    T.K.g.Dom (T.s.W T.R x) (S.s.W S.R x) ∧
    T.K.g.Dom (S.s.W S.R x * T.R) (T.s.W T.R x * S.R) := by
  evrw [← hs.span]
  unfold Span.W
  constructor <;> dominance! only [hs.cap, v.R_pos, v'.R_pos, v.B_pos, v.ℓ_pos]

omit v' in
lemma compare_cap {a d : ℋ ℝ} (ha : Ev (0 < a)) (hd : Ev (0 < d))
    (h : T.K.g.Dom a d) (x : ℋ (X 4)) (i) :
    T.K.g.Dom (T.s.cap T.R a x i) (S.s.cap S.R d x i) := by
  evrw [← hs.span]
  have transverse (k) :
      T.K.g.Dom (min T.s.ℓ⁻¹ (a / T.s.ti (x 3) k))
        (min T.s.ℓ⁻¹ (d / T.s.ti (x 3) k)) := by
    have pos : Ev (0 < T.s.ti (x 3) k) := .all (T.s.ti_pos _ _)
    dominance only [ha, hd, h, pos, v.ℓ_pos]
  fin_cases i
  · exact hs.cap
  · exact transverse 0
  · exact transverse 1
  · exact hs.cap

lemma slow_cap (x : ℋ (X 4)) (i) :
    T.K.g.Dom (T.s.slow T.R x i) (S.s.slow S.R x i) :=
  compare_cap v hs v.R_pos v'.R_pos hs.cap x i

lemma sector_cap (d : Sector) (x : ℋ (X 4)) (i) :
    T.K.g.Dom (d.cap T.s T.R x i) (d.cap S.s S.R x i) := by
  cases d
  · cases i with
    | inl i => exact core_cap hs i
    | inr => exact .refl
  · exact compare_cap v hs (v.W x).1 (v'.W x).1 (compare_W v v' hs x).1 x i
  · exact slow_cap v v' hs x i

lemma sector_rad (c : Co) (x : ℋ (X 4)) :
    S.K.g.Dom (c.rad T (10^30) x) (c.rad S (10^30) x) := by
  rw [← hs.scale]
  have rr : T.K.g.Dom (T.R^(10^30:ℝ)) (S.R^(10^30:ℝ)) := by
    dominance only [hs.cap, v.R_pos, v'.R_pos]
  have tap := hs.taper (x 0)
  cases c with
  | wave | defect | nn | accel =>
    simp only [Co.rad, carrier, edge]
    evrw [hs.span]
    dominance! only [tap, rr]
  | edge i =>
    -- W occurs here in the denominator; the growth of R beats this cost.
    have hband : band i ≤ 2 := by unfold band; split_ifs <;> decide
    have hratio : T.K.g.Dom
        (T.R^(10^30:ℝ) / (T.s.W T.R x)^band i)
        (S.R^(10^30:ℝ) / (S.s.W S.R x)^band i) := by
      dominance only [compare_W v v' hs x, hs.cap, v.R_pos, v'.R_pos,
        (v.W x).1, (v'.W x).1, hband]
    simp only [Co.rad, edge, mul_div_assoc]
    apply Gauge.Dom.mul _ hratio
    evrw [hs.span]; exact Gauge.Dom.refl.mul (tap.pow _)

end

public lemma bounds_slice (h : T.Bounds p Q z)
    (v : T.Valid) (v' : S.Valid) (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.Bounds p' (fun u => Q (f u)) z := by
  refine bound fun c x hx ψ m => (pull hs hp (read h c x (inside hs hx) ψ m)
    hx.time (sector_cap v v' hs _ x)).mono ?_
  apply Gauge.Dom.mul (Gauge.Dom.refl.mul (sector_rad v v' hs c x))
  evrw [hs.span]
  exact .refl

/-- Graph estimates pull back under a slice; the finite approximants
don't even see the change of test. -/
public lemma graph_slice (h : T.Graph p g b Q)
    (v : T.Valid) (v' : S.Valid) (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.Graph p' (fun u => g (f u)) (fun u => b (f u)) (fun u => Q (f u)) where
  per := h.per.mono fun a u => a (f u)
  mean := h.mean.mono fun a u => a (f u)
  close n := by
    refine bound fun c x hx ψ m => ?_
    have a := read (bounds_slice (h.close n) v v' hs hp) c x hx ψ m
    evrw [hs.span] at a
    exact a

lemma bdry_slice (v : T.Valid) (v' : S.Valid) (hs : T.Slice S f j) (hp : Ev (f p' = p))
    {a : ℋ (P → X 3 → E)} {e : ℝ}
    (h : T.Bdry p a T.s.lo (T.inRad e)) :
    S.Bdry p' (fun u => a (f u)) S.s.lo (S.inRad e) := by
  intro y hy m
  have h' := h y (by evrw [hs.span]; exact hy) m
  -- Need T.w time S.s.lo
  evrw [show Ev (T.s.lo = S.s.lo) from hs.span.mono (congrArg Span.lo)] at h'
  apply (pull hs hp h' v'.lo (fun i => core_cap hs i.castSucc)).mono
  rw [← hs.scale]
  simp only [inRad]
  evrw [hs.span]
  dominance! only [hs.cap, v.R_pos, v'.R_pos, hs.taper ((Fin.snoc y S.s.lo : X 4) 0)]

public lemma incomingok_slice (h : T.IncomingOK p b)
    (v : T.Valid) (v' : S.Valid) (hs : T.Slice S f j) (hp : Ev (f p' = p)) :
    S.IncomingOK p' (fun u => b (f u)) :=
  ⟨bdry_slice v v' hs hp h.a, bdry_slice v v' hs hp h.b, bdry_slice v v' hs hp h.minus⟩

/-- A slice for the cheap test (relevant to geometry) always induces a slice
for the original test. -/
lemma full_slice (v : T.Valid) (v' : S.Valid) (hs : T.cheap.Slice S.cheap f j) :
    T.Slice S f j :=
  { hs with
    cost t ht i k e := by
      have a : T.K.g.Dom (T.w t k / T.R^(0.5:ℝ)) (S.w t i / S.R^(0.5:ℝ)) :=
        hs.cost t ht i k e
      have b : T.K.g.Dom T.R S.R := hs.cap
      dominance only [a, b, v.R_pos, v'.R_pos] }

/-! ### Transporting geometry

Hypotheses: old geometry, and the new plot agrees with the pullback on
the germs of interest, with exact tube equality at the parameter itself.
`Stamp`: matching tube values together with the *ambient* germ (matching
back map, metric, coefficient and clock) give matching geometric quantities
by their definitions. `Copy`: then systematically transport estimates:

* base-point / nonlocal tests like ray bounds: unchanged by exact equality;
* germ tests: pull back equality through stamp;
* symbol tests (may have cheap weights and reserved derivatives):
  use `pull` then germ invariance.
-/

/-- Matching the ambient values. -/
def Ink (l r : Tube) (y : X 4) : Prop :=
  l.back y = r.back y ∧ l.base.G y = r.base.G y ∧
  l.base.a y = r.base.a y ∧ l.base.clock y = r.base.clock y

/-- Agreement at one point, with the ambient germ there. -/
structure Stamp (l r : Tube) (x : X 4) : Prop where
  emb : r.emb x = l.emb x
  frm : r.frm x = l.frm x
  ink : ∀ᶠ y in 𝓝 (l.emb x), Ink l r y

namespace Stamp
variable {l r : Tube} {x₀ : X 4} (h : Stamp l r x₀) (s : Span)
include h

lemma back : r.back =ᶠ[𝓝 (l.emb x₀)] l.back := h.ink.mono fun _ e => e.1.symm

lemma metric : r.base.G (l.emb x₀) = l.base.G (l.emb x₀) :=
  h.ink.self_of_nhds.2.1.symm

lemma hes : hes4 r.back (r.emb x₀) = hes4 l.back (l.emb x₀) := by
  rw [h.emb]
  funext i j
  exact pds_congr [i, j] h.back

lemma jacBack : r.jacBack x₀ = l.jacBack x₀ := by
  unfold Tube.jacBack jac
  rw [h.emb, h.back.fderiv_eq]

lemma dj : r.dj s x₀ = l.dj s x₀ := by
  unfold Tube.dj
  rw [h.jacBack]

lemma djFrame : r.djFrame s x₀ = l.djFrame s x₀ := by
  unfold Tube.djFrame
  rw [h.dj, h.frm]

lemma inv : r.inv x₀ = l.inv x₀ := by
  unfold Tube.inv Tube.host
  rw [h.emb, h.metric]

lemma wb : r.wb s x₀ = l.wb s x₀ := by
  unfold Tube.wb
  rw [h.hes, h.inv]

lemma A : r.A s x₀ = l.A s x₀ := by
  unfold Tube.A
  rw [h.inv, h.jacBack]

lemma norm : r.base.normFactor r.base.G (r.emb x₀) =
    l.base.normFactor l.base.G (l.emb x₀) := by
  unfold Ambient.normFactor
  rw [h.emb, h.metric, h.ink.self_of_nhds.2.2.2.symm]

lemma point (hl : Tube.PointOK s l x₀) : Tube.PointOK s r x₀ := by
  have met : r.base.metric (r.emb x₀) = l.base.metric (l.emb x₀) := by
    unfold Ambient.metric
    rw [h.emb, h.metric]
  exact {
    metric := by rw [met]; exact hl.metric
    accel := by rw [h.norm]; exact hl.accel
    frame := by rw [met, h.frm]; exact hl.frame
    frame_det := by rw [h.frm]; exact hl.frame_det
    n_tangent i := by rw [h.djFrame]; exact hl.n_tangent i
    e_transv := by rw [h.djFrame]; exact hl.e_transv
    back := by rw [h.emb, h.back.eq_of_nhds]; exact hl.back
    integrable := by
      obtain ⟨u, hu, w⟩ := hl.integrable
      rw [h.emb]
      exact ⟨u, hu, (h.ink.and w).mono fun _ e => (congrArg Raw.z e.1.2.2.1.symm).trans e.2⟩ }

omit h
variable {z₀ : ℝ × ℝ}

lemma center (he : ∀ᶠ y in 𝓝 (axisPt z₀), Stamp l r y)
    (hl : Tube.CenterOK s l z₀) : Tube.CenterOK s r z₀ where
  null := by rw [he.self_of_nhds.djFrame]; exact hl.null
  d_null i := by
    rw [← hl.d_null i]
    exact pd_congr _ (he.mono fun _ h => by simp only [h.djFrame])
  screen i := by rw [he.self_of_nhds.djFrame]; exact hl.screen i

lemma aligned (he : ∀ᶠ y in 𝓝 (axisPt z₀), Stamp l r y)
    (hl : PhaseAligned (l.A s) z₀) : PhaseAligned (r.A s) z₀ := by
  simp only [PhaseAligned, he.self_of_nhds.A]
  refine ⟨hl.1, fun i => ?_, hl.2.2⟩
  rw [← hl.2.1 i]
  exact pd_congr _ (he.mono fun _ h => by simp only [h.A])

end Stamp

/-- The situation. New geometry proved below in `Copy.geo`. -/
structure Copy (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube))
    (S : Test κ) (p' : ℋ P') (G' : ℋ (P' → Tube))
    (f : ℋ (P' → P)) (j : κ → Option ι) : Prop where
  v : T.Valid
  v' : S.Valid
  slice : T.cheap.Slice S.cheap f j
  base : Ev (f p' = p)
  exact_base : Ev (G' p' = g p)
  agree : S.Agree p' (fun u => g (f u)) G'
  old : T.Geometry p g

namespace Copy

variable {r' : ℋ (P' → Tube)} (c : Copy T p g S p' r' f j)
include c

lemma full : T.Slice S f j := full_slice c.v c.v' c.slice
lemma oldIn (hx : S.In x) : T.In x := inside c.full hx

lemma tend {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y I] (y : ℋ Y) :
    Ev (Tendsto (fun z => (f z.1, z.2)) (𝓝 (p', y)) (𝓝 (p, y))) := by
  evrw [← c.base]
  exact (axis_tag c.full (Y := Y)).mono fun h => (h.diff _).continuousAt

lemma uc {a : ℋ (P × X 4 → E)} (h : UCAt ⊤ a (p, x)) :
    UCAt ⊤ (fun z => a (f z.1, z.2)) (p', x) := by
  evrw [← c.base] at h
  exact UCAt.comp (x := (p', x)) (f := fun z => (f z.1, z.2)) h
    (.of_ev ((axis_tag c.full (Y := X 4)).mono fun b => b.cat _))

/-- Stamp with ambient germ, on nearby tube values. -/
lemma stamp (hx : S.In x) :
    Ev (∀ᶠ z in 𝓝 (p', x), Stamp (g (f z.1)) (r' z.1) z.2) := by
  evt [c.agree.tube x hx, c.agree.base x hx,
    (c.uc (c.old.emb x (c.oldIn hx))).ev_one le_top] with a b h
  filter_upwards [a, (continuousAt_fst.prodMk_nhds h.continuousAt).eventually
    b.eventually_nhds] with z hz e
  exact ⟨hz.1.symm, hz.2.symm, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e⟩

lemma around (hx : S.In x) :
    Ev (∀ᶠ z in 𝓝 (p', x), ∀ᶠ y in 𝓝 z.2, Stamp (g (f z.1)) (r' z.1) y) :=
  (c.stamp hx).mono fun h => h.eventually_nhds.mono fun _ e =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e

variable {a : ℋ (P → X 4 → E)} {a' : ℋ (P' → X 4 → E)}

/-- Transport `Fine` bounds when the tested data are unchanged where stamp holds. -/
lemma fine {d d' : ℋ (X 4 → ℝ)}
    (h : T.Fine p a d)
    (hd : ∀ [Cur], T.s = S.s → d = d')
    (ha : ∀ [Cur] {u x}, T.s = S.s → Stamp (g (f u)) (r' u) x → a' u x = a (f u) x) :
    S.Fine p' a' d' := by
  intro x hx w hw
  have i := pull c.slice c.base (h x (c.oldIn hx) w hw) hx.time
    (slow_cap c.v c.v' c.full x)
  evrw [c.full.span, c.full.span.mono hd] at i
  apply i.congr
  evt [c.full.span, c.around hx] with e b
  exact b.mono fun _ hz => pds_congr _ (hz.mono fun _ hy => ha e hy)

lemma fades (h : T.Fades p a)
    (ha : ∀ [Cur] {u x}, T.s = S.s → (∀ᶠ y in 𝓝 x, Stamp (g (f u)) (r' u) y) →
      a' u x = a (f u) x) :
    S.Fades p' a' := by
  intro x hx ht n
  have i := pull c.full c.base (h x (c.oldIn hx) (by evrw [c.full.span]; exact ht) n)
    hx.time (slow_cap c.v c.v' c.full x)
  rw [← c.full.scale]
  apply i.congr
  evt [c.full.span, c.around hx] with e b
  exact b.mono fun _ hz => ha e hz

lemma ambient
    (ha : ∀ [Cur] {u y}, Ink (g (f u)) (r' u) y → a' u y = a (f u) y)
    (hx : S.In x)
    (h : UCAt ⊤ (Function.uncurry a) (p, (g p).emb x)) :
    UCAt ⊤ (Function.uncurry a') (p', (r' p').emb x) := by
  evrw [c.exact_base]
  have i := c.agree.base x hx
  evrw [c.base] at i
  exact (c.uc h).congr (i.mono fun b => b.mono fun _ e => ha e)

lemma background {k : ℕ} (h : T.Background p g k a)
    (ha : ∀ [Cur] {u y}, Ink (g (f u)) (r' u) y → a' u y = a (f u) y) :
    S.Background p' r' k a' where
  smooth x hx := c.ambient ha hx (h.smooth x (c.oldIn hx))
  fine w hw := c.fine (h.fine w hw) (fun _ => rfl) (fun _ hl => by
    rw [hl.emb]
    exact pds_congr w (hl.ink.mono fun _ e => ha e))

lemma rightInv (hx : S.In x) :
    Ev (∀ᶠ z in 𝓝 (p', (r' p').emb x), (r' z.1).emb ((r' z.1).back z.2) = z.2) := by
  evrw [c.exact_base]
  have abase := c.agree.base x hx
  evrw [c.base] at abase
  evt [c.stamp hx, c.tend ((g p).emb x), abase, c.base,
    c.old.point x (c.oldIn hx), c.old.rightInv x (c.oldIn hx),
    (c.uc (c.old.back x (c.oldIn hx))).ev_one le_top] with h ht a hp pt e k
  -- The emb agreement in tube germs also applies on ambient germs
  -- composed with the old back map: that is continuous and brings
  -- the reference point back to x.
  have w := continuousAt_fst.prodMk_nhds k.continuousAt
  simp only [hp, pt.self_of_nhds.back] at w
  filter_upwards [ht.eventually e, w.eventually h, a] with z ez hz az
  rw [← az.1, hz.emb]
  exact ez

/-- Local predicate on the tube (or e.g. on axis with `m=axisPt`).
If it transports along stamp, pull back its validity in a neighborhood. -/
lemma germ {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y I]
    {m : Y → X 4} (ct : Continuous m) {z : ℋ Y} (hz : S.In (m z))
    (D : Span → Tube → Y → Prop)
    (d : Ev (∀ᶠ y in 𝓝 (p, z), D T.s (g y.1) y.2))
    (transfer : ∀ {l r y} s, (∀ᶠ x in 𝓝 (m y), Stamp l r x) → D s l y → D s r y) :
    Ev (∀ᶠ y in 𝓝 (p', z), D S.s (r' y.1) y.2) := by
  evrw [← c.full.span]
  evt [c.around hz, c.tend z, d] with h ht d
  have hm : Tendsto (fun y => (y.1, m y.2)) (𝓝 (p', z)) (𝓝 (p', m z)) :=
    (continuous_fst.prodMk (ct.comp continuous_snd)).continuousAt
  filter_upwards [hm.eventually h, ht.eventually d] with y hy ey
  exact transfer T.s hy ey

/-- A domination test where, given the tube and span equalities at the
parameters being tested, the new terms are identical to the old. -/
lemma unchanged {V : Type} [Norm V] {y y' : ℋ V} {d d' : ℋ ℝ}
    (h : T.K.g.Dom y d)
    (eq : ∀ [Cur], r' p' = g p → S.s = T.s → (y', d') = (y, d) := by intro _ e s; simp only [e, s]) :
    S.K.g.Dom y' d' := by
  have e : Ev (y' = y ∧ d' = d) := by
    evt [c.exact_base, c.full.span] with e s
    exact Prod.mk.inj (eq e s.symm)
  rw [← c.full.scale]
  evrw [e.mono And.left, e.mono And.right]
  exact h

lemma fine_A (i j) :
    S.Fine p' (fun v x => (r' v).A S.s x i j)
      (fun x => S.s.par x i * S.s.par x j) :=
  c.fine (c.old.A i j) (fun e => by rw [e]) (fun e hl => by rw [e, hl.A])

lemma principal : S.Principal p' (fun u => (r' u).A S.s) where
  tame i j x hx w hw :=
    (c.fine_A i j x hx w hw).mono (by
      change S.K.g.Dom _ _
      dominance only [c.v'.sep])
  val i j x hx := c.unchanged (c.old.principal.val i j x (c.oldIn hx))
  symm x hx := c.germ continuous_id' hx (fun s l y => (l.A s y).Symm)
    (c.old.principal.symm x (c.oldIn hx)) (fun s h => by rw [h.self_of_nhds.A]; exact id)
  elliptic x hx y := c.unchanged (c.old.principal.elliptic x (c.oldIn hx) y)
  lower z hz := c.unchanged (c.old.principal.lower z (c.oldIn hz))
  aligned z hz := c.germ axisPt_continuous hz (fun s l => PhaseAligned (l.A s))
    (c.old.principal.aligned z (c.oldIn hz)) (fun s => Stamp.aligned s)
  ray := fun hr ht => c.unchanged (c.old.principal.ray (c.oldIn hr) (c.oldIn ht))

lemma geo : S.Geometry p' r' where
  principal := c.principal
  point x hx := c.germ continuous_id' hx Tube.PointOK
    (c.old.point x (c.oldIn hx)) (fun s h => h.self_of_nhds.point s)
  rightInv _ hx := c.rightInv hx
  center z hz := c.germ axisPt_continuous hz Tube.CenterOK
    (c.old.center z (c.oldIn hz)) (fun s => Stamp.center s)
  metric := c.background c.old.metric (fun h => h.2.1.symm)
  coeff := c.background c.old.coeff (fun h => h.2.2.1.symm)
  clock := c.background c.old.clock (fun h => h.2.2.2.symm)
  emb x hx := (c.uc (c.old.emb x (c.oldIn hx))).congr
    ((c.stamp hx).mono fun h => h.mono fun _ e => e.emb)
  back x hx := c.ambient (a := fun u => (g u).back) (a' := fun u => (r' u).back)
    (fun h => h.1.symm) hx (c.old.back x (c.oldIn hx))
  fades_dj i j hij := c.fades (c.old.fades_dj i j hij)
    (fun e h => by rw [e, h.self_of_nhds.djFrame])
  fades_frm := c.fades c.old.fades_frm (fun _ h => pd_congr _ (h.mono fun _ e => e.frm))
  A i j := c.fine_A i j
  wb i := c.fine (c.old.wb i) (fun e => by rw [e]) (fun e h => by rw [e, h.wb])
  dj i := c.fine (c.old.dj i) (fun e => by rw [e]) (fun e h => by rw [e, h.dj])
  djFrame_inv := c.fine c.old.djFrame_inv (fun _ => rfl) (fun e h => by rw [e, h.djFrame])
  hes := c.fine c.old.hes (fun _ => rfl) (fun e h => by rw [e, h.hes])
  inv := c.fine c.old.inv (fun _ => rfl) (fun _ h => h.inv)
  norm_inv := c.fine c.old.norm_inv (fun _ => rfl) (fun _ h => by rw [h.norm])
  frm := c.fine c.old.frm (fun _ => rfl) (fun _ h => h.frm)
  frm_inv := c.fine c.old.frm_inv (fun _ => rfl) (fun _ h => by rw [h.frm])
  tt := fun hr ht => c.unchanged (c.old.tt (c.oldIn hr) (c.oldIn ht))
  gauge := fun hr ht h => c.unchanged (c.old.gauge (c.oldIn hr) (c.oldIn ht) h)
  c := fun hr ht h => c.unchanged (c.old.c (c.oldIn hr) (c.oldIn ht) h)

end Copy

/-- Geometry under a slice in the cheap tests. -/
public lemma geometry_slice (h : T.Geometry p g) (v : T.Valid) (v' : S.Valid)
    (hs : T.cheap.Slice S.cheap f j) (hp : Ev (f p' = p)) :
    S.Geometry p' (fun u => g (f u)) :=
  Copy.geo (g := g) ⟨v, v', hs, hp, hp.mono (congrArg g),
    ⟨fun _ _ => .all (Eventually.of_forall fun _ => ⟨rfl, rfl⟩),
     fun _ _ => .all (Eventually.of_forall fun _ => ⟨rfl, rfl, rfl, rfl⟩)⟩, h⟩

end

/-! ## Adding one parameter -/

/-- Plot test with one extra parameter and specified weight z there. -/
def more (T : Test ι) (z : ℋ ℝ) : Test (ι ⊕ Unit) :=
  { T with w t := Sum.elim (T.w t) (fun _ => z) }

lemma more_slice (T : Test ι) (z : ℋ ℝ) :
    T.Slice (more T z) (fun v : P × ℝ => v.1) leftTag where
  scale := rfl
  span := .all rfl
  hi := .all le_rfl
  cap := .refl
  taper _ := .refl
  injective := by
    rintro (i|i) (j|j) _ ⟨⟩ ⟨⟩; rfl
  affine := .all ⟨.fst _ _ _, fun _ => (zero_add _).symm,
    by rintro (i|i) <;> rfl⟩
  cost := by rintro _ _ (i|i) _ ⟨⟩; exact .refl

lemma cheap_more_slice (T : Test ι) (z : ℋ ℝ) :
    T.cheap.Slice (more T z).cheap (fun v : P × ℝ => v.1) leftTag :=
  { more_slice (P := P) T z with
    cost := by rintro _ _ (i|i) _ ⟨⟩; exact .refl }

lemma more_valid (v : T.Valid) (hz : Ev (0 < z)) : (more T z).Valid :=
  { v with
    env := fun
      | .inl i => v.env i
      | .inr _ => ⟨⟨hz.mono (fun h _ => h), fun _ => .refl⟩, fun _ => .refl⟩ }

lemma more_kit (k : Kit T p g b) (hz : Ev (0 < z)) (t : ℋ ℝ) :
    Kit (more T z) (p, t) (fun v => g v.1) (fun v => b v.1) :=
  let v := more_valid k.valid hz
  ⟨v,
    geometry_slice k.geometry k.valid v (cheap_more_slice ..) (.all rfl),
    incomingok_slice k.incoming k.valid v (more_slice ..) (.all rfl)⟩

/-! ### Dependence only on tube germs

Switch to the second tube at nonzero values of an extra parameter.
All geometry hypotheses still hold in the extended plot at parameter zero:
the nonlocal ones at that parameter only look at the first tube.
Continuity of the approximations for the extended plot now forces local
equality of the two approximations.
-/

def switch (g g' : P → Tube) (v : P × ℝ) : Tube :=
  if v.2 = 0 then g v.1 else g' v.1

omit [NormedSpace ℝ P] in
lemma switch_germs (L : X 4 → Tube → Tube → Prop) (refl : ∀ x l, L x l l)
    (h : Ev (∀ᶠ z in 𝓝 (p, x), L z.2 (g z.1) (g' z.1))) :
    Ev (∀ᶠ z in 𝓝 ((p, (0:ℝ)), x), L z.2 (g z.1.1) (switch g g' z.1)) := by
  evt [h]
  have ht : Tendsto (fun z => (z.1.1, z.2)) (𝓝 ((p, (0:ℝ)), x)) (𝓝 (p, x)) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  filter_upwards [ht.eventually h] with z hz
  unfold switch
  split
  · exact refl ..
  · exact hz

lemma switch_geo (hg : T.Geometry p g) (v : T.Valid) (he : T.Agree p g g') :
    (more T 1).Geometry (p, (0:ℝ)) (switch g g') := by
  refine Copy.geo ⟨v, more_valid v (.all one_pos), cheap_more_slice T 1,
    .all rfl, .all (ite_eq_left rfl), ⟨?_, ?_⟩, hg⟩
  · exact fun x hx => switch_germs
      (fun y l r => l.emb y = r.emb y ∧ l.frm y = r.frm y) (fun _ _ => ⟨rfl, rfl⟩)
      (he.tube x hx)
  · exact fun x hx => switch_germs
      (fun y l r => Ink l r y) (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (he.base x hx)

lemma switch_eq {E : Type} [TopologicalSpace E] [T2Space E] (f : Tube → E) (l r : Tube)
    (h : ContinuousAt (fun t : ℝ => f (if t = 0 then l else r)) 0) :
    f r = f l := by
  have h' : Tendsto (fun t : ℝ => f (if t = 0 then l else r)) (𝓝[≠] 0) (𝓝 (f l)) := by
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg f (ite_eq_right ht).symm

/-- Locality under germ agreement (`Agree`); we needn't even assume the
second geometry satisfies the estimates. -/
public lemma graph_agree [Fintype ι] (hQ : T.Graph p g b Q) (v : T.Valid)
    (hg : T.Geometry p g) (hb : T.IncomingOK p b) (he : T.Agree p g g') :
    T.Graph p g' b Q where
  per := hQ.per
  mean := hQ.mean
  close n := by
    have k := more_kit (T := T) ⟨v, hg, hb⟩ (.all one_pos) 0
    have a := bounds_approx k.valid (switch_geo hg v he) k.incoming n
    refine bound fun c x hx ψ j => (read (hQ.close n) c x hx ψ j).congr ?_
    simp only [Co.diff]
    -- Switch continuity at nearby points also; this gives equality of germs.
    evt [(read a c x hx ψ j).uc.ev_one le_top] with h
    let lift (z : P × c.slot.sect.Y) : (P × ℝ) × c.slot.sect.Y := ((z.1, 0), z.2)
    have ht : Continuous lift := by unfold lift; fun_prop
    filter_upwards [ht.continuousAt.eventually (h.eventually (by simp))] with z hz
    exact congrArg (_ - ·) (switch_eq
      (fun l => c.slot.get (approx n T.s l (b z.1)) z.2) _ _
      (hz.continuousAt.comp (f := fun t => ((z.1, t), z.2)) (by fun_prop)))

/-! ## Contraction

Interpolate two trials in one extra real parameter (also measured to
squarefree order). If their distance is `z`, we can afford weight `z`
there: the multiplier `t` costs `z⁻¹`, canceled by the input difference.
Apply ball invariance in that plot. Then the extra derivative gives us
`z` back on output differences, in addition to the ball improvement.
-/

def chord {E : Type} [Sub E] [SMul ℝ E] (l r : E) (t : ℝ) := l - t • (l - r)

/-- Raw segment (before cleaning). -/
def raw (l r : State) (t : ℝ) : State where
  h := chord l.h r.h t
  p := chord l.p r.p t
  η := chord l.η r.η t
  c := chord l.c r.c t
  y := chord l.y r.y t

def wash (s : State) : State where
  toFields := clean s.toFields
  c := Cyc.osc s.c
  y := s.y

lemma wash_eq {s : State} (h : Clean s) : wash s = s := by
  simp [wash, clean, Cyc.osc_eq_self h.mean, Cyc.osc_eq_self h.c_mean]

lemma raw_zero (l r : State) : raw l r 0 = l := by simp [raw, chord]
lemma raw_one (l r : State) : raw l r 1 = r := by simp [raw, chord]

lemma chord_map {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {f : E → F} (h : IsLinearMap ℝ f) (x y : E) (t : ℝ) :
    f (chord x y t) = chord (f x) (f y) t := by
  simp only [chord, h.map_sub, h.map_smul]

lemma Probe.raw_get (c : Probe) (l r : State) (t : ℝ) (y) :
    c.slot.get (raw l r t) y = chord (c.slot.get l y) (c.slot.get r y) t := by
  cases c with
  | fld c =>
    cases c with
    | defect => exact chord_map defect_linear (l.h y) (r.h y) t
    | _ => rfl
  | tt => exact chord_map tt_linear (l.h y) (r.h y) t
  | tension => rfl
  | rhs i => exact chord_map (cut i).isLinear (l.y y) (r.y y) t

lemma Probe.wash_get (c : Probe) (s : State) (y)
    (h : Tone s.h (c.slot.sect.loc y)) (k : Tone s.c (c.slot.sect.loc y)) :
    c.slot.get (wash s) y = c.slot.get s y := by
  cases c with
  | fld c => exact c.clean_get _ _ h
  | tt => exact congrArg Ribbon.tt (h.osc_eq y.2)
  | tension => exact k.osc_eq y.2
  | rhs _ => rfl

lemma chord_per {E : Type} [Sub E] [SMul ℝ E] {l r : X 4 × ℝ → E}
    (hl : Cyc.Per l) (hr : Cyc.Per r) (t : ℝ) : Cyc.Per (chord l r t) := by
  intro x ψ; simp only [chord, Pi.sub_apply, Pi.smul_apply, hl x, hr x]

/-- Cleaned path (affine in the last parameter in evaluation regions). -/
abbrev path (q r : ℋ (P → State)) : ℋ (P × ℝ → State) :=
  fun v => wash (raw (q v.1) (r v.1) v.2)

lemma path_germ (hq : Trial T p g b q) (hr : Trial T p g b r)
    (c : Probe) (hx : T.In x) (t ψ : ℋ ℝ) :
    Ev (∀ᶠ y in 𝓝 ((p, t), c.slot.sect.pt x ψ),
      c.slot.get (path q r y.1) y.2 =
      chord (c.slot.get (q y.1.1) y.2) (c.slot.get (r y.1.1) y.2) y.1.2) := by
  evt [trial_tone hq hx, trial_tone hr hx] with hl hr
  have ht : Tendsto (fun y => (y.1.1, c.slot.sect.loc y.2))
      (𝓝 ((p, t), c.slot.sect.pt x ψ)) (𝓝 (p, x)) :=
    continuousAt_fst.fst.prodMk_nhds ((c.slot.sect.loc_tendsto ..).comp continuousAt_snd)
  filter_upwards [ht.eventually hl, ht.eventually hr] with y a d
  unfold path
  rw [Probe.wash_get, Probe.raw_get]
  · exact a.1.sub ((a.1.sub d.1).smul _)
  · exact a.2.sub ((a.2.sub d.2).smul _)

lemma rad_more (c : Probe) [Cur] (x : X 4) :
    c.rad (more T z) x = c.rad T x := by
  cases c with
  | fld c => cases c <;> rfl
  | _ => rfl

/-- The new parameter as a multiplier of estimates costs z⁻¹. -/
lemma snd_weight (hp : Ev (0 < z)) (hz : T.K.g.Dom z 1) {t : ℋ ℝ}
    (ht : Ev (t ∈ Set.Icc 0 1)) (p : ℋ P) (y : ℋ ℝ) :
    T.K.g.Sym ⊤ (fun v => v.2) (p, t) ((more T z).w y) z⁻¹ Mask.simple := by
  apply Gauge.Drift.sym
  · refine Gauge.Drift.of_linear (.snd ℝ P ℝ) ?_
    rintro (i|i)
    · exact Gauge.Dom.zero
    · change T.K.g.Dom (1 : ℋ ℝ) (z⁻¹ * z)
      dominance only [hp]
  · change T.K.g.Dom t z⁻¹
    change Ev (0 ≤ t ∧ t ≤ 1) at ht
    dominance only [hp, hz, ht.mono And.left, ht.mono And.right]

/-- The cleaned path is a trial on the extended plot, at any interpolation point. -/
lemma path_trial (hq : Trial T p g b q) (hr : Trial T p g b r)
    (h : Close T p q r z) (hp : Ev (0 < z)) (hz : T.K.g.Dom z 1)
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    Trial (more T z) (p, t) (fun v => g v.1) (fun v => b v.1) (path q r) where
  clean := by
    evt [hq.clean, hr.clean] with a d
    intro v
    exact ⟨(chord_per (a v.1).per (d v.1).per v.2).osc, Cyc.mean_osc _,
      (chord_per (a v.1).c_per (d v.1).c_per v.2).osc, Cyc.mean_osc _⟩
  close := by
    apply close_iff.mpr
    intro c x hx ψ j
    simp only [rad_more]
    have hs := more_slice (P := P) T z
    have he : Ev ((p, t).1 = p) := .all rfl
    -- Compare left trial to center (scale 1), and left trial to right
    -- (scale z); both pull back to estimates on the extended plot.
    have a := pull hs he (close_iff.mp hq.close c x hx ψ j) hx.time (fun _ => .refl)
    have d := pull hs he (close_iff.mp h c x hx ψ j) hx.time (fun _ => .refl)
    apply (a.sub (((snd_weight hp hz ht p (x 3)).liftLeft.smul d).mono ?_)).congr
    · evt [path_germ hq hr c hx t ψ] with w
      filter_upwards [w] with y hy
      rw [hy, chord, sub_right_comm]
      rfl
    · dominance only [hp]

/-! ### Billing the extra plot derivative -/

section
variable {Y I E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def insert (t : ℝ) (v : P × Y) : (P × ℝ) × Y := ((v.1, t), v.2)

def extra : (ι ⊕ Unit) ⊕ I := .inl (.inr ())

def liftTag : ι ⊕ I → Option ((ι ⊕ Unit) ⊕ I) :=
  tag (some ∘ Sum.inl)

/-- Mask available after one derivative in the new parameter. -/
def remaining : Mask ((ι ⊕ Unit) ⊕ I) :=
  Mask.simple.left.after [extra] (List.nodup_singleton (Sum.inr (α := ι) ()))

lemma mem_remaining (w : List (ι ⊕ I)) (hw : w ∈ Mask.simple.left) :
    w.filterMap liftTag ∈ remaining := by
  change (w.filterMap leftTag).Nodup at hw
  change (((w.filterMap liftTag) ++ [extra]).filterMap leftTag).Nodup
  rw [List.filterMap_append, liftTag, tags, List.filterMap_eq_map]
  change (_ ++ [Sum.inr ()]).Nodup
  refine List.nodup_append.mpr ⟨hw.map Sum.inl_injective, List.nodup_singleton _, ?_⟩
  intro _ ha _ hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_singleton.mp hb]
  exact Sum.inl_ne_inr

lemma axis_insert (t : ℝ) : AxisMap liftTag (insert t (P := P) (Y := Y)) := by
  refine affine_axis (a := fun v => (v, t)) (.inl ℝ P ℝ) (0, t) ?_ (fun _ => rfl)
  simp

lemma insert_deriv (v : P × Y) (t : ℝ) :
    HasDerivAt (fun u => insert u v) (axis _ extra) t :=
  ((hasDerivAt_const t v.1).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t v.2)

/-- Estimate endpoint difference. Spend one derivative in the new parameter,
monitored at weight z, hence we gain z. -/
lemma step_J [Fintype ι] [Fintype I]
    {a : ℋ (P × ℝ → Y → E)} {y : ℋ Y} {τ : ℋ ℝ} {d : ℋ (I → ℝ)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → (more T z).J (p, t) a y τ d u) :
    T.J p (fun v x => a (v, 1) x - a (v, 0) x) y τ d (u * z) := by
  let b : ℋ ((P × ℝ) × Y → E) := fun w => a w.1 w.2
  refine Gauge.sym_step (fun w => b (insert w.2 w.1)) ?_ ?_
  · intro t ht
    have i := (h t ht).uc
    refine UCAt.comp (x := ((p, y), t)) (f := fun w => insert w.2 w.1) (g := b) i ?_
    refine .of_ev (.all ?_)
    unfold insert CAt
    fun_prop
  · intro t ht
    -- On slices with new parameter fixed, estimate the t derivative.
    have i := (h t ht).pd_mask extra (l := ⊤) le_top (m' := remaining) (fun _ h => h)
    refine (i.pullAxes liftTag (x := (p, y)) (A := insert t) (.all (axis_insert _)) ?_
      (fun w hw _ => mem_remaining w hw)).congr ?_
    · rintro (j|j) _ ⟨⟩ <;> exact .refl
    · evt [(h t ht).uc.ev_one le_top] with k
      filter_upwards [((axis_insert t).diff (p, y)).continuousAt.eventually
        (k.eventually (by simp))] with v kv
      exact ((CAt.diff kv le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq t (insert_deriv v t) rfl).deriv

end

variable [Fintype ι]

/-- Close distance z at step n (`z = err n`) ⇒ close distance `err (n+1)`
between outputs. -/
lemma contract (k : Kit T p g b) (hq : Trial T p g b q) (hr : Trial T p g b r)
    {n : ℕ} (h : Close T p q r (T.s.err n)) :
    Close T p (nextState T g b q) (nextState T g b r) (T.s.err (n+1)) := by
  have hp : Ev (0 < T.s.err n) := by
    evt [k.valid.R0_pos] with h
    unfold Span.err; positivity
  have hz : T.K.g.Dom (T.s.err n) 1 := by
    unfold Span.err; dominance only [k.valid.sep]
  apply rev
  apply close_iff.mpr
  intro c x hx ψ j
  -- All along the path: one-step improvement around center. Use step_J
  -- and observe that the center, being independent of t, cancels out.
  have i := step_J (T := T) (p := p) (z := T.s.err n) fun t ht =>
    close_iff.mp (one_step (more_kit k hp t) (path_trial hq hr h hp hz ht)).2 c x hx ψ j
  simp only [rad_more] at i
  apply (i.mono ?_).congr
  · evt [hq.clean, hr.clean] with hq hr
    refine Eventually.of_forall fun _ => ?_
    simp only [more, nextState, center, path, raw_zero, raw_one, wash_eq (hq _), wash_eq (hr _),
      sub_sub_sub_cancel_right]
  · simp only [Span.err, more, pow_succ]
    dominance only [k.valid.sep]

lemma cauchy_seq (k : Kit T p g b) {m n : ℕ} (h : m ≤ n) :
    Close T p (seq T g b n) (seq T g b m) (T.s.err m) := by
  induction m generalizing n with
  | zero => simp only [Span.err, pow_zero]; exact (trial_seq k n).close
  | succ m ih =>
    obtain _|n := n
    · omega
    rw [seq_succ, seq_succ]
    exact contract k (trial_seq k n) (trial_seq k m) (ih (Nat.le_of_succ_le_succ h))

/-! ## Taking the limit -/

/-- Clean and tracking the nth iterate. A limit state would track all n.
Finite satisfiability is `tracks_seq`. -/
def Tracks (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming))
    (q : ℋ (P → State)) (n : ℕ) : Prop :=
  Ev (∀ v, Clean (q v)) ∧ Close T p q (seq T g b n) (T.s.err n)

lemma tracks_seq (k : Kit T p g b) {m n : ℕ} (h : m ≤ n) :
    Tracks T p g b (seq T g b n) m :=
  ⟨(trial_seq k n).clean, cauchy_seq k h⟩

lemma tracks_exists (k : Kit T p g b) : ∃ q, ∀ n, Tracks T p g b q n := by
  apply Sat.compact_nat (P := fun n q => Tracks T p g b q n) (fun n => by
    simp only [Tracks, close_iff]
    sati)
  exact fun n => ⟨seq T g b n, fun _ h => tracks_seq k h⟩

omit [Fintype ι] in
lemma tracks_graph (v : T.Valid) (h : ∀ n, Tracks T p g b q n) :
    T.Graph p g b (fun v => (q v).toFields) where
  per := (h 0).1.mono fun k v => (k v).per
  mean := (h 0).1.mono fun k v => (k v).mean
  close n := by simp only [approx_eq]; exact forget (h n).2 v

/-- Any tracking limit is a fixed point in powers. -/
lemma tracks_fp (k : Kit T p g b) (h : ∀ n, Tracks T p g b q n) :
    FP T p g b q := by
  have a : Trial T p g b q := by
    obtain ⟨clean, close⟩ := h 0
    simp only [Span.err, pow_zero] at close
    exact ⟨clean, close⟩
  refine ⟨a, fun n => ?_⟩
  obtain ⟨m, hm⟩ := err_deep k.valid n
  have d := contract k a (trial_seq k m) (h m).2
  rw [← seq_succ] at d
  exact tight (via (h _).2 (rev d)) (by
    simp only [Span.err, pow_succ] at hm ⊢
    dominance only [hm, k.valid.sep])

public lemma exists_graph (v : T.Valid) (hg : T.Geometry p g) (hb : T.IncomingOK p b) :
    ∃ Q : ℋ (P → Fields), T.Graph p g b Q := by
  obtain ⟨_, h⟩ := tracks_exists ⟨v, hg, hb⟩
  exact ⟨_, tracks_graph v h⟩

/-- Every representative admits a lift to a fixed point, exactly preserving
fields. To see this, take a tracking limit and replace its fields with
the given ones (uniqueness in the output norm + `replace_fields`). -/
public lemma graph_FP (k : Kit T p g b) (h : T.Graph p g b Q) :
    ∃ q : ℋ (P → State), FP T p g b q ∧ (fun [Cur] v => (q v).toFields) = @Q := by
  obtain ⟨q, hq⟩ := tracks_exists k
  refine ⟨fun a => { q a with toFields := Q a }, tracks_fp k (fun n => ⟨?_, ?_⟩), rfl⟩
  · evt [h.per, h.mean, (hq n).1] with hp hm hc
    exact fun a => ⟨hp a, hm a, (hc a).c_per, (hc a).c_mean⟩
  · exact via (replace_fields k.valid (graph_diff_err h (tracks_graph k.valid hq)) n)
      (hq n).2

/-! ### Uniform selection

As in `tracks_exists` (compactness with a fixed parameter point), we have
compactness with tracking over an internal set of admissible points.
And this whole tracking relation on (input bundle including the set,
output state) is `Sat` for fixed K, so we can choose tracking solutions
uniformly by an internal map. This gives the desired selector.
-/

def TracksOn (T : Test ι) (s : ℋ (Set P)) (g : ℋ (P → Tube))
    (b : ℋ (P → Incoming)) (q : ℋ (P → State)) (n : ℕ) : Prop :=
  ∀ p : ℋ P, Ev (p ∈ s) → Tracks T p g b q n

lemma uniform {s : ℋ (Set P)} (k : ∀ p : ℋ P, Ev (p ∈ s) → Kit T p g b) :
    ∃ q, ∀ n, TracksOn T s g b q n :=
  Sat.compact_nat (P := fun n q => TracksOn T s g b q n)
    (fun n => by simp only [TracksOn, Tracks, close_iff]; sati)
    (fun n => ⟨_, fun _ h p hp => tracks_seq (k p hp) h⟩)

structure Bundle (P ι : Type) where
  s : Span
  R : ℝ
  hi : ℝ
  taper : ℝ → ℝ
  w : ℝ → ι → ℝ
  region : Set P
  g : P → Tube
  b : P → Incoming

def testOf (K : Scale) (u : ℋ (Bundle P ι)) : Test ι :=
  ⟨K, u.s, u.R, u.hi, u.taper, u.w⟩

def Rel (K : Scale) (u : ℋ (Bundle P ι)) (q : ℋ (P → State)) : Prop :=
  ∀ n, TracksOn (testOf K u) u.region u.g u.b q n

lemma sat_rel (K : Scale) :
    Sat (fun z : ℋ (Bundle P ι × (P → State)) => Rel K z.1 z.2) := by
  simp only [Rel, TracksOn, Tracks, close_iff]
  unfold Probe.rad Co.rad yRadius carrier edge
  simp only [J, In, seq, testOf]
  sati

lemma selector_spec (K : Scale) :
    SelectorSpec (ι := ι) K (selector K P) := by
  unfold selector
  refine Classical.epsilon_spec (p := SelectorSpec (P := P) (ι := ι) K) ?_
  have : Nonempty State := ⟨⟨default, 0, 0⟩⟩
  obtain ⟨f, hf⟩ := Sat.selector (R := Rel K) (sat_rel (P := P) (ι := ι) K)
  refine ⟨fun s r h a w S g b v => (f ⟨s, r, h, a, w, S, g, b⟩ v).toFields, ?_⟩
  intro T e hT S g b h p hp
  subst K
  let u : ℋ (Bundle P ι) := ⟨T.s, T.R, T.hi, T.taper, T.w, S, g, b⟩
  have ex : ∃ q, Rel T.K u q :=
    uniform (T := T) (s := S) (g := g) (b := b) (fun p hp =>
      ⟨hT, (h p hp).1, (h p hp).2⟩)
  exact tracks_graph hT (q := f u) (fun n => hf u ex n p hp)

/-- Uniform selector of plot realizations. -/
public lemma graph_selector (hT : T.Valid) {S : ℋ (Set P)}
    (h : ∀ p : ℋ P, Ev (p ∈ S) → T.Geometry p g ∧ T.IncomingOK p b)
    (hp : Ev (p ∈ S)) :
    T.Graph p g b (selector T.K P T.s T.R T.hi T.taper T.w S g b) :=
  selector_spec T.K T rfl hT S g b h p hp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.GraphAPI
