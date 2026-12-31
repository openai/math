module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Weave
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ConvergenceOfSweeps
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.GaugeSpace.GradedEstimates
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Stack response to external force

An extension of the stack solver, used in stage P.
We accommodate a small external force applied on the leaf motion.
Forces are propagated from right to left and taken into account by a
shift in the seeding. Thus solving Euler on the root with both the root
force and stress exactly preserves Euler in lifting.

The seeding correction itself is obtained by a Picard iteration. As
in Solver, we define it independently of all numerical criteria.
The stability estimate for stress uses analyticity of that solver
rather than differencing the shift lifts directly. We don't need
wavelength-sharp precision here: the smallness hypothesis pays for
all wavelength divisions.

Main results: `Force.result`, `Force.marked`, `Force.bill`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.NonlinearStack.Force

open Analysis.AsymptoticField DifferentialLayer Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

variable {J : ℕ} {A : Type}

/-! ## Seeding correction and results -/

@[expose] public section

abbrev Seeds (A : Type) (J : ℕ) := Slot J → DifferentialLayer.Vec A

section

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (w : DifferentialLayer.Stack A J) (b : Batch A J) (f : DifferentialLayer.Vec A)

/-- Given a run, push force up the nodes. -/
def spread (z : DifferentialLayer.Run A J) (j : Node J) : DifferentialLayer.Vec A :=
  Fin.reverseInduction f
    (fun i g => (w.cell i).push ((w.cell i).h (z.X i).1) ∘ g) j

/-- The correction: integrated force on each child node. -/
def collect (z : DifferentialLayer.Run A J) : Seeds A J :=
  fun i => w.ei i.castSucc •
    (w.prim ∘ ((z.F i.succ).1ᵀ *ᵥ spread w f z i.succ))

def add (d : Seeds A J) : Batch A J :=
  { b with seed i := b.seed i + (d i, 0) }

def update (d : Seeds A J) : Seeds A J :=
  collect w f (solve w (add b d) (Fin.last _))

def offset : Seeds A J :=
  Filter.limUnder Filter.atTop fun n => (update w b f)^[n] 0

/-- The batch with adjusted seed; feed to the solver. -/
def batch : Batch A J := add b (offset w b f)

abbrev run : DifferentialLayer.Run A J := solve w (batch w b f) (Fin.last _)

/-- The force at each node. -/
def field : Node J → DifferentialLayer.Vec A := spread w f (run w b f)

theorem spread_last (z) : spread w f z (Fin.last _) = f := by
  rw [spread, Fin.reverseInduction_last]

theorem leaf : field w b f (Fin.last _) = f := spread_last ..

end

variable [Scale] [NormedCommRing A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]
variable (w : DifferentialLayer.Stack A J) (s : LayerSplice.Stock A) (t : Terms J)
variable (b : Batch A J) (f : DifferentialLayer.Vec A) (C : ℝ)

def Small (t : Terms J) (C : ℝ) : Prop :=
  ∀ i : Slot J, C + t.w i.castSucc + 4 * t.a 0 ≤ 0

structure Req : Prop where
  ready : Ready w s t b (Fin.last _)
  const : Family (Mark.analytic A) w s (fun _ => b) (Fin.last _)
  loc : DifferentialLayer.VPred (w.compactAt (Fin.last _)) f
  bound : s.shift.B f C
  small : Small t C

structure Result : Prop where
  ready : Ready w s t (batch w b f) (Fin.last _)
  field_loc (j) : DifferentialLayer.VPred (w.compactAt j) (field w b f j)
  field_bound (j) : s.shift.B (field w b f j) (C + t.a 0)
  launch :
    (∀ i, w.LaunchCov i (b.seed i).1) →
    (∀ i, (run w b f).m i = ((batch w b f).seed i).1) →
    Load w (run w b f) (Fin.last _) (field w b f) ∧
      ∀ i, w.init ∘ (run w b f).m i = (b.seed i).1
  zero : f = 0 → batch w b f = b ∧ field w b f = 0

end

/-! ## Proof -/

variable [Scale]

local notation "k" => Fin.last (J + 1)

section
omit [Scale]
variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable (w : DifferentialLayer.Stack A J)
  (f : DifferentialLayer.Vec A) (z : DifferentialLayer.Run A J)

theorem spread_push (i : Slot J) :
    spread w f z i.castSucc =
    (w.cell i).push ((w.cell i).h (z.X i).1) ∘ spread w f z i.succ := by
  rw [spread, Fin.reverseInduction_castSucc]
  rfl

theorem spread_zero (j) : spread w 0 z j = 0 := by
  induction j using Fin.reverseInduction with
  | last => rw [spread_last]
  | cast i ih =>
    rw [spread_push, ih]
    exact funext fun _ => Cell.push_zero ..

theorem collect_zero : collect w 0 z = 0 := by
  funext i a
  simp [collect, spread_zero]

end

variable [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]
  {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A} {t : Terms J}
  (h : Setup w s t)

def localize (h : Setup w s t) (j : Node J)
    (g : Gauge (DifferentialLayer.Vec A)) : Gauge (DifferentialLayer.Vec A) :=
  g.inf (.subgroup
    { carrier := {x | VPred (w.compactAt j) x}
      zero_mem' := (Stack.Structure.compact_inv h.toStructure j).zeroV
      add_mem' := (Stack.Structure.compact_inv h.toStructure j).addV
      neg_mem' := (Stack.Structure.compact_inv h.toStructure j).negV })

theorem pay_localize (j) {g} (hg : Gauge.Pay g) : (localize h j g).Pay where
  smul _ _ x a hx ha := ⟨hg.smul hx.1 ha, fun i => by
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Stack.Structure.compact_mul h.toStructure (h.constants ..) (hx.2 i)⟩
  closed r := by
    have e : IsClosed {x : DifferentialLayer.Vec A | ∀ i, w.compactAt j (x i)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => (Stack.Structure.compact_inv h.toStructure j).closed.preimage
        (continuous_apply i : Continuous (fun x : DifferentialLayer.Vec A => x i))
    exact (hg.closed r).inter e
  radial r _ b := ⟨hg.radial (fun a ha => (b a ha).1), (b _ (lt_add_one r)).2⟩
  bound := by
    obtain ⟨C, b⟩ := hg.bound
    exact ⟨C, fun _ _ hx => b hx.1⟩

def size : Gauge (Seeds A J) :=
  .pi (fun i => localize h i.succ s.m)

theorem pay : (size h).Pay := .pi fun _ => pay_localize h _ h.stock.pay_m

variable {b : Batch A J} {f : DifferentialLayer.Vec A} {d : Seeds A J} {C : ℝ}

theorem ready (hr : Ready w s t b k)
    (hd : (size h).B d (-t.a 0)) : Ready w s t (add b d) k :=
  { hr with
    seed_loc i e := Cell.Inv.addK (Stack.Structure.compact_inv h.toStructure _) (hr.seed_loc i e)
      ⟨(hd i).2, (Stack.Structure.compact_inv h.toStructure _).zeroS⟩
    seed_close i e := by
      change s.knob.B (b.seed i + (d i, 0) - (b.seat i).knob) _
      rw [add_sub_right_comm]
      have ea := (h.terms.amp_hi i).trans (h.terms.a_decreasing.antitone (Fin.zero_le _))
      exact (hr.seed_close i e).add ⟨((hd i).1).mono (neg_le_neg ea), s.X.zero⟩ }

omit [IsUltrametricDist A] in
theorem family {m : Mark A} {b : 𝓡 → Batch A J} {d : 𝓡 → Seeds A J}
    (hb : Family m w s b k) (hd : (m.vec.pi _).ok d) :
    Family m w s (fun x => add (b x) (d x)) k :=
  { hb with
    seed i e := (hb.cell i).toLaws.knob.add (hb.seed i e)
      ⟨hd i, (hb.cell i).toLaws.state.zero⟩ }

variable [CompleteSpace A] [CellTheory]

section

variable {z : DifferentialLayer.Run A J} (r : Yield w s t b (Fin.last _) z)
include h r

omit h [CompleteSpace A] [CellTheory] [IsUltrametricDist A] [NormedAlgebra 𝓡 A] in
theorem v (i) : s.v.B (z.X i).1 (t.p i) :=
  (r.bound i (Fin.le_last _)).2.2.2.1

omit [CellTheory] in
theorem spread_loc (hf : DifferentialLayer.VPred (w.compactAt k) f) (j) :
    DifferentialLayer.VPred (w.compactAt j) (spread w f z j) := by
  induction j using Fin.reverseInduction with
  | last => rwa [spread_last]
  | cast i ih =>
    have est := (h.cell i).bill h.stock (h.terms.tax_lt_a i)
    rw [spread_push]
    intro a
    have p := h.pref i
    exact ⟨(h.shorter ..).mpr
             ⟨p.push (est.converges (v r i)) (p.h (SPred.pref (r.region.X i)).1) (VPred.pref ih a),
              est.push_slow (v r i)⟩,
          (h.core i).push_core _ (VPred.core ih a)⟩

omit [CellTheory] in
theorem collect_loc (hf : DifferentialLayer.VPred (w.compactAt k) f) (i : Slot J) :
    DifferentialLayer.VPred (w.compactAt i.succ) (collect w f z i) := by
  have a := spread_loc h r hf i.succ
  have b : DifferentialLayer.MPred (w.pref i.succ) (z.F i.succ).1ᵀ := fun _ _ => (r.region.F _).1 ..
  intro j
  exact Stack.Structure.compact_mul h.toStructure ((h.ei _).pref _)
    ((Stack.Structure.compact_inv h.toStructure _).prim ⟨(h.pref i).mulVec b (VPred.pref a) j,
      (h.core i).mulVec_left _ (VPred.core a) j⟩)

theorem spread_bound (hf : s.shift.B f C) (j) :
    s.shift.B (spread w f z j) (C + t.a j) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [spread_last]
    exact hf.mono (le_add_of_nonneg_right (h.terms.a_pos _).le)
  | cast i ih =>
    rw [spread_push]
    intro a
    exact ((h.est i).push 1 1 (v r i) (ih a)).mono (by tiny_linarith [h.terms.room i])

theorem collect_bound (hf : s.shift.B f C) (e : Small t C) (i : Slot J) :
    s.m.B (collect w f z i) (-2 * t.a 0) := by
  have sF : s.F.B (z.F i.succ) (tax (t.p i)) := by
    rw [r.F i (Fin.le_last _)]
    exact ((h.est i).result_bound (r.bound i (Fin.le_last _))).1
  have sf := spread_bound h r hf i.succ
  have b : s.m.B (w.prim ∘ ((z.F i.succ).1ᵀ *ᵥ spread w f z i.succ))
      (tax (t.p i) + (C + t.a i.succ) + t.p i) := by
    rw [← h.prim i]
    intro j
    apply (h.cell i).prim_cost _ _ (by unfold LayerSplice.tilt; split <;> decide)
    simp only [Matrix.mulVec, dotProduct]
    apply Gauge.sum_bound
    intro l _
    have a := h.stock.mul (sF.1 l j) (sf l)
    rw [show 1 + LayerSplice.tilt j + 1 = 2 + LayerSplice.tilt j by ring] at a
    exact a
  rw [collect, h.ei_eq, algebraMap_smul]
  exact (h.stock.pay_m.smul b (h.terms.norm_inv_ell _).le).mono (by
    tiny_linarith [e i, h.terms.room i, h.terms.a_decreasing.antitone (Fin.zero_le i.castSucc)])

end

variable [SolverTheory]

section

variable {m : Mark A} {b : 𝓡 → Batch A J} {f : 𝓡 → DifferentialLayer.Vec A}
  (hb : ∀ x : 𝓡, ‖x‖ < 1 → Ready w s t (b x) (Fin.last _))
  (mb : Family m w s b (Fin.last _)) (mf : m.vec.ok f)
include h hb mb mf

theorem spread_mark (j) :
    m.vec.ok (fun x => spread w (f x) (solve w (b x) k) j) := by
  induction j using Fin.reverseInduction with
  | last => simpa only [spread_last] using mf
  | cast i ih =>
    simp_rw [spread_push]
    exact fun a => (h.est i).push_mark (mb.cell i)
      (h.facts.marked hb mb |>.2.2 i).2.1 (ih a)
      (fun x hx => v (h.facts.yield (hb x hx)) i)

theorem collect_mark :
    (m.vec.pi _).ok (fun x => collect w (f x) (solve w (b x) k)) := by
  intro i
  simp_rw [collect, h.ei_eq, algebraMap_smul, ← h.prim i]
  have laws := mb.cell i
  refine laws.toLaws.vec.smul _ (fun a => laws.prim ?_)
  exact laws.toLaws.sum Finset.univ (fun l _ => laws.mul
    ((h.facts.marked hb mb).1 i.succ |>.1 l a)
    (spread_mark h hb mb mf i.succ l))

theorem step_mark {d : 𝓡 → Seeds A J}
    (md : (m.vec.pi _).ok d)
    (hd : ∀ x : 𝓡, ‖x‖ < 1 → (size h).B (d x) (-t.a 0)) :
    (m.vec.pi _).ok (fun x => update w (b x) (f x) (d x)) :=
  collect_mark h (fun x hx => ready h (hb x hx) (hd x hx)) (family mb md) mf

end

section
variable (r : Req w s t b f C)
include h r

/-- Key gain: the force correction is small even compared to the
smallest seed precision; hence strict contraction. -/
theorem picard :
    Gauge.Picard (size h) (fun d => (size h).B d (-t.a 0))
      (update w b f) 0 (-t.a 0) (t.a 0) := by
  refine Gauge.Picard.analytic (pay h) (h.terms.a_pos _) ?_ ?_
  · intro d md hd
    exact ((Mark.ana.vec.pi _).mp
      (step_mark h (fun _ _ => r.ready) r.const
        (Mark.ana.vec.mpr (.const f)) ((Mark.ana.vec.pi _).mpr md) hd))
  · intro d hd i
    have y := h.facts.yield (ready h r.ready hd)
    exact ⟨(collect_bound h y r.bound r.small i).mono (by tiny_linarith),
      collect_loc h y r.loc i⟩

theorem converges :
    (size h).B (offset w b f) (-t.a 0) ∧
    collect w f (run w b f) = offset w b f ∧
    Tendsto (fun n => (update w b f)^[n] 0) atTop (𝓝 (offset w b f)) :=
  (picard h r).converges rfl

/-- Given a small leaf force, the adjusted batch still qualifies
for the solver. It generates a consistent load, provided all
launch slots were indeed set at the start (as opposed to unsteady
forcing), and the solver leaves these adjusted settings alone. -/
public theorem result : Result w s t b f C := by
  obtain ⟨small, fix, _⟩ := converges h r
  let z := run w b f
  have rd : Ready w s t (batch w b f) k := ready h r.ready small
  have y := h.facts.yield rd
  have loc := spread_loc h y r.loc
  refine ⟨rd, loc, fun j => (spread_bound h y r.bound j).mono ?_, ?_, ?_⟩
  · exact add_le_add le_rfl (h.terms.a_decreasing.antitone (Fin.zero_le _))
  · intro launch seed
    have ez i : z.m i = (b.seed i).1 + collect w f z i := by
      rw [seed i, fix]
      rfl
    have a i : w.init ∘ z.m i = (b.seed i).1 := by
      rw [ez]
      funext l
      rw [Function.comp_apply, Pi.add_apply, map_add]
      have e : w.init ∘ collect w f z i = 0 := by
        rw [collect, Stack.Structure.init_smul h.toStructure (h.ei _)]
        have ip x : w.init (w.prim x) = 0 := by
          rw [← h.init i, ← h.prim i, (h.laws i).init_prim]
        funext j
        simp only [Pi.smul_apply, Function.comp_apply, ip, smul_zero, Pi.zero_apply]
      change (w.init ∘ (b.seed i).1) l + (w.init ∘ collect w f z i) l = _
      rw [e, Pi.zero_apply, add_zero, (launch i).1]
    refine ⟨⟨fun j _ => loc j, fun i _ => spread_push .., fun i _ => ?_, fun i _ => ?_⟩, a⟩
    · rw [a, (launch i).2]
    · rw [a]
      exact ez i
  · rintro rfl
    rw [collect_zero] at fix
    constructor
    · rw [batch, ← fix]
      have e : (fun i => b.seed i + (0, 0)) = b.seed := funext fun _ => add_zero _
      simp only [add, Pi.zero_apply, e]
    · exact funext fun _ => spread_zero ..

end

include h

/-- The force corrector respects the family condition. -/
public theorem marked {m : Mark A} {b : 𝓡 → Batch A J} {f : 𝓡 → DifferentialLayer.Vec A}
    (r : ∀ x : 𝓡, ‖x‖ < 1 → Req w s t (b x) (f x) C)
    (mb : Family m w s b k) (mf : m.vec.ok f) :
    Family m w s (fun x => batch w (b x) (f x)) k ∧
      ∀ j, m.vec.ok (fun x => field w (b x) (f x) j) := by
  have laws := ((mb.cell 0).toLaws.vec.pi (Slot J))
  have step (n : ℕ) :
      (m.vec.pi _).ok (fun x => (update w (b x) (f x))^[n] 0) := by
    induction n with
    | zero => exact laws.zero
    | succ n ih =>
      simp_rw [Function.iterate_succ_apply']
      exact step_mark h (fun x hx => (r x hx).ready) mb mf ih
        (fun x hx => (picard h (r x hx)).runs n)
  have fam : Family m w s (fun x => batch w (b x) (f x)) k :=
    family mb (laws.limit step (fun x hx => (converges h (r x hx)).2.2))
  exact ⟨fam, spread_mark h (fun x hx => (result h (r x hx)).ready) fam mf⟩

local instance : IsUltrametricDist (DifferentialLayer.Mat3 A) :=
  inferInstanceAs (IsUltrametricDist (DifferentialLayer.Vec (DifferentialLayer.Vec A)))

/-- Stability by analytic comparison of the new stress at node zero
as the force varies. -/
public theorem bill {D} (r : Req w s t b f C) (e : Small t (C + D)) :
    s.S.B (stress w (batch w b f) k - stress w b k) (t.q - 2 * t.w 0 - D) := by
  let : CompleteSpace (DifferentialLayer.Mat3 A) := inferInstanceAs
    (CompleteSpace (DifferentialLayer.Vec (DifferentialLayer.Vec A)))
  let u := max C (C + D)
  let g := localize h k s.shift
  let l (x) := (run w b x).S 0
  have small : Small t u := by
    dsimp only [u]
    cases max_choice C (C + D) with
    | inl e' => rw [e']; exact r.small
    | inr e' => rw [e']; exact e
  have rx x (hx : g.B x u) : Req w s t b x u :=
    ⟨r.ready, r.const, hx.2, hx.1, small⟩
  have rig : RigOn l {x | g.B x u} := by
    intro p dp hp
    have fam := marked h (fun x hx => rx _ (hp x hx)) r.const
      (Mark.ana.vec.mpr dp)
    exact Mark.ana.mat.mp ((h.facts.marked (fun x hx => (result h (rx _ (hp x hx))).ready)
      fam.1).2.1 0)
  have cost x (hx : g.B x u) : s.S.B (l x) t.q :=
    (h.facts.yield (result h (rx _ hx)).ready).S_bound _
  have force : g.B f C := ⟨r.bound, r.loc⟩
  have lip : s.S.B (l f - l 0) (t.q + (C - u)) :=
    h.stock.pay_S.lip (pay_localize h _ h.stock.pay_shift) rig cost
      (force.mono (le_max_left ..)) g.zero (by rwa [sub_zero])
  have eq : batch w b 0 = b := ((result h (rx 0 g.zero)).zero rfl).1
  have n : ‖(t.ell 0) ^ 2‖ ≤ Real.exp (-(2 * t.w 0)) := by
    rw [norm_pow, h.terms.norm_ell, sq, ← Real.exp_add, two_mul, neg_add]
  have e := h.stock.pay_S.smul lip n
  change s.S.B ((w.ell 0) ^ 2 • l f - (w.ell 0) ^ 2 • (solve w b k).S 0) _
  have el : l 0 = (solve w b k).S 0 := by simp only [l, run, eq]
  rw [← smul_sub, h.ell_eq, ← map_pow, algebraMap_smul, ← el]
  have uu : C + D ≤ u := le_max_right ..
  exact e.mono (by tiny_linarith)

end PressureFeedback.NonlinearStack.Force

end

end OAI.MathematicalPhysics.NavierStokes
