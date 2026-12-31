module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Signal
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.ReductionToSmoothExecution
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Arrow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.CableStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract

/-!
# Executing arithmetic with pulses

Numerical criterion: `Mounted.bank`.
Coordinates: public `p`, internal `q`, as in `Signal.lean`.

* Internally, mark inputs with passive ink at low strength.
* Using cut removal, the mark identifies an individual transported
  component in the **uncut** evolution.
* The arrow specification of the gate therefore controls each
  component separately.
* Transfer through rescaling, then actually cut.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace VorticityPreparation.LocalizedVorticity.Arithmetic
open scoped FastVector

/-! ## Firing a gate

Here we get the internal calculation running without cuts.
Think of placing a passive mark of a fixed (possibly tiny) strength
on just one input; the tunnel lemma then identifies that component's
contribution at the output. The whole program, including exact
chamber velocity, is the same with each such mark.
-/

section
/-- Numerical margins for running a gate without cuts.
`D` from uncut theorem; `Q` a reserve parameter, much larger
than polynomial prices. In particular the gate error budget for
cuts must beat `1/Q^D`. `P` cost of commands. -/
structure UncutBudget (q : Cell) (D : ℕ) (Q δ P : ℝ) : Prop where
  large : D ≤ Q
  L : q.L ∈ Ioc 0 Q
  V : q.V ∈ Icc 1 Q
  pay : P ≤ Q
  budget : q.gateBudget ≤ ⟨Q, Q, Q, (Q ^ D)⁻¹⟩
  visc : δ ≤ 1 / 2
  speed : δ / q.V ≤ Q
  widen : δ ≤ q.δ
  offset : δ / q.V + Q⁻¹ ≤ q.δ / q.V
  grad : q.δ / q.V ≤ q.V ^ (-0.35 : ℝ)

namespace UncutBudget
variable {q : Cell} {D : ℕ} {Q δ P : ℝ} (f : UncutBudget q D Q δ P)
  {I : Set ℝ} {e : Env}
include f

theorem offsets (he : e.Small q.toRoom δ I) (e' : Env)
    (h : e.Nudge q.toRoom I Q⁻¹ e') :
    e'.Allowed q I :=
  ((he.charged f.L.1).nudge h).weaken f.widen f.offset (f.offset.trans f.grad)

theorem allow (he : e.Small q.toRoom δ I) : e.Allowed q I :=
  f.offsets he e (he.toRegular.self (inv_nonneg.mpr (f.L.1.le.trans f.L.2)))

theorem size {S} (l : ScoreBounds q P S)
    (he : e.Small q.toRoom δ S.I) :
    Track.UncutSize D Q q.toRoom S e q.gateBudget :=
  ⟨f.large, f.L.1, f.L.2, f.V.1, f.V.2,
    l.reg, fun t ht x => (l.bound t ht x).trans f.pay, he.toRegular,
    fun t ht => ((he.charged (B := ∅) f.L.1).speed t ht).mono f.speed,
    fun t => (he.viscosity t).trans f.visc, f.budget⟩

end UncutBudget

abbrev coreRadius (q : Cell) := q.N ^ (0.09 : ℝ)
abbrev gateError (q : Cell) := q.E ^ (-0.015 : ℝ)
/-- Strength of coloring, even a single incoming profile. Set low
enough so even the weakest-level profiles in a restoration instruction
can be thus colored (under its spec). -/
abbrev strength (q : Cell) (floor : ℝ) := floor * q.unit

structure Charge (p q : Cell) (floor : ℝ) : Prop where
  pos : 0 < q.unit
  floor_ok : floor ∈ Ioc 0 1
  cap : 1 ≤ Arrow.cap q
  radius : p.regRad ≤ q.N ^ (0.4 : ℝ)

variable {α : Type} {g : Op} {p q : Cell} {floor : ℝ}
  {d : α × g.Input → R3} {m : α × g.Input → ℂ} {X : α × g.Input → VF}

/-- Ready input. `d` internal. -/
structure Loaded (g : Op) (p q : Cell) (d : α × g.Input → R3) (floor : ℝ)
    (m : α × g.Input → ℂ) (X : α × g.Input → VF) : Prop
    extends Charge p q floor where
  fits : g.fits (Arrow.cap q) floor
  seats (i) : q.Fits (d i) p.regRad
  m_bound (i) : ‖m i‖ ≤ Arrow.cap q
  weights (z) : g.weights (fun i => m (z, i))
  packet (i) : IsPacket p.regRad (X i)
  sup (i) : SupLe (X i) (Arrow.cap q)

def mark {ι : Type} (q : Cell) (m : ι → ℂ) (X : ι → VF) (χ : ι → ℂ) : Wire ι where
  f := X
  ink b := if b then χ else fun i => q.unit * m i

namespace Loaded
variable (h : Loaded g p q d floor m X)
include h

theorem positive : 0 < strength q floor :=
  mul_pos h.floor_ok.1 h.pos

theorem well (i) : WellField q.L (q.pack (d i) (X i)) :=
  (h.seats i).pack_field (h.packet i)

theorem small (i) : SupLe (q.pack (d i) (X i)) (Arrow.cap q) :=
  (h.seats i).sup_pack (h.packet i).supp (h.sup i)

/-- This input is accepted by the specification with arbitrary
coloring up to the stated strength. -/
theorem ready (r : Register) {χ} (hc : ∀ i, ‖χ i‖ ≤ strength q floor) :
    (Arrow.spec q g r).pre (mark q m X χ) := by
  refine ⟨⟨fun i => (h.packet i).mono h.radius, h.sup, ?_⟩, ?_⟩
  · rintro (_ | _) i
    · change ‖(q.unit : ℂ) * m i‖ ≤ _
      rw [norm_mul, Complex.norm_of_nonneg h.pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (h.m_bound i) h.pos.le
    · exact (hc i).trans (mul_le_mul_of_nonneg_right (h.floor_ok.2.trans h.cap) h.pos.le)
  cases g with
  | copy | sum => trivial
  | product =>
    intro z
    have one : m (z, Fin.succ 0) = 1 := h.weights z
    exact show _ * _ = _ from (congrArg (_ * ·) one).trans (mul_one _)
  | restore n κ =>
    have eq (z : α) (i : Fin n) :
        (mark q m X χ).ink false (z, i) = ↑(κ i * q.unit : ℝ) := by
      have hm : m (z, i) = κ i := h.weights z i
      change _ * m (z, i) = _
      rw [hm, Complex.ofReal_mul, mul_comm]
    refine ⟨eq, fun b z i => ?_⟩
    have lo := mul_le_mul_of_nonneg_right (h.fits i).1 h.pos.le
    have nn := h.positive.le.trans lo
    refine le_trans ?_ (le_mul_of_one_le_left nn h.cap)
    cases b
    · rw [eq, Complex.norm_of_nonneg nn]
    · exact (hc _).trans lo

end Loaded

/-- The score certifies the instruction at any marking.
For each such coloring we have an uninterrupted delivery certificate
(`Tunnel`) tied to the arrow contract (`post`). -/
def Marked [Fintype α] (g : Op) (q : Cell) (d : α × g.Input → R3)
    (d' : α × g.Output → R3) (r : Register) (floor Q R : ℝ)
    (S : MotionSchedule) (e : Env) (m : α × g.Input → ℂ) (X : α × g.Input → VF) : Prop :=
  ∀ χ, (∀ i, ‖χ i‖ ≤ strength q floor) →
    let x := mark q m X χ
    ∃ y J, (Arrow.spec q g r).post x y ∧
      Tunnel q S e R q.gateBudget Q (blend q d m X)
        (x.mass q.toRoom (q.port ∘ d))
        (y.mass q.toRoom (fun j => q.port (d' (j.1, g.dst j.2)))) J

/-- Sup budget through an uninterrupted gate. -/
def peak (q : Cell) (Q : ℝ) :=
  max ((Q ^ 10)⁻¹ + q.gateBudget.amp) (q.gateBudget.gain * Arrow.cap q)

namespace Marked
variable [Fintype α] {d' : α × g.Output → R3} {r : Register} {Q R : ℝ} {S : MotionSchedule} {e : Env}
  (h : Marked g q d d' r floor Q R S e m X) (l : Loaded g p q d floor m X)
include h l

theorem traces [KernelTheory] [Chamber.ViscousTheory] :
    let F := blend q d m X
    let z := probe q.toRoom S e F
    let w := wind q.toRoom S e F
    Tracer q.L e.ν w S.a S.b F (peak q Q) (run q.toRoom S e F) ∧
      ∀ i, Tracer q.L e.ν w S.a S.b (q.pack (d i) (X i))
        (peak q Q) (z (q.pack (d i) (X i))) := by
  -- We have full execution even with no marks.
  obtain ⟨_, _, _, t⟩ := h (fun _ => 0) (fun _ => (norm_zero.trans_le l.positive.le))
  constructor
  · exact ⟨t.uncut.plays, run_start ..,
      fun _ ht => (t.bound _ ht).mono (le_max_left ..)⟩
  intro i
  have ride := t.full.test (l.well i)
  refine ⟨ride.toAdvects, probe_start .., fun _ ha => ?_⟩
  refine (t.uncut.gain.bound_at ride.toAdvects ?_ ha).mono (le_max_right ..)
  rw [probe_start]; exact l.small i

end Marked

/-- Localization error in internal coordinates, after division by
the marking strength. -/
def haze (q : Cell) (Q floor : ℝ) :=
  Tunnel.loss q.gateBudget Q (strength q floor * Arrow.cap q) / strength q floor

namespace Marked
variable [Fintype α] {d' : α × g.Output → R3} {r : Register} {Q R : ℝ} {S : MotionSchedule} {e : Env}

private theorem slice {c : ℂ} {a : α} {i}
    (Y : α × g.Edge → VF) (χ : α × g.Input → ℂ)
    (yes : χ (a, i) = c) (no : ∀ j, j ≠ (a, i) → χ j = 0) :
    ∑ j : α × g.Edge, χ (j.1, g.src j.2) • Y j =
      c • ∑ k with g.src k = i, Y (a, k) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    split
    · rename_i eq; rw [eq, yes]
    · rw [no, zero_smul]
      simp; assumption
  · intro b _ hne
    exact Finset.sum_eq_zero (fun _ _ => by rw [no _ (by simp [hne]), zero_smul])
  · simp

/-- Model each transported component separately; no loss for array size.
`z` is passive transport in the chamber without cuts. It is dim
outside and, at the final time, very well localized to the destination
lanes for this component's arrows (e.g., for a product the source
would have **no** such lanes).

We don't need consistency between models `y` for different inputs
`(a, i)`. At this abstraction level (`Marked`), records could
depend on coloring. What's crucial is having a *common* uninterrupted
evolution. -/
theorem model [Chamber.ViscousTheory] [KernelTheory]
    (h : Marked g q d d' r floor Q R S e m X) (l : Loaded g p q d floor m X)
    (a : α) (i : g.Input) :
    let z := probe q.toRoom S e (blend q d m X) (q.pack (d (a, i)) (X (a, i)))
    (∀ t ∈ S.I, Dim q.toRoom R (haze q Q floor) (z t)) ∧
    ∃ y : g.Edge → VF,
      (∀ k, IsPacket (coreRadius q) (y k)) ∧
      (∀ k, Near r (y k) (g.sends (fun j => r.read (X (a, j))) k) (gateError q)) ∧
      SupLe (z S.b - ∑ k with g.src k = i, q.pack (d' (a, g.dst k)) (y k))
        (haze q Q floor) := by
  classical
  intro z
  let c : ℂ := strength q floor
  let χ (j : α × g.Input) := if j = (a, i) then c else 0
  have cn : ‖c‖ = strength q floor := Complex.norm_of_nonneg l.positive.le
  obtain ⟨y, _, effect, t⟩ := h χ (fun j => by
    unfold χ
    split
    · rw [cn]
    · rw [norm_zero]; exact l.positive.le)
  change Effect .. at effect
  have bound := (l.small (a, i)).smul c
  rw [cn] at bound
  -- Compare the uncut transport of the sole colored input
  -- to the terminal sum of all colored outputs.
  have ride := t.ride ((l.well (a, i)).smul c) bound (by
    change ∑ j, χ j • q.pack (d j) (X j) = _
    simp [χ])
  have mass :
      y.mass q.toRoom (fun j => q.port (d' (j.1, g.dst j.2))) true =
        c • ∑ k with g.src k = i, q.pack (d' (a, g.dst k)) (y.f (a, k)) := by
    simp only [Wire.mass, effect.ink]
    exact slice (fun j => q.pack (d' (j.1, g.dst j.2)) (y.f j)) χ
      (ite_eq_left rfl) (fun _ h => ite_eq_right h)
  -- Divide through by the coloring strength.
  have eq s hs := t.full.probe_smul (l.well (a, i)) c (s := s) hs
  constructor
  · intro s hs x hx hr
    have out := ride.2 s hs x hx hr
    rw [eq s hs, Pi.smul_apply, norm_smul, cn, mul_comm] at out
    exact (le_div_iff₀ l.positive).mpr out
  · refine ⟨fun k => y.f (a, k), fun k => effect.packet _, fun k => effect.near _, fun x => ?_⟩
    have est := ride.1 x
    rw [eq _ t.full.time, mass, ← smul_sub, Pi.smul_apply, norm_smul, cn, mul_comm] at est
    exact (le_div_iff₀ l.positive).mpr est

end Marked

end

/-! ## Playing the bank

Assemble the instructions from the internal gate library. Here we
put together:

1. Uninterrupted delivery certificates for marked wires.
2. Length rescaling, transferring to the public experiment.
3. Terminal extraction (estimate against the marked outputs as models).

This gives a numerical criterion for the capabilities of the bank.
-/

section
/-- Numerical hypotheses for the whole construction. Public budgets:

* `R` radius, `W` workspace, `P` pulse cost;
* `B` input budget, `floor` minimum level for storing;
* `C` norm equivalence cost, `ε` edge error.

At internal scales we use

* a motion rig `r`, including a setup for paying for commands;
* `δ` for disturbances, `Q` for the uncut theorem of degree `D`;
* `A` for the minimum-level exponent. -/
structure Mounted (p q : Cell) (s : ℝ) (r : Lens.Rig)
    (R W P B floor C ε : ℝ) (D : ℕ) (Q δ A : ℝ) : Prop where
  outer : Headroom p W B C ε
  signal : SignalBox p q s W P (calm p B) δ r.pay
  uncut : UncutBudget q D Q δ r.pay.P
  charge : Charge p q floor
  weights : B ≤ Arrow.cap q
  data : 1 + C * B ≤ Arrow.cap q
  slack : extractCost * haze q Q floor + gateError q ≤ ε
  noise : 0 ≤ haze q Q floor
  cut : extractCost * haze q Q floor ≤ p.expTail 0.008
  tail : haze q Q floor ≤ p.expTail 0.008
  wide : r.work < s * (W / 2)
  cores : coreRadius q < p.regRad / 2
  pitch : q.P = p.N
  grid : Arrow.Grid q
  regular : q.lean = false
  radius : s * R ≤ 1
  gap : q.E ^ 23 ≤ p.E ^ 24
  length : 0 < q.h
  space : 2 * 2 + q.h * p.regRad < q.L / 2
  separate : 2 * (q.h * p.regRad) < q.N * q.h / 20
  duration : (q.N * r.speed) ^ (-900 : ℝ) ≤ B⁻¹
  degree : A ∈ Icc 1 (Real.log q.V)
  floor_le : q.V ^ (-A) ≤ floor

variable {g : Op}

private theorem edge_inj {k l : g.Edge} (hs : g.src k = g.src l)
    (hd : g.dst k = g.dst l) : k = l := by
  cases g with
  | sum => exact hs
  | _ => exact hd

private theorem fits_mono {a b c d} (hf : g.fits a b) (h : a ≤ c) (h' : d ≤ b) :
    g.fits c d := by
  cases g with
  | sum => exact ⟨hf.1.trans h, hf.2.trans h⟩
  | restore => exact fun i => ⟨h'.trans (hf i).1, (hf i).2⟩
  | _ => trivial

namespace Mounted
variable {p q : Cell} {s : ℝ} {r : Lens.Rig}
  {R W P B floor C ε : ℝ} {D : ℕ} {Q δ A : ℝ}
  (h : Mounted p q s r R W P B floor C ε D Q δ A)
  {α : Type} [Fintype α]
include h

omit [Fintype α] in
private theorem sites {c : α → R3} (hs : Sites p.N p.h (p.E ^ 24) R c) :
    Sites q.P q.h (q.E ^ 23) (2 / 2) (s • c) where
  bound a := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg h.signal.pos.le, div_self (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (hs.bound a) h.signal.pos.le).trans h.radius
  grid a i := by
    obtain ⟨k, hk⟩ := hs.grid a i
    refine ⟨k, ?_⟩
    change s * c a i = _
    rw [hk, h.pitch, h.signal.cell]
    ring
  sep a b hne := by
    refine (mul_le_mul_of_nonneg_left h.gap h.length.le).trans ?_
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg h.signal.pos.le,
      h.signal.cell, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.sep a b hne) h.signal.pos.le

omit [Fintype α] in
private theorem placed {ι : Type} (c : α → R3) (u : ι → R3) :
    place q.h (s • c) u = s • place p.h c u := by
  funext j
  rw [Pi.smul_apply, place, place, Pi.smul_apply, smul_add, smul_smul, h.signal.cell]

private theorem seats {d : α → R3} (hs : Seated q 2 (s • d)) (i) :
    q.Fits ((s • d) i) p.regRad :=
  ⟨h.uncut.L.1, h.length, (add_le_add_left (hs.inside i) _).trans_lt h.space⟩

private theorem fit {d : α → R3} (hs : Seated q 2 (s • d)) (i) :
    p.Fits (d i) p.regRad :=
  h.signal.toZoom.fit (h.seats hs i)

variable {d : α × g.Input → R3} {d' : α × g.Output → R3}

/-- All edges out of one lane have disjoint destinations. -/
private theorem patches (hs : Seated q 2 (s • d')) (a : α) (i : g.Input) :
    Patches p p.regRad (fun k => d' (a, g.dst k)) {k | g.src k = i} where
  pos := h.outer.radius
  period := h.outer.period
  length := pos_of_mul_pos_right (h.signal.cell ▸ h.length) h.signal.pos.le
  fits k _ := h.fit hs _
  sep k hk l hl ne := by
    have e := (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
    have dist := h.separate.trans_le
      (hs.sep (a, g.dst k) (a, g.dst l) (fun eq => ne (edge_inj e (congrArg Prod.snd eq))))
    rw [h.signal.cell, Pi.smul_apply, Pi.smul_apply, dist_smul₀,
      Real.norm_of_nonneg h.signal.pos.le, mul_assoc, mul_left_comm] at dist
    exact lt_of_mul_lt_mul_left dist h.signal.pos.le

variable {reg : Register}

omit h [Fintype α] in
private theorem edge_via {b : ℝ} {w} {z : α} {i} {k}
    (hk : g.src k = i) :
    g.edge p d' b w z k =
      Patches.extract p p.regRad (fun l => d' (z, g.dst l)) (w (z, i) b) k := by
  rw [Patches.extract, Op.edge, hk]

/-- Actually extract the components of the uncut solution, and
control the remainders. For this we use models as in `Marked.model`,
rescaled back to public coordinates. -/
private theorem readout
    {a b} {X : α × g.Input → VF} {w : α × g.Input → ℝ → VF}
    (hs : Seated q 2 (s • d'))
    (hf : ∀ i, WellField p.L (w i b))
    (hmodel : ∀ z i, ∃ y : g.Edge → VF,
      (∀ k, IsPacket (coreRadius q) (y k)) ∧
      (∀ k, Near reg (y k) (g.sends (fun j => reg.read (X (z, j))) k) (gateError q)) ∧
      SupLe (w (z, i) b - ∑ k with g.src k = i, p.pack (d' (z, g.dst k)) (y k))
        (haze q Q floor))
    (hext : ∀ i, ∀ t ∈ Icc a b, ∀ x ∈ perBox p.L, W / 2 ≤ ‖x‖ →
      ‖w i t x‖ ≤ p.expTail 0.008) :
    Performance g p reg W ε d' a b X w where
  exterior := hext
  state z k := by
    rw [Op.edge]
    exact IsPacket.weak (Port.extract_isPacket _ h.outer.radius (hf _).toSol)
  arrow z k := by
    obtain ⟨y, pack, near, est⟩ := hmodel z (g.src k)
    have core := (h.patches hs z (g.src k)).extract_model h.cores (hf _).cont
      (fun l _ => (pack l).supp) est
      (i := k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    rw [edge_via (k := k) rfl]
    exact (core.trans (near k)).mono h.slack
  tail z i := by
    obtain ⟨y, pack, _, est⟩ := hmodel z i
    have hp := h.patches hs z i
    have disc := hp.discard (hf _).cont (hf _).per h.noise
      (hp.tail_of_model h.cores (fun k _ => (pack k).supp) est)
    rw [Op.discard]
    convert disc.mono h.cut using 2
    rw [Patches.stack]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [edge_via (Finset.mem_filter.mp hk).2]

variable [KernelTheory] [Chamber.ViscousTheory]

/-- Smooth performance: `e` public, `e'` internal, with exact
matching (`pair`). -/
private theorem play {S : MotionSchedule} {H : Command} {e e' : Env} {m X}
    (marked : Marked g q (s • d) (s • d') reg floor Q r.work S e' m X)
    (load : Loaded g p q (s • d) floor m X)
    (pair : Coupled p q s H e S.a S.b e'.ν (S.drift e'))
    (hs : Seated q 2 (s • d')) :
    ∃ u w, Wake p d S.a S.b H e m X (peak q Q) u w ∧
      Performance g p reg W ε d' S.a S.b X w := by
  obtain ⟨active, tracer⟩ := marked.traces load
  refine ⟨_, _, pair.wake active tracer, h.readout hs ?_ ?_ ?_⟩
  · intro i
    have t := pair.tracer (tracer i) (h.signal.toZoom.pack _ _)
    exact t.slice (right_mem_Icc.mpr pair.le)
  · intro z i
    obtain ⟨y, pack, near, est⟩ := (marked.model load z i).2
    refine ⟨y, pack, near, fun x => ?_⟩
    have bound := est (s • x)
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      h.signal.toZoom.pack, showAt] using bound
  · rintro ⟨z, i⟩ t ht x hx hout
    refine ((marked.model load z i).1 t ht _ (h.signal.toZoom.box hx) ?_).trans h.tail
    rw [norm_smul, Real.norm_of_nonneg h.signal.pos.le]
    exact h.wide.trans_le (mul_le_mul_of_nonneg_left hout h.signal.pos.le)

/-- From the arrow library, obtain smooth performance of every instruction.
The command obeys the given field restriction and the same cost and timing
bounds in every run of the program. -/
theorem bank {fields : Set (R3 → R3)} (move : MapsTo (shrink s) r.pay.A fields)
    (law : Track.UncutLaw D) (lib : Arrow.Library q r 2 reg) :
    SmoothBankFor p reg R W B floor C ε
      (fun a b => PotentialSynthesis.ScoreOn a b Motion.refl r.pay.β
        (Metric.closedBall 0 (8 * W)) fields P P) := by
  intro α _ g c u v a b hs hu hv fits dur
  rw [← h.pitch] at hu hv
  have input := lib.seats h.regular h.grid (h.sites hs) hu
  have output := lib.seats h.regular h.grid (h.sites hs) hv
  have exe := lib.build A h.regular h.grid (h.sites hs) hu hv h.degree
    (fits_mono fits h.weights h.floor_le) ⟨h.duration.trans dur.1, dur.2⟩
  rw [h.placed] at input output
  rw [h.placed, h.placed] at exe

  -- The public program.
  let d := place p.h c u
  obtain ⟨cable, rfl, rfl, hw, post⟩ := exe
  obtain ⟨bounds, H, score, fn⟩ := h.signal.deliver move hw.performs
  refine ⟨H, peak q Q, score, bounds.le, h.fit input, h.fit output, ?_⟩

  -- Works for arbitrary environment and input.
  intro e m X he hm mw pkt sup
  obtain ⟨e', he', pair⟩ := fn e he
  have load : Loaded g p q (s • d) floor m X :=
    ⟨h.charge, fits_mono fits h.weights le_rfl, h.seats input,
      fun i => (hm i).trans h.weights, mw, pkt, fun i => (sup i).mono h.data⟩
  refine h.play ?_ load pair output
  intro χ hc
  have ready := load.ready reg hc
  exact ⟨_, _, post e' _ (h.uncut.allow he') ready,
    hw.tunnel law (h.uncut.size bounds he') (h.uncut.offsets he')
      bounds.div ready rfl⟩

end Mounted

end

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
