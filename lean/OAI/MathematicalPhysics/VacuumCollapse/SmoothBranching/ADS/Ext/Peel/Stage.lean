module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Shine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Peeling a stage of a solver

At a solver evaluation and a packet boundary. Re-introduce all waves
after the boundary into the bed metric, and transport plate vs
energy-graph comparisons with them. For the transport we require a high
premium on the suffix being peeled.

Contract: `Peel.Theory`.

## Reading guide for peeling

Source: ADS breact, *Localization and successive passes*
("To peel the layer means to substitute ..."), together with
bchirp, *Elimination and restoration*, *The optical equation*.
This part is conditional on the solver and its audit; it is also
abstracted from the passes. Here a "stage" just means a part of the
stack (not a stage of the global construction).

In more detail:

* One has a bed metric, still carrying a list of wave prescriptions,
  fastest-first. Compile and evaluate the solver, retaining an
  effective density and an effective optical Hamiltonian, on top
  of that same bed. This is the terminal cut.
* Peel a suffix. At the earlier cut some slower waves are included
  into the literal metric. The faster prescriptions remain:
  we still have effective quantities for the reduced list, on top
  of that changed bed. This is literally a branch of the solver
  evaluation, freezing clocks of the peeled waves at shift zero.
  In particular still governed by a `Score.Bill` from the same
  receipts (`Score.Audit.layer`); no need for a new formal solve
  or to propagate errors through later solving to see this.
* What matters is how **accuracies** at the terminal cut propagate
  to here. Two independent uses of the audit:
  * `Dirty`: vacuum, via recovery (`Score.Audit.price_cut`).
    This realizes the locality phenomenon through cuts in
    bchirp, *Local dependence on residuals*, as a local price
    estimate on a zone, not formulas with independent residual
    inputs. Allows also for paying wave-size waste.
  * `Stage`: optics. Given a target to which we compare the
    terminal energy graph, we move that target graph along with
    peeling (restore the comparison). On zones with good angular
    clearance (`Show.Clear`) the comparison accuracy is
    preserved. See `Reserve.Move`, conclusion of obtaining a
    `Bridge`. Repair for incidence is separate, not here.

The optical restoration follows the actual canonical composition
idea: it matters that we have an actual canonical map capturing
all intervening changes to the target. We organize it instead
at graph level throughout (no need to elicit an explicit final
elliptic multiplier between Hamiltonians). And we maintain that
map in the simpler class preserving physical time:

* See `R.Silo.Plate`: plate = static energy graph + exact
  homogeneous canonical map (stored as a mixed generating
  function). The plate's target is the graph moved by this map.
  Keep the static graph **exactly** fixed and update the plate.
* Each wave averaging comes with an interpolation and generator.
  This is still in extended phase space, not time preserving!
  But for transporting plates we convert to a generator for the
  reduced graph evolution: just restrict generator to evolving
  shell. Thus plates stay plates; drift error transfers to the
  reduced circuit via transversality. Here `Path.bridge` applies
  the Plate results backwards, with sphere localization for the
  comparisons.
* `Silo.Foyer.Frame`: healthy metric as reference for handling
  shells even with optical corrections. Taking graph at a cut as
  actual `K` function (including near the incidence region),
  and through each interpolation as well.
* `Shine`: through the peel we need sharp regularity. Once we
  are at a cut, the widths we suffer reflect the **remaining slow
  oscillations in the field**, not the faster ones stored in its
  prescription; this follows from grammar before the relevant
  suffix. We use that for interpolation data too (sharp width
  informs the carrying of plates), and jointly in an auxiliary
  variable. Quiet zones and rigid-motion symmetries also persist.

Changes have a high price throughout, even in waste. Its budget
(`m`) can still be much cheaper than specific high accuracies
being preserved. The bridge is composable without losses; in
particular no subdivision of buffers needed over numerous waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Carry of comparisons through a peel

Peeling: re-incorporate a suffix of the waves already solved into
the slowly varying metric. This handles just the optical comparison
from energy graph to energy graph. Arranged as a transitive relation,
to avoid accumulating losses as we peel many waves and (in the
application) correct the earlier waves between peels.

Uses the Plate carrying theorem, along the homotopy of Hamiltonians
**backwards**, given half-way data of energy graph paths and generators.
-/

section

open ZoomCalc Plate Filter

variable [Zoom]

/-- Which sphere points are assured a propagation of fit on their
sphere neighborhood, where we must preserve stationarity, and which
periods we must keep between snapshots. -/
structure Reserve where
  clear : K → Pt K → Prop
  still : K → Pt K → Prop
  period : K → K → K → K → Prop

def Flat (p : Plate K) (z : Pt K) : Prop :=
  ∀ᶠ x in nhdsZ z, p.S x = 0

/-- Working with error `e` (or any lower price) on `disc w`. -/
structure Reserve.Move (R : Reserve) (p w e : ℝ) (f g : Family K) (P Q : Suite K) : Prop where
  same (v) : (Q v).H = (P v).H
  s (v) : Paid p ((Q v).S - (P v).S)
  target (v) : Paid p ((Q v).target - (P v).target)
  fit {v z d} : z ∈ sphere → d ≤ e → R.clear v z →
    Fits (P v) (f v) d (sphere ∩ disc w z) → Fits (Q v) (g v) d (sphere ∩ disc w z)
  flat {v z} : z ∈ band → R.still v z → Flat (P v) z → Flat (Q v) z
  keep {u v t θ} : R.period u v t θ → Alike t θ (P u) (P v) → Alike t θ (Q u) (Q v)

/-- Can carry comparisons from one family of energy graphs to another. -/
def Bridge (R : Reserve) (B p w e : ℝ) (f g : Family K) : Prop :=
  ∀ ⦃P⦄, Works B P → ∃ Q, Works B Q ∧ R.Move p w e f g P Q

variable {R : Reserve} {B p w e : ℝ} {f g h : Family K}

theorem Bridge.trans (h₁ : Bridge R B p w e f g) (h₂ : Bridge R B p w e g h) :
    Bridge R B p w e f h := by
  intro P hp
  obtain ⟨Q,hq,m⟩ := h₁ hp
  obtain ⟨S,hs,n⟩ := h₂ hq
  exact ⟨S, hs, {
    same := fun _ => (n.same _).trans (m.same _)
    s := fun _ => (n.s _).sub_trans (m.s _)
    target := fun _ => (n.target _).sub_trans (m.target _)
    fit := fun hz le c u => n.fit hz le c (m.fit hz le c u)
    flat := fun hz q u => n.flat hz q (m.flat hz q u)
    keep := fun q u => n.keep q (m.keep q u)
  }⟩

/-- Just absorb the difference at high price. -/
theorem Bridge.error (hp : ∀ v, ∀ z ∈ sphere, Price e (f v z - g v z)) :
    Bridge R B p w e f g := by
  intro P hP
  exact ⟨P, hP, {
    same := fun _ => rfl
    s := fun _ => by rw [sub_self]; exact Paid.zero
    target := fun _ => by rw [sub_self]; exact Paid.zero
    fit := fun _ le _ u z hz => (u z hz).sub_trans ((hp _ z hz.1).mono le)
    flat := fun _ _ => id
    keep := fun _ => id
  }⟩

theorem Bridge.refl : Bridge R B p w e f f :=
  Bridge.error (fun _ _ _ => by rw [sub_self]; exact Price.zero)

theorem sphere_band : sphere ⊆ band := by
  intro z hz
  change ∑ i, z.2 i * z.2 i = 1 at hz
  constructor
  · intro i
    have h : z.2 i * z.2 i ≤ 1 := hz ▸
      Finset.single_le_sum (fun j _ => mul_self_nonneg (z.2 j)) (Finset.mem_univ i)
    exact Price.one.of_abs_le (by rw [← sq_le_sq, one_pow, sq]; exact h)
  · intro high
    apply (ExactPrice.one (A := K)).low
    rw [← hz]
    exact High.sum fun i _ => zero_add (0 : ℝ) ▸ (high.apply i).mul (high.apply i)

theorem Bridge.error_band (hp : ∀ v, Paid e (f v - g v)) : Bridge R B p w e f g :=
  Bridge.error (fun v _ hz => hp v _ (sphere_band hz))

theorem Flat.dst {q : Plate K} {z} (h : Flat q z) : dst q.S z = z := by
  have h0 : dp q.S z = 0 := by
    funext i
    exact ((HasDifZ.const 0).congr (EventuallyEq.symm h)).difZ
  have e : (Fin.cons 0 0 : Fin 4 → K) = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  rw [Plate.dst, h0, e, add_zero]

theorem Flat.carry {q : Plate K} {z} (h : Flat q z) (hz : z ∈ band)
    {G a b m} (hb : Price 0 b) (hq : Carried B m q G a)
    (hquiet : ∀ᶠ x in nhdsZ z, ∀ s, Price 0 s → G s x = 0) :
    Flat (carry q G a b) z := by
  filter_upwards [h, eventually_eventually_nhdsZ h, disc_mem_nhdsZ 0,
    eventually_eventually_nhdsZ hquiet] with y hy hf hi hq'
  refine (hq.kept hb (band_subset_slit (disc_subset_band hz le_rfl hi)) ?_).trans hy
  rw [Flat.dst hf]
  exact fun s hs => hq'.mono (fun _ h' => h' s hs)

/-- Carry backwards through the graph homotopy. -/
theorem Bridge.carry [Plate.Theory] [CarryTheory] {G L : K → Family K} {m}
    (hB : 0 < B) (hm : 100*B ≤ m)
    (hw : 0 ≤ w) (hw' : w ≤ m - 10*B) (hp : p ≤ m - 10*B)
    (hG : Streams B m G) (hL : Streams B 0 L)
    (hclear : ∀ v z, z ∈ sphere → R.clear v z →
      ∀ s, Price 0 s → ∀ x ∈ sphere ∩ disc w z, Price e (Plate.error (L v) (G v) s x))
    (hquiet : ∀ v z, z ∈ band → R.still v z →
      ∀ᶠ x in nhdsZ z, ∀ s, Price 0 s → G v s x = 0)
    (hlike : ∀ u v t θ, R.period u v t θ →
      ∀ s, Price 0 s → Like t θ (G u s) (G v s)) :
    Bridge R B p w e (fun v => L v 1) (fun v => L v 0) := by
  intro P hP
  have car v := carried hB hm (hP.valid v) (hG.at_v v) Price.one
  refine ⟨_, carry_works hB hm Price.one Price.zero hP hG, {
    same := fun _ => rfl
    s := fun v => ((car v).change_S Price.zero).mono hp
    target := fun v => ((car v).change_target Price.zero).mono hp
    flat := fun hz q h => h.carry hz Price.zero (car _) (hquiet _ _ hz q)
    keep := fun per sim =>
      ⟨carry_equiv hB hm Price.one Price.zero (hP.valid _) (hP.valid _)
        (hG.at_v _) (hG.at_v _) sim.mix (hlike _ _ _ _ per), sim.graph⟩
    fit := ?_ }⟩

  intro v z d hz hd hc
  exact (car v).fits_sphere Price.zero hz hw hw' (hL.at_v v)
    (fun s hs x hx => (hclear _ _ hz hc s hs x hx).mono hd)

/-! ## From path data on extended phase space -/

section

/-- A single homotopy of Hamiltonians `H` and generator `J`, solving
the evolution equation through the needed aperture. Here and in
`Passage.Claim.homotopy` that equation is on *extended* phase space.

`g` is a reference metric for selecting the energy graph. It plays
no other role, and in particular needn't change along the path.
`s=0` is the oscillatory endpoint (sitting at one fixed phase).
`s=1` is the averaged end. We peel by moving **backwards**. -/
structure Path (R : Reserve) (b a w m e : ℝ)
    (g : K → Prize.BedFn K) (H J : K → K → FullFn K) : Prop where
  frame (v s) : Price 0 s → Prize.Frame b a (g v) (H v s)
  central (v s) : Price 0 s → Central (H v s)
  euler (v s) : Price 0 s → ∀ x ∈ fullBand, difZ (J v s) x (OpticK.euler x) = J v s x
  joint : Joint b (fun v => Prize.N (g v))
  hol_H (x) : x ∈ strips4 → Hol (unpack H) (disc b x)
  hol_J (x) : x ∈ strips4 → Hol (unpack J) (disc b x)
  lifts_H : LiftsOn (unpack H) strips4
  lifts_J : LiftsOn (unpack J) strips4
  price_J (v s) : Price 0 s → ∀ x ∈ fullBand, Price m (J v s x)
  error (v z) : z ∈ sphere → R.clear v z →
    ∀ s, Price 0 s → ∀ y ∈ sphere ∩ disc w z,
      ∀ τ, Price w (τ + Prize.N (g v) y) → Price e (error4 (H v) (J v) s (hang y τ))
  still (v z) : z ∈ band → R.still v z →
    ∀ y ∈ disc w z, ∀ τ, Price 0 τ → ∀ s, Price 0 s → J v s (hang y τ) = 0
  like {u v t θ} : R.period u v t θ → ∀ s, Price 0 s →
    Pushes t θ (g u) (g v) ∧ Like4 t θ (H u s) (H v s) ∧ Like4 t θ (J u s) (J v s)

variable {b a m : ℝ} {bed : K → Prize.BedFn K} {H J : K → K → FullFn K}
  [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory]

attribute [local irreducible] Prize.N

theorem Path.peels (h : Path R b a w m e bed H J) :
    PeelsGroup b m (fun v _ => Prize.N (bed v)) H J where
  at_v v := {
    shell := fun s hs => (h.frame v s hs).shell
    euler_H := h.central v
    euler_J := h.euler v
    price := h.price_J v
    lifts_H := h.lifts_H.comp (.pair (.const v) .id) (fun _ hx => hx)
    lifts_J := h.lifts_J.comp (.pair (.const v) .id) (fun _ hx => hx)
    hol_H := fun x hx => (h.hol_H (v,x) hx).comp (.pair (.const v) .id)
      fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩
    hol_J := fun x hx => (h.hol_J (v,x) hx).comp (.pair (.const v) .id)
      fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩
    lifts_N := h.joint.lifts.comp (.pair (.const v) (.snd .id)) (fun _ hx => hx.2)
    hol_N := fun x hx => (h.joint.hol (v,x.2) hx.2).comp (.pair (.const v) (.snd .id))
      fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy.snd⟩
  }
  lifts_H := h.lifts_H
  lifts_J := h.lifts_J
  hol_H := h.hol_H
  hol_J := h.hol_J
  lifts_N := h.joint.lifts.comp (.pair (.fst .id) (.snd (.snd .id))) (fun _ hx => hx.2)
  hol_N x hx := (h.joint.hol (x.1,x.2.2) hx.2).comp (.pair (.fst .id) (.snd (.snd .id)))
    fun _ hy => by rw [disc_prod]; exact ⟨hy.fst, hy.snd.snd⟩

variable [Plate.ShellTheory] [Plate.PeelTheory]

private theorem Path.equiv (h : Path R b a w m e bed H J)
    {u v t θ} (hp : R.period u v t θ) {s} (hs : Price 0 s) :
    Like t θ (generator (fun _ => Prize.N (bed u)) (H u) (J u) s)
      (generator (fun _ => Prize.N (bed v)) (H v) (J v) s) := by
  have ha := reduced (h.peels.at_v u)
  have hb := reduced (h.peels.at_v v)
  obtain ⟨hg,hH,hJ⟩ := h.like hp _ hs
  refine like_of_band (ha.stream_generator.conic _ hs) (hb.stream_generator.conic _ hs) ?_
  intro z hz
  have eq : energy (fun _ => Prize.N (bed v)) (H v) s (rigid t θ z) =
      energy (fun _ => Prize.N (bed u)) (H u) s z :=
    hH.read_band hg hz
  rw [ha.on_band hs hz, hb.on_band hs (rigid_band hz t θ), Plate.shell, eq, hang_rigid]
  exact hJ _ ((h.frame u s hs).band_read hz)

theorem Path.bridge [Plate.CarryTheory] [Plate.Theory]
    (h : Path R b a w m e bed H J)
    (hB : 0 < B) (hb : 100*b ≤ B) (hm : 100*B ≤ m)
    (hw : 0 ≤ w) (ha : w ≤ a) (hw' : w ≤ m - 10*B) (hp : p ≤ m - 10*B) :
    Bridge R B p w e (fun v => Prize.read (bed v) (H v 1))
      (fun v => Prize.read (bed v) (H v 0)) := by
  let N (v _ : K) := Prize.N (bed v)
  let L (v : K) := energy (N v) (H v)
  let G (v : K) := generator (N v) (H v) (J v)
  obtain ⟨hL,hG⟩ := reduced_group h.peels
  refine Bridge.carry (G := G) (L := L) hB hm hw hw' hp (hG.mono hb le_rfl)
    (hL.mono hb le_rfl) ?_ ?_ (fun _ _ _ _ p _ hs => h.equiv p hs)
  · intro v z hz hc s hs y hy
    have hyb := sphere_band hy.1
    refine ((reduced (h.peels.at_v v)).error_iff hs hyb).mpr
      (h.error _ _ hz hc _ hs _ hy _ ?_)
    rw [neg_add_eq_sub]
    exact ((h.frame v s hs).price_read hyb).sub_symm.mono ha
  · intro v z hz q
    filter_upwards [disc_mem_nhdsZ w] with y hy
    have hyb := disc_subset_band hz hw hy
    intro s hs
    exact ((reduced (h.peels.at_v v)).on_band hs hyb).trans
      (h.still _ _ hz q _ hy _ ((h.frame v s hs).exact_read hyb).price.neg _ hs)

end

end

/-! ## Main API -/

section

open ZoomCalc Set Raw Score Plate

namespace Show

variable [Zoom] {t : Tune} {σ β : Type} [Finite σ] (d : Show t σ β)

/-- Peeling from the end to `s`, paying width `B` on plates, premium `m`. -/
structure Stage (s : Set t.Packet) (b B m : ℝ) : Prop extends d.OK where
  width : d.Width b s
  pay : 100*b ≤ B
  ceiling : B ≤ d.world.w
  budget : 10^7 * d.world.w ≤ m
  room : m ≤ d.world.e
  premium : ∀ v a, a ∉ t.cut s → (d.receipts v a 0).Premium d.world m
    ((d.receipts v).previous d.world a 0)
  lit : ∀ v a, a ∉ t.cut s → (d.receipts v a 0).pilot.Lit d.world

/-- Propagation criterion for fit through a note. Clearance is against
the *terminal* bed metric throughout. -/
def Clear (a : t.Note) (v : K) (z : Pt K) : Prop :=
  (∀ x ∈ disc d.world.w z.1, d.Silent a v x) ∨
  ∀ y ∈ sphere ∩ disc d.world.w z, ∀ τ,
    Price d.world.w (τ + Prize.N (d.g univ v) y) →
    (d.receipts v a 0).pilot.device.χ (hang y τ) = 1

def reserve (s : Set t.Packet) : Reserve where
  clear v z := ∀ a ∉ t.cut s, d.Clear a v z
  still v z := ∀ x ∈ disc d.world.w z.1, d.Quiet (t.cut s) v x
  period := d.Period

/-- Cost and transport between two cuts, from the second argument
to the first. Quiet and period properties for endpoints themselves
already follow with no premium hypothesis (see `Shine`). -/
structure Between (R : Reserve) (B p : ℝ) (u u' : Set t.Note) : Prop where
  bed (v) : Price p (d.g u v - d.g u' v)
  density (v) : Price p (d.eff u v - d.eff u' v)
  action (v) : PriceOn fullBand p (d.action u v - d.action u' v)
  bridge : Bridge R B p d.world.w d.world.e (d.graph u') (d.graph u)

end Show

class Theory : Prop where
  peel : ∀ [Zoom] {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β} {s b B m},
    d.Stage s b B m →
    d.Between (d.reserve s) B (m - 10^6 * d.world.w) (t.cut s) univ

namespace Show

namespace Stage
export Peel.Theory (peel)
end Stage

variable [Zoom] {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β}
  {R : Reserve} {B p : ℝ} {u u' u'' : Set t.Note}

theorem Between.refl : d.Between R B p u u where
  bed _ := by rw [sub_self]; exact Price.zero
  density _ := by rw [sub_self]; exact Price.zero
  action _ := by rw [sub_self]; exact PriceOn.zero
  bridge := Bridge.refl

theorem Between.trans (h : d.Between R B p u u') (k : d.Between R B p u' u'') :
    d.Between R B p u u'' where
  bed v := (h.bed v).sub_trans (k.bed v)
  density v := (h.density v).sub_trans (k.density v)
  action v := (h.action v).sub_trans (k.action v)
  bridge := k.bridge.trans h.bridge

theorem Stage.paid [Theory] [ShineTheory]
    [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]
    {s b m} (h : d.Stage s b B m) (v) :
    Paid (m - 10^6 * d.world.w) (d.graph (t.cut s) v - d.graph univ v) := by
  intro z hz
  exact (h.toOK.shining h.width).graph_price (h.toOK.terminal h.width) hz
    fun _ hτ => h.peel.action v _ (Prize.hang_band hz hτ)

end Show

end

/-!
## Provider: interpolation material from the audit

The `ham`, `gen` at a note are the `Avg.Passage` family from the
one-axis averaging equation at clock shift zero. We will eventually
work in real scalars, using that everything is real on the phase
band of interest (`fullBand`, where the extended momentum has exact
price zero).

For reality as well as Euler identities and the final rigid-motion
comparisons, we just use that any `Rotate.EvalMatch` symmetry of the
solver evaluation gives us the symmetry throughout interpolation.

For regularity we track the width jointly even with the spectator,
so `Open` data (`Shine`) rather than just the one-axis certificate in
the audit.
-/

section
namespace Show

open ZoomCalc Set Raw Score Plate Rotate

variable [Zoom] {t : Tune} {σ β : Type} [Finite σ] {d : Show t σ β} {a : t.Note} {b : ℝ} {v : K}

/-- The moving Hamiltonian. -/
private def ham (d : Show t σ β) (a : t.Note) (v r : K) : OH :=
  freeze ((d.P a v).ham (d.J a v) r) 0

/-- The moving generator. -/
private def gen (d : Show t σ β) (a : t.Note) (v r : K) : OH :=
  freeze ((d.P a v).gen r) 0

private theorem ham_zero : d.ham a v 0 = d.action (Iio a) v := by
  rw [ham, Avg.Passage.ham_zero, freeze_J_zero]

private theorem Silence.gen_zero {z} (h : d.Silence a v z) (r) : d.gen a v r z = 0 := by
  simp only [gen, freeze, Avg.Passage.gen, Finset.sum_apply, Pi.smul_apply, h.G, smul_zero,
    Finset.sum_const_zero]

private theorem Open.lifts (h : d.Open b a) {z} (hz : z ∈ fullBand) :
    Lifts (fun θ => d.J a v (θ,z)) :=
  h.well.lifts.comp (f := fun θ => (v,θ,z)) (.pair (.const _) (.pair .id (.const _))) (fun _ _ => hz)

private theorem Mirrored.step [IntegrationTheory] {φ c v'} (h : d.Mirrored φ c v v')
    (o : d.Open b a) (r) :
    PhaseMatch φ fullBand c 2 (d.ham a v r) (d.ham a v' r) ∧
    PhaseMatch φ fullBand c 1 (d.gen a v r) (d.gen a v' r) := by
  obtain ⟨_,h⟩ := h
  have p := h.passage a (Mirrors.zero _)
  have m := (h.ham (isLowerSet_Iio a)).focus (Mirrors.zero _) a
  exact ⟨(p.ham m (fun _ => o.lifts) r).freeze (Mirror.zero _),
    (p.gen r).freeze (Mirror.zero _)⟩

private abbrev bundle (F : K → K → OH) (x : K × K × Full K) := F x.1 x.2.1 x.2.2

private theorem freeze_well {F : K → OP (t.key a)}
    (h : Avg.Well b {x | x.2.2 ∈ fullBand} (Function.uncurry F)) (θ) :
    Avg.Well b strips4 (bundle (fun v _ => freeze (F v) θ)) := by
  let f (x : K × K × Full K) := (x.1,θ,x.2.2)
  constructor
  · exact h.lifts.comp (f := f)
      (.pair (.fst .id) (.pair (.const _) (.snd (.snd .id)))) (fun _ hx => hx.2)
  · intro x hx
    refine (h.hol (f x) hx.2).comp (f := f)
      (.pair (.fst .id) (.pair (.const _) (.snd (.snd .id)))) ?_
    intro y hy
    simp only [f, disc_prod]
    exact ⟨hy.fst, mem_disc_self, hy.snd.snd.fst, hy.snd.snd.snd⟩

private theorem mean_well [GenericTheory] [IntegrationTheory] {F : K → OP (t.key a)}
    (h : Avg.Well b {x | x.2.2 ∈ fullBand} (Function.uncurry F)) (hb : 0 ≤ b) :
    Avg.Well b strips4 (bundle (fun v _ => Clock.mean (F v))) where
  lifts := by
    apply LiftsOn.integralZ_finite
    exact h.lifts.comp
      (f := fun p : (K × K × Full K) × Clock (t.key a) => (p.1.1,p.2,p.1.2.2))
      (.pair (.fst (.fst .id)) (.pair (.snd .id) (.snd (.snd (.fst .id)))))
      (fun _ hx => hx.1.2)
  hol x hx := by
    intro p hp hs
    apply arc_integralZ_finite
    · exact fun θ _ => (freeze_well h θ).hol x hx hp hs
    · intro i hi
      have hz := band_disc hb hx.2 (hs hi).snd.snd
      exact h.lifts.comp (f := fun θ => ((p i).1, θ, (p i).2.2))
        (.pair (.const _) (.pair .id (.const _))) (fun _ _ => hz)

private theorem Open.gen_well (h : d.Open b a) :
    Avg.Well b strips4 (bundle (d.gen a)) := by
  have cap v : (d.P a v).cap = d.degree := rfl
  unfold bundle
  simp only [gen, freeze, Avg.Passage.gen, cap, Finset.sum_apply, Pi.smul_apply]
  constructor
  · exact .sum fun ℓ _ => ((LiftsOn.id.snd.fst).pow _).smul (freeze_well (h.G ℓ) 0).lifts
  · exact fun x hx => .sum fun ℓ _ =>
      (Hol.id.snd.fst.pow _).smul ((freeze_well (h.G ℓ) 0).hol x hx)

private theorem inert_well {F : K → OH}
    (h : Avg.Well b {x | x.2 ∈ fullBand} (Function.uncurry F)) :
    Avg.Well b strips4 (bundle (fun v _ => F v)) := by
  let f (x : K × K × Full K) := (x.1,x.2.2)
  constructor
  · exact h.lifts.comp (f := f) (.pair (.fst .id) (.snd (.snd .id))) (fun _ hx => hx.2)
  · intro x hx
    refine (h.hol (f x) hx.2).comp (f := f) (.pair (.fst .id) (.snd (.snd .id))) ?_
    intro y hy
    rw [disc_prod]
    exact ⟨hy.fst, hy.snd.snd⟩

private theorem Open.ham_well [GenericTheory] [IntegrationTheory]
    (h : d.Open b a) (hb : 0 ≤ b) : Avg.Well b strips4 (bundle (d.ham a)) := by
  have cap v : (d.P a v).cap = d.degree := rfl
  have hm := mean_well h.well hb
  have hf := freeze_well h.well 0
  unfold bundle ham
  simp only [Avg.Passage.ham, Avg.Passage.addend, freeze, Clock.osc, cap,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, inert, Finset.sum_apply]
  constructor
  · exact (hm.lifts.add (((LiftsOn.const _).sub (.fst (.snd .id))).smul
        (hf.lifts.sub hm.lifts))).add
      (.sum fun ℓ _ => (LiftsOn.id.snd.fst.pow _).smul (inert_well (h.V ℓ)).lifts)
  · intro x hx
    exact ((hm.hol x hx).add (((Hol.const _).sub (.fst (.snd .id))).smul
        ((hf.hol x hx).sub (hm.hol x hx)))).add
      (.sum fun ℓ _ => (Hol.id.snd.fst.pow _).smul ((inert_well (h.V ℓ)).hol x hx))

private def re (F : K → K → OH) (v s : K) : FullFn K := fun z => (F v s z).re

private theorem re_well {F} (h : Avg.Well b strips4 (bundle F)) :
    Avg.Well b strips4 (unpack (re F)) where
  lifts := h.lifts.linear KC.reₗ
  hol x hx := (h.hol x hx).linear KC.reₗ

private theorem hol_slice {F} (h : Avg.Well b strips4 (bundle F))
    {s z} (hs : Price 0 s) (hz : z ∈ fullBand) :
    Hol (re F v s) (disc b z) := by
  refine ((re_well h).hol (v,s,z) ⟨hs,hz⟩).comp (.pair (.const _) (.pair (.const _) .id)) ?_
  intro y hy
  rw [disc_prod]
  refine ⟨mem_disc_self, ?_⟩
  rw [disc_prod]; exact ⟨mem_disc_self, hy⟩

private theorem re_error [ArcTheory] {F G} (h : Avg.Well b strips4 (bundle F))
    (j : Avg.Well b strips4 (bundle G)) {s z} (hs : Price 0 s) (hz : z ∈ fullBand)
    (hf : ∀ y ∈ fullBand, (re F v s y : KC) = F v s y)
    (hg : ∀ y ∈ fullBand, (re G v s y : KC) = G v s y) :
    error4 (re F v) (re G v) s z =
      (difZ (fun r => F v r z) s 1 + OpticK.brC (G v s) (F v s) z).re := by
  rw [error4, KC.add_re]
  congr 1
  · suffices hol : HolAt (fun r => F v r z) s from hol.difZ_linear KC.reₗ 1

    refine ⟨b, (h.hol (v,s,z) ⟨hs,hz⟩).comp (.pair (.const _) (.pair .id (.const _))) ?_⟩
    intro y hy
    rw [disc_prod]; refine ⟨mem_disc_self, ?_⟩
    rw [disc_prod]; exact ⟨hy, mem_disc_self⟩
  · have hp : HolAt (re G v s) z := ⟨b, hol_slice j hs hz⟩
    have hq : HolAt (re F v s) z := ⟨b, hol_slice h hs hz⟩
    rw [← KC.ofK_re (OpticK.br ..), ← OpticK.brC_ofK hp hq]
    apply congrArg KC.re
    have band : ∀ᶠ y in nhdsZ z, y ∈ fullBand := by
      filter_upwards [disc_mem_nhdsZ 0] with y hy using band_disc le_rfl hz hy
    exact OpticK.brC_congr (band.mono hg) (band.mono hf)

private theorem Shining.hol_Q [ArcTheory] {u} (h : d.Shining b u)
    {p : ℝ} (hp : b ≤ p) (z) :
    Hol (Q (d.metric u v)) (disc p z) := by
  have eq : Q (d.metric u v) = fun y => (quadForm (d.g u v y.1) y.2 : KC) := by
    rw [← h.cast]
    exact funext fun _ => Q_castBed _ _ (h.film.healthy v _)
  have hg : Hol (fun y : Full K => d.g u v y.1) (disc p z) :=
    ((h.film.frame v).body.hol z.1).comp (.fst .id) (fun _ hy => disc_anti hp hy.fst)
  have hi := hg.matrix_invZ (p := 0) (fun y _ =>
    have a := h.film.healthy v y.1
    ⟨by simpa only [mul_zero] using a.price.detZ, a.det_low⟩)
  rw [eq]
  suffices h' : Hol (fun y => quadForm (d.g u v y.1) y.2) (disc p z) from
    h'.linear (Algebra.linearMap K KC)
  unfold quadForm dotProduct Matrix.mulVec
  exact .sum fun i _ => (Hol.id.snd.apply i).mul (.sum fun j _ =>
    ((Hol.apply hi i).apply j).mul (Hol.id.snd.apply j))

/-!
## Provider: one note of a stage

* No premium is needed for knowing that the whole interpolation stays
  in one frame (bed metric fixed at the pre-note cut).
* Premium forces high oscillation price at this note (dirty-wave rule).
  Also charging the optical guard (`lit`), we thus get high price on
  the generators.
* The homotopy equation holds through the required precision on the
  clearer parts of the aperture.
* At the averaged endpoint the energy graphs match through that same
  precision. Here we just use the step's optical error residual
  *exactly on* the energy graph of `ham`, so the tax factor drops out
  literally (`Turn.endpoint`).
* Thus the bridge is one error step plus one backwards path bridge.

Final assembly then just conjoins all these steps. No price (or width)
accumulation.
-/

private theorem smul_price {s : K} {x : KC} {p : ℝ}
    (hs : Price 0 s) (hx : Price p x) (n : ℕ) :
    Price p (s^n • x) := by
  simpa only [mul_zero, zero_add] using (hs.pow n).smul hx

structure Turn (d : Show t σ β) (s : Set t.Packet) (b B m : ℝ)
    (a : t.Note) : Prop extends d.Stage s b B m where
  missing : a ∉ t.cut s
  pre : d.Shining b (Iio a)
  post : d.Shining b (Iic a)
  opens : d.Open b a

variable {s : Set t.Packet} {B m : ℝ}

namespace Turn

variable (h : Turn d s b B m a)
include h

private theorem claim :
    (d.receipts v a 0).Claim d.world (d.P a v) (d.J a v) (d.action (Iic a) v) :=
  (h.audit v).claim a 0

private theorem drift {r} (hr : Price 0 r) {z} (hz : z ∈ fullBand) :
    Price d.world.r (d.ham a v r z - d.action (Iio a) v z) := by
  have hz' := h.port hz
  let y := Clock.osc (d.J a v) (0,z)
  have py : Price d.world.r y := h.claim.osc _ hz'
  rw [← freeze_J_zero]
  refine Price.sub_trans (b := Clock.mean (d.J a v) z) ?_ ?_
  swap
  · exact Price.sub_symm py
  change Price _ (Clock.mean (d.J a v) z + (1 - r) • y + (d.P a v).addend r z -
    Clock.mean (d.J a v) z)
  rw [add_assoc, add_sub_cancel_left]

  apply Price.add (by simpa only [zero_add] using (Price.one.sub hr).smul py)
  simp only [Avg.Passage.addend, Finset.sum_apply, Pi.smul_apply]
  exact .sum fun ℓ _ => smul_price hr (h.claim.smallV ℓ _ hz') _

private theorem frame [GenericTheory] [IntegrationTheory] {r} (hr : Price 0 r) :
    Prize.Frame b d.world.r (d.g (Iio a) v) (re (d.ham a) v r) :=
  let w := h.opens.ham_well h.width.pos.le
  { h.pre.film.frame v with
    hol := fun _ hz => hol_slice w hr hz
    lifts := (re_well w).lifts.comp (f := fun z => (v,r,z)) (.pair (.const _) (.pair (.const _) .id))
      (fun _ hz => ⟨hr,hz⟩)
    price := fun z hz => by
      refine Price.sub_trans ?_ (h.pre.film.price v z hz)
      simpa only [re, H, KC.sub_re] using (h.drift (v := v) hr hz).re }

private theorem real_step [IntegrationTheory] (v r : K) :
    (∀ z ∈ fullBand, (re (d.ham a) v r z : KC) = d.ham a v r z) ∧
    (∀ z ∈ fullBand, (re (d.gen a) v r z : KC) = d.gen a v r z) :=
  let h' := (h.real v).step h.opens r
  ⟨fun _ => h'.1.real, fun _ => h'.2.real⟩

section

variable [RawTheory] [DirtyTheory]

private theorem price_action (v : K) :
    Above d.world.Ω (m - 10^5*d.world.w) (d.J a v - inert (d.action (Iic a) v)) ∧
    Above d.world.Ω (m - 10^5*d.world.w) (Clock.osc (d.J a v)) :=
  (h.premium v a h.missing).price_opt h.toOK.ok h.room ((h.audit v).pass a 0)

private theorem price_generator [ArcTheory] [Avg.PassageTheory]
    {r} (hr : Price 0 r) {z} (hz : z ∈ fullBand) :
    Price (m - 2*10^5*d.world.w) (d.gen a v r z) := by
  have hv := (h.audit v).vac a 0
  obtain ⟨ε,hε,hsec⟩ := h.lit v a h.missing _ hv.gw hv.uniform hv.patch
  have ho := (h.audit v).opt a 0
  have pos := h.toOK.ok.pos
  have hb : b ≤ 10*d.world.w := by linarith only [pos,h.pay,h.ceiling]
  have bound := (h.claim.small h.toOK.ok.room (fun _ _ => h.post.hol_Q hb _)
    ho.price_mean hsec hε (h.price_action v).2).1

  simp only [gen, freeze, Avg.Passage.gen, Finset.sum_apply, Pi.smul_apply]
  refine .sum fun ℓ _ => smul_price hr ((bound ℓ (0,z) (h.port hz)).mono ?_) _
  rw [min_eq_right (by linarith only [pos,h.room] :
    m - 10^5*d.world.w ≤ d.world.e)]
  linarith only [pos]

private theorem price_body (v : K) :
    Price (m - 10^5*d.world.w) (d.g (Iio a) v - d.g (Iic a) v) ∧
    Price (m - 10^5*d.world.w) (d.eff (Iio a) v - d.eff (Iic a) v) := by
  obtain ⟨p,q⟩ := (h.premium v a h.missing).toCostly.price_wave
    h.toOK.ok h.room ((h.audit v).pass a 0)
  constructor
  · have pm : Price (m - d.world.w) (d.metric (Iio a) v - d.metric (Iic a) v) := by
      have he := (h.audit v).metric_step a 0 ((0 : Clocks t.key) a)
      rw [Function.update_eq_self] at he
      rw [metric, metric, he, add_sub_cancel_left]
      exact fun _ => p _
    intro x i j
    change Price _ ((d.metric _ v _ _ _).re - (d.metric _ v _ _ _).re)
    rw [← KC.sub_re]
    exact (pm x i j).re.mono (by linarith only [h.toOK.ok.pos])
  · have he := (d.score v).freeze_focusedEff (d.ink v) d.degree a 0 ((0 : Clocks t.key) a)
    rw [Function.update_eq_self] at he
    rw [eff, eff, ← he, ← mean_focusedEff]
    exact fun _ => q _

end

private theorem pos : 0 < d.world.w := h.toOK.ok.pos

private theorem le : d.world.w ≤ d.world.r := by
  linarith only [h.pos,h.toOK.ok.room.le]

private theorem still [ShineTheory]
    {z : Pt K} (hz : z ∈ band) (q : (d.reserve s).still v z)
    {y} (hy : y ∈ disc d.world.w z) {τ} (hτ : Price 0 τ) (r) :
    re (d.gen a) v r (hang y τ) = 0 := by
  have hyb := disc_subset_band hz h.pos.le hy
  have sq := h.toOK.shines.silence (Prize.hang_band hyb hτ) (q _ hy.fst a h.missing)
  rw [re,sq.gen_zero,KC.zero_re]

variable [Silo.Warden.LowTheory]

attribute [local irreducible] Prize.N

private theorem N_price {y} (hy : y ∈ band) :
    Price d.world.w (Prize.N (d.g (Iio a) v) y - Prize.N (d.g univ v) y) := by
  unfold Prize.N
  exact (h.healthy v _).root_lip (h.pre.film.healthy v _) hy
    (Price.mono (h.pre.price v y.1) h.le)

section

variable [GenericTheory] [IntegrationTheory] [ShineTheory] [ArcTheory] [Avg.PassageTheory]

private theorem error {z} (hc : (d.reserve s).clear v z)
    {r} (hr : Price 0 r) {y} (hy : y ∈ sphere ∩ disc d.world.w z)
    {τ} (hτ : Price d.world.w (τ + Prize.N (d.g (Iio a) v) y)) :
    Price d.world.e (error4 (re (d.ham a) v) (re (d.gen a) v) r (hang y τ)) := by
  have hyb := sphere_band hy.1

  have hτ' : Price 0 τ := by
    simpa only [add_sub_cancel_right] using (hτ.mono h.pos.le).sub
      (((h.pre.film.frame v).exact_N hyb).price)
  have hz := Prize.hang_band hyb hτ'
  rw [re_error (h.opens.ham_well h.width.pos.le) h.opens.gen_well hr hz
    (h.real_step v r).1 (h.real_step v r).2]
  refine (h.claim.homotopy h.toOK.ok.room hr 0 _ (h.port hz) ?_).re
  rcases hc a h.missing with hq | cut
  · right
    rintro ⟨θ,x⟩ hx
    change x ∈ disc d.world.w _ at hx
    have sq := h.toOK.shines.silence (band_disc h.pos.le hz hx)
      (hq _ (hx.fst.sub_trans hy.2.fst))
    exact sq.osc θ
  · left
    apply cut y hy
    have e (x a b : K) : x + a - (a - b) = x + b := by abel
    simpa only [e] using hτ.sub (h.N_price (v := v) hyb)

private theorem path [RawTheory] [DirtyTheory] :
    Path (d.reserve s) b d.world.r d.world.w (m - 2*10^5*d.world.w) d.world.e
      (d.g (Iio a)) (re (d.ham a)) (re (d.gen a)) :=
  let hw := re_well (h.opens.ham_well h.width.pos.le)
  let gw := re_well h.opens.gen_well
  { frame := fun _ _ => h.frame
    central := fun v r _ =>
      central_phase ((h.dilation v).mono fun _ p => (p.step h.opens r).1)
    euler := fun v r _ _ =>
      euler_phase_one ((h.dilation v).mono fun _ p => (p.step h.opens r).2)
    joint := h.pre.film.joint_N
    hol_H := hw.hol
    hol_J := gw.hol
    lifts_H := hw.lifts
    lifts_J := gw.lifts
    price_J := fun _ _ hr _ hz => (h.price_generator hr hz).re
    error := fun _ _ _ hc _ hr _ hy _ => h.error hc hr hy
    still := fun _ _ hz q _ hy _ hτ _ _ => h.still hz q hy hτ _
    like := fun p r _ =>
      let k := Mirrored.step p h.opens r
      ⟨h.pre.pushes p, like4_phase k.1, like4_phase k.2⟩ }

end

variable [GenericTheory] [IntegrationTheory] [Silo.Foyer.FrameTheory] [ShellTheory]

attribute [local irreducible] Prize.read

private theorem endpoint (v) :
    Paid d.world.e (d.graph (Iic a) v -
      Prize.read (d.g (Iio a) v) (re (d.ham a) v 1)) := by
  intro z hz
  have fr := h.frame (v := v) Price.one
  have hg := (h.post.price v).sub_trans (h.pre.price v).sub_symm
  refine fr.compare (h.post.film.frame v) hz ((hg z.1).high fr.reserve) ?_
  let y := shell (Prize.read (d.g (Iio a) v) (re (d.ham a) v 1)) z
  have hy : y ∈ fullBand := fr.band_read hz
  have hz' : d.ham a v 1 y = 0 := by
    rw [← (h.real_step v 1).1 y hy]
    have e : re (d.ham a) v 1 y = 0 := fr.zero hz
    rw [e]; exact map_zero (algebraMap K KC)
  rw [ham, Avg.Passage.ham_one] at hz'
  change (Clock.mean (d.J a v) + (d.P a v).addend 1) y = 0 at hz'
  have hp := (h.claim (v := v)).result y (h.port hy)
  rw [Pi.sub_apply,Pi.mul_apply,hz',mul_zero,sub_zero] at hp
  exact hp.re

private theorem between [ShineTheory] [RawTheory] [DirtyTheory] [ArcTheory] [Avg.PassageTheory]
    [Plate.Theory] [CarryTheory] [PeelTheory] :
    d.Between (d.reserve s) B (m - 10^6*d.world.w) (Iio a) (Iic a) := by
  have le : m - 10^6*d.world.w ≤ m - 10^5*d.world.w := by linarith only [h.pos]
  refine ⟨fun v => (h.price_body v).1.mono le, fun v => (h.price_body v).2.mono le, ?_, ?_⟩
  · intro v z hz
    rw [← freeze_J_zero]
    exact ((h.price_action v).1 (0,z) (h.port hz)).mono le
  · have e : d.graph (Iio a) =
        fun v => Prize.read (d.g (Iio a) v) (re (d.ham a) v 0) := by
      unfold re
      simp only [ham_zero]; rfl
    rw [e]
    have pos : 0 < B := by linarith only [h.width.pos,h.pay]
    refine Bridge.trans (Bridge.error_band h.endpoint)
      (h.path.bridge pos h.pay ?_ h.pos.le h.le ?_ ?_)
    all_goals linarith only [h.pos,h.ceiling,h.budget]

end Turn

end Show
end

open ZoomCalc Set Raw Score Plate

theorem makeTheory [RawTheory] [DirtyTheory] [ShineTheory] [GenericTheory] [IntegrationTheory]
    [ArcTheory] [Avg.PassageTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory]
    [ShellTheory] [Plate.Theory] [CarryTheory] [PeelTheory] : Peel.Theory where
  peel := by
    intro _ t _ _ _ d s b B m h

    suffices ∀ u, IsLowerSet u → t.cut s ⊆ u →
        d.Between (d.reserve s) B (m - 10^6*d.world.w) (t.cut s) u
      from this _ isLowerSet_univ (subset_univ _)
    intro u hu sub
    induction u, hu, sub using inductionFrom (Tune.cut_lower h.width.lower) with
    | base => exact .refl
    | step a ha ih =>
      have w := h.toOK.shines
      have turn : d.Turn s b B m a :=
        ⟨h, fun hh => lt_irrefl a (ha hh),
          w.shining h.width (isLowerSet_Iio _) ha,
          w.shining h.width (isLowerSet_Iic _) (ha.trans Iio_subset_Iic_self),
          w.opened h.width ha⟩
      exact ih.trans turn.between

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Peel.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel
