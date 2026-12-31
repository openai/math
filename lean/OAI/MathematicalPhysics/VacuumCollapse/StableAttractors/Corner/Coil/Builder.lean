module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Mask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Bed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Engine

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil

-- internal

set_option autoImplicit false

public section
noncomputable section

/-!
# Builder for a coil ([V] K3, local part of K4)

The API exposes functions rather than existential statements: their
internality lets us apply them e.g. along a family indexed by echoes,
getting uniform conclusions (by testing arbitrary members of the
internal family). For the main steps with input coil `c` we indicate
what changes by writing the algorithm as an edit of `c`.

Preparation and completion at a positive-order tick:
* `prepare`: from Before, fill outer row, leaving regular residual in the
  mean equation.
* `rephase`: after a change at that tick to background fields, keep
  the singular component of the slow field and the amplitudes; only
  phase has to be recomputed.
* `tune`: adjust amplitudes by homogeneous transport, e.g. incoming
  to correspond to exterior data.
* `finish`: once mean equation solved, construct the new column,
  adjusting the outgoing amplitude by homogeneous transport.

Also leading insertion (`launch`). Additional operations for leading
profiles, the pinned case, etc. are in separate files.

Here the implementation is encapsulated; see Bed (pipeline),
Engine (component solvers).
-/

open ER Veil Focus Focus.Rows

variable {h : Hub} {K : Scale} {c d : ℋ Coil} {z : Tick}

theorem Spec.mono {r s r' s' : Set Tick} (hc : Spec h K c r s) (hr : r' ⊆ r) (hs : s' ⊆ s) :
    Spec h K c r' s' :=
  ⟨fun i hi => hc.bg i (hr hi), fun i hi => hc.outer i (hr hi),
    fun i hi => hc.mean i (hs hi), fun i hi => hc.inner i (hs hi),
    fun n j δ hn hj => hc.matching n j δ (hr hn) (hs hj)⟩

theorem spec_of_works {r : Set Tick} (hc : ∀ z ∈ r, Works h K c z) :
    Spec h K c r r := by
  refine ⟨fun i hi => (hc _ hi).bg i (by simp),
    fun i hi => (hc _ hi).outer i (by simp),
    fun i hi => (hc _ hi).mean i (by simp),
    fun i hi => (hc _ hi).inner i (by simp), ?_⟩
  intro n j δ hn hj
  rcases le_total n j with hn'|hj'
  · exact (hc _ hj).matching n j δ ⟨hn', le_rfl⟩ (by simp)
  · exact (hc _ hn).matching n j δ (by simp) ⟨hj', le_rfl⟩

/-- Build a full quiet expansion. -/
theorem rest_spec (hh : h.Good) (K : Scale) :
    Spec h K (rest h) Set.univ Set.univ := /-impl-/
  (Rest.scene K hh).spec

/-- Locality of the specification (on lower sets of ticks). -/
theorem Spec.replace {r s : Set Tick} (hc : Spec h K c r s) (hh : h.Good)
    (hsr : s ⊆ r)
    (hr : ∀ ⦃i j : Tick⦄, j ≤ i → i ∈ r → j ∈ r)
    (hs : ∀ ⦃i j : Tick⦄, j ≤ i → i ∈ s → j ∈ s)
    (he : ∀ l i, UsedAt r s l i → Agrees h c d l i) :
    Spec h K d r s := /-impl-/ by
  let R : Span := {
    has
      | .outer => r
      | .inner => s
    down {f} _ _ p q := by cases f; exact hr q p; exact hs q p
    row {f} _ p := by cases f; exact p; exact hsr p }
  exact ((hc.toScene R).congr hh ⟨fun _ s _ => he _ _ s,
    fun f _ s _ => he _ _ (by cases f <;> exact s)⟩).spec

@[simp] theorem usedAt_same {r : Set Tick} {l : Strand} {i : Tone} :
    UsedAt r r l i ↔ i.tick ∈ r := by
  cases l with
  | bg => rfl
  | front f => cases f <;> rfl

theorem Works.congr (hc : Works h K c z) (hh : h.Good)
    (he : ∀ l i, i.tick ≤ z → Agrees h c d l i) : Works h K d z :=
  hc.replace hh Set.Subset.rfl (fun _ _ => le_trans) (fun _ _ => le_trans) fun l i h =>
    he l i (usedAt_same.mp h)

theorem Before.congr (hc : Before h K c z) (hh : h.Good)
    (he : ∀ l i, i.tick < z → Agrees h c d l i) : Before h K d z :=
  hc.replace hh Set.Subset.rfl (fun _ _ => lt_of_le_of_lt) (fun _ _ => lt_of_le_of_lt) fun l i h =>
    he l i (usedAt_same.mp h)

def prepareDelta (h : Hub) (k : ℝ) (c : Coil) (z : Tick) :
    Front → Tone → W := /-impl-/
  (engine h k).prepare z c

/-- Fill the outer row, allowing default data at the incoming resonance.
The mean equation need not yet be solved; the singular update will leave it
regular. -/
@[expose] def prepare (h : Hub) (k : ℝ) (c : Coil) (z : Tick) : Coil :=
  editFace c z .outer (prepareDelta h k c z)

theorem Before.prepare_spec (hc : Before h K c z) (hh : h.Good) (hz : 0 < z.n)
    (hb : ∀ i : Tone, i.tick = z → Background h K c i) :
    Open h K (prepare h K.val c z) z ∧ RegularMean h K (prepare h K.val c z) z := /-impl-/
  (sound h K z).prepare (outer_input hh hz hc hb)

def rephaseDelta (h : Hub) (k : ℝ) (c : Coil) :
    Branch → Tone → W := /-impl-/
  (engine h k).rephase c

/-- Recompute the phase after changing regular fields. -/
@[expose] def rephase (h : Hub) (k : ℝ) (c : Coil) (z : Tick) : Coil :=
  editFace c z .outer fun
    | .chi B => rephaseDelta h k c B
    | _ => 0

theorem Open.rephase_spec (hc : Open h K c z) (hh : h.Good) (hz : 0 < z.n)
    (lower : ∀ l i, i.tick < z → Agrees h c d l i)
    (outer : ∀ l i, i.tick = z → Agrees h c d (.front .outer l) i)
    (hb : ∀ i : Tone, i.tick = z → Background h K d i) :
    Open h K (rephase h K.val d z) z := /-impl-/
  (sound h K z).rephase hh hz hc lower outer hb

/-- Homogeneous wave adjustment. -/
theorem Open.tune_spec (hc : Open h K c z) (hh : h.Good) (hz : 0 < z.n)
    (B : Branch) {T : ℋ Tip} (hT : Tip.OK h K z T) :
    Open h K (tune h c z B T) z := /-impl-/
  tune_open hc hh hz B hT

/-- Finish the column; this returns the data of the outgoing wave adjustment. -/
def finishTip (h : Hub) (k : ℝ) (c : Coil) (z : Tick) : Tip := /-impl-/
  ((engine h k).finish h z c).tip

def finishDelta (h : Hub) (k : ℝ) (c : Coil) (z : Tick) :
    Front → Tone → W := /-impl-/
  ((engine h k).finish h z c).delta

/-- Finish the column (includes the outgoing wave adjustment). -/
@[expose] def finish (h : Hub) (k : ℝ) (c : Coil) (z : Tick) : Coil :=
  editFace (tune h c z .outgoing (finishTip h k c z)) z .inner (finishDelta h k c z)

theorem Open.finish_spec (hc : Open h K c z) (hh : h.Good) (hz : 0 < z.n)
    (mean : Mean h c z) (cap : CanFinish h c z) :
    Tip.OK h K z (finishTip h K.val c z) ∧ Works h K (finish h K.val c z) z := /-impl-/
  (sound h K z).finish hh hz hc mean cap

/-- Leading insertion from incoming radiation ([V] K3; low terms of K4).
Gives an expansion with the new wave over the quiet pair at this tick.
Radiation: outgoing = −incoming. -/
def launch (h : Hub) (k : ℝ) (z : Tick) (T : Tip) : Coil := /-impl-/
  (engine h k).launch h z T

theorem launch_spec (hh : h.Good) (hz : 0 < z.n)
    {T : ℋ Tip} (ht : Tip.OK h K z T) :
    Works h K (launch h K.val z T) z ∧ Starts h (launch h K.val z T) z T := /-impl-/
  (sound h K z).launch hh hz ht

open scoped Real

/-- Leading inner wave from incoming radiation data. -/
@[expose] def pattern (T : Tip) (i : Tone) (x : Pt) (l : IdS) : ℂ :=
  Quartic.plane i.k
    (fun d => Complex.I * (↑(i.k : ℝ) / (2 * π)) * T i.k (X.cons (x 0) d) l)
    (X.tail x)

/-- From leading insertion, recover the inner wave after remodulation
and normalization. As in `launch_spec` we assume positive order
(here not needed; retained for API stability). -/
theorem Starts.radiation {T : ℋ Tip} (start : Starts h c z T) (ht : Tip.OK h K z T)
    (hc : Works h K c z) (hh : h.Good) (_hz : 0 < z.n) {i : Tone}
    (hi : i.tick = z) (l : IdS) :
    Ev (∀ x ∈ h.cyl,
      (rho x)⁻¹ •
        (Quartic.cis (i.k * rho x * (coef 0 (c.mix h .inner) x).re) *
          coef i (c.amp .inner l) x) = pattern T i x l) := /-impl-/
  (pairing hh hc start.lower ht ht start.wave i hi).2 l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil
