module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Instances.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Tree identities — contract

The main identities about solutions of the flat plane-wave recursion,
following F A3. We collect the results in `Tree.Theory` via:

* `FieldFacts` (local equations, variational identities, opposite stress)
* `InputFacts` (recursive solution)
* `ShellFacts` (amplitude, missing input; gauge invariance)
* `FrameFacts` (covariance)
* `TreeFacts` (multilinearity, reindexing)
* relation lemmas (rationality and degree bounds).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree

set_option autoImplicit false

noncomputable section
section
open scoped Matrix

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

/-- Identities for oscillatory perturbations $Y$ with metric head. -/
structure FieldFacts (p : σ → V R) (Y : Finset σ → M R) (L : Finset σ) : Prop where
  current_empty : L = ∅ → current p Y L = 0
  symm : (current p Y L).IsSymm
  singleton {i} : L = {i} → current p Y L = EE.symbol (Y ∅) (Y ∅)⁻¹ (p i) (Y L)
  conserved :
    (∀ I, I ⊂ L → current p Y I = 0) →
    mom p L ᵥ* current p Y L = 0
  change_top (h : L.Nonempty)
      {Z} (hz : FieldOK Z L) (e : ∀ I, I ⊂ L → Y I = Z I) :
    current p Y L - current p Z L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (mom p L) (Y L - Z L)

  ward [DecidableEq σ] {i} (hi : i ∈ L) :
    action p Y L =
      (∑ I ∈ L.powerset with i ∈ I, EE.pair (Y I) (current p Y (L \ I)))
        + mom p L ⬝ᵥ flux p Y i L
  missing [DecidableEq σ] {i} (hi : i ∈ L)
      (eqs : ∀ I, I ⊂ L.erase i → current p Y I = 0) :
    action p Y L =
      EE.pair (Y {i}) (current p Y (L.erase i)) + mom p L ⬝ᵥ flux p Y i L
  opposite [DecidableEq σ] {i j} (hne : i ≠ j) (e : L = {i, j}) (hm : p j = -p i)
      (hi : Polar (Y ∅) (p i) (Y {i})) (hj : Polar (Y ∅) (p j) (Y {j})) :
    current p Y L =
      (-EE.pair (EE.raise (Y ∅)⁻¹ (Y {i})) (Y {j})) •
        Matrix.vecMulVec ((Y ∅)⁻¹ *ᵥ p i) ((Y ∅)⁻¹ *ᵥ p i)

/-- Identities for on-shell singleton inputs. -/
structure InputFacts (g : M R) (p : σ → V R) (h : σ → M R) (L : Finset σ) : Prop where
  field (D) (v) : FieldOK (build g p h D v) L
  solve {D} (hd : IsLowerSet D) (hard : Hard g p L D) (v) :
    Solved p (build g p h D v) L D
  slice (D) (v) (hL : 2 ≤ L.card) (e : mom p L ⬝ᵥ v L = 1) :
    build g p h D v L *ᵥ v L = 0

  identify
      {Y} (ok : FieldOK Y L) (head : Y ∅ = g) (sing : ∀ i ∈ L, Y {i} = h i)
      {D} (hd : IsLowerSet D) (hard : Hard g p L D) (eqs : Solved p Y L D)
      (v : Finset σ → V R)
      (slice : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card →
        mom p I ⬝ᵥ v I = 1 ∧ Y I *ᵥ v I = 0) :
    ∀ I, I ⊆ L → I ∈ D → Y I = build g p h D v I
  tip_conserved (hL : 2 ≤ L.card)
      (hard : Hard g p L {I | I ⊂ L}) (v) :
    mom p L ᵥ* tip g p h v L = 0
  optic_eq (hL : 2 ≤ L.card) (hard : Hard g p L Set.univ)
      {Y} (ok : FieldOK Y L) (head : Y ∅ = g) (sing : ∀ i ∈ L, Y {i} = h i)
      (eqs : Solved p Y L Set.univ)
      {u} (incident : mom p L ⬝ᵥ u = 0)
      (sep : ∀ I, I ⊂ L → 2 ≤ I.card → mom p I ⬝ᵥ u ≠ 0)
      (slice : ∀ I, I ⊂ L → 2 ≤ I.card → Y I *ᵥ u = 0) :
    optic g p h u L = -(u ⬝ᵥ (Y L *ᵥ u))

/-- Identities for regular conserving data with at least three legs. -/
structure ShellFacts (g : M R) (p : σ → V R) (h : σ → M R) (L : Finset σ) : Prop where
  amplitude
      {Y} (ok : FieldOK Y L) (head : Y ∅ = g)
      (sing : ∀ i ∈ L, ∃ z, Y {i} = h i + EE.sym (p i) z)
      (eqs : Solved p Y L (channel L)) :
    action p Y L = amp g p h L
  partial_solution [DecidableEq σ]
      {Y} (ok : FieldOK Y L) (head : Y ∅ = g) (sing : ∀ i ∈ L, Y {i} = h i)
      {D} (hd : IsLowerSet D) (eqs : Solved p Y L D)
      (cover : ∀ I, I ⊆ L → I ∈ D ∨ L \ I ∈ D) :
    action p Y L = amp g p h L
  missing [DecidableEq σ] {i} (hi : i ∈ L)
      {Y} (ok : FieldOK Y (L.erase i)) (head : Y ∅ = g)
      (sing : ∀ j ∈ L.erase i, ∃ z, Y {j} = h j + EE.sym (p j) z)
      (eqs : ∀ I, I ⊂ L.erase i → current p Y I = 0) :
    EE.pair (h i) (current p Y (L.erase i)) = amp g p h L
  tip [DecidableEq σ] {i} (hi : i ∈ L) (v) :
    EE.pair (h i) (tip g p h v (L.erase i)) = amp g p h L

/-- Linear frame transformation, with additional constant metric
and momentum scalings. Sufficient hypotheses through $L$ only. -/
structure Frame (a c : R) (J : M R) (L : Finset σ)
    (g g' : M R) (p p' : σ → V R) : Prop where
  ne_factor : a ≠ 0
  ne_freq : c ≠ 0
  det_ne : J.det ≠ 0
  metric : EE.IsMetric g
  pull : g' = a • (Jᵀ * g * J)
  covector : ∀ i ∈ L, p' i = c • (Jᵀ *ᵥ p i)

structure PullFacts (a c : R) (J : M R) (L : Finset σ)
    (p p' : σ → V R) (Y Y' : Finset σ → M R) : Prop where
  current :
    J * current p' Y' L * Jᵀ = (c ^ 2 / a ^ 2) • current p Y L
  action : action p' Y' L = c ^ 2 / a * action p Y L

structure FrameFacts (a c : R) (J : M R) (L : Finset σ)
    (g g' : M R) (p p' : σ → V R) (h h' : σ → M R) : Prop where
  amp : amp g' p' h' L = c ^ 2 / a * amp g p h L
  optic {u u'} (hu : J *ᵥ u' = u) (hL : 2 ≤ L.card) :
    optic g' p' h' u' L = a * optic g p h u L

  build (D) {v v' : Finset σ → V R}
      (hv : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → v I = c • (J *ᵥ v' I)) :
    ∀ I, I ⊆ L → build g' p' h' D v' I = a • (Jᵀ * build g p h D v I * J)

/-- Multilinearity and invariance under ambient label embeddings. -/
structure TreeFacts (g : M R) (p : σ → V R) (L : Finset σ) : Prop where
  multi_amp : Multi R L (fun h => amp g p h L)
  multi_optic (u) (hL : 2 ≤ L.card) : Multi R L (fun h => optic g p h u L)
  multi_build (D v) : Multi R L (fun h => build g p h D v L)
  multi_current (D v) : Multi R L (fun h => current p (build g p h D v) L)
  multi_action (D v) : Multi R L (fun h => action p (build g p h D v) L)
  embed_amp {σ' : Type} [Finite σ'] (e : σ ↪ σ')
      {p' : σ' → V R} {h : σ → M R} {h' : σ' → M R}
      (hp : ∀ i ∈ L, p' (e i) = p i) (hh : ∀ i ∈ L, h' (e i) = h i) :
    amp g p' h' (L.map e) = amp g p h L

/-! ## Regularity

We expose a degree bound in the form of a universal property. `P` is any
binary relation closed under the basic arithmetic operations (with a degree
fee). For example one could take equality; or relate expressions in a
parameter and their limits. This subsumes unary properties of families
of functions (e.g., regularity on an open set): take `R = S`, `X = Z`
and use everything on the diagonal. -/

section Across
variable {S X Z : Type} [Field S] [CharZero S]
variable (P : EE.Rel (X → R) (Z → S)) (L : Finset σ)

omit [Finite σ] in
def fee : Finset σ → ℕ := fun I => 1000 * (I.card + 1)

abbrev vec (n : ℕ) (f : X → V R) (g : Z → V S) :=
  ∀ a, P.r n (fun x => f x a) (fun z => g z a)
abbrev mat (n : ℕ) (f : X → M R) (g : Z → M S) :=
  ∀ a b, P.r n (fun x => f x a b) (fun z => g z a b)

structure Across (g : X → M R) (g' : Z → M S)
    (p : X → σ → V R) (p' : Z → σ → V S) : Prop where
  metric : mat P 1 g g'
  di : P.r 1 (fun x => (g x).det⁻¹) (fun z => (g' z).det⁻¹)
  /-- Typically both equal one. -/
  unit : P.r 0 (fun x => (g x).det⁻¹ * (g x).det) (fun z => (g' z).det⁻¹ * (g' z).det)
  momenta : ∀ i ∈ L, vec P 1 (fun x => p x i) (fun z => p' z i)

abbrev AcrossInputs (h : X → σ → M R) (h' : Z → σ → M S) :=
  ∀ i ∈ L, mat P 1 (fun x => h x i) (fun z => h' z i)

abbrev AcrossHard
    (g : X → M R) (g' : Z → M S) (p : X → σ → V R) (p' : Z → σ → V S)
    (D : Set (Finset σ)) :=
  ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card →
    P.r 1 (fun x => (sq (g x) (mom (p x) I))⁻¹)
      (fun z => (sq (g' z) (mom (p' z) I))⁻¹)

abbrev AcrossGauge
    (v : X → Finset σ → V R) (v' : Z → Finset σ → V S)
    (D : Set (Finset σ)) :=
  ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card →
    vec P 1 (fun x => v x I) (fun z => v' z I)

structure AcrossOutput (p : X → σ → V R) (p' : Z → σ → V S)
    (Y : X → Finset σ → M R) (Y' : Z → Finset σ → M S) : Prop where
  metric : mat P (fee L) (fun x => Y x L) (fun z => Y' z L)
  current : mat P (fee L) (fun x => current (p x) (Y x) L) (fun z => current (p' z) (Y' z) L)
  action : P.r (fee L) (fun x => action (p x) (Y x) L) (fun z => action (p' z) (Y' z) L)
  flux (i : σ) :
    vec P (fee L) (fun x => flux (p x) (Y x) i L) (fun z => flux (p' z) (Y' z) i L)

end Across

/-- Contract: the main plane-wave tree identities.
For regularity conventions see `Across` and `AcrossOutput`. -/
class Theory : Prop where
  fieldFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      (p : σ → V R) {Y : Finset σ → M R} {L} (hy : FieldOK Y L) :
    FieldFacts p Y L
  inputFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      {g : M R} {p : σ → V R} {h L} (hx : Inputs g p h L) :
    InputFacts g p h L
  shellFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      {g : M R} {p : σ → V R} {h L} (hx : Shell g p h L) (hn : 3 ≤ L.card) :
    ShellFacts g p h L
  treeFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      (g : M R) (p : σ → V R) (L) : TreeFacts g p L
  pullFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      {L : Finset σ} {a c : R} {J p p'} {Y Y' : Finset σ → M R}
      (hf : Frame a c J L (Y ∅) (Y' ∅) p p')
      (hy : FieldOK Y L) (hy' : ∀ I, I ⊆ L → Y' I = a • (Jᵀ * Y I * J)) :
    PullFacts a c J L p p' Y Y'

  frameFacts {R σ : Type} [Field R] [CharZero R] [Finite σ]
      {L : Finset σ} {a c : R} {J p p' g g'}
      (hf : Frame a c J L g g' p p')
      {h h' : σ → M R} (hs : ∀ i ∈ L, (h i).IsSymm)
      (he : ∀ i ∈ L, h' i = a • (Jᵀ * h i * J)) :
    FrameFacts a c J L g g' p p' h h'
  acrossOutput {R S σ X Z : Type} [Field R] [CharZero R] [Field S] [CharZero S] [Finite σ]
      {P : EE.Rel (X → R) (Z → S)} {L : Finset σ} {p p'}
      {Y : X → Finset σ → M R} {Y' : Z → Finset σ → M S}
      (ha : Across P L (fun x => Y x ∅) (fun z => Y' z ∅) p p')
      (hy : ∀ I, I ⊆ L → mat P 1 (fun x => Y x I) (fun z => Y' z I)) :
    AcrossOutput P L p p' Y Y'
  acrossBuild {R S σ X Z : Type} [Field R] [CharZero R] [Field S] [CharZero S] [Finite σ]
      {P : EE.Rel (X → R) (Z → S)} {L : Finset σ} {g g' p p' h h' v v' D}
      (ha : Across P L g g' p p') (hh : AcrossInputs P L h h')
      (hd : AcrossHard P L g g' p p' D) (hv : AcrossGauge P L v v' D) :
    AcrossOutput P L p p'
      (fun x => build (g x) (p x) (h x) D (v x))
      (fun z => build (g' z) (p' z) (h' z) D (v' z))

  acrossOptic {R S σ X Z : Type} [Field R] [CharZero R] [Field S] [CharZero S] [Finite σ]
      {P : EE.Rel (X → R) (Z → S)} {L : Finset σ} {g g' p p' h h'}
      (ha : Across P L g g' p p') (hh : AcrossInputs P L h h')
      (hd : AcrossHard P L g g' p p' Set.univ) {u u'} (hu : vec P 1 u u')
      (hr : AcrossGauge P L (fun x => ray (p x) (u x)) (fun z => ray (p' z) (u' z)) {I | I ⊂ L})
      (hL : 2 ≤ L.card) :
    P.r (fee L)
      (fun x => optic (g x) (p x) (h x) (u x) L)
      (fun z => optic (g' z) (p' z) (h' z) (u' z) L)

namespace FieldOK
export Theory (fieldFacts)
end FieldOK

namespace Inputs
export Theory (inputFacts)
end Inputs

namespace Shell
export Theory (shellFacts)
end Shell

namespace Frame
export Theory (pullFacts frameFacts)
end Frame

namespace Across
export Theory (acrossOutput acrossBuild acrossOptic)
end Across

export Theory (treeFacts)

variable [Theory]

theorem Across.amp
    {S X Z : Type} [Field S] [CharZero S] {P : EE.Rel (X → R) (Z → S)}
    {L : Finset σ} {g g' p p' h h'}
    (ha : Across P L g g' p p') (hh : AcrossInputs P L h h')
    (hd : AcrossHard P L g g' p p' (channel L)) :
    P.r (fee L)
      (fun x => amp (g x) (p x) (h x) L)
      (fun z => amp (g' z) (p' z) (h' z) L) :=
  (ha.acrossBuild hh hd (v := fun _ => 0) (v' := fun _ => 0)
    (fun _ _ _ _ _ => P.mono P.zero (Nat.zero_le _))).action

section Map
variable {S : Type} [Field S] [CharZero S]
variable (φ : R →+* S)

omit [CharZero R] [CharZero S] [Theory] in
theorem map_sq (g : M R) (k : V R) : φ (sq g k) = sq (g.map φ) (φ ∘ k) := by
  have h : (g.map φ)⁻¹ = g⁻¹.map φ := by
    change (φ.mapMatrix g)⁻¹ = φ.mapMatrix g⁻¹
    rw [Matrix.inv_def, Matrix.inv_def, ← φ.map_adjugate, ← φ.map_det]
    rw [Series.mapMatrix_smul]
    simp
  simp [sq, dot, Matrix.mulVec, dotProduct, h]

def pointRel (P : EE.Rel R S) : EE.Rel (Unit → R) (Unit → S) where
  r n f g := P.r n (f ()) (g ())
  mono := P.mono
  add := P.add
  neg := P.neg
  mul := P.mul
  zero := P.zero
  one := P.one
  half := P.half

/-- Naturality hypotheses, local to the label $L$. -/
structure Map (L : Finset σ) (g : M R) (g' : M S)
    (p : σ → V R) (p' : σ → V S) : Prop where
  head : g.map φ = g'
  momenta : ∀ i ∈ L, φ ∘ p i = p' i

variable {φ} {L : Finset σ} {p : σ → V R} {p' : σ → V S}
  {g : M R} {g' : M S}
  {h : σ → M R} {h' : σ → M S}
  {Y : Finset σ → M R} {Y' : Finset σ → M S}

omit [Theory] [Finite σ] in
theorem Map.across (hm : Map φ L g g' p p') :
    Across (pointRel (EE.Rel.graph φ)) L (fun _ => g) (fun _ => g') (fun _ => p) (fun _ => p') where
  metric a b := Matrix.ext_iff.mpr hm.head a b
  di := by change φ g.det⁻¹ = g'.det⁻¹; rw [map_inv₀, φ.map_det, ← hm.head]; rfl
  unit := by
    change φ (g.det⁻¹ * g.det) = g'.det⁻¹ * g'.det
    rw [map_mul, map_inv₀, φ.map_det, ← hm.head]
    rfl
  momenta i hi a := congrFun (hm.momenta i hi) a

omit [Theory] [Finite σ] [CharZero R] [CharZero S] in
theorem Map.mom (hm : Map φ L g g' p p') {I} (hI : I ⊆ L) :
    φ ∘ mom p I = mom p' I := by
  funext a
  simp only [Tree.mom, Function.comp_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => congrFun (hm.momenta i (hI hi)) a

omit [Theory] [Finite σ] in
theorem Map.hard (hm : Map φ L g g' p p') {D} :
    AcrossHard (pointRel (EE.Rel.graph φ)) L (fun _ => g) (fun _ => g') (fun _ => p) (fun _ => p') D := by
  intro I hi _ _
  change φ (sq g (Tree.mom p I))⁻¹ = (sq g' (Tree.mom p' I))⁻¹
  rw [map_inv₀, map_sq, hm.head, hm.mom hi]

structure MapsOutput (φ : R →+* S) (L : Finset σ) (p : σ → V R) (p' : σ → V S)
    (Y : Finset σ → M R) (Y' : Finset σ → M S) : Prop where
  current : (current p Y L).map φ = current p' Y' L
  action : φ (action p Y L) = action p' Y' L
  flux (i) : φ ∘ flux p Y i L = flux p' Y' i L

theorem maps_output (hp : ∀ i ∈ L, φ ∘ p i = p' i)
    (he : ∀ I, I ⊆ L → (Y I).map φ = Y' I) : MapsOutput φ L p p' Y Y' :=
  have m : Map φ L (Y ∅) (Y' ∅) p p' := ⟨he ∅ (by simp), hp⟩
  have a := m.across.acrossOutput (Y := fun _ => Y) (Y' := fun _ => Y')
    (fun I hI => Matrix.ext_iff.mpr (he I hI))
  ⟨Matrix.ext a.current, a.action, fun i => funext (a.flux i)⟩

theorem Map.build (hm : Map φ L g g' p p')
    (hh : ∀ i ∈ L, (h i).map φ = h' i)
    {D} {v : Finset σ → V R} {v' : Finset σ → V S}
    (hv : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → φ ∘ v I = v' I) :
    (build g p h D v L).map φ = build g' p' h' D v' L :=
  Matrix.ext (hm.across.acrossBuild
    (h := fun _ => h) (h' := fun _ => h') (v := fun _ => v) (v' := fun _ => v')
    (fun i hi => Matrix.ext_iff.mpr (hh i hi))
    hm.hard (fun I hI hD hn => congrFun (hv I hI hD hn))).metric

theorem Map.amp (hm : Map φ L g g' p p') (hh : ∀ i ∈ L, (h i).map φ = h' i) :
    φ (amp g p h L) = amp g' p' h' L :=
  hm.across.amp (h := fun _ => h) (h' := fun _ => h') (fun i hi => Matrix.ext_iff.mpr (hh i hi)) hm.hard

theorem Map.optic (hm : Map φ L g g' p p') (hh : ∀ i ∈ L, (h i).map φ = h' i)
    {u u'} (hu : φ ∘ u = u') (hL : 2 ≤ L.card) :
    φ (optic g p h u L) = optic g' p' h' u' L := by
  refine hm.across.acrossOptic (h := fun _ => h) (h' := fun _ => h') (u := fun _ => u)
    (u' := fun _ => u') (fun i hi => Matrix.ext_iff.mpr (hh i hi)) hm.hard (congrFun hu) ?_ hL

  intro I hI _ _ a
  change φ ((_ ⬝ᵥ u)⁻¹ * u a) = (_ ⬝ᵥ u')⁻¹ * u' a
  rw [map_mul, map_inv₀, φ.map_dotProduct, hm.mom hI, ← hu]
  rfl

end Map

end

/-!
# Cut factorization and soft law — contract

As in F A3, we use the pole at a cut and the soft law. We only need
their leading terms here.

A useful generality of the soft law is that we don't need to place
the soft test itself on-shell (so it can even have *spacelike*
momentum). Here it tests the current on a set of hard inputs. This
lets us use the **same** law to prove optical nonvanishing.
-/

open Filter
open scoped Topology Matrix

def softFactor {R σ : Type} [Field R] (g : M R) (p : σ → V R) (L : Finset σ)
    (q : V R) (W : M R) : R :=
  ∑ i ∈ L, let r := g⁻¹ *ᵥ p i; (r ⬝ᵥ (W *ᵥ r)) / (2 * dot g q (p i))

/-- Cut limits needed in principal-interaction ranks. -/
class Cuts : Prop where
  cut
      {R σ X : Type} [NormedField R] [CharZero R] [Finite σ] [DecidableEq σ] {l : Filter X}
      {L I : Finset σ} (hi : I ⊆ L) (hi₂ : 2 ≤ I.card) (hj₂ : 2 ≤ (L \ I).card)
      {g : M R} (hg : EE.IsMetric g)
      {p : X → σ → V R} {h : X → σ → M R} {p₀ h₀}
      (hp : Tendsto p l (𝓝 p₀)) (hh : Tendsto h l (𝓝 h₀))

      (ev : ∀ᶠ x in l, Shell g (p x) (h x) L)
      (zero : sq g (mom p₀ I) = 0)
      (only : ∀ S, S ⊆ L → 2 ≤ S.card → S.card + 2 ≤ L.card →
        S ≠ I → S ≠ L \ I → sq g (mom p₀ S) ≠ 0) :
    Tendsto (fun x => sq g (mom (p x) I) * amp g (p x) (h x) L) l
      (𝓝 (-EE.pair (revLower g (tip g p₀ h₀ 0 I)) (tip g p₀ h₀ 0 (L \ I))))
  /-- The spare leg index is just so we can insert a test. -/
  soft
      {R σ X : Type} [NormedField R] [CharZero R] [Finite σ] {l : Filter X}
      {L : Finset σ} (hn : 4 ≤ L.card) {j : σ} (hj : j ∉ L)
      {g : M R}
      {p : X → σ → V R} {h : X → σ → M R} {p₀ h₀}
      (hp : Tendsto p l (𝓝 p₀)) (hh : Tendsto h l (𝓝 h₀))
      (shell : Shell g p₀ h₀ L)
      (polar : ∀ i ∈ L, Polar g (p₀ i) (h₀ i))
      {q : X → V R} {q₀} (hq : Tendsto q l (𝓝 q₀))
      (sep : ∀ i ∈ L, dot g q₀ (p₀ i) ≠ 0)
      {t : X → R} (ht : Tendsto t l (𝓝 0))
      (ev : ∀ᶠ x in l, t x ≠ 0 ∧ mom (p x) L + t x • q x = 0 ∧
        ∀ i ∈ L, Polar g (p x i) (h x i))

      {v : X → Finset σ → V R} {v₀ : Finset σ → V R}
      (hv : ∀ I, I ⊂ L → 2 ≤ I.card → Tendsto (fun x => v x I) l (𝓝 (v₀ I)))
      {W : X → M R} {W₀} (hW : Tendsto W l (𝓝 W₀))
      (symm : W₀.IsSymm) (evW : ∀ᶠ x in l, (W x).IsSymm) :
    (∀ᶠ x in l, Hard g (p x) L {I | I ⊂ L}) ∧
    Tendsto (fun x => t x * EE.pair (tip g (p x) (h x) (v x) L) (W x)) l
      (𝓝 (amp g p₀ h₀ L * softFactor g p₀ L q₀ W₀))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree
