module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Slices
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Page
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Midpoint
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Row
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI

/-!
# Drawing rows via invertible adapted frames
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Page

variable (p : Page T E ι)

/-- Midpoint selection at a fixed age. -/
def pick (U : Event ι) (u : ℝ) (k : ℕ) : Set (p.dim.idx k) :=
  {x | (u, (p.slot k).ages x) ∈ U}

/-- Adapted coordinates on a single axis; customize for a prime if desired. -/
def jets (K : NF) (P : E.Point KB) (n : ℕ) (q : Option Nat.Primes) :
    Matrix (Fin n) (Fin n) KB :=
  match q with
  | none => E.adapt n P
  | some r => E.jetRows K P {r} n

lemma jets_unit (K : NF) (P : E.Point KB) (n q) : IsUnit (jets K P n q) := by
  cases q
  · exact E.adapt_unit ..
  · exact E.jetRows_unit ..

lemma jets_flag [JetRowThm] {K : NF} {P : E.Point KB} (hP : P ∈ E.rational K)
    (n q) : E.JetRowsFlag P (jets K P n q) := by
  cases q
  · exact E.adapt_flag ..
  · exact E.jetRows_flag _ _ hP

/-- Per-axis basis, on chosen axes. -/
def ops (q : Option Nat.Primes) (I : Finset ι) (P : ι → E.Point KB) (k : ℕ) :
    (p.slot k).Ops KB :=
  fun i => if i ∈ I then jets T.K (P i) _ q else 1

lemma ops_unit (q I P k i) : IsUnit (p.ops q I P k i) := by
  rw [ops]; split
  · exact jets_unit ..
  · exact isUnit_one


/-- Square basis matrix. -/
def frame (q : Option Nat.Primes) (I : Finset ι) (P : ι → E.Point KB) :
    IMat p.dim p.dim :=
  fun k => (p.slot k).prod (p.ops q I P k)

lemma frame_unit (q I P k) : IsUnit (p.frame q I P k) :=
  (p.slot k).prod_isUnit (p.ops_unit q I P k)

/-- Masked-frame matrix. -/
def slice (q : Option Nat.Primes) (I : Finset ι) (P : ι → E.Point KB)
    (S : ∀ k, Set (p.dim.idx k)) : IMat p.dim p.dim :=
  fun k => mask (p.frame q I P k) (S k)

lemma slice_row (q I P S k) :
    (p.slice q I P S).row k = rs (p.frame q I P k) (S k) :=
  span_mask ..

lemma slice_univ (q I P) :
    p.slice q I P (fun _ => univ) = p.frame q I P :=
  funext fun _ => mask_univ _

lemma rs_none {I : Finset ι} {U : Event ι} (hu : ReadsOnly U I) (P u k) :
    rs (p.frame none I P k) (p.pick U u k) = p.rows P U u k :=
  Slot.row_congr_inactive (I := I) (U := {y | (u,y) ∈ U})
    (p.ops_unit none I P k) (fun i => E.adapt_unit _ (P i))
    (fun _ hi => (ite_eq_left hi).trans rfl)
    (fun _ _ hx he => hu he hx)

lemma slice_none {I : Finset ι} {U : Event ι} (hu : ReadsOnly U I) (P u) :
    (p.slice none I P (p.pick U u)).row = p.rows P U u := by
  funext k
  rw [slice_row, p.rs_none hu]


lemma rows_congr {I : Set ι} {U : Event ι} (hu : ReadsOnly U I)
    {P Q : ι → E.Point KB} (he : EqOn P Q I) :
    p.rows P U = p.rows Q U :=
  funext fun u => funext fun _ =>
    Slot.row_congr_inactive (I := I) (U := {y | (u,y) ∈ U})
      (fun i => E.adapt_unit _ (P i)) (fun i => E.adapt_unit _ (Q i))
      (fun _ hi => congrArg _ (he hi))
      (fun _ _ hx he => hu he hx)

lemma event_congr' (w B) {C} {P Q : Labels T E ι} {U I}
    (h : ReadsOnly U I) (he : ∀ g ∈ C, EqOn (P g) (Q g) I) :
    p.event w B C P U = p.event w B C Q U :=
  iSup_congr fun g => iSup_congr fun hg =>
    congrArg _ (p.rows_congr h (he g hg))

section Prime
variable [JetRowThm]

lemma ops_triangular (q r I) {P} (hP : ∀ i, P i ∈ E.rational T.K) (k i j l) (h : j < l) :
    (p.ops q I P k i * (p.ops r I P k i)⁻¹) j l = 0 := by
  rw [ops,ops]
  split
  · exact (jets_flag (hP i) _ q).triangular (jets_flag (hP i) _ r) h
  · simp [h.ne]


variable {p}

lemma Valid.rs_pick (hp : p.Valid) (q) {I : Finset ι} {U}
    (hU : IsLowerSet U) (hu : ReadsOnly U I) {P} (hP : ∀ i, P i ∈ E.rational T.K)
    (u k) :
    rs (p.frame q I P k) (p.pick U u k) = p.rows P U u k := by
  rw [← p.rs_none hu]
  have aux (r s) :=
    Slot.row_le_of_triangular (U := {y | (u,y) ∈ U}) (p.ops_unit s I P k) hp.pos
      (fun y z hy h => hU (show (u,z) ≤ (u,y) from ⟨le_rfl,h⟩) hy) (p.ops_triangular r s I hP k)
  exact le_antisymm (aux q none) (aux none q)

lemma Valid.slice_pick (hp : p.Valid) (q) {I : Finset ι} {U}
    (hU : IsLowerSet U) (hu : ReadsOnly U I) {P} (hP : ∀ i, P i ∈ E.rational T.K)
    (u) :
    (p.slice q I P (p.pick U u)).row = p.rows P U u := by
  funext k
  rw [slice_row, hp.rs_pick q hU hu hP]

end Prime

omit [DecidableEq ι] in
lemma readsOnly_all (U : Event ι) : ReadsOnly U (Finset.univ : Finset ι) := by
  rw [Finset.coe_univ]
  exact readsOnly_univ _

lemma rows_empty (P) : p.rows P ∅ = ⊥ :=
  funext fun _ => funext fun _ => Slot.row_empty _

lemma rows_univ (P) : p.rows P univ = ⊤ :=
  funext fun _ => funext fun _ => Slot.row_univ fun _ => E.adapt_unit ..


lemma rows_union (P U V) : p.rows P (U ∪ V) = p.rows P U ⊔ p.rows P V :=
  funext fun u => funext fun _ => Slot.row_union _ {y | (u,y) ∈ U} _

lemma rows_inter (P U V) : p.rows P (U ∩ V) = p.rows P U ⊓ p.rows P V :=
  funext fun u => funext fun _ => Slot.row_inter (fun _ => E.adapt_unit ..) {y | (u,y) ∈ U} _

variable {p}

lemma Valid.rows_le (hp : p.Valid) (P) {U V u t}
    (h : ∀ y, indoor p.span y → (u,y) ∈ U → (t,y) ∈ V) :
    p.rows P U u ≤ p.rows P V t :=
  fun k => Slot.row_mono fun x => h _ ((p.slot k).ages_indoor hp.pos x)

lemma Valid.rows_ratio (hp : p.Valid) (P) {U} (hU : IsLowerSet U) (u) :
    (p.rows P U u).ratio = p.dim.ratio * (axes p.span).real (Prod.mk u ⁻¹' U) := by
  apply tendsto_nhds_unique (First.Row.tendsto_ratio _)
  have hy : IsLowerSet (Prod.mk u ⁻¹' U) :=
    fun y z h => hU (show (u,z) ≤ (u,y) from ⟨le_rfl,h⟩)
  refine (p.rack.tendsto_count hp.toValid hy).congr fun k => ?_
  rw [← p.rs_none (readsOnly_all _), finrank_rs (p.frame_unit ..)]
  rfl

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
