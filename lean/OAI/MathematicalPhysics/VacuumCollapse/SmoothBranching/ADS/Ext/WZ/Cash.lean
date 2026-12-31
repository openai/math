module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore

/-!
# Single coefficients

Data and formulas for a marked coefficient of leading response (ADS bchirp,
breact). An interaction here has:

* one leaf per species, all with the same sign, the leaf of species 0 marked;
* or (solo) two leaves of species 0, opposite signs, the first marked (or
  both marked if muted).

Marking means charging one coin for a corresponding program insertion.
The first or distinguished leaf determines the sign of the interaction.

We will identify this coefficient by a squarefree series calculation in
the *leaves alone*, where we need the metric only on proper subsets.
For the vacuum response take the series density and average over the
mask. For optical response, in addition to the Hamiltonian formed from
the inverse metric ("bare" contribution), account for the canonical
averaging flux. The formulas here are before trace adjustment.

See also `Coupon` (validity of these data) and `Logic`, `Avg`, `Score`
(series solvers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Pen

/-! ## Leaves -/

-- Use Bool.rec for easy reduction at literal arguments (Fin 24 or Fin 2).

abbrev arity (solo : Bool) : ℕ := Bool.rec 24 2 solo

instance (solo : Bool) : NeZero (arity solo) := ⟨by cases solo <;> decide⟩

abbrev Leaf (solo : Bool) := Fin (arity solo)

/-- Proper subset for a label: neither empty nor full. -/
def Proper {α : Type} [Fintype α] (S : Finset α) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

namespace Leaf

def species : {solo : Bool} → Leaf solo → Fin 24
  | true, _ => 0
  | false, i => i

variable {solo : Bool}

def sign (neg : Bool) (i : Leaf solo) : Bool :=
  if solo = true ∧ i ≠ 0 then !neg else neg

def voice (neg : Bool) (S : Finset (Leaf solo)) : Voice :=
  ∑ i ∈ S, Voice.single i.species (Pen.sign (sign neg i))

end Leaf

/-! ## A slip and coupon -/

variable [Zoom]

/-- Data specifying a response. No clocks from other packets. -/
structure Slip (s : Staff) where
  k : Key
  snap : Snap s K
  Λ : KC
  venue : MF
  solo : Bool
  batch : Fin s.size
  neg : Bool
  drum : Drum KC
  ink : Ink K KC
  ct : K

variable {s : Staff}

namespace Slip

variable (l : Slip s)

abbrev Leaves := Leaf l.solo
abbrev book := (l.solo, l.batch)
def muted := Pen.muted l.book
def tints (i : l.Leaves) : Bool := l.muted || i == 0

def nib (i : l.Leaves) (j : s.Lane) (e : Bool) : Nib s :=
  ⟨j, e, Leaf.species i, Leaf.sign l.neg i⟩

/-- Marker multiplicities for the specified leaf. -/
def jobs (i : l.Leaves) : Bool → ℕ :=
  if l.tints i then MI.basis (Leaf.sign l.neg i) else 0

def label (S : Finset l.Leaves) : Label :=
  (Leaf.voice l.neg S).label

end Slip

/-- Metric coefficients, with full-set coefficient omitted (set to zero).
The hard shift is also omitted: it is fixed at zero here. -/
structure Coupon (l : Slip s) where
  y : K → Finset l.Leaves → MF

namespace Coupon

variable {l : Slip s} (c : Coupon l)

def series (cm : K) : Series l.Leaves MF :=
  Series.squarefree (c.y cm)

def vol (cm : K) :=
  EE.Formal.vol (c.series cm) (Raw.vol l.venue)

def F (cm : K) (S : Finset l.Leaves) : MF :=
  EE.Formal.density (Series.C l.Λ) (c.vol cm) (c.series cm) (MI.mark S)

def vac : MF :=
  Clock.mean (i := Fin 1) fun z => c.F (z.1 0) Finset.univ z.2

def ham (cm : K) (S : Finset l.Leaves) : OH :=
  let U := EE.Formal.upper (c.series cm) (MI.mark S)
  fun z => ∑ i, ∑ j, U z.1 i j * (z.2 i : KC) * (z.2 j : KC)

def bare : OH :=
  Clock.mean (i := Fin 1) fun z => c.ham (z.1 0) Finset.univ z.2

/-- Generator coefficients at proper subsets. -/
structure View (c : Coupon l) where
  g : K → ℕ → Finset l.Leaves → OH

namespace View

variable {c} (v : c.View)

def diff (cm : K) (ℓ : ℕ) (S : Finset l.Leaves) : OH :=
  Avg.diff (fun k => v.g cm k S) ℓ

/-- Convolution over positive splits via bracket. -/
def crossed (cm : K) (ℓ : ℕ) (S : Finset l.Leaves) : OH :=
  ∑ T ∈ S.powerset with T ≠ ∅ ∧ T ≠ S,
    OpticK.brC (c.ham cm T) (v.diff cm ℓ (S \ T))

def rhs (cm : K) (ℓ : ℕ) (S : Finset l.Leaves) : OH :=
  (if ℓ = 0 then c.ham cm S else 0) + v.crossed cm ℓ S

def gain (cm : K) : OH :=
  ∑ ℓ ∈ Finset.range (arity l.solo),
    ((ℓ : KC) + 1)⁻¹ • v.crossed cm ℓ Finset.univ

def mean : OH :=
  Clock.mean (i := Fin 1) fun z => v.gain (z.1 0) z.2

end View
end Coupon

/-! ## Support -/

open DSL

/-- Predicate on beam rulings. -/
abbrev Shade := Bool → K → Launch K → Prop

namespace Shade
variable (D : Shade) (p : Snap s K)

/-- Coverage at this tile pose. -/
def cover (ct : K) (x : K4) : Prop :=
  ∃ (e : Bool) (q : Spot),
    p.face e q ∧ p.hit e q = x ∧ IntK (ct - p.clkT e q) ∧ D e q.z q.l

/-- Uniform width on the face; can descend through deck aliases. -/
structure Good : Prop where
  wide : ∃ w : ℝ, ∀ (e : Bool) (q q' : Spot), p.face e q → p.face e q' →
    High w (q.z - q'.z) → High w (q.l - q'.l) → D e q.z q.l → D e q'.z q'.l
  mate (e : Bool) (q q' : Spot) :
    p.face e q → p.face e q' → (p.wing e).Mate q.a q'.a → IntK (q.z - q'.z) →
    D e q.z q.l → D e q'.z q'.l

end Shade

namespace Slip

variable (l : Slip s)

def coats (D : Shade) : Prop :=
  ∀ j, s.batch j = l.book → ∀ (e : Bool) (q : Spot),
    l.snap.live e j q → IntK (l.ct - l.snap.clkT e q) →
    (l.snap.record e j q).flare ≠ 0 →
    l.ink j e l.neg (l.snap.record e j q).take ≠ 0 →
    D e q.z q.l

def present (cm : K) (x : K4) : Prop :=
  ∃ j e, s.batch j = l.book ∧ l.snap.hardFoot e j x l.ct cm

/-- Stronger witness: the relevant ink on such a lane and wing is
not identically zero. -/
def staged (cm : K) (x : K4) : Prop :=
  ∃ j e, s.batch j = l.book ∧ l.snap.hardFoot e j x l.ct cm ∧ l.ink j e l.neg ≠ 0

def covered (x : K4) : Prop :=
  ∀ (D : Shade), D.Good l.snap → l.coats D → D.cover l.snap l.ct x

structure Shows (cm : K) (S : Finset l.Leaves) (x : K4) : Prop where
  present : S.Nonempty → l.present cm x
  staged : 0 ∈ S → l.staged cm x
  covered : 0 ∈ S → l.covered x

end Slip

/-! ## Leaf bookkeeping -/

open Finset
namespace Leaf

omit [Zoom]
variable {solo : Bool}

theorem card (solo) : Fintype.card (Leaf solo) = arity solo := Fintype.card_fin _

theorem two_le (solo) : 2 ≤ arity solo := by cases solo <;> decide

theorem proper_singleton (i : Leaf solo) : Proper {i} := by
  refine ⟨singleton_nonempty _, fun e => ?_⟩
  have h := congrArg Finset.card e
  rw [card_singleton, card_univ, card] at h
  exact (two_le solo).not_gt (h ▸ (by decide : 1 < 2))

theorem species_zero : species (0 : Leaf solo) = 0 := by cases solo <;> rfl

theorem species_solo (h : solo = true) (i : Leaf solo) : i.species = 0 := by
  subst solo
  rfl

theorem sign_zero (neg) : sign neg (0 : Leaf solo) = neg := by simp [sign]

theorem injective {neg : Bool} {i j : Leaf solo}
    (h : i.species = j.species) (h' : sign neg i = sign neg j) : i = j := by
  cases solo
  · exact h
  · revert i j
    cases neg <;> decide

theorem voice_empty (neg) : voice (solo := solo) neg ∅ = 0 := sum_empty

theorem voice_singleton (neg) (i : Leaf solo) :
    voice neg {i} = Voice.single i.species (Pen.sign (sign neg i)) :=
  sum_singleton ..

theorem voice_transaction (neg) (S : Finset (Leaf false)) (i : Leaf false) :
    voice neg S i = if i ∈ S then Pen.sign neg else 0 := by
  rw [voice, Finset.sum_apply]
  change (∑ j ∈ S, if i = j then Pen.sign (sign neg j) else 0) = _
  simp [sign]

theorem voice_solo_full (neg) : voice (solo := true) neg univ = 0 := by
  funext i
  have h : (univ : Finset (Leaf true)) = {0,1} := by decide
  rw [h, voice, sum_pair (by decide), Pi.add_apply]
  change Voice.single 0 (Pen.sign neg) i + Voice.single 0 (Pen.sign (!neg)) i = 0
  unfold Voice.single
  split
  · cases neg <;> rfl
  · rfl

theorem label_full (neg) : (voice (solo := solo) neg univ).label = 0 := by
  cases solo
  · funext j
    rw [Voice.label, voice_transaction, voice_transaction,
      ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), sub_self]
    rfl
  · rw [voice_solo_full, Voice.label_zero]

theorem label_proper (neg) {S : Finset (Leaf solo)} (h : Proper S) :
    (voice neg S).label ≠ 0 := by
  cases solo
  · intro e
    obtain ⟨i,hi⟩ := h.1
    apply h.2
    refine eq_univ_of_forall fun j => ?_
    by_contra hj
    have m := congrFun (Label.miss_label (voice neg S) j) i
    rw [e, Label.miss_zero, Pi.zero_apply, voice_transaction, voice_transaction,
      ite_eq_left hi, ite_eq_right hj, sub_zero] at m
    cases neg <;> contradiction
  · have ca : S.card = 1 := by
      refine le_antisymm (Nat.le_of_lt_succ ?_) (card_pos.mpr h.1)
      have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h.2⟩)
      rw [card_univ, card] at hh
      exact hh
    obtain ⟨i,rfl⟩ := card_eq_one.mp ca
    rw [voice_singleton]
    exact Label.single_eq_zero.not.mpr (by cases sign neg i <;> decide)

theorem label_solo (neg) (hs : solo = true) (S : Finset (Leaf solo)) :
    ∃ n, (voice neg S).label = Label.single 0 n := by
  subst solo
  refine ⟨voice neg S 0, congrArg Voice.label ?_⟩
  funext j
  by_cases hj : j = 0
  · subst j
    rw [Voice.single_self]
  rw [Voice.single_ne hj, voice, Finset.sum_apply]
  exact sum_eq_zero fun _ _ => Voice.single_ne hj _

end Leaf

namespace Slip

variable (l : Slip s)

theorem label_empty : l.label ∅ = 0 := by rw [label, Leaf.voice_empty, Voice.label_zero]

theorem label_singleton (i : l.Leaves) :
    l.label {i} = Label.single (Leaf.species i) (sign (Leaf.sign l.neg i)) := by
  rw [label, Leaf.voice_singleton]; rfl

theorem label_union {S T} (h : Disjoint S T) :
    l.label (S ∪ T) = l.label S + l.label T := by
  unfold label Leaf.voice
  rw [sum_union h, Voice.label_add]

theorem label_split {S T} (h : T ⊆ S) : l.label T + l.label (S \ T) = l.label S := by
  rw [← l.label_union disjoint_sdiff, union_sdiff_of_subset h]

theorem label_full : l.label univ = 0 := Leaf.label_full _

theorem label_proper {S} (h : Proper S) : l.label S ≠ 0 := Leaf.label_proper _ h

theorem label_size (S) : (l.label S).Small S.card := by
  intro j
  induction S using Finset.induction_on with
  | empty => rw [label_empty]; exact le_rfl
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, ← singleton_union, l.label_union
      (disjoint_singleton_left.mpr hi), label_singleton, Pi.add_apply, add_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih (by
      unfold Label.single Voice.label Voice.single
      split <;> split <;> cases Leaf.sign l.neg i <;> decide))

variable {j : s.Lane}

theorem solo_lane (hj : s.batch j = l.book) : s.solo j = l.solo :=
  congrArg Prod.fst hj

theorem takes (hj : s.batch j = l.book) (S) : s.Takes j (l.label S) :=
  fun h => Leaf.label_solo _ ((l.solo_lane hj).symm.trans h) _

theorem muted_solo (h : l.muted = true) : l.solo = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem tints_iff (i) : l.tints i = true ↔ l.muted = true ∨ i = 0 := by simp [tints]

theorem species_tints {i} (h : l.tints i = true) : Leaf.species i = 0 := by
  rcases (l.tints_iff _).mp h with h | rfl
  · exact Leaf.species_solo (l.muted_solo h) _
  · exact Leaf.species_zero

theorem jobs_zero : l.jobs 0 = MI.basis l.neg := by simp [jobs, tints, Leaf.sign_zero]

theorem nib_label (i j e) : (l.nib i j e).label = l.label {i} :=
  (l.label_singleton i).symm

theorem nib_active (hj : s.batch j = l.book) (i e) : (l.nib i j e).Active :=
  fun h => Leaf.species_solo ((l.solo_lane hj).symm.trans h) _

theorem nib_takes (hj : s.batch j = l.book) (i e) :
    (l.nib i j e).Takes (l.jobs i) := by
  refine ⟨l.nib_active hj i e, fun h => ite_eq_right (fun ht => h (l.species_tints ht)), fun _ => ?_⟩
  by_cases h : l.tints i = true
  · exact .inl (ite_eq_left h)
  · refine .inr ⟨ite_eq_right h, ?_⟩
    change s.muted j = false
    rw [Staff.muted, hj]
    exact Bool.eq_false_iff.mpr (fun hm => h ((l.tints_iff i).mpr (.inl hm)))

end Slip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
