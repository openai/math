module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew.Permit

/-!
# Tracks for train compression

Slot combinatorics, charges for imperfect splits, and detuning
geometry. ADS jbelt (“Reserve sampling”).
Second half: compression proof and `PoleTheory`.

Pay a smallness charge (price gain) on an **unclean** carriage:
a slot with a satellite interrupted from its predecessors. Pay
double for a group of satellites only (two or more). Thus when a
prefix is split, the only split not gaining two charges is the
correct one into previous prefix and last satellite. And in a
split of a terminal slot (whole chains), if both sides are clean
then both are terminal.

This bookkeeping identifies leading terms and leaves enough gain
for compression discrepancies after dividing by a pole. It allows
a proof with no enumeration or cancellation of tree diagrams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew.Track

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Code

variable {N : ℕ}

abbrev Car (N : ℕ) := Code (Quire N)
abbrev ChainId := Fin 5

def root (i : ChainId) : Car N := leg (.inl i)
def sat (j : Fin N) : Car N := leg (.inr j)

theorem root_ne (i) : root (N := N) i ≠ 0 := MI.basis_ne_zero _
theorem sat_ne (j : Fin N) : sat j ≠ 0 := MI.basis_ne_zero _

theorem root_size (i) : (root (N := N) i).size = 1 := MI.size_basis _
theorem sat_size (j : Fin N) : (sat j).size = 1 := MI.size_basis _

theorem cases_car {I : Car N} (l : I ≤ war) (z : I ≠ 0) :
    (∃ i, I = root i) ∨ (∃ j, I = sat j) ∨ 2 ≤ I.size := by
  rcases le_or_gt 2 I.size with e|e
  · exact .inr (.inr e)
  have p := MI.size_pos.mpr z
  obtain ⟨i|j, rfl⟩ := eq_leg l (by omega)
  · exact .inl ⟨i, rfl⟩
  · exact .inr (.inl ⟨j, rfl⟩)

/-! ## Chain slots -/

variable (v : Train N)

def row (i : ChainId) (k : ℕ) : Car N := code (v.chain i k)

def fore (j : Fin N) : Car N := code (v.before j)

def aft (j : Fin N) : Car N := code (v.through j)

variable {i : ChainId} {k : ℕ}

theorem root_row (b) : root b ≤ row v i k ↔ b = i :=
  (leg_le_code _ _).trans (Train.inl_mem_chain _)

theorem sat_row (j) : sat j ≤ row v i k ↔ v j = i ∧ j.val < k :=
  (leg_le_code _ _).trans (Train.inr_mem_chain _)

theorem small_row (i k) : small (row v i k) := by
  simp [row, Quire.count, Finset.filter_eq']

theorem active_row (i k) : Active (row v i k) := by
  have r := (root_row (k := k) v i).mpr rfl
  refine ⟨ne_of_gt ((pos_of_ne_zero (root_ne i)).trans_le r),
    lt_of_le_of_ne (code_le_war _) ?_⟩
  obtain ⟨b, n⟩ := exists_ne i
  exact fun e => n ((root_row v b).mp (e.symm ▸ leg_le_war _))

theorem active_fore (j) : Active (fore v j) := active_row v _ _
theorem active_aft (j) : Active (aft v j) := active_row v _ _

theorem stitch (j) : fore v j + sat j = aft v j := by
  rw [add_comm, aft, v.through_eq, code_insert (v.notMem_before _)]
  rfl

theorem fore_lt (j) : fore v j < aft v j := by
  rw [← stitch]
  exact lt_add_of_pos_right _ (pos_of_ne_zero (sat_ne _))

theorem aft_size (j) : 2 ≤ (aft v j).size :=
  Nat.succ_le_of_lt ((Nat.succ_le_of_lt (MI.size_pos.mpr (active_fore v j).1)).trans_lt
    (MI.size_lt_size (fore_lt v j)))

theorem row_cases (i k) :
    v.chain i k = {.inl i} ∨ ∃ j, i = v j ∧ v.chain i k = v.through j := by
  induction k with
  | zero =>
    left; ext (b|j) <;> simp
  | succ k ih =>
    by_cases e : ∃ j, v j = i ∧ j.val = k
    · obtain ⟨j, rfl, rfl⟩ := e
      exact .inr ⟨j, rfl, rfl⟩
    have eqn : v.chain i (k+1) = v.chain i k := by
      ext (b|j)
      · simp
      simp only [Train.inr_mem_chain]
      by_cases h : v j = i
      · have : j.val ≠ k := fun eq => e ⟨_, h, eq⟩
        rw [and_iff_right h, and_iff_right h]
        omega
      · simp [h]
    rwa [eqn]

def PrefixCar (I : Car N) : Prop := ∃ j, I = aft v j

/-! ## Charges -/

def Clean (I : Car N) : Prop := ∀ j, sat j ≤ I → aft v j ≤ I
def Pure (I : Car N) : Prop := ∀ i, ¬ root i ≤ I

variable {I J J' : Car N}

theorem row_mono {l} (h : k ≤ l) : row v i k ≤ row v i l := by
  apply code_le_code.mpr
  rintro (b|j)
  · simp
  rw [Train.inr_mem_chain, Train.inr_mem_chain]
  exact fun e => ⟨e.1, e.2.trans_le h⟩

theorem clean_row (i k) : Clean v (row v i k) := by
  intro j h
  obtain ⟨rfl, l⟩ := (sat_row v j).mp h
  exact row_mono v l

theorem clean_zero : Clean v 0 :=
  fun j h => ((sat_ne j) (nonpos_iff_eq_zero.mp h)).elim

theorem clean_root (i) : Clean v (root i) := by
  intro j h
  simp [sat, root, leg, MI.basis_apply] at h

theorem pure_sat (j : Fin N) : Pure (sat j) := by
  intro i h
  simp [sat, root, leg, MI.basis_apply] at h

variable {v}

theorem Pure.down (h : Pure I) (l : J ≤ I) : Pure J := fun i e => h i (e.trans l)

theorem Clean.root_le (h : Clean v I) {j} (l : sat j ≤ I) : root (v j) ≤ I :=
  ((root_row v _).mpr rfl).trans (h j l)

theorem Pure.dirty (h : Pure I) (l : I ≤ war) (z : I ≠ 0) : ¬ Clean v I := by
  intro a
  obtain ⟨i|j, e⟩ := exists_leg_le l z
  · exact h i e
  · exact h _ (a.root_le e)

theorem sat_split (j) : sat j ≤ J+J' → sat j ≤ J ∨ sat j ≤ J' := by
  simp [sat, leg]

theorem Clean.add (a : Clean v J) (b : Clean v J') : Clean v (J+J') := by
  intro j h
  rcases sat_split _ h with l|l
  · exact (a j l).trans le_self_add
  · exact (b j l).trans le_add_self

open Classical in
def tax (v : Train N) (p : ℝ) (I : Car N) :=
  if Clean v I then 0 else if Pure I ∧ 2 ≤ I.size then 2*p else p

variable {p : ℝ}

theorem no_tax (p : ℝ) (a : Clean v I) : tax v p I = 0 := ite_eq_left a

theorem tax_nonneg (v : Train N) (hp : 0 ≤ p) (I) : 0 ≤ tax v p I := by
  unfold tax
  split
  · exact le_rfl
  split <;> linarith only [hp]

theorem tax_dirty (hp : 0 ≤ p) (h : ¬ Clean v I) : p ≤ tax v p I := by
  rw [tax, ite_eq_right h]
  split <;> linarith only [hp]

theorem tax_sat (v : Train N) (p) (j) : tax v p (sat j) = p := by
  have e : ¬ Clean v (sat j) := (pure_sat j).dirty (leg_le_war _) (sat_ne j)
  simp [tax, e, sat_size]

theorem tax_split (v : Train N) (hp : 0 ≤ p) (l : J+J' ≤ war) :
    tax v p (J+J') ≤ tax v p J + tax v p J' := by
  by_cases a : J = 0
  · rw [a, zero_add, no_tax _ (clean_zero _), zero_add]
  by_cases b : J' = 0
  · rw [b, add_zero, no_tax _ (clean_zero _), add_zero]
  rw [tax]
  split
  · exact add_nonneg (tax_nonneg _ hp _) (tax_nonneg _ hp _)
  rename_i d
  split
  · rename_i h
    rw [two_mul]
    exact add_le_add
      (tax_dirty hp ((h.1.down le_self_add).dirty (le_self_add.trans l) a))
      (tax_dirty hp ((h.1.down le_add_self).dirty (le_add_self.trans l) b))
  by_cases e : Clean v J
  · rw [no_tax _ e, zero_add]
    exact tax_dirty hp fun g => d (e.add g)
  · exact (tax_dirty hp e).trans (le_add_of_nonneg_right (tax_nonneg _ hp _))

variable {j : Fin N}

private theorem split_sat (hp : 0 ≤ p) (ek : J' ≠ 0)
    (e : J+J' = aft v j) (m : sat j ≤ J) :
    (J = sat j ∧ J' = fore v j) ∨ 2*p ≤ tax v p J + tax v p J' := by
  have l : J+J' ≤ war := e ▸ (active_aft v j).le
  have d : ¬ Clean v J := by
    intro h
    have g := h _ m
    rw [← e] at g
    exact ek (by simpa using g)
  by_cases a : 2 ≤ J.size
  swap
  · have sz : J.size ≤ (sat j).size := by rw [sat_size]; omega
    obtain rfl := MI.eq_of_le_size m sz
    rw [← stitch, add_comm (fore v j)] at e
    exact .inl ⟨rfl, add_left_cancel e⟩
  right
  by_cases b : Pure J
  · rw [tax, ite_eq_right d, ite_eq_left ⟨b, a⟩]
    exact le_add_of_nonneg_right (tax_nonneg _ hp _)
  have c : Pure J' := by
    intro i h
    apply b
    intro k hk
    have hi := (root_row v _).mp (h.trans (le_add_self.trans e.le))
    have hi' := (root_row v _).mp (hk.trans (le_self_add.trans e.le))
    subst i
    subst k
    exact separate l hk (root_ne _) h
  rw [two_mul]
  exact add_le_add (tax_dirty hp d) (tax_dirty hp (c.dirty (le_add_self.trans l) ek))

theorem split_aft (hp : 0 ≤ p) (ej : J ≠ 0) (ek : J' ≠ 0)
    (e : J+J' = aft v j) :
    (J = fore v j ∧ J' = sat j) ∨
    (J = sat j ∧ J' = fore v j) ∨
    2*p ≤ tax v p J + tax v p J' := by
  rcases sat_split j (show sat j ≤ J+J' by rw [e, ← stitch]; exact le_add_self) with m|m
  · exact .inr (split_sat hp ek e m)
  rcases split_sat hp ej ((add_comm ..).trans e) m with c|c
  · exact .inl c.symm
  · rw [add_comm] at c; exact .inr (.inr c)

/-! ## End of the track: whole chains -/

variable (v)
variable {L : Car 0}

/-- Inflate to whole chains. -/
def endMap : Blocks (Option (Quire 0)) (Option (Quire N)) where
  toFun L
    | none => L none
    | some (.inl i) => L (some (.inl i))
    | some (.inr j) => L (some (.inl (v j)))
  map_zero' := funext (by rintro (_|i|j) <;> rfl)
  map_add' _ _ := funext (by rintro (_|i|j) <;> rfl)
  le_iff := by
    intro _ _
    constructor
    · rintro h (_|i|j)
      · exact h none
      · exact h (some (.inl i))
      · exact Fin.elim0 j
    · rintro h (_|i|j)
      · exact h none
      · exact h _
      · exact h _

theorem fit : Fit (endMap v) where
  top := funext (by rintro (_|i|j) <;> rfl)
  test := by
    apply funext
    rintro (_|i|j) <;> simp [endMap, mark, MI.basis_apply]

theorem end_root (i) : endMap v (root i) = row v i N := by
  apply funext
  rintro (_|b|j) <;>
    simp [endMap, row, root, leg, MI.basis_apply, code_none, code_some]

theorem root_end (i) : root i ≤ endMap v L ↔ root i ≤ L := by
  simp [root, leg, endMap]

theorem clean_end (L) : Clean v (endMap v L) := by
  intro j h
  have k : root (v j) ≤ L := by simpa [endMap, root, sat, leg] using h
  have e := (endMap v).le_iff.mpr k
  rw [end_root] at e
  exact (row_mono v j.isLt).trans e

theorem small_end (L) : small (endMap v L) ↔ small L := by
  have e (i) : leg (.inl i) ≤ endMap v L ↔ leg (.inl i) ≤ L := root_end v i
  unfold small Quire.count
  rw [Finset.filter_congr (s := Finset.univ) (p := fun i => Sum.inl i ∈ Code.leaves (endMap v L))
    (q := fun i => Sum.inl i ∈ Code.leaves L) (fun i _ => by rw [mem_leaves, mem_leaves, e])]

theorem active_end (L) : Active (endMap v L) ↔ Active L := by
  rw [Active, Active, ← (fit v).top]
  simp [lt_iff_le_not_ge, (endMap v).le_iff]

theorem size_end (l : L ≤ war) (t : 2 ≤ L.size) :
    2 ≤ (endMap v L).size := by
  have z : L ≠ 0 := by rintro rfl; simp at t
  obtain ⟨i|j, m⟩ := exists_leg_le l z
  swap
  · exact Fin.elim0 j
  have e : ¬ L ≤ root i := by
    intro h
    have := t.trans (MI.size_mono h)
    rw [root_size] at this
    omega
  have r : root i < endMap v L :=
    lt_of_le_not_ge ((root_end v _).mpr m) (fun h => by
      apply e
      refine (endMap v).le_iff.mp (h.trans ?_)
      exact (root_end v _).mpr le_rfl)
  have s := MI.size_lt_size r
  rw [root_size] at s
  exact s

theorem end_not_prefix (t : 2 ≤ L.size) : ¬ PrefixCar v (endMap v L) := by
  rintro ⟨j, e⟩
  have h : L ≤ root (v j) := (endMap v).le_iff.mp (by
    rw [e, end_root]; exact row_mono v j.isLt)
  have := t.trans (MI.size_mono h)
  rw [root_size] at this
  omega

variable {v}

theorem Clean.lag (a : Clean v J) (l : J ≤ war) (j : Fin N) :
    J (some (.inr j)) ≤ J (some (.inl (v j))) := by
  by_cases e : J (some (.inr j)) = 0
  · rw [e]; exact Nat.zero_le _
  have h : sat j ≤ J := MI.basis_le_iff.mpr (Nat.pos_of_ne_zero e)
  exact (l (some (.inr j))).trans (MI.basis_le_iff.mp (a.root_le h))

theorem end_split (a : Clean v J) (b : Clean v J')
    (l : J+J' ≤ war) (e : J+J' = endMap v L) :
    J ∈ Set.range (endMap v) := by
  let L' : Car 0 := fun
    | none => J none
    | some (.inl i) => J (some (.inl i))
    | some (.inr j) => Fin.elim0 j
  refine ⟨L', funext ?_⟩
  rintro (_|i|j)
  · rfl
  · rfl
  change J (some (.inl (v j))) = _
  have r := a.lag (le_self_add.trans l) j
  have s := b.lag (le_add_self.trans l) j
  have eqn : (J+J' : Car N) (some (.inl (v j))) = (J+J' : Car N) (some (.inr j)) := by
    rw [e]; rfl
  rw [Pi.add_apply, Pi.add_apply] at eqn
  omega

theorem end_gain (hp : 0 ≤ p)
    (l : J+J' ≤ war) (e : J+J' = endMap v L) (h : J ∉ Set.range (endMap v)) :
    p ≤ tax v p J + tax v p J' := by
  by_cases a : Clean v J
  · rw [no_tax _ a, zero_add]
    exact tax_dirty hp fun b => h (end_split a b l e)
  exact (tax_dirty hp a).trans (le_add_of_nonneg_right (tax_nonneg _ hp _))

/-! ## Labels on the two tracks -/

variable [Zoom] {w : Quire N → Note} {t : Keyboard}

local notation "full" => Battle.full

def seat (v : Train N) (w : Quire N → Note) (i : ChainId) (k : ℕ) : Note :=
  Train.merge w i (v.chain i k)

section
variable (v w t)

theorem seat_label (i k) :
    (full t w).label (row v i k) = (seat v w i k).lab :=
  (full t w).label_code _

theorem seat_cases (i k) :
    row v i k = root i ∧ seat v w i k = w (.inl i) ∨
    ∃ j, row v i k = aft v j ∧ seat v w i k = v.child w j := by
  rw [row, seat]
  rcases row_cases v i k with e|⟨j, rfl, e⟩
  · left
    rw [e, code_singleton]
    refine ⟨rfl, ?_⟩
    simp [Train.merge, Note.lab, Note.spin, Note.level, Note.key, Voice.spin, Voice.level, Voice.key]
  · right
    rw [e]
    exact ⟨j, rfl, rfl⟩

theorem label_end (l : L ≤ war) :
    (full t w).label (endMap v L) = (v.last t w).label L := by
  rw [← code_leaves l]
  generalize Code.leaves L = s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    rw [code_insert h, Blocks.map_add, Battle.label_add, ih, Battle.label_add, Battle.label_leg]
    congr 1
    cases a with
    | inr j => exact Fin.elim0 j
    | inl i =>
      rw [← root, end_root, seat_label]
      rfl

theorem top_end :
    (full t w).topLabel = (v.last t w).topLabel := by
  have e := label_end v w t le_rfl
  rwa [(fit v).top, Battle.label_war, Battle.label_war] at e

end

theorem kept_end :
    (full t w).kept small (endMap v L) ↔ (v.last t w).kept small L := by
  rw [Battle.kept, Battle.kept, active_end, small_end]; rfl

/-! ## Transferring detuning and gaps -/

variable [Request] [Design] [Forecast]
  {s : Stage} {l m : Label}

/-- Change from plane bookkeeping to actual label, keeping charge. -/
structure Moves (s : Stage) (l m : Label) : Prop where
  q : l.q = m.q
  b : Price (s.fy 0.49) (l.b - m.b)
  key : Price (s.fy 0.2) (l.2 - m.2)

namespace Moves

theorem zero : Moves s 0 0 := ⟨rfl, by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

theorem add (a : Moves s l m) {l' m'} (b : Moves s l' m') : Moves s (l+l') (m+m') where
  q := congrArg₂ _ a.q b.q
  b := by
    change Price _ ((l.b+l'.b) - (m.b+m'.b))
    rw [add_sub_add_comm]
    exact a.b.add b.b
  key := by
    rw [Prod.snd_add, Prod.snd_add, add_sub_add_comm]
    exact a.key.add b.key

variable [PlaneTheory]

theorem leaf (hs : s.Valid) {n} (f : Fresh s n) :
    Moves s (Frequency.model s n).lab n.lab where
  q := rfl
  b := (Frequency.b_error hs f.toTuned).sub_symm
  key := by
    have e := Frequency.resonance_error hs f.toTuned
    have a := (e.mono (by eprice [s.weight_pos])).add f.resonance
    rw [sub_add_cancel] at a
    exact a.sub_symm

theorem resonance (h : Moves s l m) (hs : s.Valid) (a : s.Audible m)
    (σ d x y : K) (e : x-y = l.2-m.2) :
    Price (s.fy 0.2) (s.Λ (m.1, σ, d, y) - s.Λ (l.1, σ, d, x)) := by
  have b := Frequency.ref_cost hs _ a h.b
  rw [add_sub_cancel] at b
  have u : Price (s.fy 0.2) (s.baseKey (l.1, σ, d) - s.baseKey (m.1, σ, d)) := by
    change Price _ ((-(s.c*l.b^2/l.q + σ*s.Ω + |l.q|/l.q*s.Φ*(d+1/2))) -
      (-(s.c*m.b^2/m.q + σ*s.Ω + |m.q|/m.q*s.Φ*(d+1/2))))
    rw [h.q, neg_sub_neg, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact b.sub_symm.mono (by eprice [s.weight_pos])
  have v : Price (s.fy 0.2) (x-y) := e.symm ▸ h.key
  rw [Plane.Λ, Plane.Λ, sub_sub_sub_comm]
  exact v.sub_symm.sub u.sub_symm

theorem gap (h : Moves s l m) (hs : s.Valid) (a : s.Audible m)
    {p} (g : s.Gap l p) (lo : p < s.fy 0.2) :
    s.Gap m p := by
  rintro ⟨σ, d, y⟩ u r
  let x := l.2 + (y-m.2)
  let i : Voice := (σ, d, x)
  have j : i.Valid l :=
    ⟨u.spin, u.int, u.nonneg, by
      change IntK (l.2 + (y-m.2) - l.2)
      rw [add_sub_cancel_left]
      exact u.twist⟩
  have e : Price (s.fy 0.2) (s.Λ (m.note (σ, d, y)) - s.Λ (l.note i)) :=
    h.resonance hs a σ d x y (by dsimp [x]; abel)
  have b := (g i j r).add (e.high lo)
  rwa [add_sub_cancel] at b

end Moves

/-! ## Geometry from a valid layout -/

abbrev gap (s : Stage) := fee s 230.451
abbrev toll (s : Stage) := fee s 230.117

theorem prefix_range (s : Stage) : Bond.Range s (prefixGap s) :=
  ⟨le_rfl, by eprice [s.weight_pos]⟩

theorem prefix_nonneg (s : Stage) : 0 ≤ prefixGap s := by eprice [s.weight_pos]

structure Line (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N)
    (r : ℝ) (y : K) : Prop where
  bench : Workshop s t
  count : N ≤ s.m.v 230.06
  ready : (full t w).Ready s
  still : (full t w).Still
  near : (full t w).Near y
  fresh (i : Quire N) : Fresh s (w i)
  scale : Bond.TrueScale s r
  valid : v.Valid s r (t.reed ∘ w)

variable {r : ℝ} {y : K}

namespace Line

variable (u : Line s t w v r y)
include u

theorem length : Length s (Quire N) := by
  have h := u.count
  unfold Length
  simp [Quire, Nat.card_eq_fintype_card]
  eprice [h]

theorem audible (a : Active I) : s.Audible ((full t w).label I) :=
  u.ready.audible I a trivial

theorem audible_child (j) : s.Audible (v.child w j).lab := by
  have e := u.audible (active_aft v j)
  rw [aft, Battle.label_code] at e
  exact e

theorem still_end : (v.last t w).Still := by
  rw [Battle.Still, ← top_end]
  exact u.still

theorem near_end : (v.last t w).Near y := by
  intro L a _
  rw [← label_end _ _ _ a.le]
  exact u.near _ ((active_end _ _).mpr a) trivial

theorem join (j) : Hand.join (v.prev w j) (v.child w j) = v.hand w j := by
  have h := u.valid.satellite j
  rw [Hand.join, Train.of_prev_child _ _ _ h.1 h.2]
  rfl

omit u [Request] [Design] [Forecast] in
theorem bond (j) :
    (t.reed (v.prev w j), t.reed (v.child w j)) =
      v.bond (t.reed ∘ w) j :=
  Prod.ext (Train.reed_merge ..) (Train.reed_merge ..)

variable [PlaneTheory]

theorem moves (S : Finset (Quire N)) :
    Moves s (∑ i ∈ S, (s.baseNote (t.reed (w i))).lab) ((full t w).label (code S)) := by
  rw [Battle.label_code, u.bench.frame]
  induction S using Finset.induction with
  | empty => simpa using (Moves.zero (s := s))
  | @insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Moves.leaf u.ready.valid (u.fresh _)).add ih

/-- Cheap solve on kept nonsingleton slots except the prefixes. -/
theorem cheap (k : (full t w).kept small I) (m : 2 ≤ I.size) (h : ¬ PrefixCar v I) :
    s.Gap ((full t w).label I) (gap s) := by
  have e := code_leaves k.1.le
  have z := u.moves I.leaves
  rw [e] at z
  refine z.gap u.ready.valid (u.audible k.1)
    (u.valid.gap _ ?_ k.2.2 ?_) (by eprice [s.weight_pos])
  · rwa [← size_code, e]
  · rintro ⟨j, hj⟩
    rw [hj] at e
    exact h ⟨j, e.symm⟩

theorem child (j) : ExactPrice (prefixGap s) (s.Λ (v.child w j)) := by
  let z := v.child (s.baseNote ∘ (t.reed ∘ w)) j
  have k : Moves s z.lab (v.child w j).lab := by
    have e := u.moves (v.through j)
    rw [Battle.label_code] at e
    exact e
  have d : Price (s.fy 0.2) (s.Λ (v.child w j) - s.Λ z) :=
    k.resonance u.ready.valid (u.audible_child j) z.spin z.level _ _ rfl
  have e : ExactPrice (prefixGap s) (s.Λ z) := u.valid.child j
  have := e.add (d.high (by eprice [s.weight_pos]))
  rwa [add_sub_cancel] at this

theorem child_tuned (j) : s.Tuned (v.child w j) :=
  let n := (u.fresh (.inl (v j))).toTuned
  ⟨⟨n.valid.spin, n.valid.int, n.valid.nonneg⟩, u.audible_child j, n.level,
    (u.child j).price.mono (by eprice [s.weight_pos])⟩

theorem seat_status (i k) :
    s.Tuned (seat v w i k) ∧ Price (prefixGap s) (s.Λ (seat v w i k)) := by
  rcases seat_cases v w i k with ⟨_, m⟩|⟨j, _, m⟩
  · rw [m]
    exact ⟨(u.fresh _).toTuned, (u.fresh _).resonance.mono (by eprice [s.weight_pos])⟩
  · rw [m]
    exact ⟨u.child_tuned _, (u.child _).price⟩

theorem end_status (i) :
    s.Tuned (v.terminal w i) ∧ Price (prefixGap s) (s.Λ (v.terminal w i)) := by
  cases i with
  | inl i => exact u.seat_status i N
  | inr j => exact Fin.elim0 j

theorem end_ready : (v.last t w).Ready s where
  toDuty := Battle.duty_full _ _ (by simp [Quire, Nat.card_eq_fintype_card])
  valid := u.ready.valid
  keys := u.ready.keys
  tuned i := (u.end_status i).1
  audible I a _ := by rw [← label_end _ _ _ a.le]; exact u.audible ((active_end _ _).mpr a)
  gap I a _ f := by
    rw [← label_end _ _ _ a.le]
    refine u.ready.gap _ ((active_end _ _).mpr a) trivial ⟨size_end v a.le f.1, fun _ => ?_⟩
    rw [← (fit v).complement a.le]
    exact size_end v tsub_le_self (f.2 u.still_end)

theorem sound (j) : (v.hand w j).Sound s where
  a := (u.seat_status (v j) j.val).1
  b := (u.fresh _).toTuned
  d := u.child_tuned _
  key := (add_comm ..).trans (v.lab_child w j).symm

theorem here (j) : ((v.bond (t.reed ∘ w) j).there y).Here := by
  have e := u.near (aft v j) (active_aft v j) trivial
  rw [aft, Battle.label_code] at e
  rw [← bond, u.bench.frame]
  exact .inr (Frequency.near_reed u.ready.valid (u.child_tuned _) e)

theorem detuning (j) :
    Detuning s t (prefixGap s) (v.hand w j).d :=
  u.bench.detuning (u.sound j).d (prefix_range s) (u.child j)

variable [BondTheory]

theorem cubic (j) :
    Price (-(fee s 230.115)) ((v.hand w j).c t) ∧
    Low (fee s 230.115) ((v.hand w j).c t) := by
  have k : ∃ G, s.Timber G ∧ t = s.keys G := u.ready.keys
  obtain ⟨G, hg, rfl⟩ := k
  have e := u.join j
  have a := u.sound j
  rw [← e] at a ⊢
  have b := u.valid.bond j
  rw [← bond] at b
  exact (BondTheory.coupons u.ready.valid u.scale (prefix_range s)).attachment G
    (v.prev w j) (v.child w j) hg a.a a.d b a.b

theorem factor (j) :
    Price (prefixGap s - toll s) ((v.hand w j).factor t) :=
  ((u.detuning j).price.neg.div (u.cubic j).2).mono (by eprice [s.weight_pos])

theorem low (j) :
    Low (prefixGap s + toll s) ((v.hand w j).factor t) :=
  ((u.detuning j).low.neg.div (u.cubic j).1 (u.cubic j).2.ne_zero).mono
    (by eprice [s.weight_pos])

theorem attachments : v.Attachments s t w y where
  sound := u.sound
  test j := (u.bench.playing (u.child_tuned j)).reed
  price j := (u.factor j).mono (by eprice [s.weight_pos])
  low j := (u.low j).mono (by eprice [s.weight_pos])
  here := u.here
  join := u.join
  bond := bond

theorem ticket_pair (S : Finset (Fin N)) :
    Price (S.card * (prefixGap s - toll s)) (∏ j ∈ S, (v.hand w j).factor t) ∧
    Low (S.card * (prefixGap s + toll s)) (∏ j ∈ S, (v.hand w j).factor t) := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact ⟨.one, ExactPrice.one.low⟩
  | @insert j S h ih =>
    rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    constructor
    · exact (u.factor j).mul ih.1
    · rw [add_mul, one_mul]
      exact (u.low j).mul ih.2

theorem ticket :
    Price (N * prefixGap s - Train.toll s) (v.ticket w t) ∧
    Low (N * prefixGap s + Train.toll s) (v.ticket w t) := by
  have h := u.ticket_pair Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, mul_sub, mul_add] at h
  have l : N * toll s ≤ Train.toll s := by
    have z : 0 ≤ toll s := by eprice [s.weight_pos]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.count) z)
    eprice [s.weight_pos]
  exact ⟨h.1.mono (sub_le_sub_left l _), h.2.mono (by gcongr)⟩

end Line

end
end

/-!
# Compression along a train

ADS jbelt (“Reserve sampling”), replacing the satellite transport
calculation.

Cut the initial and terminal combats. Use tiny boosts on the
satellites (the ticket factors and their variations). Use also
uniform padding on *all* leaves to make the estimates close
cleanly without size-dependent losses.

We track normalized fields in both base and marked slots. At
every prefix we can replace with the padded merged note to
precision one detuning factor. Indeed the forcing is suppressed
by one such factor and the cubic tile computes its Schur
projection to precision two factors: only the correct split
survives. Thus the pole estimate, with the small tested response,
consumes one factor and leaves one.

Now put the terminal profiles on the slots of whole chains.
We have just seen that this substitution matches to precision
one detuning factor on each single chain. This estimate propagates
to all whole-chain slots and to the action: imperfect splits
already have a detuning gain, and no pole solve remains. We can
then remove padding and conclude the action/test compression
of `PoleTheory`.
-/

noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
    {N : ℕ} {s : Stage} {t : Keyboard} {w : Quire N → Note} {v : Train N}
    {I J : Car N} {L : Car 0} {r : ℝ} {y : K}
    {H : MF} {h : Hand}
    {Y V : Duel (Quire N)} {U : Duel (Quire 0)}

local notation "full" => Battle.full

/-! ## Padding and charges -/

abbrev cushion (s : Stage) := fee s 230.452

theorem cushion_nonneg (s : Stage) : 0 ≤ cushion s := by eprice [s.weight_pos]

def pad (s : Stage) : KC := mon (3*cushion s)
def padding (s : Stage) (I : Car N) : KC := pad s ^ I.size
def pillow (s : Stage) (I : Car N) : Dot := scalar (padding s I)

theorem pad_exact (s : Stage) : ExactPrice (3*cushion s) (pad s) :=
  (ExactPrice.mon _).ofK

theorem pillow_price (s : Stage) (z : I ≠ 0) :
    Price (3*cushion s) (pillow s I) := by
  have n : (1 : ℝ) ≤ I.size := by exact_mod_cast (show 1 ≤ I.size from MI.size_pos.mpr z)
  exact price_scalar (((pad_exact s).pow I.size).price.mono
    (le_mul_of_one_le_left (by eprice [s.weight_pos]) n))

theorem padding_add (s : Stage) (I J : Car N) :
    padding s (I+J) = padding s I * padding s J := by simp [padding, pow_add]

theorem pillow_root (s : Stage) (i) :
    pillow s (root (N := N) i) = scalar (pad s) := by simp [pillow, padding, root_size]

theorem padding_sat (s : Stage) (j : Fin N) :
    padding s (sat j) = pad s := by simp [padding, sat_size]

def charge (s : Stage) (v : Train N) (I : Car N) :=
  tax v (prefixGap s) I

open Classical in
def dues (s : Stage) (v : Train N) (I : Car N) :=
  if I = 0 then 0 else charge s v I + cushion s

section
variable (s v)

theorem dues_pos (z : I ≠ 0) :
    dues s v I = charge s v I + cushion s := ite_eq_right z

theorem dues_zero : dues s v 0 = 0 := ite_eq_left rfl

theorem dues_ge (z : I ≠ 0) :
    cushion s ≤ dues s v I := by
  rw [dues_pos _ _ z]
  exact le_add_of_nonneg_left (tax_nonneg v (prefix_nonneg s) _)

theorem dues_clean (a : Clean v I) (z : I ≠ 0) :
    dues s v I = cushion s := by rw [dues_pos _ _ z, charge, no_tax _ a, zero_add]

theorem dues_sat (j) :
    dues s v (sat j) = prefixGap s + cushion s := by
  rw [dues_pos _ _ (sat_ne j), charge, tax_sat]

theorem dues_fore (j) :
    dues s v (fore v j) = cushion s :=
  dues_clean _ _ (clean_row v _ _) (active_fore v j).1

theorem dues_aft (j) :
    dues s v (aft v j) = cushion s :=
  dues_clean _ _ (clean_row v _ _) (active_aft v j).1

variable {J' : Car N}

theorem dues_both {p} (a : J ≠ 0) (b : J' ≠ 0)
    (g : p ≤ charge s v J + charge s v J') :
    p + 2*cushion s ≤ dues s v J + dues s v J' := by
  rw [dues_pos _ _ a, dues_pos _ _ b, add_add_add_comm (charge ..), ← two_mul]
  gcongr

theorem dues_base (l : I ≤ war) (z : J ≠ 0) (m : J < I) :
    charge s v I + 2*cushion s ≤ dues s v J + dues s v (I-J) :=
  dues_both s v z (tsub_pos_of_lt m).ne' (by
    have e := tax_split v (prefix_nonneg s) ((add_tsub_cancel_of_le m.le).le.trans l)
    rwa [add_tsub_cancel_of_le m.le] at e)

theorem dues_prefix {j} (z : J ≠ 0) (m : J < aft v j) :
    prefixGap s + 2*cushion s ≤ dues s v J + dues s v (aft v j - J) := by
  have y := (tsub_pos_of_lt m).ne'
  have e := add_tsub_cancel_of_le m.le
  rcases split_aft (prefix_nonneg s) z y e with ⟨a, b⟩|⟨a, b⟩|d
  · rw [b, a, dues_fore, dues_sat]
    linarith only
  · rw [b, a, dues_sat, dues_fore]
    linarith only
  · exact dues_both s v z y (le_trans (by eprice [s.weight_pos]) d)

theorem dues_rate : Rate (dues s v) where
  zero := dues_zero ..
  split {J J'} l := by
    by_cases a : J = 0
    · rw [a, zero_add, dues_zero, zero_add]
    by_cases b : J' = 0
    · rw [b, add_zero, dues_zero, add_zero]
    rw [dues_pos s v (by simp [a])]
    exact le_trans (by linarith only [cushion_nonneg s])
      (dues_both s v a b (show charge s v (J + J') ≤ _ from tax_split v (prefix_nonneg s) l))

end

theorem close_dues {x y : Slip} {d p}
    (l : Price d x) (e : Price (prefixGap s + cushion s) (x-y))
    (ld : d = cushion s) (lp : p ≤ prefixGap s + cushion s) :
    Both d p x y := by
  have k := l.sub (e.mono (by rw [ld]; eprice [s.weight_pos]))
  rw [sub_sub_cancel] at k
  exact ⟨l, k, e.mono lp⟩

/-! ## Satellite boost -/

def tick (s : Stage) (t : Keyboard) (H : MF) (h : Hand) : Dot :=
  scale (pad s * h.factor t) (-h.change t H)

theorem refund (s : Stage) (ne : h.c t ≠ 0) (H) :
    boost (tick s t H h) (fare t H h) =
      scalar (pad s * -(t.d h.d : KC)) := by
  apply Prod.ext <;> simp only [boost, tick, fare, scale, scalar, Hand.change, Hand.factor,
    smul_eq_mul] <;> field_simp
  ring

theorem refund_prefix (s : Stage) (ne : h.c t ≠ 0) (H) (v : Train N) (j) :
    boost (pillow s (fore v j)) (boost (tick s t H h) (fare t H h)) =
      -((t.d h.d : KC) • pillow s (aft v j)) := by
  rw [refund s ne, pillow, boost_scalar, ← stitch, pillow, padding_add, padding_sat]
  apply Prod.ext <;> simp [scalar]
  ring

omit [Request] [Design] [Forecast] in
theorem kept_aft (v : Train N) (w : Quire N → Note) (t : Keyboard) (j) :
    (full t w).kept small (aft v j) :=
  ⟨active_aft v j, trivial, small_row v _ _⟩

/-- Cut on initial profiles. -/
structure Trip (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N)
    (r : ℝ) (y : K) (H : MF) (Y : Duel (Quire N)) : Prop
    extends Line s t w v r y where
  mark : Medic s H
  response (j) : Price (2*prefixGap s) (t.P H (t.reed (v.child w j)))
  run : Run s t (full t w) small H Y
  root_eq (i) : pack Y (root i) =
    boost (pillow s (root (N := N) i)) (shoot t H (w (.inl i)))
  sat_eq (j) : pack Y (sat j) =
    boost (tick s t H (v.hand w j)) (shoot t H (w (.inr j)))

/-- Induction conclusions at each slot. -/
structure Bounds (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N)
    (H : MF) (Y : Duel (Quire N)) (I : Car N) : Prop where
  price : Price (dues s v I) (pack Y I)
  match_aft {j} : I = aft v j →
    Price (prefixGap s + cushion s)
      (pack Y I - boost (pillow s I) (shoot t H (v.child w j)))

def Lower (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N)
    (H : MF) (Y : Duel (Quire N)) (I : Car N) :=
  ∀ J, J ≠ 0 → J < I → Bounds s t w v H Y J

/-- Target for the pole criterion. -/
abbrev midway (s : Stage) := prefixGap s + 1.5*cushion s

section

-- Internal lemmas; take recurring contract dependencies as a unit.

set_option linter.unusedSectionVars false

variable [ProfileTheory] [CombatTheory] [ArcTheory] [LedgerTheory]
    [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
    [Cal.ZoomTheory] [PlaneTheory] [BondTheory]

namespace Trip

variable (u : Trip s t w v r y H Y)
include u

theorem tick_price (j) :
    Price (prefixGap s + 2*cushion s) (tick s t H (v.hand w j)) := by
  have p := (pad_exact s).price.mul (u.factor j)
  have f := u.bench.fare_price (u.sound j) u.mark
  unfold fare at f
  have q := (price_components f).2.div (u.cubic j).2
  exact ⟨p.mono (by eprice [s.weight_pos]), (p.mul q.neg).mono (by eprice [s.weight_pos])⟩

theorem pillow_field {n} (a : s.Tuned n) (z : I ≠ 0) :
    Price (cushion s) (boost (pillow s I) (shoot t H n)) :=
  (price_boost (pillow_price s z) (u.bench.shoot_price a u.mark)).mono
    (by eprice [s.weight_pos])

theorem root_price (i) :
    Price (dues s v (root i)) (pack Y (root i)) := by
  rw [u.root_eq, dues_clean s v (clean_root v i) (root_ne _)]
  exact u.pillow_field (u.ready.tuned _) (root_ne _)

theorem sat_price (j) :
    Price (dues s v (sat j)) (pack Y (sat j)) := by
  rw [u.sat_eq, dues_sat]
  exact (price_boost (u.tick_price j)
    (u.bench.shoot_price (u.fresh (.inr j)).toTuned u.mark)).mono
      (by eprice [s.weight_pos])

theorem match_row {i k} (b : Bounds s t w v H Y (row v i k)) :
    Price (prefixGap s + cushion s)
      (pack Y (row v i k) -
       boost (pillow s (row v i k)) (shoot t H (seat v w i k))) := by
  rcases seat_cases v w i k with ⟨e, d⟩|⟨j, e, d⟩
  · rw [d, e, u.root_eq, sub_self]; exact .zero
  · rw [d]; exact b.match_aft e

/-! ## Cheap slots -/

theorem off_prefix (l : I ≤ war) (z : I ≠ 0) (ih : Lower s t w v H Y I)
    (a : ¬ PrefixCar v I) :
    Price (dues s v I) (pack Y I) := by
  by_cases k : (full t w).kept small I
  swap
  · rw [u.run.skip l z k]; exact .zero
  rcases cases_car l z with ⟨i, rfl⟩|⟨j, rfl⟩|m
  · exact u.root_price i
  · exact u.sat_price j
  have f := (u.bench.sheet u.mark).force_bound u.length (dues_rate s v)
    u.run.stowed l z (fun J b c => (ih J b c).price)
    (fun _ => dues_base s v l)
  rw [dues_pos s v z]
  exact (u.bench.vacant_price (u.audible k.1) u.mark
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) (u.cheap k m a)
    (u.run.manned k) (u.run.solves k m) f).mono (by eprice [s.weight_pos])

/-! ## Prefix pole slot

The force at the pole has one detuning gain from the incoming
slots. To evaluate its projection to **two** detuning gains we
compare it with the force of the cubic tile, using the match on
the previous row. This supplies exactly the pole criterion.
-/

section

variable {j : Fin N} (ih : Lower s t w v H Y (aft v j))
include ih

theorem incoming :
    Price (midway s) (force t.G Y (aft v j)) := by
  have a := active_aft v j
  have e := (u.bench.sheet u.mark).force_bound u.length (dues_rate s v)
    u.run.stowed a.le a.1 (fun J b c => (ih J b c).price)
    (fun _ => dues_prefix s v)
  exact e.mono (by eprice [s.weight_pos])

theorem split_clause
    (k : InTile s t H (v.hand w j) (fore v j) (sat j)
      (pillow s (fore v j)) (tick s t H (v.hand w j)) V)
    (z : J ≠ 0) (m : J < aft v j) :
    Clause (dues s v) (2*prefixGap s + 2*cushion s) Y V (aft v j) J := by
  unfold Clause
  have b := ih J z m
  by_cases a : J = fore v j
  · subst J
    rw [k.left]
    refine close_dues b.price (u.match_row b) (dues_fore s v j) ?_
    rw [← stitch, add_tsub_cancel_left, dues_sat]
    linarith only
  by_cases d : J = sat j
  · subst J
    have eq : pack V (sat j) = pack Y (sat j) := k.right.trans (u.sat_eq j).symm
    rw [eq]
    exact .same b.price
  rw [k.off (by rw [stitch]; exact m.le) z a d]
  have x := (tsub_pos_of_lt m).ne'
  refine .left_only b.price (b.price.mono (sub_le_iff_le_add.mpr (dues_both s v z x ?_)))
  rcases split_aft (prefix_nonneg s) z x (add_tsub_cancel_of_le m.le) with e|e|e
  · exact (a e.1).elim
  · exact (d e.1).elim
  · exact e

theorem criterion :
    Price (midway s + prefixGap s)
      (project t H (v.child w j) (force t.G Y (aft v j)) +
       (t.d (v.child w j) : KC) • pillow s (aft v j)) := by
  have a := active_aft v j
  obtain ⟨V, k, e⟩ := u.bench.input_tile (u.sound j) u.mark.toScion
    (active_fore v j).1 (sat_ne j) (by rw [stitch]; exact a.2)
    (pillow s (fore v j)) (tick s t H (v.hand w j))
  have f := (u.bench.sheet u.mark).force_diff u.length (dues_rate s v)
    u.run.stowed k.toStowed a.le a.1
    (fun _ => u.split_clause ih k)
  have p := u.bench.project_diff (u.sound j).d u.mark
    (u.run.stowed.regular_force u.bench.valid u.mark.reg a.le a.1)
    (k.toStowed.regular_force u.bench.valid u.mark.reg a.le a.1) f
  rw [stitch, refund_prefix s (u.cubic j).2.ne_zero] at e
  rw [e, sub_neg_eq_add] at p
  exact p.mono (by eprice [s.weight_pos])

theorem compressed_aft :
    Price (prefixGap s + cushion s)
      (pack Y (aft v j) - boost (pillow s (aft v j)) (shoot t H (v.child w j))) := by
  have k := kept_aft v w t j
  have d := u.child_tuned j
  have r := u.bench.strike d (prefix_range s) (u.child j) u.mark (u.response j)
  have a := u.run.manned k
  have e : (full t w).label (aft v j) = (v.child w j).lab :=
    seat_label v w t _ _
  rw [e] at a
  exact (u.bench.pole d u.mark r a (u.run.solves k (aft_size v j))
    (u.incoming ih)
    ((pillow_price s k.1.1).mono (by eprice [s.weight_pos]))
    (u.criterion ih)).mono (by eprice [s.weight_pos])

theorem aft_price :
    Price (dues s v (aft v j)) (pack Y (aft v j)) := by
  have h := u.pillow_field (u.child_tuned j) (active_aft v j).1
  have d := ((u.compressed_aft ih).mono (by eprice [s.weight_pos])).add h
  rw [dues_aft]
  rwa [sub_add_cancel] at d

end

/-! ## Initial run estimates -/

theorem step (l : I ≤ war) (z : I ≠ 0) (ih : Lower s t w v H Y I) :
    Bounds s t w v H Y I where
  price := by
    by_cases a : PrefixCar v I
    · obtain ⟨_, rfl⟩ := a
      exact u.aft_price ih
    · exact u.off_prefix l z ih a
  match_aft e := by
    subst I
    exact u.compressed_aft ih

theorem bounds (l : I ≤ war) (z : I ≠ 0) : Bounds s t w v H Y I := by
  induction I using (measure (fun i : Car N => i.size)).wf.induction with
  | h I ih =>
    exact u.step l z fun J b m => ih J (MI.size_lt_size m) (m.le.trans l) b

theorem match_terminal (i) :
    Price (prefixGap s + cushion s)
      (pack Y (row v i N) -
        boost (pillow s (row v i N)) (shoot t H (v.terminal w (.inl i)))) :=
  u.match_row (u.bounds (active_row v i N).le (active_row v i N).1)

end Trip

/-! ## Matching to the terminal run -/

structure Match (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N)
    (r : ℝ) (y : K) (H : MF) (Y : Duel (Quire N)) (U : Duel (Quire 0)) : Prop
    extends Trip s t w v r y H Y where
  terminal : Run s t (v.last t w) small H U
  leaf (i) : pack U (root i) =
    boost (pillow s (row v i N)) (shoot t H (v.terminal w (.inl i)))

def Agrees (s : Stage) (v : Train N)
    (Y : Duel (Quire N)) (U : Duel (Quire 0)) (L : Car 0) :=
  Price (prefixGap s + cushion s) (pack Y (endMap v L) - pack U L)

def Shorter (s : Stage) (v : Train N)
    (Y : Duel (Quire N)) (U : Duel (Quire 0)) (L : Car 0) :=
  ∀ M, M ≠ 0 → M < L → Agrees s v Y U M

namespace Match

variable (m : Match s t w v r y H Y U)
include m

/-- Proper splits from a whole-chain slot. -/
theorem clause (l : L ≤ war) (ih : Shorter s v Y U L)
    (z : J ≠ 0) (k : J < endMap v L) :
    Clause (dues s v) (prefixGap s + 2*cushion s) Y ((endMap v).inflate U)
      (endMap v L) J := by
  have a := (fit v).le_war.mpr l
  have p := (m.bounds (k.le.trans a) z).price
  have b := (tsub_pos_of_lt k).ne'
  unfold Clause
  by_cases h : J ∈ Set.range (endMap v)
  · obtain ⟨M, rfl⟩ := h
    rw [(fit v).on]
    have lM : M < L := by simpa only [lt_iff_le_not_ge, (endMap v).le_iff] using k
    exact close_dues p (ih M (mt (endMap v).map_eq_zero.mpr z) lM)
      (dues_clean s v (clean_end v M) z) (by linarith only [dues_ge s v b])
  · rw [(fit v).off _ h]
    have e := add_tsub_cancel_of_le k.le
    have d := dues_both s v z b (end_gain (prefix_nonneg s) (e.le.trans a) e h)
    exact .left_only p (p.mono (sub_le_iff_le_add.mpr d))

/-- Propagate on multiple chains by a cheap slot solve. -/
theorem propagate (u : (v.last t w).kept small L) (n : 2 ≤ L.size)
    (ih : Shorter s v Y U L) :
    Agrees s v Y U L := by
  have l := u.1.le
  have k := kept_end.mpr u
  have n' := size_end v l n
  have g := m.cheap k n' (end_not_prefix v n)
  have f := (m.bench.sheet m.mark).force_diff m.length (dues_rate s v)
    m.run.stowed ((fit v).stowed m.terminal.stowed)
    k.1.le k.1.1 (fun _ => m.clause l ih)
  rw [(fit v).force_map] at f
  have a := m.run.manned k
  have b := m.terminal.manned u
  rw [← label_end v w t l] at b
  have e := m.bench.solves_sub a b (m.run.solves k n') (m.terminal.solves u n)
  exact (m.bench.vacant_price (m.audible k.1) m.mark
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) g
    (a.sub b) e f).mono (by eprice [s.weight_pos])

theorem skip (l : L ≤ war) (z : L ≠ 0) (k : ¬ (v.last t w).kept small L) :
    pack Y (endMap v L) = 0 ∧ pack U L = 0 :=
  ⟨m.run.skip ((fit v).le_war.mpr l) (mt (endMap v).map_eq_zero.mp z) (mt kept_end.mp k),
    m.terminal.skip l z k⟩

theorem step (l : L ≤ war) (z : L ≠ 0) (ih : Shorter s v Y U L) :
    Agrees s v Y U L := by
  rcases cases_car l z with ⟨i, rfl⟩|⟨j, _⟩|n
  · rw [Agrees, end_root, m.leaf]
    exact m.match_terminal i
  · exact Fin.elim0 j
  by_cases k : (v.last t w).kept small L
  · exact m.propagate k n ih
  · obtain ⟨a, b⟩ := m.skip l z k
    rw [Agrees, a, b, sub_self]
    exact .zero

theorem agrees (l : L ≤ war) (z : L ≠ 0) : Agrees s v Y U L := by
  induction L using (measure (fun L : Car 0 => L.size)).wf.induction with
  | h L ih =>
    exact m.step l z fun M b k => ih M (MI.size_lt_size k) (k.le.trans l) b

/-- Whole action comparison, still on padded fields. -/
theorem compressed :
    Price (prefixGap s) (action t.G Y war - action t.G U war) := by
  have wf := fit v
  have ih : Shorter s v Y U war := fun _ z k => m.agrees k.le z
  have c : Comparison s t.G H (dues s v) (prefixGap s + 2*cushion s)
      Y ((endMap v).inflate U) war := by
    refine ⟨m.run.stowed, wf.stowed m.terminal.stowed, le_rfl, war_ne, dues_rate s v, ?_⟩
    rw [← wf.top]
    intro J z l
    rcases l.lt_or_eq with k|e
    · exact m.clause le_rfl ih z k
    · obtain ⟨a, b⟩ := m.skip le_rfl war_ne (fun h => lt_irrefl _ h.1.2)
      rw [Clause, e, a, wf.on, b]
      exact .zero
  rw [← wf.action_map t.G U]
  exact (c.action_diff (m.bench.sheet m.mark) m.length).mono (by eprice [s.weight_pos])

end Match

end

/-! ## Cutting with boosts -/

/-- Leaf scales. -/
def start (s : Stage) (t : Keyboard) (w : Quire N → Note) (v : Train N) :
    Quire N → KC :=
  Sum.elim (fun _ => pad s) (fun j => pad s * (v.hand w j).factor t)

/-- Logarithmic variations applied to these scales. -/
def shift (t : Keyboard) (w : Quire N → Note) (v : Train N) (H : MF) :
    Quire N → KC :=
  Sum.elim (fun _ => 0) (fun j => -(v.hand w j).change t H)

/-- Terminal leaf scales. No variations. -/
def finish (s : Stage) (v : Train N) (i : Quire 0) :=
  padding s (endMap v (leg i))

section

variable (s t w v H)

/-- Total padding. -/
def total (s : Stage) (N : ℕ) := padding s (war : Car N)

omit [Zoom] [Request] [Design] [Forecast] in
theorem letters (N : ℕ) : MI.letters (Quire N) = Finset.univ := by ext; simp

theorem start_prod :
    (∏ i ∈ MI.letters (Quire N), start s t w v i) =
      total s N * v.ticket w t := by
  rw [letters, Fintype.prod_sum_type, Train.ticket]
  simp [start, Finset.prod_mul_distrib, total, padding, Code.size_war,
    Quire, Nat.card_eq_fintype_card, pow_add, mul_assoc]

omit [Request] [Design] [Forecast] in
theorem shift_sum :
    (∑ i ∈ MI.letters (Quire N), shift t w v H i) =
      -∑ j, (v.hand w j).change t H := by
  rw [letters, Fintype.sum_sum_type]
  simp [shift]

theorem finish_prod :
    (∏ i ∈ MI.letters (Quire 0), finish s v i) = total s N := by
  rw [letters, total, ← (fit v).top, ← Code.code_univ]
  generalize (Finset.univ : Finset (Quire 0)) = S
  induction S using Finset.induction with
  | empty => simp [padding]
  | @insert i S h ih =>
    rw [Finset.prod_insert h, ih, Code.code_insert h, Blocks.map_add, padding_add, finish]

theorem total_price (n : N ≤ s.m.v 230.06) :
    Low (fee s 230.454) (total s N) := by
  refine ((pad_exact s).pow _).low.mono ?_
  simp [Code.size_war, Quire, Nat.card_eq_fintype_card]
  have e : (5 : ℝ) + N ≤ 5 + (s.m.v 230.06 : ℝ) := by gcongr
  refine le_trans (mul_le_mul_of_nonneg_right e (by eprice [s.weight_pos])) ?_
  rw [add_mul]
  eprice [s.weight_pos]

theorem unpad (n : N ≤ s.m.v 230.06)
    {x y : Dot}
    (d : Price (prefixGap s) (total s N • x - total s N • y)) :
    Price (Train.precision s) (x-y) := by
  have b := total_price s n
  rw [← smul_sub] at d
  have k := b.inv.smul d
  rw [inv_smul_smul₀ b.ne_zero, add_comm, ← sub_eq_add_neg] at k
  exact k

omit [Request] [Design] [Forecast] in
theorem multiply (a x y : KC) : a • ((x, y) : Dot) = (a*x, a*y) := rfl

end

omit [Request] [Design] [Forecast] in
theorem parts {a b c d : KC} {p}
    (u : Price p ((a, b) - (c, d))) :
    Price p (a-c) ∧ Price p (b-d) := u

variable [ProfileTheory] [CombatTheory] [ArcTheory] [LedgerTheory]
    [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
    [Cal.ZoomTheory] [PlaneTheory] [BondTheory]
variable [MajorityTheory]

namespace Line

variable (u : Line s t w v r y)
include u

/-- Cut both, compress, then remove padding. -/
theorem compress {g h} (hg : HardCombat s (full t w) g)
    (hh : HardCombat s (v.last t w) h) (j : Medic s H)
    (resp : ∀ i, Price (2*prefixGap s) (t.P H (t.reed (v.child w i)))) :
    Price (Train.precision s)
      (v.ticket w t * (full t w).signal g - (v.last t w).signal h) ∧
    Price (Train.precision s)
      (v.ticket w t * ((full t w).test g H -
        (full t w).signal g * ∑ i, (v.hand w i).change t H) - (v.last t w).test h H) := by
  obtain ⟨Y, run, a, e⟩ := u.bench.cut rfl minority_small u.ready u.still u.near
    hg j.toScion (start s t w v) (shift t w v H)
  obtain ⟨U, term, b, d⟩ := u.bench.cut rfl minority_small u.end_ready u.still_end
    u.near_end hh j.toScion (finish s v) (fun _ => 0)
  have trip : Trip s t w v r y H Y := by
    refine ⟨u, j, resp, run, ?_, fun i => a (.inr i)⟩
    intro i
    rw [pillow_root, ← scale_zero]
    exact a (.inl i)
  have m : Match s t w v r y H Y U := by
    refine ⟨trip, term, fun i => ?_⟩
    rw [pillow, ← end_root, ← scale_zero]
    exact b (.inl i)
  have p := m.compressed
  rw [start_prod, shift_sum, neg_mul, mul_comm _ ((full t w).signal g),
    ← sub_eq_add_neg, mul_smul, multiply (v.ticket w t)] at e
  simp only [finish_prod, Finset.sum_const_zero, zero_mul, add_zero] at d
  rw [e, d] at p
  exact parts (unpad s u.count p)

theorem route : v.Route s t w y where
  attachments := u.attachments
  price := u.ticket.1
  low := u.ticket.2
  still := u.still_end
  ready := u.end_ready
  near := u.near_end
  discrepancy i := (u.end_status i).2
  signal hg hh := (u.compress hg hh (zero_medic s) (fun _ => by
    rw [Keyboard.P, Keyboard.direct, Rest.trio, couple_zero_left]
    exact .zero)).1
  test hg hh _ j p := (u.compress hg hh j p).2

end Line

omit [Zoom] [Request] [Design] [Forecast] in
public theorem makePole [ModeTheory] [WF.HardTheory] [RelayTheory] [DyeTheory] :
    PoleTheory where
  train n ready still near fresh scale valid := by
    refine Line.route ⟨?_, n, ready, still, near, fresh, scale, valid⟩
    obtain ⟨_, hg, e⟩ := ready.keys
    exact Eq.mpr (congrArg (Workshop _) e) (Workshop.keys ready.valid hg)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Crew.Track.makePole

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew.Track
