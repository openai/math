module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gate


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical
open _root_.CategoryTheory CategoryTheory
universe v u

/-- Short chain grid. Number from 0 on each leaf; the preceding window
at index 0 is the zero window. -/
structure Tray (s : Finset ℝ) (r : ℝ) where
  top : ℝ → ℕ
  w : ℝ → ℕ → Window
  parked : ∀ i, i ∉ s.erase r → top i = 0

namespace Tray

variable {s : Finset ℝ} {r : ℝ}

abbrev test (g : Tray s r) (p : ℝ → ℕ) : Shape :=
  ⟨s,r,fun i => g.w i (p i)⟩

def prev (g : Tray s r) (p : ℝ → ℕ) (i : ℝ) : Window :=
  if p i = 0 then 0 else g.w i (p i - 1)

structure Fine (g : Tray s r) (base : Fielding) (d : WithTop ℝ) : Prop where
  sub : s ⊆ base.V
  root : r ∈ s
  fee : (base.fee : WithTop ℝ) ≤ d
  short : (g.test g.top).Short base.L
  pool : d ≠ ⊤ → ∀ i ∈ s.erase r, ∀ n ≤ g.top i, g.w i n ∈ base.pool
  zero : d ≠ ⊤ → 0 ∈ base.pool
  mono : ∀ i ∈ s.erase r, ∀ ⦃n n'⦄, n ≤ n' → n' ≤ g.top i → g.w i n ≤ g.w i n'

variable {g : Tray s r} {p q : ℝ → ℕ} {i : ℝ}

theorem leaf (hp : p ≤ g.top) (pos : 0 < p i) : i ∈ s.erase r :=
  by_contradiction fun h => Nat.not_lt_zero _
    (pos.trans_le ((hp i).trans (g.parked i h).le))

theorem finite (g : Tray s r) : (Set.Iic g.top).Finite := by
  let f (p : ℝ → ℕ) (i : s.erase r) := p i
  apply Set.Finite.of_injOn (f := f) _ _
    (Set.Finite.pi' (fun i : s.erase r => Set.finite_Iic (g.top i)))
  · exact fun p hp i => hp i
  · intro p hp q hq e
    funext i
    by_cases hi : i ∈ s.erase r
    · exact congrFun e ⟨i,hi⟩
    · have h1 : p i ≤ g.top i := hp i
      have h2 : q i ≤ g.top i := hq i
      have := g.parked i hi
      omega

def points (g : Tray s r) := g.finite.toFinset

@[simp] theorem mem_points : p ∈ g.points ↔ p ≤ g.top := by simp [points]

namespace Fine

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]
  {base : Fielding}
  {d : WithTop ℝ} (h : g.Fine base d) (a : Arena N base)
include h

theorem top : base.Ready (g.test g.top) d :=
  ⟨h.sub,h.root,h.fee,h.short,fun fin i hi => h.pool fin i hi _ le_rfl⟩

theorem over (le : p ≤ q) (hq : q ≤ g.top) :
    (g.test q).Over (g.test p).w :=
  fun i hi => h.mono i hi (le i) (hq i)

theorem ready (hp : p ≤ g.top) : base.Ready (g.test p) d :=
  h.top.shrink (h.over hp le_rfl) (fun fin i hi => h.pool fin i hi _ (hp i))

theorem prev_le (le : p ≤ q) (hq : q ≤ g.top) :
    (g.test q).Over (g.prev p) := by
  intro i hi
  unfold prev
  split
  · exact Window.zero_le _
  · exact h.mono i hi ((Nat.sub_le ..).trans (le i)) (hq i)

theorem prev_pool (hp : p ≤ g.top) (fin : d ≠ ⊤) (hi : i ∈ s.erase r) :
    g.prev p i ∈ base.pool := by
  unfold prev
  split
  · exact h.zero fin
  · exact h.pool fin i hi _ ((Nat.sub_le ..).trans (hp i))

theorem layer (le : p ≤ q) (hq : q ≤ g.top) :
    base.Layer (g.test q) (g.prev p) d :=
  (h.ready hq).layer (h.prev_le le hq)
    (fun fin _ hi => h.prev_pool (le.trans hq) fin hi)

theorem drop (le : p ≤ q) (hq : q ≤ g.top) (hi : i ∈ s.erase r) :
    base.Ready ((g.test q).set i (g.prev p i)) d :=
  (h.ready hq).set (h.prev_le le hq i hi)
    (fun fin => h.prev_pool (le.trans hq) fin hi)

theorem shrink (le : p ≤ q) (hq : q ≤ g.top) {x : a.E s}
    (nul : a.read (g.test q) d x = 0) :
    a.read (g.test p) d x = 0 :=
  a.read_shrink (h.ready hq).ok (h.ready (le.trans hq)).ok le_rfl (h.over le hq) nul

/-- A piece is invisible to any corner not containing its index. -/
theorem hide (hp : p ≤ g.top) (hq : q ≤ g.top) (nle : ¬ p ≤ q)
    {x : a.E s} (low : a.Clear (g.test g.top) (g.prev p) d x) :
    a.read (g.test q) d x = 0 := by
  obtain ⟨i,lt⟩ : ∃ i, q i < p i := by
    by_contra! le
    exact nle le
  have hi := leaf hp (lt_of_le_of_lt (Nat.zero_le _) lt)
  refine a.read_shrink (h.drop hp le_rfl hi).ok (h.ready hq).ok le_rfl ?_ (low i hi)
  intro j hj
  obtain rfl|ne := eq_or_ne j i
  · rw [Function.update_self, prev, _root_.ite_eq_right (by omega)]
    exact h.mono j hi (by omega) ((Nat.sub_le ..).trans (hp j))
  · rw [Function.update_of_ne ne]
    exact h.over hq le_rfl j hj

/-- A discrepancy vanishing on predecessors lifts to a piece. -/
theorem fill (hp : p ≤ g.top) (x : a.E s)
    (nul : ∀ q, q < p → a.read (g.test q) d x = 0) :
    ∃ y : a.E s, a.read (g.test p) d y = a.read (g.test p) d x ∧
      a.Clear (g.test g.top) (g.prev p) d y := by
  refine a.rise_low (h.layer le_rfl hp) (h.layer hp le_rfl)
    h.short (h.over hp le_rfl) x ?_
  intro i hi
  have ok := (h.drop le_rfl hp hi).ok
  by_cases e : p i = 0
  · exact a.dead_leaf ok hi (by simp [Shape.set,prev,e]) x
  let q := Function.update p i (p i - 1)
  have lt : q < p := by
    refine lt_of_le_of_ne ?_ ?_
    · intro j
      obtain rfl|ne := eq_or_ne j i
      · simp [q]
      · exact (Function.update_of_ne ne ..).le
    · intro eq
      have : p i - 1 = p i := by simpa [q] using congrFun eq i
      omega
  refine a.read_shrink (h.ready (lt.le.trans hp)).ok ok le_rfl ?_ (nul q lt)
  intro j _
  obtain rfl|ne := eq_or_ne j i
  · simp [q, prev, e]
  · simp [q, ne]

/-- Extending grid data as a sum of pieces in top's simultaneous
kernels. Each zero reading can use a zero piece. -/
theorem pieces (S : Finset (ℝ → ℕ))
    (bound : ∀ p ∈ S, p ≤ g.top)
    (down : ∀ p ∈ S, ∀ q, q ≤ p → q ∈ S)
    (x : (ℝ → ℕ) → a.E s)
    (compat : ∀ p ∈ S, ∀ q, q ≤ p →
      a.read (g.test q) d (x p) = a.read (g.test q) d (x q)) :
    ∃ y : (ℝ → ℕ) → a.E s,
      (∀ p ∈ S, a.read (g.test p) d (∑ q ∈ S, y q) = a.read (g.test p) d (x p)) ∧
      (∀ p ∈ S, a.Clear (g.test g.top) (g.prev p) d (y p)) ∧
      (∀ p ∈ S, a.read (g.test p) d (x p) = 0 → y p = 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  obtain emp | ne := S.eq_empty_or_nonempty
  · exact ⟨0, by simp [emp]⟩
  obtain ⟨p,hp,max⟩ := Finset.exists_maximal ne
  have no (q) (hq : q ∈ S.erase p) : ¬ p ≤ q := fun le =>
    (mem_erase.mp hq).1 ((max (mem_of_mem_erase hq) le).antisymm le)
  have down' (q) (hq : q ∈ S.erase p) (k) (le : k ≤ q) : k ∈ S.erase p :=
    mem_erase.mpr ⟨fun e => no q hq (e ▸ le),down q (mem_of_mem_erase hq) _ le⟩
  obtain ⟨y,read,low,zero⟩ := ih _ (erase_ssubset hp)
    (fun q hq => bound q (mem_of_mem_erase hq)) down'
    (fun q hq => compat q (mem_of_mem_erase hq))
  let z := ∑ q ∈ S.erase p, y q
  have : ∃ v : a.E s,
      a.read (g.test p) d v = a.read (g.test p) d (x p - z) ∧
      a.Clear (g.test g.top) (g.prev p) d v ∧
      (a.read (g.test p) d (x p) = 0 → v = 0) := by
    by_cases e : a.read (g.test p) d (x p) = 0
    · refine ⟨0,?_,fun i _ => map_zero _,fun _ => rfl⟩
      rw [map_zero,map_sub,e]
      suffices eq : a.read (g.test p) d z = 0 by rw [eq,sub_zero]
      unfold z
      rw [map_sum]
      refine sum_eq_zero fun q hq => ?_
      by_cases le : q ≤ p
      · rw [zero q hq, map_zero]
        rw [← compat p hp q le]
        exact h.shrink a le (bound p hp) e
      exact h.hide a (bound _ (mem_of_mem_erase hq)) (bound p hp) le (low q hq)
    have nul (q) (lt : q < p) : a.read (g.test q) d (x p - z) = 0 := by
      have eq : a.read (g.test q) d z = a.read (g.test q) d (x q) :=
        read q (mem_erase.mpr ⟨lt.ne,down p hp q lt.le⟩)
      rw [map_sub,eq,compat p hp q lt.le,sub_self]
    obtain ⟨v,eq,l⟩ := h.fill a (bound p hp) _ nul
    exact ⟨v,eq,l,fun hn => (e hn).elim⟩
  obtain ⟨v,eq,l,n⟩ := this
  let y' := Function.update y p v
  have sum : ∑ q ∈ S, y' q = v + z := by
    rw [← add_sum_erase S y' hp]
    exact congrArg₂ _ (Function.update_self ..)
      (sum_congr rfl (fun q hq => Function.update_of_ne (mem_erase.mp hq).1 ..))
  refine ⟨y',?_,?_,?_⟩
  · intro q hq
    rw [sum,map_add]
    by_cases e : q = p
    · rw [e,eq,map_sub,sub_add_cancel]
    · rw [h.hide a (bound p hp) (bound q hq) (no q (mem_erase.mpr ⟨e,hq⟩)) l,
        zero_add]
      exact read q (mem_erase.mpr ⟨e,hq⟩)
  · intro q hq
    by_cases e : q = p
    · simpa [y',e] using l
    · simpa [y',e] using low q (mem_erase.mpr ⟨e,hq⟩)
  · intro q hq
    by_cases e : q = p
    · subst q; simpa [y'] using n
    · simpa [y',e] using zero q (mem_erase.mpr ⟨e,hq⟩)

/-- Match prescribed readings below top. -/
theorem fill_boundary
    (x : (ℝ → ℕ) → a.E s)
    (compat : ∀ p, p < g.top → ∀ q, q ≤ p →
      a.read (g.test q) d (x p) = a.read (g.test q) d (x q)) :
    ∃ z : a.E s, ∀ p, p < g.top →
      a.read (g.test p) d z = a.read (g.test p) d (x p) := by
  let S := g.points.erase g.top
  have mem (p) : p ∈ S ↔ p < g.top := by
    rw [mem_erase,mem_points,and_comm,lt_iff_le_and_ne]
  obtain ⟨y,eq,_⟩ := h.pieces a S
    (fun p hp => ((mem p).mp hp).le)
    (fun p hp q le => (mem q).mpr (le.trans_lt ((mem p).mp hp)))
    x (fun p hp => compat p ((mem p).mp hp))
  exact ⟨∑ q ∈ S,y q,fun p hp => eq p ((mem p).mpr hp)⟩

/-- A receiving test reached by a path from top. A kernel piece is
killed whenever there is a sharing of the common edge among the
preceding windows. Thus, for vanishing of the restriction, it is enough
to match zero at each corner without such sharing. -/
theorem share_factor {T : Shape} {d' : WithTop ℝ} (ht : base.Ready T d')
    (guard : base.Pays (g.test g.top) d T d')
    (path : (g.test g.top).Path T)
    (x : a.E s)
    (check : ∀ p, p ≤ g.top → a.read (g.test p) d x = 0 ∨
      (g.test g.top).Share (g.prev p) T) :
    a.read T d' (a.via path.1 x) = 0 := by
  obtain ⟨y,read,low,zero⟩ := h.pieces a g.points
    (fun _ hp => mem_points.mp hp)
    (fun _ hp _ le => mem_points.mpr (le.trans (mem_points.mp hp)))
    (fun _ => x) (fun _ _ _ _ => rfl)
  let z := ∑ p ∈ g.points, y p
  have diff : a.read (g.test g.top) d (z - x) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact read _ (mem_points.mpr le_rfl)
  have nul := (a.path h.top.ok ht.ok path guard).zero diff
  rw [map_sub,map_sub,sub_eq_zero] at nul
  rw [← nul]
  unfold z
  rw [map_sum,map_sum]
  refine sum_eq_zero fun p hp => ?_
  rcases check p (mem_points.mp hp) with eq|share
  · rw [zero p hp eq,map_zero,map_zero]
  exact a.share_zero (h.layer (mem_points.mp hp) le_rfl) ht.ok h.short ht.short
    path guard share (low p hp)

end Fine
end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
