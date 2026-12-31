module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Jump
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathLocks

/-!
# Squeezing a credit reserve

If singleton loops are sparse on a tiny slot, we can get a tiny
credit under the tree without losing any singletons, by two
critical-width arguments.

The general lemmas here work with any idempotent in place of the
singleton projector.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

namespace Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {a b d e : D} {i : ℤ}

/-- Can pull back all locked vectors along the given increase? -/
abbrev Thick (g : F.Op F ∅ 0) (K) (i) (e d) :=
  OnLocks (wire g K i) (wire g K i) (unit _) e d

variable {g : F.Op F ∅ 0}

theorem thick_of_thin (split : Splits (wire g K i)) (m : F.Monic K a)
    (eq : d-a=e) (thin : ∀ x : (stage F (insert a K) i).obj d,
      Locks (wire g (insert a K) i) x → x = 0) :
    Thick g K i e d where
  le := by rw [unit_fee, add_zero, ← eq]; exact sub_le_self _ m.nonneg
  lift {y} k := by
    obtain ⟨x, h⟩ := (cut F (enter a K) i).land (add_zero d).le y
    have hx := k.forward h rfl (wire_cut g (enter a K) i).symm
    obtain ⟨w, hw⟩ := up_lift m y (thin x hx ▸ h) eq
    exact split.lift_locked k hw (by simp)

theorem thick_via_thin (split : Splits (wire g K i)) (m : F.Monic K a)
    (eq : d-a=e) (waive : F.Waive (insert a K) b)
    (van : ∀ n, (F.slot K (d-b-a)).Van n)
    (thin : ∀ x : (stage F K i).obj (d-b), Locks (wire g K i) x → x = 0) :
    Thick g K i e d := by
  apply thick_of_thin split m eq
  intro x k
  have bij := backward_bij waive i (sub_add_cancel d b)
  obtain ⟨z, hz⟩ := (backward ..).land bij.le x
  apply (bij.zero_iff hz).mpr
  have lz : Locks (wire g (insert a K) i) z :=
    k.forward hz rfl (backward_op _ waive waive i)
  have cb := cut_bij m i van
  obtain ⟨w, hw⟩ := cb.lift z
  exact (cb.zero_iff hw).mp (thin w (lz.back hw rfl (wire_cut g _ _).symm cb))

/-- An increase is surjective on locked vectors in the higher degree if
it is so on the lower side of the critical swing. -/
theorem thick_jump {d' e' : D} {j : Jump D}
    (p : j.Here F K) (eq : e+j.price=e') (eq' : d+j.price=d')
    (top : Bij (j.lift F K i) d d') (h : Thick g K i e d) :
    Thick g K (i+1) e' d' := by
  have low : e+(j.lift F K i).fee=e' := (j.fee F K i).symm ▸ eq
  have cost : e' + 0 ≤ d' := by
    have l : e ≤ d := by simpa using h.le
    rw [add_zero, ← eq, ← eq']
    exact add_le_add_left l _
  refine ⟨cost, ?_⟩
  intro y k
  have mov : j.lift F K i ≫ₛ wire g K (i+1) = _ :=
    p.lift_op p _ i
  obtain ⟨z, hz⟩ := top.lift y
  obtain ⟨x, l, hx⟩ := h.lift (k.back hz rfl mov top)
  obtain ⟨w, hw⟩ := (j.lift F K i).land low.le x
  have hy : Lands (j.lift F K i ≫ₛ unit _) x y := by simpa using hx.seq hz
  exact ⟨w, l.forward hw rfl mov, hy.of_seq hw cost⟩

end Path

variable {R P S B : Type} [Ring R]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric R (Twist P S)} {t : Bed P S B} {c : Roads S}
    {x z : ℕ} {g : F.Op F ∅ 0} {d : Twist P S} {p : P}

/-- A credit of size `pole p` at z. Apply `Sticker.small` as `thin`. -/
theorem reserve (l : F.Loom t c) (b : F.Bounds t c) (bare : t.rug = 0)
    (split : Splits (wire g ∅ 0))
    (ne : x ≠ z) (hp : 0 ≤ p)
    (rect : d.2 = 0)
    (cold : t.w d x ≤ 0) (room : t.pole p ≤ t.w d z)
    (spec : ∀ y ≠ x, 0 ≤ t.w d y)
    (thin : ∀ e : Twist P S, e.2 = 0 →
      t.w e x = -t.w d x →
      t.w e z = t.pole p →
      (∀ y, y ≠ x → y ≠ z → t.w e y = t.w d y) →
      ∀ v : (stage F ∅ 0).obj e, Locks (wire g ∅ 0) v → v = 0) :
    Path.Thick g ∅ d1 (d - mark z p) d := by
  obtain ⟨a, ha, _, ah⟩ := l.ok.fresh 0 _ le_rfl (neg_nonneg.mpr cold)
  obtain ⟨a', _, disj, ah'⟩ := l.ok.fresh a _ ha (neg_nonneg.mpr cold)
  let j : Jump (Twist P S) := ⟨mark x a', mark x a⟩
  have tall : j.Tall t x (-t.w d x) := ⟨_, _, rfl, rfl, disj, ah', ah⟩
  let high := d + mark x a' + mark x a
  have reach : high + j.price = d := by
    simp [high, j, Jump.price, sub_eq_add_neg, ← add_assoc]
  have flat : high.2 = 0 := by simp [high, rect]
  have highX : t.w high x = -t.w d x := by simp [high, t.w_add, ah, ah']
  have highY y (h : y ≠ x) : t.w high y = t.w d y := by simp [high, t.w_add, Ne.symm h]
  have reach' : high - mark z p + j.price = d - mark z p := by
    rw [sub_add_eq_add_sub, reach]
  have tree : LoomTree (P := P) c {z} ∅ := LoomTree.nil _
  have bij := tall.bij tree l b (by simpa using ne) (by rw [bare]; rfl)
    flat highX (fun y _ h => by rw [bare, highY y h]; exact spec y h) reach 0
  apply thick_jump (tall.here tree l) reach' reach bij

  obtain ⟨q, _, qp, height⟩ := l.ok.fresh p _ hp (sub_nonneg.mpr room)
  have waive : F.Waive (insert (mark z p) ∅) (mark z q) :=
    (l.covered z qp).waive.cut (by simp)
  have highZ : t.w (high - mark z q) z = t.pole p := by
    rw [t.w_sub, Bed.shift_mark, Finsupp.single_eq_same, height, highY _ (Ne.symm ne)]
    exact sub_sub_cancel _ _
  apply thick_via_thin split (tree.monic_mark l z hp) rfl waive
  · have critical : t.w (high - mark z q - mark z p) z = 0 := by
      rw [t.w_sub, highZ]; simp
    apply (LoomTree.nil x).both_van l b (by simp [flat]) _ (show z ∉ ({x} : Finset ℕ) by simp [Ne.symm ne])
    · simp [critical, bare]
    · intro y hy
      by_cases hz : z = y
      · simp [← hz, bare, critical]
      · have h : y ≠ x := by simpa using hy
        simpa [bare, t.w_sub, hz, highY y h] using spec y h
  · apply thin _ (by simp [flat]) (by simp [t.w_sub, Ne.symm ne, highX]) highZ
    intro y h k
    simp [t.w_sub, Ne.symm k, highY y h]

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
