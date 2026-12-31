module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.DropExact
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.DropTrip
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathFerry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree.HighRoot

/-!
# Swing through critical width

Choose two mutually disjoint fees `a,b`. When the slots at d−a and
d−b vanish, restriction at a and its connecting map, bridged by
waiving b, give an isomorphism shifting from d to d−a−b
and increasing degree by one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

structure Jump (D : Type) where
  a : D
  b : D

namespace Jump
section
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {d e r : D} {j : Jump D}

def price (j : Jump D) := -j.b - j.a

def lift (j : Jump D) (F : Fabric R D) (K) (i) :
    Path (stage F K i) (stage F K (i+1)) :=
  cut F (enter j.a K) i ≫ₛ backward F _ j.b i ≫ₛ drop F _ _ j.a i

@[simp] theorem fee (j : Jump D) (F : Fabric R D) (K) (i) :
    (j.lift F K i).fee = j.price := by
  simp [lift, price, sub_eq_add_neg]

structure Here (j : Jump D) (F : Fabric R D) (K) : Prop where
  seat : F.Pierce K (insert j.a K) j.a
  waive : F.Waive (insert j.a K) j.b

theorem Here.bij (p : j.Here F K)
    (ca : ∀ i, (F.slot K (d-j.a)).Van i) (cb : ∀ i, (F.slot K (d-j.b)).Van i)
    (eq : d + j.price = e) (i : ℤ) :
    Bij (j.lift F K i) d e :=
  (cut_bij p.seat.monic i ca).seq ((backward_bij p.waive i (sub_add_cancel d j.b)).seq
    (drop_bij p.seat.monic i cb (by simpa [price, sub_eq_add_neg, add_assoc] using eq)))

theorem Here.lift_cut (p : j.Here F K) (q : j.Here F L) (h : K ⊆ L) (i) :
    j.lift F K i ≫ₛ cut F h (i+1) = cut F h i ≫ₛ j.lift F L i :=
  let k := Set.insert_subset_insert (a := j.a) h
  square_join (square_join (cut_drop p.seat q.seat h k i).symm (cut_backward p.waive k i).symm)
    ((cut_trans _ _ _ _).trans (cut_trans _ _ _ _).symm)

theorem Here.lift_op (p : j.Here F K) (q : j.Here G K) (o : F.Op G K r) (i) :
    j.lift F K i ≫ₛ op o (i+1) = op o i ≫ₛ j.lift G K i :=
  square_join (square_join (op_drop p.seat q.seat o i).symm (backward_op _ p.waive q.waive i))
    (cut_op _ _ _)

theorem Here.lift_mat {ι κ : Type} [Fintype ι] (p : j.Here F K) (q : j.Here G K)
    (m : Matrix κ ι (F.Op G K r)) (i) :
    (j.lift F K i).pow ι ≫ₛ mat m (i+1) = mat m i ≫ₛ (j.lift G K i).pow κ :=
  ((table_mat ..).right _).eq ((table_mat ..).left _)
    (by simp [add_comm]) (fun _ _ => p.lift_op q _ _)

end

variable {R P S B : Type} [Ring R]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric R (Twist P S)} {t : Bed P S B} {c : Roads S}
    {T : Finset ℕ} {K : Set (Twist P S)} {d e : Twist P S}
    {j : Jump (Twist P S)} {y : ℕ} {h : B}

def Tall (j : Jump (Twist P S)) (t : Bed P S B) (y : ℕ) (h : B) : Prop :=
  ∃ p q, j.a = mark y p ∧ j.b = mark y q ∧ p ⊓ q = 0 ∧ t.pole p = h ∧ t.pole q = h

omit [IsOrderedAddMonoid B] in
theorem Tall.here (v : j.Tall t y h) (tree : LoomTree c T K) (l : F.Loom t c) :
    j.Here F K := by
  obtain ⟨p, q, a, b, m, _, _⟩ := v
  refine ⟨⟨a.symm ▸ tree.monic_mark l y (m ▸ inf_le_left), rfl⟩, ?_⟩
  rw [a,b]
  exact (l.covered y m).symm.waive.cut (by simp)

theorem Tall.bij (v : j.Tall t y h) (tree : LoomTree c T K)
    (l : F.Loom t c) (b : F.Bounds t c) (hy : y ∉ T)
    (bare : t.rug y = 0)
    (flat : d.2 = 0) (high : t.w d y = h)
    (width : ∀ x ∉ T, x ≠ y → t.rug x ≤ t.w d x)
    (eq : d + j.price = e) (i : ℤ) :
    Bij (j.lift F K i) d e := by
  have vanish {p : P} (m : t.pole p = h) :
      ∀ n, (F.slot K (d-mark y p)).Van n := by
    apply tree.both_van l b (by simp [flat]) _ hy
    · simp [t.w_sub, high, bare, m]
    · intro x hx
      by_cases e : x = y
      · simp [e, t.w_sub, high, bare, m]
      · simpa [t.w_sub, Ne.symm e] using width x hx e
  have g := v.here tree l
  obtain ⟨p, q, a, b', _, p', q'⟩ := v
  exact g.bij (by rw [a]; exact vanish p') (by rw [b']; exact vanish q') eq i

end Jump

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
