module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Block
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Scalar assembly from broad roots

Canonical splice over the master limit and canonical padding choices
for the scalar construction (no additional toric axes).

For the outer index `(S,N)` choose a prime > N for padding widths.
Width padding occurs in *each* cell and is compatible with all moves
which go to the desired cell. Thus at a fixed prime the coordinate
of the removal index is eventually independent of this padding, even
as the inner index (giving the root width) goes to infinity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace ScalarAssembly

open Filter Cardinal

abbrev O := Atlas.Outer Ix
abbrev I := Atlas.Index Ix
abbrev U := Atlas.master Ix

theorem small : #I ≤ 𝔠 := by
  apply Atlas.small
  rw [Ix, mk_finsupp_lift_of_infinite, mk_real, lift_id, lift_id]
  exact max_le (mk_le_aleph0.trans aleph0_le_continuum) le_rfl

abbrev block := Atlas.block (G := Ix)
abbrev cell (i : I) := (block i.1).Cell

theorem regular : Block.Regular (fun i : I => block i.1) U.f :=
  Atlas.regular (Atlas.fst Ix)

theorem cofinal : Tendsto (fun o : O => o.2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop ((∅, n) : O)] with _ h using h.2

theorem cofinal' : Tendsto (fun i : I => i.1.2) U.f atTop :=
  cofinal.comp (Atlas.fst _)

def prime (o : O) : Nat.Primes :=
  ⟨(Nat.exists_infinite_primes (o.2+1)).choose,
    (Nat.exists_infinite_primes (o.2+1)).choose_spec.2⟩

theorem fresh (p : Nat.Primes) : ∀ᶠ o in atTop, p ≠ prime o := by
  filter_upwards [cofinal.eventually (eventually_ge_atTop p.val)] with o ho
  exact ne_of_apply_ne Subtype.val (lt_of_le_of_lt ho
    (Nat.lt_of_succ_le (Nat.exists_infinite_primes (o.2+1)).choose_spec.1)).ne

def width (i : I) : ℝ := i.2 + 1

theorem width_pos (i : I) : 0 < width i :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem width_large (o : O) : Tendsto (fun k => width (o,k)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- Index into the root. -/
def raw (w : ℝ) (i : I) (j : cell i) : Ix :=
  Ix.pad (prime i.1) (width i) w ((block i.1).pos j)

theorem raw_apply {p : Nat.Primes} (w : ℝ) (i : I) (j) (hp : p ≠ prime i.1) :
    raw w i j p = (block i.1).pos j p :=
  Ix.pad_apply hp ..

theorem raw_inner (o : O) {w} (hw : 0 ≤ w) :
    ∀ᶠ k in atTop, ∀ j, Hop (width (o,k)) w (raw w (o,k) j) := by
  change ∀ᶠ k in atTop, ∀ j : (block o).Cell, _
  rw [eventually_all]
  intro j
  filter_upwards [(width_large o).eventually
    (eventually_ge_atTop (w + ((block o).pos j).degree))] with k hk
  exact Ix.pad_hop _ (Atlas.nonneg o j) hw hk

theorem raw_hop {w} (hw : 0 ≤ w) :
    ∀ᶠ i in U.f, ∀ j, Hop (width i) w (raw w i j) :=
  Atlas.eventually (Eventually.of_forall fun o => raw_inner o hw)

def Large (w : ℝ) (i : I) : Prop :=
  ∀ j, Hop (width i) w (raw w i j)

open Classical in
def index (w : ℝ) (i : I) (j : cell i) :=
  if Large w i then raw w i j else 0

theorem index_apply {p : Nat.Primes} {w i} (hi : Large w i) (hp : p ≠ prime i.1) (j) :
    index w i j p = (block i.1).pos j p := by
  rw [index, ite_eq_left hi, raw_apply _ _ _ hp]

theorem Large.index_hop {w i} (hi : Large w i) (j) : Hop (width i) w (index w i j) := by
  rw [index, ite_eq_left hi]
  exact hi j

theorem index_hop {w} (hw : 0 ≤ w) :
    ∀ᶠ i in U.f, ∀ j, Hop (width i) w (index w i j) :=
  (raw_hop hw).mono fun _ => Large.index_hop

abbrev move (e : Ix) : Agg.Perm cell :=
  fun i => (block i.1).move e

theorem advance {w v e} (h : Hop w v e) :
    Most U.f fun i j => index w i j + e = index v i (move e i j) := by
  have both : Most U.f fun i (_ : cell i) => Large w i ∧ Large v i :=
    Most.all (((raw_hop h.src).and (raw_hop h.tgt)).mono fun _ hi _ => hi)
  refine ((regular e).and both).mono ?_
  rintro i j ⟨h', hi, hi'⟩
  rw [index, index, ite_eq_left hi, ite_eq_left hi']
  change _ = Ix.pad _ _ _ ((block i.1).pos ((block i.1).move _ j))
  rw [h', Ix.pad_add _ _ _ h]
  rfl

theorem index_le {w v e} (h : Hop w v e) :
    Most U.f fun i j => index w i j ≤ index v i (move e i j) :=
  (advance h).mono fun _ _ h' => (le_add_of_nonneg_right h.nn).trans_eq h'

variable {R : I → Arith}

/-- Splice using raw moves on index cells and child transitions. -/
@[instance_reducible]
def splice (x : ∀ i, Hub (R i)) : Splice R cell where
  grid w i j := (x i).child (index w i j)
  move _ _ := move
  rad w v _ i j k := (x i).between (index w i j) (index v i k)

theorem splice_valid {x : ∀ i, Hub (R i)} {A : ∀ i, Palettes (R i)} {K}
    {r} (hr : 0 < r)
    (h : ∀ᶠ i in U.f, (x i).Rooted (A i) (K i) r (width i)) :
    (splice x).Valid U A K r := by
  have aux {w} (hw : 0 ≤ w) :
      Most U.f fun i j =>
        (x i).toNode.Valid r (width i) ∧ 0 ≤ index w i j := by
    apply Most.all
    filter_upwards [h, index_hop hw] with _ hi hw' j
    exact ⟨hi.works.toValid, (hw' j).nn⟩
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro w hw
    unfold HubGrid.Works
    filter_upwards [h, index_hop hw] with _ hi hw' j
    exact hi.child (hw' j)
  · intro w v e he
    refine ((aux he.src).and (advance he)).mono fun i j hj => ?_
    exact Hub.steps_between hj.1.1 hj.1.2 he.nn hj.2 _
  · intro w hw
    exact ((aux hw).and regular.zero).mono fun i j hj =>
      ⟨hj.2, Hub.between_self hj.1.1 hj.1.2⟩
  · intro w v u e d he hd
    refine ((((aux he.src).and (regular.add e d)).and (index_le he)).and
      ((index_le hd).perm (move e))).mono ?_
    rintro i j ⟨⟨⟨⟨hv,hj⟩, hm⟩, hjk⟩, hkl⟩
    change move d i (move e i j) = move (e+d) i j at hm
    rw [hm] at hkl
    exact ⟨hm, Hub.between_between hv hj hjk hkl⟩

end ScalarAssembly

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
