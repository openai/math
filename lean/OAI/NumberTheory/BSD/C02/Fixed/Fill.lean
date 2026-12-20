module

public import OAI.NumberTheory.BSD.C02.Fixed.API
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Contact.Spec
public import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.Fixed.Cube
import OAI.NumberTheory.BSD.C02.Fixed.Root
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Separation from store soundness

The result `StoreAPI`, using the budget and displacement estimates, hence
producing the points needed to start the construction of `Mesh`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02
open HeckeWeil.AR BSD.Sep Contact

set_option autoImplicit false
namespace Fixed

/-! ## A little more tensor calculus -/

open RowWeb RowWeb.Trays

section

variable {I : Type} {cat : Catalog Arena2} (U : RowWeb I cat)
variable {R : Rack cat} {A : Row I} (D : Slot)

/-- Enlarge on the right (repeat on the inner coordinate). -/
def carry (x : U R A) : U R (A * D.row) :=
  U.move ((Rack.Iso.swap R 1).trans (.leftUnit R)) (.refl _)
    (U.ten x (U.o 1 D.row))

lemma call_carry (x y : U R A) :
    call (carry U D x) (carry U D y) = call x y := by
  funext s
  unfold carry o
  rw [call, gap, ← move_shift, ← move_inf, len_move, len_move,
    ← shift_ten, ← inf_ten, len_ten, len_ten, len_zero, add_zero, add_zero]
  rfl

lemma d1_carry (x y : U R A) :
    d1 (carry U D x) (carry U D y) = d1 x y := by
  unfold carry o
  rw [d1_eq_sub, d1_eq_sub, ← move_inf, ← move_sup, len_move, len_move,
    ← inf_ten, ← sup_ten, len_ten, len_ten, len_zero, add_zero, add_zero]

variable [U.TrayData] [U.Trays]

lemma carry_eq (x : U R A) :
    carry U D x = U.reindex (Row.prodComm D.row A) (U.diag D x) := by
  rw [diag, stack_const, ltensor, ← U.move_swap x]
  unfold carry reindex
  rw [move_move, move_move]
  rfl

variable {D}

lemma reps_carry (K B : Slot) (x : U R D.row) :
    reps U K (carry U B x) = carry U B (U.diag K x) := by
  have h : U.reindex (Row.prodAssoc K.row D.row B.row)
      (U.ten (U.diag K x) (U.o 1 B.row)) =
      U.diag K (U.ten x (U.o 1 B.row)) :=
    stack_ten K (fun _ => x) _
  unfold reps carry
  rw [← move_diag, ← h]
  unfold reindex
  rw [move_move, move_move]
  rfl

/-- The second map in a displacement. -/
def follow (g : Gate D) (x : U R (D.row * A)) : U R ((g.k*D).row * A) :=
  U.mix (g.k*D) g.glq (reps U g.k x)

lemma d1_reps (K : Slot) (x y : U R (D.row * A)) :
    d1 (reps U K x) (reps U K y) = d1 x y := by
  rw [d1_eq_sub, d1_eq_sub, ← reps_inf, ← reps_sup, len_reps, len_reps]

lemma d1_follow (g : Gate D) (x y : U R (D.row * A)) :
    d1 (follow U g x) (follow U g y) = d1 x y := by
  rw [follow, follow, d1_eq_sub, ← mix_inf, ← mix_sup, len_mix, len_mix, ← d1_eq_sub, d1_reps]

lemma disp_snip (g : Gate D) (y : U R A) (H : ℝ) (x : U R (D.row * A)) :
    disp U g (snip (U.diag D y) H x) =
    dist (snip (reps U g.k (U.diag D y)) H (reps U g.k x))
      (snip (reps U g.k (U.diag D y)) H (follow U g x)) := by
  unfold disp snip follow
  rw [reps_sup, reps_inf, reps_shift, reps_shift, mix_sup, mix_inf, mix_shift, mix_shift,
    mix_reps_diag]

end

/-! ## The initial point -/

section

variable {I : Type 1} {F : Type} [Field F] [CharZero F]
variable {cv : Canvas I F} [cv.toAtmos.Air] {cat : Catalog Arena2}
variable (c : Coda cv cat) (time : I → Time)
variable (R : Rack cat)

local notation "U" => c.W.toRowWeb.pull time

lemma carry_via (A B : Slot) (x : U R A.row) :
    carry U B x =
      c.W.via ((Rack.Iso.swap R 1).trans (.leftUnit R))
        (c.W.ten (A := A.row) x (0 : c.W 1 B.row)) :=
  congrArg _ (c.W.perm_refl _)

lemma mix_carry (g : Gate R.slot) (x : U R (g.k*R.slot).row) :
    (U).mix (g.k*R.slot) g.glq (carry U R.slot x) = carry U R.slot (show U R (g.k*R.slot).row from c.W.gate g x) := by
  rw [carry_via c time R (g.k*R.slot), carry_via c time R (g.k*R.slot),
    WOps.gate, WOps.ten_act_fst, WAlgebra.via_act]
  rfl

variable (b : CT R.slot R.slot)

/-- The two points from repetition and swap. -/
def center : U R (R.slot.row * R.slot.row) :=
  c.pt R (A := R.slot*R.slot) (b.reps R.slot)

def cross : U R (R.slot.row * R.slot.row) :=
  c.pt R (A := R.slot*R.slot) (turn (b.reps R.slot))

/-- Swap clipped. -/
def initial (H : ℝ) : U R (R.slot.row * R.slot.row) :=
  snip (center c time R b) H (cross c time R b)

variable [Assign.CoreAPI]

lemma diag_pt (K : Slot) :
    (U).diag K (A := R.slot.row) (c.pt R (A := R.slot) b) = c.pt R (A := K*R.slot) (b.reps K) := by
  rw [diag, stack_const, WOps.pull_ltensor, Coda.pt_reps]

lemma center_eq :
    center c time R b = (U).diag R.slot (show U R R.slot.row from c.pt R (A := R.slot) b) :=
  (diag_pt c time R b R.slot).symm

lemma cross_eq :
    cross c time R b = carry U R.slot (show U R R.slot.row from c.pt R (A := R.slot) b) := by
  rw [cross, turn, Coda.pt_perm, carry_eq, diag_pt, WOps.pull_reindex]

lemma reps_cross (K : Slot) :
    reps U K (cross c time R b) = carry U R.slot (show U R (K*R.slot).row from c.pt R (A := K*R.slot) (b.reps K)) := by
  rw [cross_eq, reps_carry, diag_pt]

lemma follow_cross (g : Gate R.slot) :
    follow U g (cross c time R b) = carry U R.slot (show U R (g.k*R.slot).row from c.W.gate g (c.pt R (b.reps g.k))) := by
  rw [follow, reps_cross, mix_carry]

lemma initial_mem {H : ℝ} (h : 0 ≤ H) :
    let y := (U).diag R.slot (A := R.slot.row) (c.pt R (A := R.slot) b)
    initial c time R b H ∈ Set.Icc (shift y (-H)) (shift y H) := by
  rw [← center_eq]
  exact snip_mem _ h _

lemma d1_swap :
    d1 (reps U R.slot (cross c time R b))
        (follow U (Gate.swap R.slot) (cross c time R b)) =
      d1 (cross c time R b) (center c time R b) := by
  rw [reps_cross, follow_cross, d1_carry, gate_turn, d1_comm]
  rfl

variable {c R b} {C κ H K η ε fee : ℝ} {g : Fin 3 → Gate R.slot}
variable (budget : Budget C κ H K η ε)
variable (v : Verdict (c.model R fee) b (ask g) C κ H η)

include budget v

lemma initial_lower :
    8 / K ≤ disp U (Gate.swap R.slot) (initial c time R b H) :=
  budget.lower.trans (swap_bound v budget.positive (budget.tail_small R.slot)
    (reps U R.slot (R := R) (D := R.slot) (A := R.slot.row))
    (follow U (Gate.swap R.slot) (R := R) (A := R.slot.row))
    ((U).rate_one ..)
    (d1_reps U R.slot (R := R) (D := R.slot) (A := R.slot.row))
    (d1_follow U (Gate.swap R.slot) (R := R) (A := R.slot.row))
    (d1_swap c time R b))

lemma initial_upper (i : Fin 3) :
    disp U (g i) (initial c time R b H) ≤ K / 2 * (ε + (g i).err) := by
  apply budget.upper _ _ (Real.sqrt_nonneg _)
  rw [initial, center_eq, disp_snip, reps_cross, follow_cross]
  have h := budget.positive.le
  have hh : 2*H ≤ 4*H := mul_le_mul_of_nonneg_right (by norm_num) h
  have est := gate_bounds v (g i) (asked g i) (asked_undo g i)
  apply dist_sq_snip _ h
  · intro s hs hk
    rw [call_carry]
    exact (est s hs (hk.trans hh)).1
  · intro s hs hk
    rw [call_carry]
    exact (est s hs (hk.trans hh)).2

end

/-! ## Putting it together -/

variable {bench : Bench} {run : Run bench} {s : Schedule} {z : Store s}

open scoped RankCircuits

lemma initial_common (shoe : Shoe run z.cat) (R : Rack z.cat) (b : CT R.slot R.slot) (H : ℝ) :
    shoe.common (A := R.slot*R.slot) (R := R)
      (fun i => initial (shoe.coda i) (shoe.trial i).time R b H) := by
  have hy := shoe.common_pt R (b.reps R.slot)
  have hx := shoe.common_pt R (turn (b.reps R.slot))
  exact (hx.inf (hy.up H)).sup (hy.up (-H))

lemma spark [Assign.CoreAPI] [PairAPI] (shoe : Shoe run z.cat) (hs : z.Sound shoe)
    (e : s.Leg)
    (hp : Primed s.K e.req.ε e.req.gate (z.height e) (z.P e)) :
    ∃ (A : Slot) (y : Profile shoe.web (z.single e) A),
      Spark shoe.web shoe.common s e.req y := by
  obtain ⟨C,κ,H,η,b,budget,h⟩ := hp
  let R := z.single e
  have vt (i : shoe.mesh.Ω) : ∃ fee,
      Verdict ((shoe.coda i).model R fee) b (ask e.req.gate) C κ H η := by
    obtain ⟨p,off,plate⟩ := hs.vol i
    exact ⟨off R, h _ p (plate.contactAt (co := shoe.coda i) e)⟩
  refine (shoe.root_rules hs.common_len).spark (A := R.slot) s e.req _
    (shoe.pt R b) (initial_common shoe R b H) (shoe.common_pt R b) budget.room
    (fun i => initial_mem (shoe.coda i) (shoe.trial i).time R b budget.positive.le) ?_ ?_
  · intro i
    obtain ⟨_,v⟩ := vt i
    exact initial_lower (shoe.trial i).time budget v
  · intro i
    obtain ⟨_,v⟩ := vt i
    exact initial_upper (shoe.trial i).time budget v

end Fixed

attribute [local instance] Store.nonemptyTime

public theorem storeAPI [Assign.CoreAPI] [PairAPI] [ContactAPI] : StoreAPI where
  exists_store := by
    obtain ⟨s,z,h⟩ := Fixed.stock
    exact ⟨s,z,fun shoe hs => Fixed.proposal (fun e => Fixed.spark shoe hs e (h e))⟩

end OAI.NumberTheory.BSD.C02
