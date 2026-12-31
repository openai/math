module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathTwins
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathMatrix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Paths and relay

Transport identity operators across costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {U V W X Y Z : Node R D}
variable {a b c d e : D}

open Studio Fabric.Op

variable {F G : Fabric R D} {K L : Set D} {r s : D}
variable {f : F.Op F K r} {g : G.Op G K r}

/-- Relays can be pulled through all other operations, if we can cancel. -/
private theorem relay_slide_op (o : F.Op G K s)
    (hf : f.Relay a) (hg : g.Relay a)
    (hm : G.Monic K b) (cost : a ≤ r+b) :
    o.comp f = (g.comp o).pay (add_comm ..).le := by
  have le : a+s ≤ (r+s)+b := by
    rw [add_right_comm r]
    exact add_le_add_left cost _
  apply hm.pay_inj (add_le_add_left hf.cost s) le
  have aux := congrArg (fun v => Fabric.Op.pay v (add_comm s a).le) (pay_comp g o hg.cost)
  dsimp only
  rw [← comp_pay _ _ hf.cost, hf.pay, comp_pay, comp_id, pay_pay, pay_pay]
  rw [hg.pay, pay_comp, id_comp, pay_pay, pay_pay, pay_pay] at aux
  exact aux

theorem relay_op (o : F.Op G K s)
    (hf : f.Relay a) (hg : g.Relay a)
    (hm : G.Monic K b) (cost : a ≤ r+b) (i : ℤ) :
    op f i ≫ₛ op o i = op o i ≫ₛ op g i := by
  rw [← op_comp, ← op_comp, relay_slide_op o hf hg hm cost, op_pay]
  exact (eq_of_same_fee (le_pay ..) (add_comm ..)).symm

/-- On paying a, the relay acts by ordinary inclusion. -/
theorem relay_le (hf : f.Relay a) (i : ℤ) :
    op f i ≤ (unit (stage F K i)).pay hf.nonneg := by
  apply (le_pay _ hf.cost).trans
  rw [← op_pay, hf.pay, op_pay]
  exact le_rfl

theorem Lands.with_price {p : Path X Y} {x : X.obj d} {y : Y.obj e} (h : Lands p x y)
    (k : p.fee ≤ r) (le : d+r ≤ e) : Lands (p.pay k) x y :=
  h.of_le (le_pay ..) le

theorem Lands.erase_relay {i : ℤ} {ι : Type}
    {x : ι → (F.slot K d).H i} {y : ι → (F.slot K e).H i}
    (h : Lands ((op f i).pow ι) x y)
    (hf : f.Relay a) (le : d+a ≤ e) :
    Lands (unit ((stage F K i).pow ι)) x y := by
  have paid := h.of_le (pow_le (relay_le hf i)) le
  rw [← unit_pow]
  exact paid.cheaper (pow_le (le_pay ..))

open scoped Classical in
/-- Inverse to a waivable increase. -/
@[no_expose] def ferry (F : Fabric R D) (K : Set D) (b : D) : F.Op F K (-b) :=
  if h : F.Waive K b then h.unpay (Fabric.Op.id F K) (neg_add_cancel b).ge else 0

theorem ferry_relay (h : F.Waive K b) : (ferry F K b).Relay 0 where
  nonneg := le_rfl
  cost := neg_nonpos.mpr h.nonneg
  pay := by rw [ferry, dite_eq_left h, h.unpay_pay, pay_refl]

theorem ferry_cut (h : F.Waive K b) (k : K ⊆ L) :
    (ferry F K b).cut k = ferry F L b := by
  have l := (ferry_relay h).cut k
  apply (h.cut k).monic.pay_inj l.cost (neg_add_cancel _).ge
  exact l.pay.trans (ferry_relay (h.cut k)).pay.symm

def backward (F : Fabric R D) (K : Set D) (b : D) (i : ℤ) :
    Path (stage F K i) (stage F K i) :=
  op (ferry F K b) i

@[simp] theorem backward_fee (F : Fabric R D) (K b i) :
    (backward F K b i).fee = -b := rfl

theorem cut_backward (h : F.Waive K b) (k : K ⊆ L) (i : ℤ) :
    Path.cut F k i ≫ₛ backward F L b i =
    backward F K b i ≫ₛ Path.cut F k i := by
  rw [backward, ← ferry_cut h k, cut_op]
  rfl

theorem backward_le (h : F.Waive K b) (i) : backward F K b i ≤ unit _ :=
  relay_le (ferry_relay h) i

theorem le_of_lower {p q r : Path X Y} (hp : p ≤ q) (hq : p ≤ r) (k : q.fee ≤ r.fee) :
    q ≤ r :=
  ⟨k, fun i j => (eq_of_le hp i).symm.trans (eq_of_le hq j)⟩

theorem backward_bij (h : F.Waive K b) (i) (eq : d+b=e) :
    Bij (backward F K b i) e d := by
  have l := backward_le h i
  have o := le_pay (unit (stage F K i)) h.nonneg
  let p := (unit (stage F K i)).pay h.nonneg
  refine Bij.of_inverse (r := p) ?_ ?_ ?_ eq.le
  · apply le_of_lower l _ (neg_add_cancel _).ge
    simpa using preSeq (backward F K b i) o
  · apply le_of_lower l _ (add_neg_cancel _).ge
    simpa using postSeq (backward F K b i) o
  · rw [← eq, backward_fee, add_neg_cancel_right]

theorem backward_op (o : F.Op G K s) (h : F.Waive K b) (k : G.Waive K b) (i : ℤ) :
    backward F K b i ≫ₛ op o i = op o i ≫ₛ backward G K b i :=
  relay_op _ (ferry_relay h) (ferry_relay k) k.monic (neg_add_cancel _).ge _

theorem backward_mat {ι κ : Type} [Fintype ι]
    (M : Matrix κ ι (F.Op G K s)) (h : F.Waive K b) (k : G.Waive K b) (i : ℤ) :
    (backward F K b i).pow ι ≫ₛ mat M i = mat M i ≫ₛ (backward G K b i).pow κ :=
  ((table_mat ..).right _).eq ((table_mat ..).left _) (add_comm ..) (fun _ _ => backward_op _ h k i)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
