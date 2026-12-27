module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Counter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Tails

/-!
# Contract moment calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open MeasureTheory Plane Item

variable {e : Axis} {d p : ℝ} {r : Probe m e d A} {s : Probe m e d B}

namespace Contract

variable {X X' X'' : Contract r} {Y : Contract s}
variable {t : Probe m e d C}

def credit (X : Contract r) (p) := moment p X.fee
def Covers (X : Contract r) (p) := Integrable (payout p X.fee)
def Liquid (X : Contract r) := ∀ {p}, 1 < p → X.Covers p

theorem nonneg (X : Contract r) (hp : 1 < p) : 0 ≤ X.credit p :=
  integral_nonneg (X.profile.payout_nonneg hp)

theorem lower (hp : 1 < p) (hX : X.Covers p) :
    X.num.worth ^ p ≤ X.credit p := by
  rw [show X.num.worth = X.fee 0 by simp [fee,bundle]]
  exact X.profile.lower hp hX

theorem submul (hp : 1 < p) (hX : X.Covers p) (hY : Y.Covers p) :
    (X.ten Y).Covers p ∧ (X.ten Y).credit p ≤ X.credit p * Y.credit p :=
  X.profile.submul Y.profile (X.ten Y).profile hp hX hY (fun c _ => X.slice Y c)

theorem Liquid.ten (hX : X.Liquid) (hY : Y.Liquid) : (X.ten Y).Liquid :=
  fun hp => (submul hp (hX hp) (hY hp)).1

theorem mono (hp : 1 < p) (hX : X.Covers p)
    (e : X'.base = X.base) (h : X'.num ≤ X.num) :
    X'.Covers p ∧ X'.credit p ≤ X.credit p :=
  X'.profile.mono_moment hp hX (fun _ _ => Item.mono (sup_le_sup h (by rw [e])))

theorem Liquid.mono (hX : X.Liquid) (e : X'.base = X.base) (h : X'.num ≤ X.num) :
    X'.Liquid :=
  fun hp => (Contract.mono hp (hX hp) e h).1

theorem subadd (hp : 1 < p) (hX : X.Covers p) (hX' : X'.Covers p)
    (e : X.base = X'.base) (e' : X.base = X''.base)
    (h : X''.num ≤ X.num ⊔ X'.num) :
    X''.Covers p ∧ X''.credit p ≤ X.credit p + X'.credit p := by
  have sub (c : ℝ) (hc : 0 ≤ c) :
      X''.fee c - c ≤ (X.fee c - c) + (X'.fee c - c) := by
    have k := (X.bundle c).submod (X'.bundle c) (z:=resize c X.base)
      le_sup_right (by rw [e]; exact le_sup_right)
    rw [worth_resize _ hc, X.unit,mul_one] at k
    have u : X''.bundle c ≤ X.bundle c ⊔ X'.bundle c :=
      sup_le (h.trans (sup_le_sup le_sup_left le_sup_left))
        ((by rw [← e']; exact le_sup_right : _ ≤ X.bundle c).trans le_sup_left)
    unfold fee; linarith [Item.mono u]
  have bd : payout p X''.fee ≤ payout p X.fee + payout p X'.fee := by
    intro x
    simp only [Pi.add_apply,payout,premium_eq, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub _ (exp_pos _).le) (exp_pos _).le) (ticket_pos hp _).le
  have i := Integrable.add hX hX'
  have j := X''.profile.integrate hp i bd
  exact ⟨j,(integral_mono j i bd).trans_eq (integral_add hX hX')⟩

theorem Liquid.merge (hX : X.Liquid) (hX' : X'.Liquid)
    (e : X.base = X'.base) (e' : X.base = X''.base)
    (h : X''.num ≤ X.num ⊔ X'.num) : X''.Liquid :=
  fun hp => (subadd hp (hX hp) (hX' hp) e e' h).1

theorem premium_rule (X : Contract r) (x) :
    premium X.fee x = (X.base ⊔ resize (exp x) X.num).worth - 1 := by
  rw [premium,fee,bundle, ← worth_resize _ (exp_pos _).le, resize_sup,
      resize_mul _ (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero,resize_one,sup_comm]

theorem scaled (hX : X.Covers p) (e : X'.base = X.base)
    (t : ℝ) (h : X'.num = resize (exp t) X.num) :
    X'.Covers p ∧ X'.credit p = exp (p*t) * X.credit p :=
  moment_shift hX _ fun x => by
    rw [premium_rule,premium_rule,e,h,resize_mul _ (exp_pos _).le,exp_add]

theorem Liquid.scale (hX : X.Liquid) (e : X'.base = X.base)
    (t : ℝ) (h : X'.num = resize (exp t) X.num) :
    X'.Liquid := fun hp => (scaled (hX hp) e t h).1

theorem empty (p : ℝ) (h : X.num = ⊥) : X.Covers p ∧ X.credit p = 0 := by
  have k : payout p X.fee = 0 := by
    ext; simp [payout,premium_rule,h,X.unit]
  simp [Covers,credit,moment,k]

theorem flat (hp : 1 < p) (h : X.num = X.base) : X.Covers p ∧ X.credit p = 1 := by
  have k : X.fee = max 1 := by
    ext c
    have e := (resize_mono X.base).map_sup 1 c
    rw [resize_one] at e
    rw [fee,bundle,h, ← e,worth_resize _ (le_max_of_le_left zero_le_one),X.unit,mul_one]
  rw [Covers,credit,k]
  simpa using moment_flat hp (zero_le_one (α:=ℝ))

theorem liquid_flat (h : X.num = X.base) : X.Liquid := fun hp => (flat hp h).1

@[instance_reducible]
def par (X : Contract r) : Contract r := ⟨X.base,X.base,X.unit⟩

private theorem fee_via {f} (h : r.toTester.EqualVia s.toTester f)
    (a : act f X.num.val = Y.num.val) (b : act f X.base.val = Y.base.val) :
    X.fee = Y.fee := by
  ext c
  refine Item.via _ _ h ?_
  simp only [bundle,Item.sup,act_sup,a,X.base.act_resize Y.base b]

section
variable (X Y) (Z : Contract t)

theorem swap : (X.ten Y).credit p = (Y.ten X).credit p :=
  congrArg (moment p) (fee_via (X:=X.ten Y) (Y:=Y.ten X) (Tester.swap r.toTester s.toTester)
    (ten_swap X.num.val _) (ten_swap X.base.val _))

theorem assoc : ((X.ten Y).ten Z).credit p = (X.ten (Y.ten Z)).credit p :=
  congrArg (moment p) (fee_via (X:= (X.ten Y).ten Z) (Y:=X.ten (Y.ten Z))
    (Tester.assoc r.toTester s.toTester t.toTester)
    (ten_assoc X.num.val _ _) (ten_assoc X.base.val _ _))

theorem ten_flat (h : X.num = X.base) : (X.ten Y).credit p = Y.credit p := by
  have k : (X.ten Y).fee = Y.fee := by
    ext c
    change (X.num.ten Y.num ⊔ resize c (X.base.ten Y.base)).worth = _
    rw [h, ← ten_resize, ← Item.ten_sup, worth_ten,X.unit,one_mul]
    rfl
  rw [credit,k]; rfl

end

@[instance_reducible]
def diag (X X' : Contract r) : Contract r.double :=
  ⟨X.num.diag X'.num, X.base.diag X'.base,
    by linarith [worth_diag X.base X'.base,X.unit,X'.unit]⟩

theorem diagonal (hX : X.Covers p) (hX' : X'.Covers p) :
    (X.diag X').Covers p ∧
      (X.diag X').credit p = (X.credit p + X'.credit p)/2 := by
  have k c : 2 * (X.diag X').fee c = X.fee c + X'.fee c := by
    simp [fee,bundle,diag,resize_diag,diag_sup,worth_diag]
  have eq : payout p (X.diag X').fee = fun x => (payout p X.fee x + payout p X'.fee x)/2 := by
    ext x; unfold payout premium
    linear_combination ticket p x * exp x / 2 * k (exp (-x))
  rw [Covers,credit,moment,eq,integral_div,integral_add hX hX']
  exact ⟨(Integrable.add hX hX').div_const _, rfl⟩

theorem Liquid.diag (hX : X.Liquid) (hX' : X'.Liquid) : (X.diag X').Liquid :=
  fun hp => (diagonal (hX hp) (hX' hp)).1

theorem triangle_ten (hp : 1 < p) {W : Contract r.double}
    (h : Item.Tri W.num X.num X'.num) (b : Item.Tri W.base X.base X'.base)
    (hW : W.Covers p) (hX : X.Covers p) (hX' : X'.Covers p) (hY : Y.Covers p) :
    (X.ten Y).credit p + (X'.ten Y).credit p ≤ 2 * (W.ten Y).credit p := by
  have k c : (X.ten Y).fee c + (X'.ten Y).fee c ≤ 2 * (W.ten Y).fee c := by
    change _ ≤ 2 * ((W.num.ten Y.num) ⊔ resize c (W.base.ten Y.base)).worth
    rw [worth_distribute,distribute_sup,distribute_resize]
    exact ((h.ten Y.num).sup ((b.ten Y.base).resize c)).worth
  have iw := (submul hp hW hY).1
  have ix := (submul hp hX hY).1
  have ix' := (submul hp hX' hY).1
  unfold credit moment
  rw [← integral_add ix ix', ← integral_const_mul]
  refine integral_mono (Integrable.add ix ix') (Integrable.const_mul iw _) fun x => ?_
  dsimp only [payout,premium]
  have u := ticket_pos hp x
  linear_combination ticket p x * exp x * k (exp (-x))

end Contract
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
