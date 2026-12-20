module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Energy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def narrow (a : V.Sector) := p.s ⊓ (a,a)
def wide (a : V.Sector) := p.s ⊔ (a,a)
def span (a b c) := p.narrow a ⊔ p.narrow b ⊔ p.narrow c
def jam (a b) := p.wide a ⊓ p.wide b
def extra (a b c) := (p.wide a ⊔ p.wide b) ⊓ p.wide c

def tollFree (a) := p.A * (1 - v.mass a) + p.B * v.mass a

variable {a b c : V.Sector}
variable (u : p.Label 2 a) (w : p.Label 2 b) (z : p.Label 2 c)

include u in
theorem narrow_near : p.Near 3 (p.narrow a) := (p.idle 2).inf u.diag
include u in
theorem wide_near : p.Near 3 (p.wide a) := (p.idle 2).sup u.diag
include u in
theorem launch :
    p.energy (p.narrow a) + p.energy (p.wide a) ≤ p.energy p.s + p.tollFree a := by
  exact (p.comp (p.idle 2) u.diag).trans_eq (congrArg _ (p.diagonal u))

include u w
theorem jam_near : p.Near 5 (p.jam a b) :=
  ((p.wide_near u).inf (p.wide_near w)).R
include z
theorem span_near : p.Near 5 (p.span a b c) :=
  ((p.narrow_near u).sup (p.narrow_near w)).sup ((p.narrow_near z).mono (by decide))
theorem extra_near : p.Near 5 (p.extra a b c) :=
  ((p.wide_near u).sup (p.wide_near w)).inf ((p.wide_near z).mono (by decide))

theorem narrow_bill :
    p.energy (p.span a b c) + p.A * (1 - v.mass (a ⊓ b))
        + p.A * (1 - v.mass ((a ⊔ b) ⊓ c)) ≤
    p.energy (p.narrow a) + p.energy (p.narrow b) + p.energy (p.narrow c) := by
  have m := p.narrow_near u; have n := p.narrow_near w
  have r := (p.narrow_near z).mono (show 3 ≤ 4 by decide)
  have j := m.sup n
  have i := p.discard_left (m.inf n).R (v.tight_inf u.tight w.tight)
    (inf_le_inf inf_le_right inf_le_right)
  have k := p.discard_left (j.inf r) (v.tight_inf (v.tight_sup u.tight w.tight) z.tight)
    (inf_le_inf (sup_le_sup inf_le_right inf_le_right) inf_le_right)
  unfold span
  linarith only [p.comp m n,p.comp j r,i,k]

theorem wide_bill :
    p.energy (p.jam a b) + p.energy (p.extra a b c) + p.B * v.mass (a ⊔ b ⊔ c) ≤
    p.energy (p.wide a) + p.energy (p.wide b) + p.energy (p.wide c) := by
  have m := p.wide_near u; have n := p.wide_near w
  have r := (p.wide_near z).mono (show 3 ≤ 4 by decide)
  have j := m.sup n
  have k := p.discard_right (j.sup r) (v.tight_sup (v.tight_sup u.tight w.tight) z.tight)
    (sup_le_sup (sup_le_sup le_sup_right le_sup_right) le_sup_right)
  unfold jam extra
  linarith only [p.comp m n,p.comp j r,k]

omit u w z in
private theorem rebate (ta : v.Tight a) (tb : v.Tight b) :
    p.tollFree (a ⊓ b) + p.tollFree (a ⊔ b) = p.tollFree a + p.tollFree b := by
  unfold tollFree
  linear_combination (p.B - p.A) * v.mass_balance ta tb

theorem protocol :
    p.excess (p.span a b c) + p.excess (p.jam a b) ≤
      p.A * (1 - v.mass (a ⊔ b ⊔ c))
      + p.B * v.mass (a ⊓ b)
      + p.B * v.mass ((a ⊔ b) ⊓ c)
      + 6 * rent G := by
  have e : p.tollFree (a ⊓ b) + p.tollFree ((a ⊔ b) ⊓ c) +
      p.tollFree (a ⊔ b ⊔ c) = p.tollFree a + p.tollFree b + p.tollFree c := by
    rw [add_assoc,p.rebate (v.tight_sup u.tight w.tight) z.tight,
      ← add_assoc,p.rebate u.tight w.tight]
  conv_lhs at e => unfold tollFree
  linear_combination
    p.tangent (p.span_near u w z) + p.tangent (p.jam_near u w)
    + p.tangent_weak (p.extra_near u w z)
    + p.narrow_bill u w z + p.wide_bill u w z
    + p.launch u + p.launch w + p.launch z
    - e

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
