module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Log

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

/-- End penalties. -/
def high (charge : V.Sector → G.R) (a) := charge a + (1 - v.mass a)
def low (charge : V.Sector → G.R) (a) := charge a + v.mass a

def tariff (x : G.R) := fineRate G * (5*x - x^2)
@[legal] theorem legal_tariff : Legal (@tariff G) := by unfold tariff; legal

def cost (c) (h l) := load (v.flow h l) + tariff (v.high c h) + tariff (v.low c l)

def rent (G : Scale) := fineRate G / G.res iterCap

/-- Local minimum criterion. Base pair (h,l), not assumed ordered.
Nearby endpoints stay in a good zone; the pair's cost has almost
bottomed out against independent shallow moves. Depth 5
is tailored for the three-cell test. -/
structure Plateau (tokens : V.Sector → Prop) where
  live : ¬ ledgerD.Tiny O.dim.val
  h : V.Sector
  l : V.Sector
  charge : V.Sector → G.R
  zone : V.Sector → Prop
  moveH {a} : Move tokens h 5 a → zone a
  moveL {a} : Move tokens l 5 a → zone a
  tight {a} : zone a → v.Tight a
  nn {a} : zone a → 0 ≤ charge a
  cheapH : v.high charge h ≤ 1/1000
  cheapL : v.low charge l ≤ 1/1000
  free {a} : tokens a → charge a = 0
  submod {a b} : zone a → zone b → zone (a ⊓ b) → zone (a ⊔ b) →
    charge (a ⊓ b) + charge (a ⊔ b) ≤ charge a + charge b
  stable {a b} : Move tokens h 5 a → Move tokens l 5 b →
    v.cost charge h l ≤ v.cost charge a b + 2 * rent G

theorem tariff_floor (coarse : ledgerD ≤ G) {x : G.R} (p : 0 ≤ x) (b : x ≤ 2) :
    fineRate G * x ≤ tariff x := by
  unfold tariff
  exact mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans (costly coarse))

theorem iter_props (coarse : ledgerD ≤ G) :
    G.Mod iterCap ∧ 0 < G.res iterCap := by
  unfold iterCap; unfold ledgerD at coarse; rtrop

theorem rent_nn (coarse : ledgerD ≤ G) : 0 ≤ rent G :=
  div_nonneg (zero_le_one.trans (costly coarse)) (iter_props coarse).2.le

theorem rent_dust (coarse : ledgerD ≤ G) :
    (QS 509999900).Tiny (rent G).val := by
  unfold rent fineRate iterCap; unfold ledgerD at coarse; rtrop

end OAI.NumberTheory.RankCircuits.XTR.Vertical
