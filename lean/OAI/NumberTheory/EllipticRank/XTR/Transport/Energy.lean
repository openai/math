module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Orbit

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

def P := v.high p.charge
def Qfee := v.low p.charge

def slope (x : G.R) := fineRate G * (5 - 2*x)
def A := slope (p.P p.h)
def B := slope (p.Qfee p.l)

-- Keep p available for dot notation
set_option linter.unusedSectionVars false
include p in theorem cost_pos : 0 < fineRate G := lt_of_lt_of_le zero_lt_one (costly v.coarse)

include p in
theorem slope_range {x : G.R} (nn : 0 ≤ x) (le : x ≤ 1/1000) :
    0 ≤ slope x ∧ slope x ≤ 5*fineRate G := by
  unfold slope
  rw [mul_comm 5]
  exact ⟨mul_nonneg p.cost_pos.le (by linarith),
    mul_le_mul_of_nonneg_left (by linarith) p.cost_pos.le⟩

theorem Ar : 0 ≤ p.A ∧ p.A ≤ 5*fineRate G :=
  p.slope_range (add_nonneg (p.nn p.zh) (sub_nonneg.mpr (mass_le ..))) p.cheapH

theorem Br : 0 ≤ p.B ∧ p.B ≤ 5*fineRate G :=
  p.slope_range (add_nonneg (p.nn p.zl) (mass_nn ..)) p.cheapL

def volume (x : V.Sector × V.Sector) := v.flow x.1 x.2 / (1 + p.F)
/-- Tangent energy (constants ignored), used for the three-cell network. -/
def energy (x : V.Sector × V.Sector) :=
  p.volume x + p.A * p.P x.1 + p.B * p.Qfee x.2

theorem vol_nn {x} (u : p.Near 5 x) : 0 ≤ p.volume x := by
  exact div_nonneg (v.flow_nn (bound_tight u.t₁) (bound_tight u.t₂)) (by linarith [p.flow_big])

include p in
theorem strong (x y : G.R) :
    tariff y - tariff x + (y-x)^2 ≤ slope x * y - slope x * x := by
  unfold tariff slope
  linear_combination (y-x)^2 * costly v.coarse

def excess (x : V.Sector × V.Sector) :=
  (p.P x.1 - p.P p.h)^2 + (p.Qfee x.2 - p.Qfee p.l)^2

theorem excess_nn (x) : 0 ≤ p.excess x := by unfold excess; positivity

theorem tangent {x} (u : p.Near 5 x) :
    p.energy p.s + p.excess x ≤ p.energy x + 2*rent G := by
  have c := p.stable u.fst u.snd
  have n : 0 ≤ v.flow p.h p.l := (by norm_num : (0:G.R) ≤ 1/2).trans p.flow_big
  have w := load_tangent n (v.flow_nn (bound_tight u.t₁) (bound_tight u.t₂))
  rw [sub_div] at w
  have a := p.strong (v.high p.charge p.h) (v.high p.charge x.1)
  have b := p.strong (v.low p.charge p.l) (v.low p.charge x.2)
  unfold cost at c
  dsimp only [s,energy,volume,F,excess,A,B,P,Qfee]
  linarith only [c,w,a,b]

theorem tangent_weak {x} (u : p.Near 5 x) :
    p.energy p.s ≤ p.energy x + 2*rent G :=
  (le_add_of_nonneg_right (p.excess_nn _)).trans (p.tangent u)

theorem diagonal {a d} (u : p.Label d a) :
    p.energy (a,a) = p.A * (1 - v.mass a) + p.B * v.mass a := by
  simp [energy,P,Qfee,volume,high,low,u.zero]

theorem discard_left {x a} (u : p.Near 5 x) (t : v.Tight a) (le : x.1 ≤ a) :
    p.A * (1 - v.mass a) ≤ p.energy x := by
  have h : 1 - v.mass a ≤ p.P x.1 :=
    (sub_le_sub_left (v.mass_mono u.t₁ t le) 1).trans (le_add_of_nonneg_left (p.nn u.z₁))
  have n : 0 ≤ p.Qfee x.2 := add_nonneg (p.nn u.z₂) (mass_nn ..)
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left h p.Ar.1,p.vol_nn u,mul_nonneg p.Br.1 n]

theorem discard_right {x a} (u : p.Near 5 x) (t : v.Tight a) (le : a ≤ x.2) :
    p.B * v.mass a ≤ p.energy x := by
  have h : v.mass a ≤ p.Qfee x.2 :=
    (v.mass_mono t u.t₂ le).trans (le_add_of_nonneg_left (p.nn u.z₂))
  have n : 0 ≤ p.P x.1 :=
    add_nonneg (p.nn u.z₁) (sub_nonneg.mpr (mass_le ..))
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left h p.Br.1,p.vol_nn u,mul_nonneg p.Ar.1 n]

theorem price_comp {a b} (x : p.zone a) (y : p.zone b)
    (i : p.zone (a ⊓ b)) (j : p.zone (a ⊔ b)) :
    p.P (a ⊓ b) + p.P (a ⊔ b) ≤ p.P a + p.P b ∧
    p.Qfee (a ⊓ b) + p.Qfee (a ⊔ b) ≤ p.Qfee a + p.Qfee b := by
  unfold P Qfee high low
  constructor <;> linarith only [p.submod x y i j, v.mass_balance (p.tight x) (p.tight y)]

theorem comp {d x y} (u : p.Near d x) (w : p.Near d y) (k : d < 5 := by decide) :
    p.energy (x ⊓ y) + p.energy (x ⊔ y) ≤ p.energy x + p.energy y := by
  have i := (u.inf w).R k
  have j := (u.sup w).R k
  have a := u.R k.le; have b := w.R k.le
  have h := (p.price_comp a.z₁ b.z₁ i.z₁ j.z₁).1
  have l := (p.price_comp a.z₂ b.z₂ i.z₂ j.z₂).2
  have t : p.volume (x ⊓ y) + p.volume (x ⊔ y) ≤ p.volume x + p.volume y := by
    unfold volume; rw [←add_div, ←add_div]
    exact div_le_div_of_nonneg_right (v.flow_submod a.t₁ a.t₂ b.t₁ b.t₂) (by linarith [p.flow_big])
  simp only [energy,Prod.fst_inf,Prod.fst_sup,Prod.snd_inf,Prod.snd_sup]
  linear_combination t + mul_le_mul_of_nonneg_left h p.Ar.1 + mul_le_mul_of_nonneg_left l p.Br.1

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
