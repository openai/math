module

public import OAI.NumberTheory.Langlands.DegreeFuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Warm

/-! Fuel of a modeled degree. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d f : L → ℝ} {n : ℕ} {G : FlagChain L n}
  {D : Degree L}

namespace Models

omit [CutOK L] in section
lemma canonical (D : Degree L) : Models D.rawP D.rawD D where
  on hx := (D.coe_rawD hx).symm
  off hx := not_ne_iff.mp hx

lemma domain_eq (h : Models p d D) : D.rawP = p :=
  funext fun _ => propext h.ne_bot

lemma rawD_eq_on (h : Models p d D) {x} (hx : p x) :
    D.rawD x = d x := by
  rw [Degree.rawD,h.on hx,EReal.toReal_coe]

end

lemma energy_eq (h : Models p d D) : D.energy = fuel p d := by
  rw [D.energy_eq_fuel,h.domain_eq]
  exact fuel_congr h.goodRaw.top (fun _ => h.rawD_eq_on)

lemma warm_iff (h : Models p d D) : Warm p d ↔ D.hn.L2 := by
  rw [←D.energy_ne_top,h.energy_eq]
  exact ⟨fun hw => hw.finite,fun hf => ⟨h.goodRaw,hf⟩⟩

lemma cell_eq (h : Models p d D) {a b} (hab : a ≤ b) (ha : p a) (hb : p b) :
    cellFuel p d hab = cellFuel D.rawP D.rawD hab := by
  rw [D.cellFuel_eq_energy hab (h.ne_bot.mpr ha) (h.ne_bot.mpr hb)]
  exact (h.slice hab ha hb).energy_eq.symm

lemma chain_eq (h : Models p d D) (hall : Ledger.All G p) :
    G.chainFuel p d = G.chainFuel D.rawP D.rawD :=
  Finset.sum_congr rfl fun _ _ => h.cell_eq _ (hall _) (hall _)
