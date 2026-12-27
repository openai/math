module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type} (b : Budget α)

@[instance_reducible] def loose : Budget α :=
  ⟨fun i => scale (b.T i) * (1 + |b.v i|) - 1, fun _ => 0⟩

theorem loose_eq : b.loose = basic fun i => b.u i - 1 := rfl

theorem loose_light : b.loose.Light := light_basic (fun i => b.u i - 1)

theorem loose_u : b.loose.u = b.u := by
  funext i
  rw [loose_eq, basic_u, abs_of_nonneg (sub_nonneg.mpr (b.one_le_u i)), add_sub_cancel]

theorem loose_comp (r : β → α) : b.loose.comp r = (b.comp r).loose := rfl

theorem loose_lin : Lin b.u b.loose.u :=
  loose_u b ▸ Lin.refl _

theorem linLe_loose : b.LinLe b.loose :=
  b.loose_light.linLe_iff.mpr (by rw [loose_u]; exact .refl _)

variable {b} {c : Budget α}

theorem Le.loose (h : b.Le c) : b.loose.Le c.loose :=
  c.loose_light.le_iff.mpr (by rw [loose_u, loose_u]; exact h.size)

theorem LinLe.loose (h : b.LinLe c) : b.loose.LinLe c.loose :=
  c.loose_light.linLe_iff.mpr (by rw [loose_u, loose_u]; exact h.lin)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget
