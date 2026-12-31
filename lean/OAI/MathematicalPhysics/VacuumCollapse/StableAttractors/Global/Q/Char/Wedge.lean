module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Existence

-- internal

/-!
# Existence and stability on the large characteristic wedge

API for Q7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false

public section
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Solve on `wedge P` with the given data on its initial line `p+q=0`.
Data are given with an ambient extension, and the estimates along
that line should hold also in transverse directions (one may
just use constant extension in the q coordinate). -/
theorem exists_on_wedge {k : ℕ} (hk : 1 ≤ k)
    {P : ℋ ℝ} (hP : Ev (P ≤ 2)) {δ : ℋ ℝ} (hδ : Small δ)
    {c : ℋ (System ι κ)} {d : State ι κ} {r : ℝ}
    (hc : Tame (order k) c (wedge P) d δ r)
    {g : ℋ (Shell → State ι κ)}
    (hg : ∀ x : ℋ Shell, Ev (x ∈ tube (wedge P) ∧ x.1.1 + x.1.2 = 0) →
      OB (order k) g x δ) :
    ∃ v : ℋ (Shell → State ι κ),
      (Ev (Radial v ∧ ∀ x ∈ tube (wedge P),
        PDEAt 1 c v x ∧ (x.1.1 + x.1.2 = 0 → v x = g x))) ∧
      ∀ x : ℋ Shell, Ev (x ∈ tube (wedge P)) → OB k v x δ := /-impl-/ by
  let D : ℋ Zone := ⟨true, P, 1-P⟩
  have hd : Ev D.Thick := by
    evt []
    change -(1-P) < P ∧ -P < 1-P
    constructor <;> linarith only
  let a : ℋ (Shell → Vec ι) := fun x => (g x).1
  let b : ℋ (Shell → Vec κ) := fun x => (g x).2
  obtain ⟨v, hv, hv'⟩ := exists_solution (a := a) (b := b) hk
    (n := order k) (by unfold order; omega) hd hP hδ hc
    (fun x hx => (hg x (hx.mono (fun h => ⟨h.1, eq_neg_iff_add_eq_zero.mp h.2⟩))).fst)
    (fun x hx => (hg x (hx.mono (fun h => ⟨h.1, (add_comm ..).trans
      (eq_neg_iff_add_eq_zero.mp h.2)⟩))).snd)
  refine ⟨v, ?_, hv'⟩
  evt [hv]
  refine ⟨hv.1, fun x hx => ?_⟩
  obtain ⟨hp, ha, hb⟩ := hv.2 x hx
  exact ⟨hp, fun h => Prod.ext (ha (eq_neg_of_add_eq_zero_left h))
    (hb (eq_neg_of_add_eq_zero_right h))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
