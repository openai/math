module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Kit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.GaugeSea
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagCross

/-! Getting a Kit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

variable [B.Central] [U.CI]

theorem kit
    (close : ∀ z z' q, q ≤ min (D.val z) (D.val z') → D.Close z z' q)
    (patch : D.patch 0 = {1}) (law : G.pod.Law) (sep : G.pod.Separates)
    (h : S.Laws) :
    Nonempty (Kit S) := by
  have pick (c a : ℝ) : ∃ A : Gauge (S.T a), 0 < c → 0 < a →
      A.k = c*a ∧ Raw A.g ∧ Raw A.h ∧ (basis h .origin).Controls c A := by
    by_cases e : 0 < c ∧ 0 < a
    · obtain ⟨p,hp,eq⟩ := h.frame e.2
      obtain ⟨A,s⟩ := make_gauge (basis h .origin) e.1 e.2 p (hp.mono fun _ i => i.2.2) eq
      exact ⟨A, fun _ _ => s⟩
    exact ⟨Gauge.one _, fun hc ha => (e ⟨hc,ha⟩).elim⟩
  let A c a := (pick c a).choose
  have good {c a : ℝ} hc ha := (pick c a).choose_spec hc ha
  refine ⟨⟨close, patch, law, sep, h, A, fun hc ha => (good hc ha).1,
    fun hc ha => ⟨(good hc ha).2.1, (good hc ha).2.2.1⟩, ?_⟩⟩
  intro w c a hw ha
  have u : Wave.Close .origin w c := hw.deep
  exact (good hw.pos ha).2.2.2.change_flag
    (fun _ _ _ => h.cut_cross u)
    (fun _ _ _ => h.cut_cross u.swap)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
