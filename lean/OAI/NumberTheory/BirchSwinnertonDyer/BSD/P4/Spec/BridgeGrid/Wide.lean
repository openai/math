module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped Topology ENNReal

namespace BSD.P4.Spec.BridgeGrid

open BSDSpec.Ports
open P3 P3.Vol P3.Dyad P3.Paired

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
  (q : B.Privacy) {R : ZMod 2 → Ban 𝕜 P}

variable {I : Type*}

lemma wideApprox {X Y : Ban 𝕜 P} (f : I → (X ⟶ Y)) :
    (gBoard q 𝕜).WideApprox f ↔ WideApprox f := Iff.rfl

lemma wide_iff (s : I → Grid (gBoard q 𝕜) R) :
    Grid.WideApprox s ↔ WidePair (back q ∘ s) := by
  simp only [Grid.WideApprox, wideApprox, WidePair]
  have subZero {X Y : Ban 𝕜 P} (f : I → (X ⟶ Y)) :
      WideApprox (fun n ↦ f n - 0) ↔ WideApprox f := by simp
  constructor
  · intro h t i
    obtain ⟨a,b,c,p⟩ := h i
    cases t
    · exact (subZero _).mpr a
    · exact (subZero _).mpr b
    · exact (subZero _).mpr c
    · exact p
  · intro h i
    exact ⟨(subZero _).mp (h .a i), (subZero _).mp (h .b i), (subZero _).mp (h .c i), h .p i⟩

variable (g : Grid (gBoard q 𝕜) R) (s : ℕ → Grid (gBoard q 𝕜) R)

lemma approachesWide :
    g.ApproachesWide s ↔
      WidePair (back q ∘ s) ∧
      TightFill (back q ∘ s) ∧
      (∀ n i, IsIso ((back q (s n)).blocks.p i)) ∧
      (∀ n i, Det.Pivot ((back q (s n)).blocks.p i)) ∧
      ∀ t i, Tendsto (fun n => (back q (s n)).blocks.get t i)
        atTop (𝓝 ((back q g).blocks.get t i)) := by
  simp only [Grid.ApproachesWide, wide_iff, fill_iff, nuclear_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · intro h t i
    obtain ⟨a,b,c,p⟩ := h i
    cases t <;> [exact a; exact b; exact c; exact p]
  · exact fun h i => ⟨h .a i, h .b i, h .c i, h .p i⟩

theorem doneWide (Q : Pair (Ban 𝕜 P) (ZMod 2)) (h : WidePair (fun _ : Unit => Q))
    (ac : Acyclic Q) (ex : ∃ s, (gGrid q Q).ApproachesWide s) :
    HasTorsionWide (gGrid q Q) (τ Q) := by
  refine ⟨(wide_iff ..).mpr h, (acyclic q Q).mpr ac, ex, fun s hs ↦ ?_⟩
  obtain ⟨wide,tight,iso,piv,lim⟩ := (approachesWide ..).mp hs
  refine ⟨fun n i ↦ (priceable_iff q).mpr (piv n i), ?_⟩
  have t : Tendsto (fun n ↦ τ (back q (s n))) atTop (𝓝 (τ Q)) :=
    τ_tendsto_wide Q (fun n ↦ (back q (s n)).blocks) (fun n ↦ (back q (s n)).isDiff)
      wide tight h ac lim
  exact t.congr fun n =>
    τ_pivot_D_wide _ (wide.reindex (fun _ => n)) (piv n) (iso n)

/-- The wide prescription computes dyadic torsion. -/
theorem eq_τ_wide {x : ℝ} (h : HasTorsionWide g x) : x = τ (back q g) := by
  have h' : HasTorsionWide g (τ (back q g)) :=
    doneWide q (back q g) ((wide_iff ..).mp h.1)
      ((acyclic q _).mp h.2.1) h.2.2.1
  obtain ⟨s,hs⟩ := h.2.2.1
  exact tendsto_nhds_unique (h.2.2.2 s hs).2 (h'.2.2.2 s hs).2

/-- The polynomial-approximation prescription computes the
same dyadic torsion. -/
theorem eq_τ_poly {x : ℝ} (h : HasTorsion g x) : x = τ (back q g) := by
  have h' : HasTorsion g (τ (back q g)) :=
    done q (back q g) (((swift ..).mp h.1).fastPair 0)
      ((acyclic q _).mp h.2.1) h.2.2.1
  obtain ⟨s,hs⟩ := h.2.2.1
  exact tendsto_nhds_unique (h.2.2.2 s hs).2 (h'.2.2.2 s hs).2

end BSD.P4.Spec.BridgeGrid

end OAI.NumberTheory.BirchSwinnertonDyer
