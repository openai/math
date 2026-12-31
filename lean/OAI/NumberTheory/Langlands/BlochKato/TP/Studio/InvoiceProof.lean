module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.InvoiceTheorem
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Prove
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen

/-!
# Marked Riemann–Roch for concrete frames

The abstract argument applies because every seam is dominated by a
null one; we use a multiple of the fixed veil.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

private lemma upper (P : Packets K) {I : Finset ℕ} {d : Paint K} (hd : d.axes ⊆ I) :
    ∃ x : Paint K, P.Null x ∧ x.axes ⊆ I ∧ d ≤ x := by
  let f (p : Seam K) := p.weight 0 • P.veil
  have f0 : f 0 = 0 := by simp [f]
  let x : Paint K := (d.1,d.2.mapRange f f0)
  refine ⟨x, fun r => P.null.smul_mem _ P.veil_mem, ?_, ⟨le_rfl, fun r => P.le_veil _⟩⟩
  rw [Twist.axes_subset] at hd ⊢
  refine ⟨hd.1, fun r hr => ?_⟩
  change f (d.2 r) = 0
  rw [hd.2 _ hr, f0]

theorem Fabric.invoiceTheorem : InvoiceTheorem := by
  intro E K _ _ _ _ _ _ F P b a k hb loom boost fin base
  apply InvoiceRR.invoice rfl hb loom boost fin
  intro I d hd
  have h {x : Paint K} (nx : P.Null x) (hx : x.axes ⊆ I) :
      InvoiceRR.Anchor F (P.bed b) k I x :=
    ⟨hx, fun e he h2 pos => base (fun r => by rw [h2]; exact nx r) pos he⟩
  obtain ⟨y,ny,hy,le⟩ := upper P hd
  obtain ⟨x,nx,hx,le'⟩ := upper P (d := -d) (I := I) (by simpa)
  exact ⟨-x,y,h nx.neg (by simpa),h ny hy, neg_le.mp le', le⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
