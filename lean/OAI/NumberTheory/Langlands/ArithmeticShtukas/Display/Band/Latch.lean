module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Shot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
import OAI.NumberTheory.Langlands.BLine.Scale.Tread

/-! Inner-end trap for a Band. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Band

open Cyc BLine Set

variable {p : ℕ} [Fact p.Prime] {a b : Band (chart p)}

lemma latch (h : b.c < a.c) (h' : a.C ≤ b.C) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Set (Pt p), T.Nonempty ∧ IsCompact T ∧ (∀ z ∈ T, v z.val ∈ Ioc a.c a.C) ∧
      ∀ f : Pt p → ℝ, Pt.wpsh f → Continuous f → (∃ M, ∀ z, f z ≤ M) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ z z' : b.End, f z.val ≤ f z'.val + M) →
          ∀ z : a.End, ∃ w : a.End, w.val ∈ T ∧ f z.val ≤ f w.val + ε*M := by
  obtain ⟨T,tk,ti,t⟩ := (scale p).tread (K := K p) h a.lt he
  let U (c : ℝ) := {x : BLine (K p) | 0 < x 0 ∧ (scale p).v x ∈ Ioo c a.C}
  have up {c} (hc : 0 < c) : U c ⊆ punct p := by
    rw [← band_zero]
    exact fun _ hx => ⟨hx.1,hc.trans hx.2.1⟩
  have ug {c} (hc : 0 < c) {z} (hz : pt z ∈ U c) : Good z :=
    pt_mem_punct.mp (up hc hz)
  have ui {c} (hc : 0 < c) {z} (hz : pt z ∈ U c) :
      v (Pt.at z).val ∈ Ioc c a.C := by
    rw [Pt.val_at (ug hc hz), ← depth_pt, ← scale_v]
    exact ⟨hz.2.1,hz.2.2.le⟩
  obtain ⟨x,hx⟩ := a.ae.exists
  let x : a.End := ⟨x,hx⟩
  let C := insert x.val (Pt.at '' T)
  have ck : IsCompact C := (tk.image_of_continuousOn fun _ hz =>
    (Pt.continuousAt_at (ug a.pos (ti hz))).continuousWithinAt).insert _
  have ci (z) (hz : z ∈ C) : v z.val ∈ Ioc a.c a.C := by
    rcases hz with rfl|⟨_,hz,rfl⟩
    · exact x.2
    · exact ui a.pos (ti hz)
  refine ⟨C,insert_nonempty ..,ck,ci,?_⟩
  intro f hf hc hb M hm hM z
  obtain ⟨w,hw,max⟩ := ck.exists_isMaxOn (insert_nonempty ..) hc.continuousOn
  refine ⟨⟨w,ci w hw⟩,hw,(chart_peak a.pos hf hc hb _ z.2.1.le).trans ?_⟩
  rw [chart_read a.pos hf hc]
  refine t _ (fun y hy => hf _ (up b.pos hy)) (f w) M hm ?_ ?_
  · intro z hz
    have u := ui b.pos hz
    have u' := ci w hw
    exact hM ⟨_,u.1,u.2.trans h'⟩ ⟨_,h.trans u'.1,u'.2.trans h'⟩
  · exact fun z hz => max (.inr ⟨z,hz,rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Band
