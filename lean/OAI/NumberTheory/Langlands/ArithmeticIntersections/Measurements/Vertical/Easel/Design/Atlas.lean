module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Design.Batch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Design.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Hang

/-!
Atlas construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

namespace Design

variable [Fintype I] [Finite M] {b : I → Set M}
variable {cut : I → Cell Plane} {g : Design cut}
variable {a : Apt N} {k m n : ℕ} {c : LocalScene p N}
variable [Nontrivial N] [Engine] (book : ∀ k, g.Batch p a b k)

def atlas : Atlas p a b cut where
  page c k := (book k).cap c
  valid _ _ := (book _).valid _
  printed _ _ := (book _).printed _
  accurate := by
    intro L Ω Ls κ _ _ D w t f e k hk z hs i
    have ledger : w.Ledger t f :=
      hs.mono fun r h => (((book _).valid _).place t (f ∘ κ r) (e r)).sub.trans h
    let l (r) : g.Line := ((book (k r)).line (D.c r) i).rename (e r)
    have eq : (fun r => (z r).x i) = fun r => (l r).patch g.sign g.main := by
      funext r
      change dub (f ∘ κ r) (e r) (((book (k r)).cap _).x _) = _
      rw [(book _).patch,Line.dub_patch]
    rw [eq]
    have hm := tendsto_atTop_mono (fun r => (book (k r)).later.1) hk
    have hn := tendsto_atTop_mono (fun r => (book (k r)).later.2) hk
    refine decode hk hm hn ?_ ?_ (ledger.means _)
    · filter_upwards [hs] with r hr
      have h : Wall t (f ∘ κ r) (e r) ((book (k r)).cap (D.c r)).K (w.k r) := hr
      simpa only [dub_bit] using! ((book _).hung _ i).rename h
    · filter_upwards [ledger.stock (b i),w.good] with r hr hg
      exact (supply_bit.mpr (Available.of_mem hg hr)).lower (by norm_num)
end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
