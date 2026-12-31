module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.PrintShop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Wire

/-!
Component-uniform pages and their evidence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

namespace Design

variable {cut : I → Cell Plane} (g : Design cut)
variable [Fintype I] [Finite M]

structure Batch (p : ℕ) [Fact p.Prime] (a : Apt N) (b : I → Set M) (k : ℕ) where
  m : ℕ
  n : ℕ
  later : k ≤ m ∧ k ≤ n
  cap (c : LocalScene p N) : Capture c M I
  line (c : LocalScene p N) (i : I) : g.Line
  valid (c) : (cap c).Valid 0 id k
  printed (c) : Printed c (cap c).K
  bus (c) : ∃ lo hi, ∀ o ∈ (cap c).K.osc.dom,
    ((cap c).K.osc.port o).lo = lo ∧ ((cap c).K.osc.port o).hi = hi
  stable {s : OC.Scale} {F : Frame s} (c d : FixedScene F p N) :
    (cap c.toLocalScene).K = (cap d.toLocalScene).K ∧
    (cap c.toLocalScene).x = (cap d.toLocalScene).x ∧
    (cap c.toLocalScene).offset = (cap d.toLocalScene).offset
  hung (c i) : (line c i).Hung c (cap c).K a 0 k m n i (bit (b i))
  patch (c i) : (cap c).x i = (line c i).patch g.sign g.main

lemma batch [Engine] [ProfileAPI] [Nontrivial N] (a : Apt N) (b : I → Set M) (k) :
    Nonempty (g.Batch p a b k) := by
  have hp := price (a := a) (t := ink p b) (fun _ => rfl) (g.trunc k)
    (show 0 < 1 / (k+1 : ℝ) by positivity)
  obtain ⟨m,hm,hp⟩ := ((eventually_ge_atTop k).and hp).exists
  obtain ⟨n,hn,hl,hp⟩ := ((eventually_ge_atTop k).and ((g.valid k).long.and hp)).exists
  let x (c : LocalScene p N) :=
    (bundle (g.valid k) (ink_valid (p := p) b _) a hl c.frame).some.run c.toFixedScene m
  exact ⟨{
    m := m, n := n, later := ⟨hm,hn⟩
    cap c := sheet (x c) k g.sign g.main
    line c := layout (x c)
    valid c := Easel.valid _ (hp _ _) ..
    printed c := printed (x c)
    bus c := ⟨_,_,endpoints (x c)⟩
    stable _ _ := ⟨rfl,rfl,rfl⟩
    hung c := layout_hung (x c)
    patch _ _ := rfl
  }⟩

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
