module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory

/-!
# Congruence for batch parameters
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]

variable {s : Space P S} {I : ℕ → Type} {d e : Plan P S I}

omit [Lattice P] in
theorem Space.Good.congr (h : s.Good d) (he : ∀ᶠ n in Scale.uf.f, d n = e n) :
    s.Good e where
  finite := h.finite
  high := (he.and h.high).mono fun _ ⟨eq,hd⟩ ↦ eq ▸ hd
  axes := h.axes.imp fun _ hx ↦ (he.and hx).mono fun _ ⟨eq,hd⟩ ↦ eq ▸ hd
  qp := by
    have eq : Scale.uf.cls (s.total d) = Scale.uf.cls (s.total e) := by
      rw [UFrame.cls_eq]
      filter_upwards [he] with n hn
      rw [total, total, hn]
    change Scale.QP (Scale.uf.cls _)
    rw [← eq]
    exact h.qp

variable {X : World P S} {A : System X}

theorem Gauge.Squares.congr {g : Gauge A} (h : g.Squares)
    (hd : X.s.Good d) (he : ∀ᶠ n in Scale.uf.f, d n = e n) :
    g.val d = g.val e :=
  le_antisymm
    ((h.restrict hd (hd.congr he) (he.mono fun _ ↦ le_of_eq)).le.trans inf_le_right)
    ((h.restrict (hd.congr he) hd (he.mono fun _ ↦ ge_of_eq)).le.trans inf_le_right)

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem System.w_congr (A : System X) (he : ∀ᶠ n in Scale.uf.f, d n = e n) :
    A.w d = A.w e := by
  ext z
  rw [mem_w, mem_w]
  apply eventually_congr
  filter_upwards [X.pull he] with ω eq
  rw [eq]

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
