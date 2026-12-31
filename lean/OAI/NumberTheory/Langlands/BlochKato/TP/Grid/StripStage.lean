module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Defect

/-!
# Stripping a read, stage level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


variable {P S I : Type}

namespace Card

open Classical in
/-- A card operating on converted cells with a fixed viewing mark. -/
def strip (C : Card I P) (g : I → Finset P) (m : P) : Card (Spot g) P :=
  ⟨C.marks, fun p ↦ (C.src p).bind fun i ↦
    if h : m ∈ g i then some ⟨i,m,h⟩ else none⟩

end Card

variable [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {s : Space P S}
variable {x y i j k : ℕ} {t : Request P S}
variable {d : I → Twist P S} {e : Twist P S} {C : Card I P}

namespace Space

/-- One stage of the critical-cost mesh. -/
abbrev pools (s : Space P S) (x : ℕ) (t : Request P S) (d : I → Twist P S) :=
  fun i ↦ s.grid t (s.bed.w (d i) x)

omit [Lattice P] in
theorem high_pick (hd : ∀ r, s.High (d r)) (he : s.High e) (p : P) :
    s.High (C.pick p e d) := by
  unfold Card.pick
  cases C.src p with
  | none => exact he
  | some r => exact hd r

theorem OK.path_defect [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (ok : s.OK)
    (hd : ∀ r, s.High (d r)) (he : s.High e) (hc : s.Path i j d e C)
    (p) (hp : p ∈ C.marks) :
    s.High (s.defect i p e (C.pick p e d)) :=
  ok.defect_high he (high_pick hd he p) ((ok.price_le hc.1.1 hp).trans hc.1.2.le)

end Space

namespace Model

variable {E : Point} {M : Model s E}
variable {m : P} {z : I → M.V}

theorem glint_zero (hg : s.Glint x y t m e) : M.Glint x y t m e 0 0 :=
  ⟨hg, Submodule.zero_mem _, by rw [sub_self]; exact Submodule.zero_mem _⟩

variable {a : Spot (s.pools x t d) → M.V}
local notation "R" => s.rotate x y t

theorem glint_pick
    (ga : ∀ j : Spot (s.pools x t d), M.Glint x y t j.m (d j.i) (z j.i) (a j))
    (ge : s.Glint x y t m e)
    (p : P) (hm : m ∈ s.grid t (s.bed.w (C.pick p e d) x)) :
    (C.strip (s.pools x t d) m).pick p (R m e) (fun j ↦ R j.m (d j.i)) =
      R m (C.pick p e d) ∧
    M.Glint x y t m (C.pick p e d) (C.pick p 0 z) ((C.strip _ m).pick p 0 a) := by
  cases h : C.src p with
  | none =>
    simpa [Card.pick, Card.strip, h] using glint_zero (M := M) ge
  | some k =>
    have hm' : m ∈ s.pools x t d k := by simpa [Card.pick, h] using hm
    simpa [Card.pick, Card.strip, h, hm'] using ga ⟨k,m,hm'⟩

namespace OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : M.OK)
include ok
variable {w b : M.V}

theorem path_defect
    (hd : ∀ r, s.High (d r)) (he : s.High e) (hc : s.Path i j d e C)
    (hz : ∀ r, z r ∈ M.W (d r)) (hw : w ∈ M.W e)
    (hr : M.Echo i e C z w) (p) (hp : p ∈ C.marks) :
    w - C.pick p 0 z ∈ M.W (s.defect i p e (C.pick p e d)) := by
  refine ok.defect_in he.1 (Space.high_pick hd he p).1 (hc.2 p hp).agree ?_ hw (hr p hp)
  unfold Card.pick
  cases C.src p with
  | none => exact Submodule.zero_mem _
  | some r => exact hz r

theorem strip_stage (h : Hop x y i j k) (hc : s.Path i j d e C)
    (hk : ∀ p ∈ C.marks, p ∈ t.avoid) (hm : m ∈ s.grid t (s.bed.w e x))
    (ga : ∀ j : Spot (s.pools x t d), M.Glint x y t j.m (d j.i) (z j.i) (a j))
    (gb : M.Glint x y t m e w b)
    (gc : ∀ p ∈ C.marks, ∃ c, M.Glint x y t m
      (s.defect i p e (C.pick p e d)) (w - C.pick p 0 z) c) :
    s.Path i k (fun j ↦ R j.m (d j.i)) (R m e) (C.strip (s.pools x t d) m) ∧
    M.Echo i (R m e) (C.strip (s.pools x t d) m) a b := by
  have gp := fun p hp ↦ glint_pick (C := C) ga gb.geom p
    (by rwa [(hc.2 p hp).width x h.ne])
  refine ⟨⟨⟨hc.1.1, hc.1.2.trans (gb.rest h.ne.symm).symm⟩, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rw [(gp p hp).1]
    exact (hc.2 p hp).rotate h (hk p hp) (gp p hp).2.geom gb.geom
  · obtain ⟨_,g⟩ := gc p hp
    exact ok.defect_out h (hc.2 p hp) (hk p hp) (gp p hp).2 gb g

end OK
end Model

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
