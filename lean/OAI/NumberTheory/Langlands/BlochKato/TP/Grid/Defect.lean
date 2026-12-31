module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Convert

/-!
# The read defect under conversion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {s : Space P S}
variable {x y : ℕ} {m : P} {d e : Twist P S}
variable {i j k : ℕ} {p : P} {t : Request P S}

namespace Space

def above (s : Space P S) (e d : Twist P S) := Classical.epsilon (s.Upper e d)

def defect (s : Space P S) (i : ℕ) (p : P) (e d : Twist P S) := s.above e d - mark i p

theorem OK.above_spec [IsOrderedAddMonoid S] (ok : s.OK) (he : s.Null e) (hd : s.Null d) :
    s.Upper e d (s.above e d) := Classical.epsilon_spec (ok.common he hd)

theorem OK.defect_high [IsOrderedAddMonoid S] (ok : s.OK)
    (he : s.High e) (hd : s.High d) (hp : s.bed.pole p ≤ s.bed.w e i) :
    s.High (s.defect i p e d) :=
  have h := ok.above_spec he.1 hd.1
  (ok.high_mono he h.null h.left).cut (hp.trans (ok.bed.w_mono h.left i))

/-- Geometry at a viewing cell. The set of obstacles need not be global;
in use we take it to include all marks for the read. -/
structure Glint (s : Space P S) (x y : ℕ) (t : Request P S) (m : P) (d : Twist P S) : Prop where
  high : s.High d
  thin : s.Thin x m (s.rotate x y t m d)
  rest ⦃i : ℕ⦄ : i ≠ x → s.bed.w (s.rotate x y t m d) i = s.bed.w d i
  agree ⦃i : ℕ⦄ ⦃p : P⦄ : x ≠ i → 0 ≤ p → p ∈ t.avoid → Agree i p (s.rotate x y t m d) d

theorem Link.rotate [IsOrderedAddMonoid P] (l : s.Link i j p d e)
    (h : Hop x y i j k) (hp : p ∈ t.avoid)
    (gd : s.Glint x y t m d) (ge : s.Glint x y t m e) :
    s.Link i k p (s.rotate x y t m d) (s.rotate x y t m e) := by
  have hp' := l.agree.off.right
  refine ⟨hop_around h l.around, fun z hz ↦ ?_,
    (gd.agree h.ne hp' hp).trans (l.agree.trans (ge.agree h.ne hp' hp).symm)⟩
  by_cases e' : z = x
  · rw [e', gd.thin.width, ge.thin.width]
  rw [gd.rest e', ge.rest e', l.width z hz]

end Space

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace Model

variable {E : Point} {M : Model s E}

structure Glint (M : Model s E) (x y : ℕ) (t : Request P S) (m : P)
    (d : Twist P S) (z v : M.V) : Prop extends geom : s.Glint x y t m d where
  rot : v ∈ M.W (s.rotate x y t m d)
  beam : v - z ∈ M.ker x m 0

namespace OK

variable (ok : M.OK)
include ok
variable {z w a b c : M.V}

/-- Before converting: locate the read error in the defect twist. -/
theorem defect_in (he : s.Null e) (hd : s.Null d) (h : Agree i p d e)
    (hz : z ∈ M.W d) (hw : w ∈ M.W e) (hr : w - z ∈ M.ker i p e) :
    w - z ∈ M.W (s.defect i p e d) :=
  have hu := ok.space.above_spec he hd
  ok.sat hu.null h.off.right (Submodule.sub_mem _
    (ok.mono he hu.null hu.left hw) (ok.mono hd hu.null hu.right hz))
    (M.ker_mono (hu.agree h.symm).symm hr)

/-- Detection across three target twists equal on x and incident edges. -/
theorem detect_triangle {F : Twist P S} {u : Set ℕ} (hx : x ∉ u)
    (he : s.Thin x m e) (hd : s.Null d) (hf : s.Null F)
    (had : Around u d e) (haf : Around u F e)
    (ha : a ∈ M.W d) (hb : b ∈ M.W e) (hc : c ∈ M.W F)
    (h : (b - a) - c ∈ M.ker x m 0) :
    b - a = c := by
  obtain ⟨r,hr⟩ := ok.space.common he.high.1 hd
  have har := hr.around had.symm
  obtain ⟨R,hR⟩ := ok.space.common hr.null hf
  have haR := (hR.around (har.trans haf.symm)).trans har
  have th : s.Thin x m R :=
    ⟨ok.space.high_mono he.high hR.null (hr.left.trans hR.left),
     (haR.width hx).trans he.width, by rw [Agree, haR.pole x hx]; exact he.fresh⟩
  exact sub_eq_zero.mp (ok.thin_detect th
    (Submodule.sub_mem _
      (Submodule.sub_mem _ (ok.mono he.high.1 hR.null (hr.left.trans hR.left) hb)
        (ok.mono hd hR.null (hr.right.trans hR.left) ha))
      (ok.mono hf hR.null hR.right hc))
    h)

/-- After converting: the defect still accounts for the read error. -/
theorem defect_out (h : Hop x y i j k) (l : s.Link i j p d e) (hp : p ∈ t.avoid)
    (ga : M.Glint x y t m d z a) (gb : M.Glint x y t m e w b)
    (gc : M.Glint x y t m (s.defect i p e d) (w - z) c) :
    b - a ∈ M.ker i p (s.rotate x y t m e) := by
  have hu := ok.space.above_spec gb.high.1 ga.high.1
  have har : Around {i,j} (s.defect i p e d) e :=
    (Parallel.cut.around (by simp)).trans (hu.around l.around.symm)
  have eq : b - a = c := by
    refine ok.detect_triangle h.notMem gb.thin ga.thin.high.1 gc.thin.high.1
      (Space.hop_around h l.around) (Space.hop_around h har)
      ga.rot gb.rot gc.rot ?_
    rw [show b - a - c = ((b - w) - (a - z)) - (c - (w - z)) by abel]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ gb.beam ga.beam) gc.beam

  have hp' := l.agree.off.right
  let R := s.rotate x y t m (s.defect i p e d)
  have ha : Agree i p (R + mark i p) (s.above e d) := by
    have : Agree i p R (s.defect i p e d) := gc.agree h.ne hp' hp
    rw [Agree] at this ⊢
    simpa [Space.defect, sub_sub_eq_add_sub] using this
  rw [eq]
  apply le_ker_of gc.thin.high.1.add_mark
    ((ha.trans (hu.agree l.agree.symm)).trans (gb.agree h.ne hp' hp).symm)
  rw [add_sub_cancel_right]
  exact gc.rot

end OK
end Model

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
