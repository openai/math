module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Folio

/-! # Port projections and readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


section Split

variable {V : Type} [AddCommGroup V]

/-- Two complementary subgroups. -/
structure Port (L R : AddSubgroup V) : Prop where
  unique {v} : v ∈ L → v ∈ R → v = 0
  write (v) : ∃ u ∈ L, v-u ∈ R

namespace Port

variable {L R : AddSubgroup V}

theorem eq_of (p : Port L R) {v u u'}
    (h : u ∈ L ∧ v-u ∈ R) (k : u' ∈ L ∧ v-u' ∈ R) : u = u' :=
  sub_eq_zero.mp (p.unique (L.sub_mem h.1 k.1) (by simpa using R.sub_mem k.2 h.2))

def proj (p : Port L R) : AddMonoid.End V where
  toFun v := (p.write v).choose
  map_zero' := p.eq_of (p.write _).choose_spec ⟨L.zero_mem,by simp⟩
  map_add' x y := p.eq_of (p.write _).choose_spec (by
    have h := (p.write x).choose_spec
    have k := (p.write y).choose_spec
    exact ⟨L.add_mem h.1 k.1,by rw [add_sub_add_comm]; exact R.add_mem h.2 k.2⟩)

theorem left (p : Port L R) (v) : p.proj v ∈ L := (p.write v).choose_spec.1
theorem right (p : Port L R) (v) : v - p.proj v ∈ R := (p.write v).choose_spec.2

theorem spec (p : Port L R) {v u} (h : u ∈ L) (k : v-u ∈ R) : p.proj v = u :=
  p.eq_of ⟨p.left v,p.right v⟩ ⟨h,k⟩

theorem fix (p : Port L R) {v} : p.proj v = v ↔ v ∈ L :=
  ⟨fun h => by rw [← h]; exact p.left v, fun h => p.spec h (by simp)⟩

theorem ker (p : Port L R) {v} : p.proj v = 0 ↔ v ∈ R :=
  ⟨fun h => by simpa [h] using p.right v, fun h => p.spec L.zero_mem (by simpa)⟩

theorem eq (p : Port L R) {v w} : p.proj v = p.proj w ↔ v-w ∈ R := by
  rw [← sub_eq_zero,← map_sub,p.ker]

theorem map {V' : Type} [AddCommGroup V'] {L' R' : AddSubgroup V'}
    (p : Port L R) (p' : Port L' R') (f : V →+ V')
    (hl : ∀ v ∈ L, f v ∈ L') (hr : ∀ v ∈ R, f v ∈ R') (v) :
    p'.proj (f v) = f (p.proj v) :=
  p'.spec (hl _ (p.left v)) (by rw [← map_sub]; exact hr _ (p.right v))

end Port
end Split

variable (D : Desk)

/-- Availability of Taylor reading. -/
class Cursor : Prop where
  port (p : Needle) (s : ℝ) (G : Coef) :
    Port (D.initial (G := G) p.x s) (D.finalGap p s)

variable [D.Cursor]

theorem edges (p s G) : Port (D.initial (G := G) p.x s) (D.finalGap p s) :=
  Cursor.port p s G

/-- Taylor reading as an ambient operator. -/
def seek (p : Needle) (s : ℝ) : D.Pool := fun G => (D.edges p s G).proj

variable {G : Coef}

theorem seek_initial (p s) (v : D.Folio G) : D.seek p s G v ∈ D.initial p.x s :=
  (D.edges p s G).left v

theorem seek_final (p s) (v : D.Folio G) : v - D.seek p s G v ∈ D.finalGap p s :=
  (D.edges p s G).right v

variable {D} {p : Needle} {s t : ℝ} {v w : D.Folio G}

theorem seek_fix : D.seek p s G v = v ↔ v ∈ D.initial p.x s :=
  (D.edges p s G).fix

theorem seek_ker : D.seek p s G v = 0 ↔ v ∈ D.finalGap p s :=
  (D.edges p s G).ker

theorem seek_eq : D.seek p s G v = D.seek p s G w ↔ v-w ∈ D.finalGap p s :=
  (D.edges p s G).eq

theorem seek_zero (hs : s ≤ 0) : D.seek p s G v = 0 := seek_ker.mpr (final_zero hs v)

theorem seek_bound (h : v ∈ D.initial p.x t) : D.seek p s G v ∈ D.initial p.x t := by
  rcases le_total s t with hs|hs
  · exact D.initial_mono _ hs (D.seek_initial ..)
  · rwa [seek_fix.mpr (D.initial_mono _ hs h)]

theorem seek_nest :
    D.seek p s G (D.seek p t G v) = D.seek p (min s t) G v := by
  rcases le_total s t with hs|hs
  · rw [min_eq_left hs]
    exact (seek_eq.mpr (D.final_anti _ hs (D.seek_final ..))).symm
  · rw [min_eq_right hs]
    exact seek_fix.mpr (D.initial_mono _ hs (D.seek_initial ..))

variable (D)

abbrev cut (x : Q) := D.seek (stamp x 0)

/-- Frequency band projector. -/
def strip (x : Q) (l h : ℝ) := D.cut x h - D.cut x l

theorem cut_initial (x s) (v : D.Folio G) : D.cut x s G v ∈ D.initial x s :=
  D.seek_initial (stamp x 0) _ _

theorem cut_final (x s) (v : D.Folio G) : v - D.cut x s G v ∈ D.finalFreq x s :=
  D.seek_final _ _ _

variable {D} {x : Q}

theorem cut_fix : D.cut x s G v = v ↔ v ∈ D.initial x s := seek_fix

theorem cut_ker : D.cut x s G v = 0 ↔ v ∈ D.finalFreq x s := seek_ker

theorem cut_start (h : v ∈ D.initial x t) : D.cut x s G v ∈ D.initial x t :=
  seek_bound (p := stamp x 0) h

theorem cut_end (h : v ∈ D.finalFreq x t) : D.cut x s G v ∈ D.finalFreq x t := by
  rcases le_total s t with hs|hs
  · rw [cut_ker.mpr (D.final_anti _ hs h)]
    exact AddSubgroup.zero_mem _
  · simpa using (D.finalFreq x t).sub_mem h (D.final_anti _ hs (D.cut_final x s v))

theorem strip_apply : D.strip x s t G v = D.cut x t G v - D.cut x s G v := rfl

theorem strip_fix (hs : v ∈ D.finalFreq x s) (ht : v ∈ D.initial x t) :
    D.strip x s t G v = v := by rw [strip_apply,cut_fix.mpr ht,cut_ker.mpr hs,sub_zero]

theorem strip_initial (hs : s ≤ t) : D.strip x s t G v ∈ D.initial x t :=
  (D.initial x t).sub_mem (D.cut_initial x t v) (D.initial_mono x hs (D.cut_initial x s v))

theorem strip_final (hs : s ≤ t) : D.strip x s t G v ∈ D.finalFreq x s := by
  rw [strip_apply]
  simpa using (D.finalFreq x s).sub_mem (D.cut_final x s v)
    (D.final_anti _ hs (D.cut_final x t v))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
