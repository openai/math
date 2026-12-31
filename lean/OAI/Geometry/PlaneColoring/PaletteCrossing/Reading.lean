module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.Path
public import OAI.Geometry.PlaneColoring.PaletteCrossing.Bridge

/-! Reading the King's path from two centers in a score. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Pipes Fan Regal

variable {H : Cover} (s : Score H) (x : ℂ) (t : ℝ)

/-- At centers x and x + ray t, jump read at phase a. Bits for y
use the opposite direction. -/
def read (a : ℝ) (b : Bool) : Word :=
  let y := x + ray t
  let slot (z : ℂ) (k : Fan.J) (c : C) := color c ∈ s.letter z (↑a + k.toNat) b
  ⟨fun k => slot x k 0,
    fun j => if j then slot y 3 1 else slot x 0 5,
    fun j => if j then slot y 2 1 else slot x 5 5⟩

lemma read_exit (P : Word → Prop) {a b} (l : a < b)
    (pa : P (read s x t a true)) (pb : ¬ P (read s x t b false)) :
    ∃ u, a < u ∧ u < b ∧ P (read s x t u false) ∧ ¬ P (read s x t u true) := by
  let y := x + ray t
  let R (a b : ℝ) := a < b ∧ read s x t a true = read s x t b false
  have path : Relation.TransGen R a b := by
    refine Relation.TransGen.mono ?_ _ _ (s.interp {x, y} l)
    rintro u v ⟨uv, link⟩
    refine ⟨uv, ?_⟩
    have slot z (hz : z ∈ ({x, y} : Finset ℂ)) (k : ℕ) :
        s.letter z (↑u + k) true = s.letter z (↑v + k) false := by
      simpa using link z hz k
    simp only [read, slot x (by simp), slot (x + ray t) (by simp [y])]
  clear l
  have lt {a b} (g : Relation.TransGen R a b) : a < b := by
    induction g with
    | single h => exact h.1
    | tail _ h ih => exact ih.trans h.1
  induction path with
  | single h => exact (pb (h.2 ▸ pa)).elim
  | @tail c b g h ih =>
    by_cases pc : P (read s x t c false)
    · exact ⟨c, lt g, h.1, pc, fun k => pb (h.2 ▸ k)⟩
    obtain ⟨u, hu, uc, q⟩ := ih pc
    exact ⟨u, hu, uc.trans h.1, q⟩

lemma wrap (j : Bool) :
    matchPrev (read s x t t) j (read s x t (t+1) false) := by
  have h1 : (↑(t+1) : Ang) + 2 = ↑t + 3 := by
    rw [AddCircle.coe_add, coe_one, add_assoc]
    norm_num
  have h2 : (↑(t+1) : Ang) + 5 = ↑t + ((0 : ℕ) : Ang) := by
    rw [Nat.cast_zero, AddCircle.coe_add, coe_one, add_assoc, ← six_eq_zero]
    norm_num
  cases j
  · exact iff_of_eq (congrArg (fun u => color 5 ∈ s.letter x u false) h2)
  · exact iff_of_eq (congrArg (fun u => color 1 ∈ s.letter (x + ray t) u false) h1)

lemma mask_wrap {j k : J} (h : k.toNat = j.toNat + 1) :
    (read s x t (t+1) false).mask j ↔ (read s x t t false).mask k := by
  have e : (↑(t+1) : Ang) + j.toNat = ↑t + k.toNat := by
    rw [AddCircle.coe_add, coe_one, h, Nat.cast_add, Nat.cast_one, add_assoc,
      add_comm 1]
  simp only [read, e]

lemma path (st : start (read s x t t))
    (jump : ∀ a, t < a → a < t+1 →
      Word.transition (read s x t a false) (read s x t a true)) :
    Path t (read s x t) where
  exit := read_exit s x t
  initial := st.2.1
  stop k := st.2.2 ((mask_wrap s x t (j := 2) (k := 3) rfl).mp k.1)
  endpoint :=
    ⟨(mask_wrap s x t (j := 1) (k := 2) rfl).mpr st.1.1,
     (mask_wrap s x t (j := 4) (k := 5) rfl).mpr st.1.2⟩
  wrap := wrap s x t
  transition := jump _

lemma model_jump [H.Good] [H.HasParity] (p : Plan) (j : J) :
    jump (model s p) p.home j = read s p.base (p.α 0) (p.α j) := by
  have slot (k : J) :
      (p.angle p.home (Fan.dir k j) : Ang) = ↑(p.α j) + k.toNat := by
    have h : (Fan.dir k j).j = j ∧ (Fan.dir k j).k = k := by
      revert k j; decide
    rw [Plan.angle, AddCircle.coe_add, coe_natCast, h.1, h.2]
    rfl
  funext t
  have hx : p.point p.home X = p.base := MeshFacts.point_root _
  simp only [jump, read, model_A, point_y, hx, slot]

end OAI.Geometry.PlaneColoring.PaletteCrossing
