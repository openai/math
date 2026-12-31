module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir
-- use Choir.wt_sum
import all OAI.NumberTheory.Langlands.BlochKato.TP.Choir

/-!
# Yoked markers

A variation of Choir where each column can specify its own block
inclusion. The independence test can be carried out against a whole
family of columns at once, even reading different marker rows from
different columns.

`Bard` is a single column. To yoke several, we use an H-indexed family,
for which we simply use the type of functions. (`Yoke.Sound`, etc.,
for the conditions.) This file also shows compatibility with the
older style of choirs, and defines a mating relation: columns which
only differ by applying a given matrix on the coefficient space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

structure Bard (K d J : Type) where
  wide : ℕ
  first : Fin wide
  W : K → Matrix (Fin wide) (Fin wide) ℝ
  ins : Matrix J (Fin wide) ℝ
  test : Matrix (Fin wide) J ℝ
  mark : Fin wide → d

variable {K d J H : Type}

namespace Bard

variable (a : Bard K d J)

abbrev spot := a.mark a.first

def choir : Choir K d J where
  B := Unit
  wide _ := a.wide
  first _ := a.first
  copies _ := 1
  W _ := a.W
  ins _ := a.ins
  test _ := a.test
  mark _ _ := a.mark

open Matrix

variable [Fintype J]

/-- Columns differing only by applying a matrix. Allow changing first and test. -/
def Mates (M : Matrix J J ℝ) (a b : Bard K d J) : Prop :=
  ∃ first test, b = {a with ins := M * a.ins, first, test}

variable [Group K]

structure Sound (χ : Chime K d) (U : K → Matrix J J ℝ) : Prop where
  ortho (g : K) : a.W g * (a.W g)ᵀ = 1
  W_one : a.W 1 = 1
  intertwine (g : K) : U g * a.ins = a.ins * a.W g
  hit : a.test * a.ins = 1
  gram (g : K) (i j) : (χ.gram g (a.mark i) (a.mark j)).re = a.W g i j

theorem Sound.choir {a : Bard K d J} {χ : Chime K d} {U : K → Matrix J J ℝ}
    (h : a.Sound χ U) : a.choir.Sound χ U where
  ortho _ := h.ortho
  W_one _ := h.W_one
  intertwine _ := h.intertwine
  hit _ := h.hit
  miss {i j} ne := (ne (by cases i; cases j; rfl)).elim
  gram g _ _ := h.gram g
  first_gram _ i j := by
    have ij : i = j := @Subsingleton.elim (Fin 1) _ i j
    rw [ite_eq_left ij]
    simpa [Bard.choir, h.W_one] using h.gram 1 a.first a.first

end Bard

namespace Yoke

variable [Group K] [Fintype J]

/-- Inspection by one coefficient test, hitting a whole family of columns,
with the rows used across those columns orthonormal. -/
structure Scan (y : H → Bard K d J) (χ : Chime K d) (T : Finset H)
    (r : Matrix Unit J ℝ) : Prop where
  hit (i) (hi : i ∈ T) :
    r * (y i).ins = Matrix.of fun _ j ↦ if j = (y i).first then 1 else 0
  miss (i) (hi : i ∉ T) : r * (y i).ins = 0
  one (i) (hi : i ∈ T) : (χ.gram 1 (y i).spot (y i).spot).re = 1
  zero (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ne : i ≠ j) :
    (χ.gram 1 (y i).spot (y j).spot).re = 0

structure Sound (y : H → Bard K d J) (χ : Chime K d) (U : K → Matrix J J ℝ) : Prop where
  sound (i) : (y i).Sound χ U
  inspect (i : H) : ∃ T r, i ∈ T ∧ Scan y χ T r

theorem Scan.gram {y : H → Bard K d J} {χ : Chime K d} {T : Finset H} {r}
    (h : Scan y χ T r) [DecidableEq T] (i j : T) :
    (χ.gram 1 (y i).spot (y j).spot).re = if i = j then 1 else 0 := by
  split_ifs with e
  · subst j
    exact h.one i i.property
  · exact h.zero i i.property j j.property fun eq ↦ e (Subtype.ext eq)

theorem Scan.wt {y : H → Bard K d J} {χ : Chime K d} {T : Finset H} {r}
    (h : Scan y χ T r) [Fintype d] [DecidableEq d] (x : T → ℝ) :
    χ.wt (∑ i : T, Pi.single (y i).spot (x i : ℂ)) = ∑ i, x i ^ 2 := by
  classical
  exact Choir.wt_sum (fun i : T ↦ (y i).spot) h.gram x

end Yoke

namespace Choir

variable (C : Choir K d J)

abbrev Cast := Σ b, Fin (C.copies b)

lemma card_cast : Fintype.card C.Cast = C.rank := by
  simp [Cast, rank, Fintype.card_sigma]

def yoke (i : C.Cast) : Bard K d J where
  wide := C.wide i.1
  first := C.first i.1
  W := C.W i.1
  ins := C.ins i.1
  test := C.test i.1
  mark := C.mark i.1 i.2

variable {C} [Group K] [Fintype J] {χ : Chime K d} {U : K → Matrix J J ℝ}

set_option backward.isDefEq.respectTransparency.types false in
theorem Sound.yoke (h : C.Sound χ U) : Yoke.Sound C.yoke χ U where
  sound i :=
    { ortho := h.ortho i.1
      W_one := h.W_one i.1
      intertwine := h.intertwine i.1
      hit := h.hit i.1
      gram := fun g ↦ h.gram g i.1 i.2 }
  inspect := by
    classical
    rintro ⟨b, j⟩
    let T : Finset C.Cast := Finset.univ.filter fun i ↦ b = i.1
    have mem (b' k) : (⟨b', k⟩ : C.Cast) ∈ T ↔ b = b' := by simp [T]
    let r : Matrix Unit J ℝ := Matrix.of fun _ ↦ C.test b (C.first b)
    refine ⟨T, r, (mem ..).2 rfl, ?_, ?_, ?_, ?_⟩
    · rintro ⟨b', k⟩ hk
      obtain rfl := (mem ..).1 hk
      ext u i
      change (C.test b * C.ins b) (C.first b) i =
        if i = C.first b then 1 else 0
      rw [h.hit, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    · rintro ⟨b', k⟩ hk
      ext u i
      change (C.test b * C.ins b') (C.first b) i = 0
      rw [h.miss (fun e ↦ hk ((mem ..).2 e))]
      rfl
    · rintro ⟨b', k⟩ _
      exact (h.first_gram b' k k).trans (ite_eq_left rfl)
    · rintro ⟨b', k⟩ hk ⟨b'', l⟩ hl ne
      obtain rfl := (mem ..).1 hk
      obtain rfl := (mem ..).1 hl
      exact (h.first_gram b k l).trans (ite_eq_right (fun e ↦ ne (by rw [e])))

end Choir

end OAI.NumberTheory.Langlands.BlochKato.TP
