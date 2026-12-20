module
public import OAI.NumberTheory.EllipticRank.Geo.Shape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW

open Geo Hue

/-- Labels for incidence configuration. -/
abbrev Glyph := Fin 16 × Fin 16 × Fin 16

/-- Agreement count. -/
def Glyph.cross (a b : Glyph) : ℕ :=
  (if a.1 = b.1 then 1 else 0) +
  (if a.2.1 = b.2.1 then 1 else 0) +
  (if a.2.2 = b.2.2 then 1 else 0)

theorem Glyph.cross_comm (a b : Glyph) : a.cross b = b.cross a := by simp [cross,eq_comm]

theorem Glyph.cross_self (a : Glyph) : a.cross a = 3 := by simp [cross]

theorem Glyph.cross_away {a b : Glyph} (ne : a ≠ b) : a.cross b ≤ 2 := by
  rcases a with ⟨x,y,z⟩; rcases b with ⟨r,s,t⟩
  simp only [cross]; split_ifs <;> first | decide | grind

/-- Even agreement (in `{0,1,2,3}`). -/
def Glyph.Orthogonal (a b : Glyph) := a.cross b = 0 ∨ a.cross b = 2

theorem Glyph.Orthogonal.symm {a b : Glyph} : a.Orthogonal b → b.Orthogonal a := by
  unfold Orthogonal; rw [cross_comm]; exact id

/-- Which two labelled axes may occur together in a board.
Among non-fog distinct colors: blue next to its own glyph (red or mark);
red and mark together just for orthogonal glyphs. -/
def Compat : (i : Hue) → (a : Glyph) → (j : Hue) → (b : Glyph) → Prop
  | red, a, blue, b | blue, a, red, b | blue, a, mark, b | mark, a, blue, b => a = b
  | red, a, mark, b | mark, a, red, b => a.Orthogonal b
  | fog, _, j, _ => j ≠ fog
  | i, _, fog, _ => i ≠ fog
  | _, _, _, _ => False

theorem Compat.symm {i j a b} : Compat i a j b → Compat j b i a := by
  cases i <;> cases j <;> simp [Compat,eq_comm]
  all_goals exact Glyph.Orthogonal.symm

theorem Compat.ne {i j a b} : Compat i a j b → i ≠ j := by
  rintro h rfl; cases i <;> simp [Compat] at h

theorem Compat.fog_left {j a b} (ne : fog ≠ j) : Compat fog a j b := by cases j <;> exact Ne.symm ne

theorem Compat.fog_right {i a b} (ne : i ≠ fog) : Compat i a fog b := (fog_left (Ne.symm ne)).symm

/-- A shape (progress along each color, at least one non-fog full),
decorated by pairwise compatible glyphs on pending colors
(always default on fog). Completed colors forget their glyphs. -/
structure Board (p : Stage) extends Shape p where
  glyph : Hue → Glyph
  blank : ∀ i, n i = p.full i → glyph i = default
  grey : glyph fog = default
  compat : ∀ {i j}, n i < p.full i → n j < p.full j → i ≠ j →
    Compat i (glyph i) j (glyph j)

namespace Board
variable {p : Stage} (s : Board p)

theorem ext {s t : Board p} (e : ∀ i, s.n i = t.n i)
    (g : ∀ i, s.n i < p.full i → s.glyph i = t.glyph i) : s = t := by
  have e₁ : s.toShape = t.toShape := Shape.ext (funext e)
  have e₂ : s.glyph = t.glyph := by
    funext i
    rcases (s.le i).eq_or_lt with h|h
    · rw [s.blank i h,t.blank i ((e i).symm.trans h)]
    · exact g i h
  cases s; cases t; cases e₁; cases e₂; rfl

def grow (i : Hue) (k : ℕ) (j : Hue) :=
  if j = i then min (s.n i + k) (p.full i) else s.n j

theorem lower (i k j) : s.n j ≤ s.grow i k j := by
  by_cases h : j = i
  · simp [grow,h,s.le]
  · simp [grow,h]

theorem upper (i k j) : s.grow i k j ≤ p.full j := by
  by_cases h : j = i <;> simp [grow,h,s.le]

/-- Saturating. -/
def push (i : Hue) (k : ℕ) : Board p where
  n := s.grow i k
  le := s.upper i k
  hit := by
    obtain ⟨j,nj,e⟩ := s.hit
    exact ⟨j,nj,le_antisymm (s.upper ..) (e ▸ s.lower ..)⟩
  glyph j := if s.grow i k j < p.full j then s.glyph j else default
  blank j e := by simp [e]
  grey := by simp [s.grey]
  compat := by
    intro r t hr ht ne
    simpa only [ite_eq_left hr, ite_eq_left ht] using
      s.compat ((s.lower ..).trans_lt hr) ((s.lower ..).trans_lt ht) ne

theorem push_n (i k j) :
    (s.push i k).n j = if j = i then min (s.n i + k) (p.full i) else s.n j := rfl

@[simp] theorem push_on (i k) : (s.push i k).n i = min (s.n i + k) (p.full i) := by simp [push_n]

@[simp] theorem push_off (i k j) (ne : j ≠ i) : (s.push i k).n j = s.n j := ite_eq_right ne

theorem n_le_push (i k j) : s.n j ≤ (s.push i k).n j := s.lower i k j

theorem push_glyph (i k j) (h : (s.push i k).n j < p.full j) :
    (s.push i k).glyph j = s.glyph j := ite_eq_left h

theorem push_glyph_off (i k j) (ne : j ≠ i) :
    (s.push i k).glyph j = s.glyph j := by
  rcases ((s.push i k).le j).eq_or_lt with h|h
  · rw [(s.push i k).blank j h,s.blank j (by simpa [ne] using h)]
  · exact s.push_glyph i k j h

@[simp] theorem push_zero (i) : s.push i 0 = s := by
  refine ext (fun j => ?_) (s.push_glyph _ _)
  by_cases e : j = i <;> simp [e,s.le]

theorem push_self (i k) (h : s.n i = p.full i) : s.push i k = s := by
  refine ext (fun j => ?_) (s.push_glyph _ _)
  by_cases e : j = i <;> simp [e,h]

theorem push_add (i k l) : (s.push i k).push i l = s.push i (k+l) := by
  have e j : ((s.push i k).push i l).n j = (s.push i (k+l)).n j := by
    simp only [push_n]; split_ifs <;> omega
  apply ext e
  intro j h
  rw [push_glyph _ _ _ _ h, push_glyph _ _ _ _ ((n_le_push ..).trans_lt h),
    push_glyph _ _ _ _ (by rwa [← e])]

theorem push_comm (i k j l) : (s.push i k).push j l = (s.push j l).push i k := by
  by_cases ne : i = j
  · rw [ne,push_add,push_add,add_comm]
  have e r : ((s.push i k).push j l).n r = ((s.push j l).push i k).n r := by
    by_cases ei : r = i
    · simp [ei,ne]
    by_cases ej : r = j
    · simp [ej,Ne.symm ne]
    simp [ei,ej]
  apply ext e
  intro r h
  have g : ((s.push j l).push i k).n r < p.full r := by rwa [← e]
  rw [push_glyph _ _ _ _ h, push_glyph _ _ _ _ ((n_le_push ..).trans_lt h),
    push_glyph _ _ _ _ g, push_glyph _ _ _ _ ((n_le_push ..).trans_lt g)]

theorem push_move (i k) (h : s.n i + k ≤ p.full i) :
    s.Move (s.push i k).toShape i k where
  off j := s.push_off i k j
  on := by rw [push_on,min_eq_left h]

end Board
end OAI.NumberTheory.EllipticRank.FW
