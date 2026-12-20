module
public import OAI.NumberTheory.EllipticRank.FW.Board
public import OAI.NumberTheory.EllipticRank.Geo.Tuning

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW

open Geo Hue
namespace Board

variable (p : Stage)

/-- All colors complete except fog (empty). -/
def terminal : Board p where
  n i := if i = fog then 0 else p.full i
  le i := by split <;> simp
  hit := ⟨red,by decide,rfl⟩
  glyph _ := default
  blank _ _ := rfl
  grey := rfl
  compat := by
    intro i j hi hj ne; split_ifs at hi hj <;> grind

/-- Pending i, also fog as usual. Allows i=fog, giving terminal. -/
def one (i : Hue) (a : Glyph) : Board p where
  n j := if j = i ∨ j = fog then 0 else p.full j
  le j := by split <;> simp
  hit := by
    by_cases e : red = i
    · exact ⟨blue,by decide,by simp [← e]⟩
    · exact ⟨red,by decide,by simp [e]⟩
  glyph j := if j = i ∧ j ≠ fog then a else default
  blank j h := by
    split
    · next hj =>
      rw [ite_eq_left (Or.inl hj.1)] at h
      exact ((p.full_pos j).ne h).elim
    · rfl
  grey := by simp
  compat := by
    intro j k hj hk ne
    by_cases jf : j = fog
    · subst j; exact Compat.fog_left ne
    by_cases kf : k = fog
    · subst k; exact Compat.fog_right ne
    split_ifs at hj hk <;> grind

theorem one_push (i) (nf : i ≠ fog) (a) :
    (one p i a).push i (p.full i) = terminal p := by
  apply ext
  · intro j; by_cases h : j = i <;> simp [h,nf,one,terminal]
  · intro j hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    rw [push_glyph _ _ _ _ hj]
    simp [one,terminal,ne]

theorem third (i j : Hue) : ∃ k, k ≠ i ∧ k ≠ j ∧ k ≠ fog := by
  cases i <;> cases j <;>
    first | exact ⟨mark, by decide⟩ | exact ⟨blue, by decide⟩ | exact ⟨red, by decide⟩

/-- From terminal, reset two compatible colors to empty with their glyph labels. -/
def pair {i a j b} (ni : i ≠ fog) (nj : j ≠ fog) (h : Compat i a j b) : Board p where
  n k := if k = i ∨ k = j ∨ k = fog then 0 else p.full k
  le k := by split <;> simp
  hit := by
    obtain ⟨k,x,y,z⟩ := third i j
    exact ⟨k,z,by simp [x,y,z]⟩
  glyph k := if k = i then a else if k = j then b else default
  blank k e := by
    have := p.full_pos k
    split at e
    · omega
    · split_ifs <;> grind
  grey := by simp [Ne.symm ni,Ne.symm nj]
  compat := by
    intro k l hk hl ne
    by_cases kf : k = fog
    · subst k; exact Compat.fog_left ne
    by_cases lf : l = fog
    · subst l; exact Compat.fog_right ne
    have alt : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
      split_ifs at hk hl <;> grind
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [Ne.symm ne]
    · simpa [ne] using h.symm

theorem pair_push {i a j b} (ni : i ≠ fog) (nj : j ≠ fog) (h : Compat i a j b) :
    (pair p ni nj h).push i (p.full i) = one p j b ∧
    (pair p ni nj h).push j (p.full j) = one p i a := by
  constructor
  · apply ext
    · intro k
      by_cases e : k = i
      · simp [e,one,h.ne,ni]
      · simp [e,one,pair]
    · intro k hk
      have e : k ≠ i := by rintro rfl; simp at hk
      rw [push_glyph _ _ _ _ hk]
      by_cases f : k = j
      · subst k; simp [pair,e,one,nj]
      · simp [pair,e,f,one]
  · apply ext
    · intro k
      by_cases e : k = j
      · simp [e,one,Ne.symm h.ne,nj]
      · simp [e,one,pair]
    · intro k hk
      have e : k ≠ j := by rintro rfl; simp at hk
      rw [push_glyph _ _ _ _ hk]
      by_cases f : k = i
      · subst k; simp [pair,one,ni]
      · simp [pair,e,f,one]

theorem count_terminal : (terminal p).count = 48 := by
  simp [terminal,Shape.count,Stage.full,p.cast_w,p.cast_marker]
  field_simp [p.N_pos.ne']
  ring

theorem count_mark (s : Board p) (h : s.n mark = 0) : s.count = 1 := by
  simp [Shape.count,h]

theorem count_rb (s : Board p) (r : s.n red = 0) (b : s.n blue = 0)
    (m : s.n mark = p.marker) : s.count = 0 := by
  simp [Shape.count,r,b,m,p.cast_w,p.cast_marker,p.N_pos.ne']

end Board
end OAI.NumberTheory.EllipticRank.FW
