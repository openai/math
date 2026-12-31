module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Around
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Fresh

/-!
# Horizontal conversion at a viewing mark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [Turn S]
variable {x y : ℕ} {m : P} {d e : Twist P S}
variable {i j k : ℕ} {r : Pair}

/-- Delete one seam. -/
def erase (x y : ℕ) (d : Twist P S) : Twist P S := d - seam x y (d.read x y)

theorem erase_fst : (erase x y d).1 = d.1 := by simp [erase]

theorem erase_snd_out (hr : r ∉ Pair.within {x,y}) :
    (erase x y d).2 r = d.2 r := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hn : (⟨x,y,h⟩ : Pair) ≠ r := by rintro rfl; simp at hr
    simp [erase, seam_of_lt h, hn]
  · simp [erase]
  · have hn : (⟨y,x,h⟩ : Pair) ≠ r := by rintro rfl; simp at hr
    simp [erase, seam_of_gt h, hn]

theorem erase_comm : erase x y d = erase y x d := by
  rw [erase, erase, ← d.turn_read, seam_turn]

theorem erase_pair (r : Pair) : (erase r.i r.j d).2 r = 0 := by
  simp [erase, seam_pair, Twist.read_pair]

theorem erase_snd_in (hr : r ∈ Pair.within {x,y}) : (erase x y d).2 r = 0 := by
  rcases within_or hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact erase_pair _
  rw [erase_comm, erase_pair]

theorem read_zero_of (h : ∀ r ∈ Pair.within {x,y}, d.2 r = 0) : d.read x y = 0 := by
  rcases lt_trichotomy x y with e | rfl | e
  · rw [Twist.read_of_lt _ e, h _ (by simp)]
  · simp
  · rw [Twist.read_of_gt _ e, h _ (by simp), map_zero]

namespace Space

variable (s : Space P S)

/-- Effective upper. -/
def ceiling (q : S) : S :=
  Classical.epsilon fun a ↦ s.Effective a ∧ q ≤ a

variable [Lattice P]

/-- Vertical cost for a signed seam. -/
def fare (t : Request P S) (m : P) (q : S) : P :=
  s.bite t m (s.ceiling q) - s.bite t m (s.ceiling q - q)

def rotate (x y : ℕ) (t : Request P S) (m : P) (d : Twist P S) : Twist P S :=
  s.slim x m (erase x y d + mark y (s.fare t m (d.read x y)))

variable {s} {t : Request P S}

theorem rotate_slim : s.slim x m (s.rotate x y t m d) = s.rotate x y t m d :=
  slim_idem

theorem rotate_free (h : d.read x y = 0) : s.rotate x y t m d = s.slim x m d := by
  simp [rotate, erase, h, fare]

theorem rotate_snd : (s.rotate x y t m d).2 = (erase x y d).2 := by
  simp [rotate, slim]

theorem rotate_out (hr : r ∉ Pair.within {x,y}) : (s.rotate x y t m d).2 r = d.2 r := by
  rw [rotate_snd, erase_snd_out hr]

theorem rotate_in (hr : r ∈ Pair.within {x,y}) : (s.rotate x y t m d).2 r = 0 := by
  rw [rotate_snd, erase_snd_in hr]

theorem rotate_pole (hi : i ≠ x) :
    (s.rotate x y t m d).1 i =
      d.1 i + Finsupp.single y (s.fare t m (d.read x y)) i := by
  simp [rotate, slim, erase_fst, Ne.symm hi]

theorem rotate_cut (hi : x ≠ i) (p : P) :
    s.rotate x y t m (d - mark i p) = s.rotate x y t m d - mark i p := by
  rw [rotate, rotate, ← slim_cut hi]
  simp only [erase, Twist.read_sub, Twist.read_mark, sub_zero]
  congr 1
  rw [sub_right_comm, sub_add_eq_add_sub]

theorem rotate_around : Around {x,y} (s.rotate x y t m d) d := by
  refine ⟨fun i hi ↦ ?_, fun _ hr ↦ rotate_out hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
  rw [rotate_pole hi.1, Finsupp.single_eq_of_ne hi.2, add_zero]

theorem hop_around (h : Hop x y i j k) (ha : Around {i,j} d e) :
    Around {i,k} (s.rotate x y t m d) (s.rotate x y t m e) := by
  have he (r : Pair) (hr : r ∉ Pair.within {i,k}) :
      (erase x y d).2 r = (erase x y e).2 r := by
    by_cases hin : r ∈ Pair.within {x,y}
    · rw [erase_snd_in hin, erase_snd_in hin]
    rw [erase_snd_out hin, erase_snd_out hin]
    cases h
    · exact ha.seam r hr
    · rw [Set.pair_comm] at hin
      exact ha.seam r hin
  refine ⟨fun z hz ↦ ?_, fun r hr ↦ by rw [rotate_snd, rotate_snd, he r hr]⟩
  by_cases hzx : z = x
  · rw [hzx]
    apply slim_fst_eq
    intro r hr
    simpa using he r (fun h' ↦ h.notMem (within_at h' hr))
  rw [rotate_pole hzx, rotate_pole hzx]
  have hn := h.notMem
  cases h
  · rw [ha.pole z hz, ha.read hn]
  · simp at hz
    rw [ha.pole z (by simp [hz,hzx])]
    simp [Ne.symm hz]

def Tested (s : Space P S) (x y : ℕ) (t : Request P S) (d : Twist P S) : Prop :=
  s.ceiling (d.read x y) ∈ t.tests ∧ s.ceiling (d.read x y) - d.read x y ∈ t.tests

omit [Lattice P] in
theorem fresh_tested {I : ℕ → Type} (hI : ∀ n, Finite (I n))
    (s : Space P S) (x y : ℕ) (d : Plan P S I) :
    ∀ᶠ r in fresh P S, ∀ n i, s.Tested x y (r n) (d n i) := by
  filter_upwards [fresh_tests P hI (fun n i ↦ s.ceiling ((d n i).read x y)),
    fresh_tests P hI (fun n i ↦ s.ceiling ((d n i).read x y) - (d n i).read x y)]
    with r h h' n i
  exact ⟨h n i, h' n i⟩

namespace OK

variable (ok : s.OK)
include ok

theorem read_null (hd : s.Null d) : d.read x y ∈ s.null := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Twist.read_of_lt _ h]; exact hd _
  · rw [Twist.read_self]; exact s.null.zero_mem
  · rw [Twist.read_of_gt _ h]; exact ok.turn_mem (hd _)

theorem ceiling_spec [IsOrderedAddMonoid S] {q : S} (hq : q ∈ s.null) :
    s.Effective (s.ceiling q) ∧ s.Effective (s.ceiling q - q) := by
  have h : s.Effective (s.ceiling q) ∧ q ≤ s.ceiling q := by
    obtain ⟨a,ha,p,l⟩ := ok.upper hq
    exact Classical.epsilon_spec (p := fun a ↦ s.Effective a ∧ q ≤ a) ⟨a,⟨p,ha⟩,l⟩
  exact ⟨h.1,sub_nonneg.mpr h.2,s.null.sub_mem h.1.2 hq⟩

theorem rotate_agree [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (hd : s.Null d) (ht : s.Tested x y t d) (hm : s.Ready t m)
    (hi : x ≠ i) {p : P} (hp : 0 ≤ p) (hp' : p ∈ t.avoid) :
    Agree i p (s.rotate x y t m d) d := by
  rw [Agree, rotate_pole hi.symm, add_sub_cancel_left]
  by_cases h : i = y
  · rw [h, Finsupp.single_eq_same, fare]
    have hu := ok.ceiling_spec (ok.read_null (x := x) (y := y) hd)
    have h₁ := (hm.avoids ht.1 hu.1 hp').symm
    have h₂ := (hm.avoids ht.2 hu.2 hp').symm
    rw [abs_of_nonneg hp] at h₁ h₂
    rw [sub_eq_add_neg]
    exact Off.abs_add (by rwa [abs_of_nonneg h₁.left]) (by rwa [abs_neg, abs_of_nonneg h₂.left])
  rw [Finsupp.single_eq_of_ne h, abs_zero]
  exact Off.zero hp

end OK
end Space

namespace Model.OK

variable [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {s : Space P S} {E : Point} {M : Model s E}
variable (ok : M.OK)
include ok

theorem rotate_bridge (h : x ≠ y) {t : Request P S}
    (hd : s.Null d) (ht : s.Tested x y t d) (hm : s.Ready t m) :
    M.Bridge x y m d (s.rotate x y t m d) (t.ε + t.ε) := by
  let q := d.read x y
  let u := s.ceiling q
  let l := u - q
  have hu : s.Effective u ∧ s.Effective l :=
    ok.space.ceiling_spec (ok.space.read_null hd)
  let e := d + seam x y l - mark y (s.bite t m l)
  have b₁ : M.Bridge x y m d e t.ε := by
    rw [← add_sub_cancel_right d (seam x y l)]
    exact ok.bridge_jaw (d := d + seam x y l) (q := l)
      h hm.nonneg t.pos.le hu.2 (hm.jaw ht.2 hu.2)
  have b₂ := (ok.bridge_jaw (d := e + mark y (s.bite t m u))
    h hm.nonneg t.pos.le hu.1 (hm.jaw ht.1 hu.1)).symm
  rw [add_sub_cancel_right] at b₂
  have he : e + mark y (s.bite t m u) - seam x y u =
      erase x y d + mark y (s.fare t m q) := by
    dsimp only [e, l, u, q, erase, Space.fare]
    rw [map_sub, map_sub]
    abel
  rw [he] at b₂
  exact b₁.trans (b₂.right Space.slim_par)

end Model.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
