module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Faces
import Mathlib.Tactic.Linarith

/-!
Arithmetic of a pair of pit axes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

structure Chair where
  i : ℕ
  j : ℕ
  ne : i ≠ j

def Chair.list (e : Chair) : Finset ℕ := {e.i,e.j}
theorem Chair.hi (e : Chair) : e.i ∈ e.list := by simp [list]
theorem Chair.hj (e : Chair) : e.j ∈ e.list := by simp [list]
theorem Chair.cases {e : Chair} {k} (h : k ∈ e.list) : k = e.i ∨ k = e.j := by
  simpa [list] using h

variable {P : Type*} [AddCommGroup P] {e : Chair} {B C D S T : Box P} {k : ℕ}

theorem put_comm {i j} (ne : i ≠ j) (B : Box P) (p q) :
    put (put B i p) j q = put (put B j q) i p := by
  ext k
  rcases eq_or_ne i k with rfl|ik
  · rw [put_away ne.symm,put_at,put_at]
  rw [put_away ik]
  rcases eq_or_ne j k with rfl|jk
  · rw [put_at,put_at]
  rw [put_away jk,put_away jk,put_away ik]

def Out (e : Chair) (B C : Box P) := ∀ k, k ∉ e.list → B k = C k

theorem Out.refl : Out e B B := fun _ _ => rfl
theorem Out.symm (h : Out e B C) : Out e C B := fun _ k => (h _ k).symm
theorem Out.trans (h : Out e B C) (g : Out e C D) : Out e B D :=
  fun _ k => (h _ k).trans (g _ k)

theorem out_put (hk : k ∈ e.list) {p} : Out e (put B k p) B :=
  fun _ h => put_away (by rintro rfl; exact h hk)

def Chair.pack (e : Chair) (B : Box P) (p q : P) := put (put B e.i p) e.j q

theorem pack_i (e : Chair) (B : Box P) (p q) : e.pack B p q e.i = p := by
  rw [Chair.pack, put_away e.ne.symm, put_at]

theorem pack_j (e : Chair) (B : Box P) (p q) : e.pack B p q e.j = q := put_at ..

theorem out_pack {p q} : Out e (e.pack B p q) B := (out_put e.hj).trans (out_put e.hi)

theorem pack_puti (e : Chair) (B : Box P) (p q x) :
    put (e.pack B p q) e.i x = e.pack B x q := by
  rw [Chair.pack,put_comm e.ne.symm,put_put]; rfl

theorem pack_putj (e : Chair) (B : Box P) (p q x) :
    put (e.pack B p q) e.j x = e.pack B p x := put_put ..

theorem pack_repr (h : Out e B C) : e.pack B (C e.i) (C e.j) = C := by
  ext k
  by_cases hk : k ∈ e.list
  · rcases Chair.cases hk with rfl|rfl
    · rw [pack_i]
    · rw [pack_j]
  · exact (out_pack.trans h) k hk

variable [Fuel P] [Lattice P] [Banks P] {t : Weight}

theorem face_put {i j} (ne : i ≠ j) (B : Box P) (p s q) :
    put (face B i p s) j q = face (put B j q) i p s := by
  rw [face, face, put_comm ne, put_away ne.symm]

def Mild2 (t : Weight) (e : Chair) (D B : Box P) : Prop :=
  ∀ k ∈ e.list, Mild t k (D k) (B k)

def Beat2 (t : Weight) (e : Chair) (D B : Box P) : Prop :=
  ∀ k ∈ e.list, Beat t k (D k) (B k)

def Wide2 (t : Weight) (e : Chair) (D B : Box P) : Prop :=
  ∀ k ∈ e.list, Wide t k (D k) (B k)

def Low (t : Weight) (e : Chair) (D : Box P) : Prop :=
  ∀ k ∈ e.list, 0 ≤ debt t k (D k)

theorem Beat2.mild (h : Beat2 t e D B) : Mild2 t e D B := fun k hk => (h k hk).mild
theorem Beat2.wide (h : Beat2 t e D B) : Wide2 t e D B := fun k hk => (h k hk).wide

theorem Beat2.pack {p q} (a : Beat t e.i (D e.i) p) (b : Beat t e.j (D e.j) q) :
    Beat2 t e D (e.pack B p q) := by
  intro k hk; rcases Chair.cases hk with rfl|rfl
  · rwa [pack_i]
  · rwa [pack_j]

variable [IsOrderedAddMonoid P]

theorem get_mild2 (t : Weight) (e : Chair) (B : Box P) : ∃ D, Mild2 t e D B := by
  obtain ⟨p,a⟩ := get_mild t e.i (B e.i)
  obtain ⟨q,b⟩ := get_mild t e.j (B e.j)
  refine ⟨e.pack B p q, ?_⟩
  intro k hk; rcases Chair.cases hk with rfl|rfl
  · rwa [pack_i]
  · rwa [pack_j]

theorem Mild2.heart (h : Mild2 t e D B) : ∃ T, Beat2 t e D T ∧ Out e T B ∧ B ≤ T := by
  obtain ⟨p,a,l⟩ := (h _ e.hi).heart
  obtain ⟨q,b,r⟩ := (h _ e.hj).heart
  exact ⟨_,Beat2.pack a b,out_pack,le_put (le_put le_rfl l) r⟩

theorem Low.heart (h : Low t e D) (S) : ∃ T, Beat2 t e D T ∧ Out e T S := by
  obtain ⟨p,a⟩ := get_beat (h _ e.hi)
  obtain ⟨q,b⟩ := get_beat (h _ e.hj)
  exact ⟨_,Beat2.pack a b,out_pack⟩

variable [Flowing P]

theorem Mild2.lower (h : Mild2 t e D B) (le : C ≤ D) : Mild2 t e C B :=
  fun k hk => (h k hk).lower (le k)

theorem Mild2.low (h : Mild2 t e D B) : Low t e D :=
  fun k hk => (h k hk).nn

theorem Wide2.mono (h : Wide2 t e D B) (le : B ≤ C) : Wide2 t e D C :=
  fun k hk => (h k hk).mono (le k)

def turn (D B : Box P) (k s) := put D k (shiftOn (D k) (B k) s)

theorem Mild2.turn_low (h : Mild2 t e D B) (k s) : Low t e (turn D B k s) := by
  intro j hj
  unfold turn
  rcases eq_or_ne k j with rfl|ne
  · rw [put_at]; exact (h k hj).shift s
  rw [put_away ne]; exact h.low j hj

omit [Flowing P] in
theorem Mild2.turn_le (h : Mild2 t e D B) (hk : k ∈ e.list) (s) :
    D ≤ turn D B k s := le_put le_rfl (le_shiftOn (h k hk).le s)

/-- Negative rectangle volume at spectators S. -/
def area (t : Weight) (e : Chair) (D S : Box P) :=
  debt t e.i (D e.i) * debt t e.j (D e.j) * (t.atBox S).coeff e.list

theorem Beat2.w (h : Beat2 t e D B) (k) (hk : k ∈ e.list) :
    max ((t.atBox B).w k) 0 = debt t k (D k) := by
  have neg : (t.atBox B).w k = -debt t k (B k) := by
    rw [Weight.atBox_w,debt,neg_neg]
  rw [neg, (h k hk).balance, neg_neg, max_eq_left (h.mild.low k hk)]

theorem Beat2.vol (h : Beat2 t e D B) (out : Out e B S) :
    (t.atBox B).vol = area t e D S := by
  rw [Weight.vol_two _ e.ne, h.w _ e.hi, h.w _ e.hj, area, ← t.atBox_congr out]; rfl

private theorem area_put (h : Beat2 t e D T) (hk : k ∈ e.list) (x : P) :
    area t e (put D k x) T = debt t k x * (t.atBox T).coeff {k} := by
  unfold area Chair.list
  rcases Chair.cases hk with rfl|rfl
  · rw [put_at, put_away e.ne,
      Weight.coeff_split _ (show e.j ∉ ({e.i} : Finset ℕ) by simpa using e.ne.symm),
      h.w _ e.hj, Finset.pair_comm, mul_assoc]
  · rw [put_at, put_away e.ne.symm,
      Weight.coeff_split _ (show e.i ∉ ({e.j} : Finset ℕ) by simpa using e.ne),
      h.w _ e.hi, ← mul_assoc, mul_comm (debt _ e.i _)]

theorem Beat2.vol_turn (h : Beat2 t e D T) (m : Mild2 t e D B)
    (hk : k ∈ e.list) (s) :
    area t e (turn D B k s) T + (t.atBox (face T k (B k) s)).vol = (t.atBox T).vol := by
  have wk : (t.atBox T).w k = debt t k (D k) := by
    have q := (h k hk).balance
    rw [Weight.atBox_w]
    exact neg_inj.mp q
  have v : (t.atBox T).w k - mass (bank s (T k - B k)) = mass (bank s (B k - D k)) := by
    rw [wk, ← (h k hk).eq s, sub_eq_iff_eq_add, ← map_add, ← map_add]
    exact congrArg (fun x => mass (bank s x)) (by abel)
  rw [turn, area_put h hk, shiftOn_debt, face_cut, Weight.vol_cut, v,
    max_eq_left (money (bank_nn _ (sub_nonneg.mpr (m k hk).le))),
    Weight.vol_one _ k, h.w k hk]
  ring

theorem Wide2.turn (h : Wide2 t e D T) (m : Mild2 t e D B)
    (le : B ≤ T) (k s) : Wide2 t e (turn D B k s) T := by
  intro j hj
  unfold RR.turn
  rcases eq_or_ne k j with rfl|ne
  · rw [put_at]
    exact (h k hj).up (le_shiftOn (m k hj).le s) ((shiftOn_le (m k hj).le s).trans (le k))
  rw [put_away ne]; exact h j hj

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
