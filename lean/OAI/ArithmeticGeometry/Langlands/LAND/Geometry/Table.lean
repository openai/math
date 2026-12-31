module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Board
public import OAI.ArithmeticGeometry.Langlands.LAND.Slot

/-!
# Book a board to answer Slot requests
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Slot
open scoped Classical

variable {n m k : ℕ}

def block (h : k ≤ m) : Fin (m-k) ⊕ Fin k ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h))

def stamp (h : k ≤ m) (g : Lock n (Fin k)) : Lock n (Fin m) :=
  doubleGate (weave (block h)) (.refl _) g

def book (m : ℕ) (G : Gates (4^n)) : Finset (Lock n (Fin m)) :=
  Finset.univ.biUnion fun k : Fin (m+1) =>
    (G k).image (stamp (n := n) (Nat.le_of_lt_succ k.isLt))

theorem in_book {G : Gates (4^n)} (h : k ≤ m) {g} (hg : g ∈ G k) :
    stamp h g ∈ book m G := by
  apply Finset.mem_biUnion.mpr
  exact ⟨⟨k,by omega⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩

theorem book_size (G : Gates (4^n)) {b : ℕ} (h : ∀ k, (G k).card ≤ b) :
    (book m G).card ≤ (m+1)*b := by
  unfold book
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ b ?_) (by simp)
  exact fun k _ => Finset.card_image_le.trans (h k)


variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {E : Type} [NormedAddCommGroup E]

@[simp] def hue (Y : Finset E) : Option Y → E
  | none => 0
  | some y => y

abbrev Table (n m : ℕ) (Y : Finset E) (δ : ℝ) (G : Gates (4^n)) :=
  Board S n (Fin m) (hue Y) δ (book m G)

variable {S} {Y : Finset E} {δ : ℝ} {G : Gates (4^n)}
variable (B : Table S n m Y δ G)

def Served (y : E) (x : S (B.row.reps (Word n (Fin k)))) : Prop :=
  ∀ (h : k ≤ m) (hy : y ∈ Y),
    B.plays (tag (block h) none (some ⟨y,hy⟩)) (pad S (weave (block h)) x) ∧
    ∀ g ∈ G k, dist x (S.gate g x) ≤ δ

structure Tray where
  base : S B.row
  x (k : ℕ) (y : E) : S (B.row.reps (Word n (Fin k)))
  center : B.plays (fun _ => none) (S.rep _ base)
  served {k y} : Served B y (x k y)

variable {B}

def Tray.cloud (T : Tray B) : Cloud S E (4^n) := ⟨B.row,T.base,T.x⟩

theorem Tray.play (T : Tray B) {y : E} (h : k ≤ m) (hy : y ∈ Y)
    {I : Type} [Finite I] (d : I ⊕ Fin k ≃ Fin m) :
    B.plays (tag d none (some ⟨y,hy⟩)) (pad S (weave d) (T.x k y)) := by
  obtain ⟨p⟩ := layout_eqSize (block h) d
  rw [← route_pad (block h) d p, ← route_tag (block h) d p]
  exact B.stable (T.served h hy).1 _

variable (B) [RepDescent.{0}]

private theorem serve (k : ℕ) (y : E) :
    ∃ x, Served (k := k) B y x := by
  by_cases e : k ≤ m ∧ y ∈ Y
  · obtain ⟨h,hy⟩ := e
    let d := block h
    let f := tag d none (some (⟨y,hy⟩ : Y))
    obtain ⟨z,hz,h0,hg⟩ := B.available f
    have blank (g) : S.gate (doubleGate (weave d) g (.refl _)) z = z := by
      apply h0 _ (local_double _ _ _ (lock_id _))
      apply whole
      simp [f]
    obtain ⟨x,rfl⟩ := unpad S _ z blank
    refine ⟨x,fun _ _ => ⟨hz, fun g hmem => ?_⟩⟩
    rw [← dist_pad S (weave d), ← gate_pad S _ (.refl _)]
    apply hg _ (in_book h hmem) y
    apply local_double _ _ (lock_id _)
    apply whole
    simp [f,d]
  · exact ⟨0, fun h hy => (e ⟨h,hy⟩).elim⟩


theorem getTray : Nonempty (Tray B) := by
  choose x hx using serve B
  obtain ⟨z,hz,h0,_⟩ := B.available fun _ => none
  obtain ⟨base,rfl⟩ := unrep S z (fun g => h0 g (whole _ (fun _ => rfl) _))
  exact ⟨⟨base,x,hz,hx _ _⟩⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
