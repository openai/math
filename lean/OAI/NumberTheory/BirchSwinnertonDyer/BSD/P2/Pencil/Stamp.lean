module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Bound

/-!
# Stamping a label

Stickers distinguishing conjugates of points. Degree estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {F : Level}

open Primary Finset

section
variable (P) (x : P.Point)

def stamp : Sticker :=
  insert (P.x0 x) (insert (P.y0 x) (univ.image (P.g0 x)))

lemma stamp_card : (P.stamp x).card ≤ P.deg + 2 :=
  (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)) _)

lemma stamped : P.Based x F ↔ ∀ z ∈ P.stamp x, z ∈ F.toIntermediateField := by
  simp [stamp]
  exact ⟨fun h ↦ ⟨h.x0,h.y0,h.g0⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩

lemma based_stamp (F) : P.Based x ((P.stamp x).hull F) :=
  (P.stamped x).mpr (fun _ ↦ (P.stamp x).hull_mem F)

def inkCost := 1 + P.lLoss + (1 + (univ.sup P.start : ℕ) : ℝ) * P.deg

lemma inkCost_pos : 0 < P.inkCost := by unfold inkCost; have := P.lLoss_nonneg; positivity


lemma stamp_height {z} (hz : z ∈ P.stamp x) :
    hgt z ≤ P.inkCost * (1 + P.ht x) := by
  have h := P.ht_nonneg' x
  have d := P.lLoss_nonneg
  let s := 1 + (univ.sup P.start : ℕ)
  suffices hgt z ≤ P.lLoss + (s : ℝ) * (P.deg * P.ht x) by
    refine this.trans ?_
    rw [inkCost]
    push_cast [s]
    linarith [mul_nonneg d h,show (0:ℝ) ≤ (univ.sup P.start : ℕ) * (P.deg:ℝ) by positivity]
  simp only [stamp,mem_insert,mem_image] at hz
  rcases hz with rfl|rfl|⟨g,_,rfl⟩
  · rw [← P.deg_mul_ht]
    exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ s by simp [s])).trans
      (le_add_of_nonneg_left d)
  · have : hgt (P.y0 x) = 0 := by rcases P.y0_cases x with h|⟨_,h⟩ <;> simp [h]
    rw [this]
    positivity
  · refine (P.g0_hgt x g).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : P.start g ≤ s := (le_sup (f := P.start) (mem_univ g)).trans (Nat.le_add_left ..)
    exact_mod_cast this

end


variable {g g' : GQ} {x y y' : P.Point}

lemma Moves.stamp (m : P.Moves g x y) (n : P.Moves g' x y) :
    ∀ z ∈ P.stamp x, g z = g' z := by
  simp [Pencil.stamp, ← m.x0, ← n.x0, ← m.y0, ← n.y0, ← m.g0, ← n.g0]

lemma Moves.of_stamp (m : P.Moves g x y) (n : P.Moves g' x y') (h : P.IsFull)
    (he : ∀ z ∈ P.stamp x, g z = g' z) : y = y' := by
  apply h.point_ext
  · rw [m.x0,n.x0]; exact he _ (by simp [Pencil.stamp])
  · rw [m.y0,n.y0]; exact he _ (by simp [Pencil.stamp])
  · intro i
    rw [m.g0,n.g0]; exact he _ (by simp [Pencil.stamp])

lemma Moves.fix_stamp (m : P.Moves g x x) : ∀ z ∈ P.stamp x, g z = z :=
  m.stamp (Moves.refl x)

/-- If over the level F, the orbit lies in T, then the (non-normal)
sticker degree is at most level degree times size of T. -/
lemma degree_stamp (T : Finset P.Point)
    (ht : ∀ g : GQ, F.res g = 1 → ∃ y ∈ T, P.Moves g x y) :
    (P.stamp x).degree ≤ F.degree * T.card := by
  choose b hb using F.surjective_res
  have ex (g : GQ) : ∃ y : T, P.Moves ((b (F.res g))⁻¹ * g) x y := by
    obtain ⟨y,hy,m⟩ := ht ((b (F.res g))⁻¹ * g) (by simp [hb])
    exact ⟨⟨y,hy⟩,m⟩
  choose y m using ex
  rw [← F.card_G, show T.card = Nat.card T by simp, ← Nat.card_prod]
  apply Sticker.degree_code _ (fun g ↦ (F.res g,y g))
  intro g h he z hz
  simp only [Prod.mk.injEq] at he
  have n := m g
  rw [he.1,he.2] at n
  exact (b (F.res h))⁻¹.injective (n.stamp (m h) z hz)

lemma Based.degree (h : P.Based x F) : (P.stamp x).degree ≤ F.degree := by
  rw [← F.card_G]
  apply Sticker.degree_code _ F.res
  intro g k e z hz
  exact (F.coe_res g ⟨z, (P.stamped x).mp h z hz⟩).symm.trans (by rw [e,F.coe_res])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
