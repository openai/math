module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Send

/-!
# Selecting rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {A B C : ℕ → Type} {c d e : Coords σ}
variable {u v z : ℝ}

abbrev Mask (c : Coords σ) := ∀ n, Set (c n)

namespace Mask

def coords (s : Mask c) : Coords σ where
  val n := s n
  fits := Index.fits_of_le c (.of_forall fun _ ↦ Fintype.card_subtype_le _)

/-- Submatrix of given rows. -/
def take (s : Mask c) (M : Mx A c) : Mx A s.coords :=
  fun n ↦ .of fun i j ↦ M n i.val j

/-- Matrix restricted to given rows (other rows zeroed). -/
def keep (s : Mask c) (M : Mx A c) : Mx A c :=
  fun n ↦ .of fun i j ↦ if i ∈ s n then M n i j else 0

lemma subrow (s : Mask c) (M : Mx A c) : Subrow σ (s.take M) M :=
  .of_forall fun _ i ↦ Or.inr ⟨i.val,rfl⟩

lemma subrow_of_le {s t : Mask c} (h : s ≤ t) (M : Mx A c) :
    Subrow σ (s.take M) (t.take M) :=
  .of_forall fun n i ↦ Or.inr ⟨⟨i.val,h n i.prop⟩,rfl⟩

lemma keep_take (s : Mask c) (M : Mx A c) : Subrow σ (s.keep M) (s.take M) :=
  .of_forall fun n i ↦ by
    by_cases h : i ∈ s n
    · exact Or.inr ⟨⟨i,h⟩, funext fun _ ↦ _root_.ite_eq_left h⟩
    · exact Or.inl (funext fun _ ↦ _root_.ite_eq_right h)


lemma take_keep (s : Mask c) (M : Mx A c) : Subrow σ (s.take M) (s.keep M) :=
  .of_forall fun _ i ↦ Or.inr ⟨i.val,funext fun _ ↦ (_root_.ite_eq_left i.prop).symm⟩

end Mask

variable {M : Mx A c}

lemma Allowed.take (h : Allowed σ F u M) (s : Mask c) :
    Allowed σ F u (s.take M) :=
  h.subrow (s.subrow M)

lemma Moderate.take (h : Moderate σ F M) (s : Mask c) :
    Moderate σ F (s.take M) :=
  h.subrow (s.subrow M)

lemma Moderate.keep (h : Moderate σ F M) (s : Mask c) :
    Moderate σ F (s.keep M) :=
  (h.take s).subrow (s.keep_take M)

lemma Surj.take [∀ n, Fintype (A n)] (h : Surj σ M) (s : Mask c) :
    Surj σ (s.take M) := by
  filter_upwards [h] with n hn y
  obtain ⟨x,hx⟩ := hn (fun i ↦ if hi : i ∈ s n then y ⟨i,hi⟩ else 0)
  exact ⟨x,funext fun i ↦ (congrFun hx i.val).trans (_root_.dite_eq_left i.prop)⟩


namespace Mask

lemma card_coords (s : Mask c) (n) : s.coords.card n = (s n).ncard :=
  (Nat.card_eq_fintype_card (α := s.coords n)).symm.trans (Nat.card_coe_set_eq (s n))

lemma cap_sup (F : Level) {s t : Mask c} (h : Disjoint s t) :
    cap F (s ⊔ t).coords = cap F s.coords + cap F t.coords := by
  unfold cap
  rw [← add_mul]; congr 1
  apply Coords.volume_eq
  refine (s.coords.tendsto.add t.coords.tendsto).congr' ?_
  refine .of_forall fun n ↦ ?_
  dsimp only
  rw [card_coords,card_coords,card_coords,Pi.sup_apply, show s n ⊔ t n = s n ∪ t n from rfl,
    Set.ncard_union_eq (Pi.disjoint_iff.mp h n),Nat.cast_add,mul_add,add_div]

end Mask

namespace World

variable (w : World σ F)

/-- Mask test. -/
def probe (u : ℝ) (J : Mat c c) (s : Mask c) : FreqBox → Finset F.G → w.Cond c u :=
  w.send u (s.take J)

variable [w.Good] (hu : 0 ≤ u) {J : Mat c c} (hj : Moderate σ F J)
include hu hj

lemma probe_keep (s : Mask c) (R p) :
    w.probe u J s R p = w.send u (s.keep J) R p :=
  le_antisymm (w.send_subrow hu (hj.keep s) (s.take_keep _) ..)
    (w.send_subrow hu (hj.take s) (s.keep_take _) ..)


lemma probe_mono {s t : Mask c} (hst : s ≤ t) {R S : FreqBox} (h : R ≤ S)
    {p q} (hp : p ⊆ q) :
    w.probe u J s R p ≤ w.probe u J t S q :=
  (w.send_subrow hu (hj.take t) (Mask.subrow_of_le hst _) ..).trans
    (w.send_mono hu _ h hp)

lemma probe_bot (R p) : w.probe u J ⊥ R p = ⊥ := by
  have h : (⊥ : Mask c).keep J = 0 := by
    ext; simp [Mask.keep]
  rw [w.probe_keep hu hj,h,w.send_zero hu]

lemma probe_top (hi : Inj σ J) (R p) : w.probe u J ⊤ R p = w.parcel c u R p := by
  have h : (⊤ : Mask c).keep J = J := by
    ext; simp [Mask.keep]
  rw [w.probe_keep hu hj,h,w.send_inj hu hj hi]

lemma probe_sup (s t : Mask c) (R p) :
    w.probe u J (s ⊔ t) R p = w.probe u J s R p ⊔ w.probe u J t R p := by
  refine le_antisymm ?_ <| sup_le (w.probe_mono hu hj le_sup_left le_rfl le_rfl)
    (w.probe_mono hu hj le_sup_right le_rfl le_rfl)
  let v := t ⊓ sᶜ
  refine le_trans ?_ (sup_le_sup_left (w.probe_mono hu hj (show v ≤ t from inf_le_left) le_rfl le_rfl) _)

  have h : (s ⊔ t).keep J = s.keep J + v.keep J := by
    ext n i j
    by_cases hs : i ∈ s n
    · simp [Mask.keep, v, hs]
    · simp [Mask.keep, v, hs]
  rw [w.probe_keep hu hj,w.probe_keep hu hj,w.probe_keep hu hj,h]
  exact w.send_add_le hu (hj.keep _) (hj.keep _) ..

variable {R : FreqBox}
omit hu

lemma size_probe (hi : Inj σ J) (s : Mask c) (hR : R.μ ≤ u) (p) :
    size (w.probe u J s R p) = cap F s.coords * (R.μ / F.degree * p.card) :=
  w.size_send (hj.take _) (hi.surj.take _) hR _

lemma disjoint_probe (hi : Inj σ J) {s t : Mask c} (hd : Disjoint s t) (hR : R.μ ≤ u) (p) :
    Disjoint (w.probe u J s R p) (w.probe u J t R p) := by
  rw [disjoint_iff, ← size_eq_zero]
  have hu := R.μ_pos.le.trans hR
  have h := size_inf_add_size_sup (w.probe u J s R p) (w.probe u J t R p)
  rw [← w.probe_sup hu hj, w.size_probe hj hi _ hR, w.size_probe hj hi _ hR,
    w.size_probe hj hi _ hR,Mask.cap_sup F hd,add_mul] at h
  exact (add_eq_right.mp h)


end World

/-! ## Concatenated rows -/

section
variable {ι : Type} [Fintype ι] (d : ι → Coords σ)
open scoped Topology

lemma bank_tends :
    Tendsto (fun n ↦ (σ.k n : ℝ) * Fintype.card (Σ i, d i n) / σ.s n)
      σ.f (𝓝 (∑ i, (d i).volume)) := by
  refine (tendsto_finsetSum _ (fun i _ ↦ (d i).tendsto)).congr' ?_
  exact .of_forall fun n ↦ by
    simp [Fintype.card_sigma,Finset.mul_sum, Finset.sum_div,Index.card]

def bank : Coords σ where
  val n := Σ i, d i n
  fits := Index.fits_of_tendsto (bank_tends d)

lemma cap_bank (F : Level) :
    cap F (bank d) = ∑ i, cap F (d i) := by
  simp only [cap,(bank d).volume_eq (bank_tends d),Finset.sum_mul]

variable {d}

def stack (M : ∀ i, Mat c (d i)) : Mat c (bank d) :=
  fun n ↦ .of fun i j ↦ M i.1 n i.2 j

namespace World
variable (w : World σ F) [w.Good]

lemma size_joint_send (M : ∀ i, Mat c (d i)) (h : ∀ i, Moderate σ F (M i))
    (hs : Surj σ (stack M)) {R : FreqBox} (hR : R.μ ≤ u) (p) :
    size (⨆ i, w.send u (M i) R p) = ∑ i, cap F (d i) * (R.μ / F.degree * p.card) := by

  have hu := R.μ_pos.le.trans hR
  obtain ⟨hm,hc⟩ := w.send_cover hu Finset.univ M (fun i _ ↦ h i) (M := stack M)
    (.of_forall fun _ i ↦ Or.inr ⟨i.1,Finset.mem_univ _,i.2,rfl⟩) R p
  have he : w.send u (stack M) R p = ⨆ i, w.send u (M i) R p := by
    refine le_antisymm (hc.trans (iSup₂_le fun i _ ↦ le_iSup_of_le i le_rfl)) (iSup_le fun i ↦ ?_)
    exact w.send_subrow hu hm (.of_forall fun _ j ↦ Or.inr ⟨⟨i,j⟩,rfl⟩) R p
  rw [← he,w.size_send hm hs hR,cap_bank, Finset.sum_mul]

end World
end

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
