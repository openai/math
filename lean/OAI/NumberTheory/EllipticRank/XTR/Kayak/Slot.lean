module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

namespace Core
open Finset
open scoped Classical

theorem extend {U : Type} [Finite U] (P : U → Prop) (f : U → U)
    (h : ∀ i j, P i → P j → f i = f j → i = j) :
    ∃ q : Equiv.Perm U, ∀ i, P i → q i = f i := by
  obtain ⟨q,e⟩ := Equiv.Perm.exists_extending_pair (fun x : Subtype P => x.val)
    (fun x => f x.val) Subtype.val_injective
    (fun x y m => Subtype.ext (h _ _ x.2 y.2 m))
  exact ⟨q,fun i m => e ⟨i,m⟩⟩

variable {n : ℕ}
local notation "U" => Fin n


theorem position (S : Finset U) :
    ∃ q : Equiv.Perm U, ∀ i, i ∈ S ↔ (q i).val < S.card := by
  let e := S.orderIsoOfFin rfl
  let f : Fin S.card ↪ U := Fin.castLEEmb (by simpa using S.card_le_univ)
  obtain ⟨q,h⟩ := Equiv.Perm.exists_extending_pair (fun i => (e i).val) f
    (Subtype.val_injective.comp e.injective) f.injective
  refine ⟨q, fun i => ⟨fun m => ?_, fun m => ?_⟩⟩
  · have b := h (e.symm ⟨i,m⟩)
    simp only [OrderIso.apply_symm_apply] at b
    rw [b]
    exact (e.symm ⟨i,m⟩).isLt
  · have b := h ⟨_,m⟩
    rw [← q.injective (show q (e ⟨_,m⟩).val = q i from b)]
    exact Subtype.property _

def slot (S : Finset U) : Equiv.Perm U := (position S).choose

/-- Complement fillers align whenever pS fits into T. -/
theorem relabel (S T : Finset U) (p : Equiv.Perm U)
    (h : S.map p.toEmbedding ⊆ T) :
    ∃ q : Equiv.Perm U, (∀ i ∈ S, q (p i) = i) ∧
      ∀ i, i ∉ T → q i ∉ S ∧ slot S (q i) = slot T i := by
  let g i := (slot S).symm (slot T i)
  have m : S.card ≤ T.card := by simpa using card_le_card h
  have spec R i : i ∈ R ↔ (slot (n := n) R i).val < R.card := (position R).choose_spec _
  have ok i (e : i ∉ T) : g i ∉ S := by
    rw [spec] at e ⊢
    unfold g
    rw [Equiv.apply_symm_apply]; omega
  let f i := if i ∈ T then p.symm i else g i
  obtain ⟨q,e⟩ := extend (fun i => i ∈ T → p.symm i ∈ S) f (by
    intro i j a b
    unfold f; split <;> split
    · exact fun r => p.symm.injective r
    · exact fun r => False.elim (ok j (by assumption) (r ▸ a (by assumption)))
    · exact fun r => False.elim (ok i (by assumption) (r.symm ▸ b (by assumption)))
    · exact fun r => (slot T).injective ((slot S).symm.injective r))
  · refine ⟨q,fun i mi => ?_, fun i u => ?_⟩
    · have inT : p i ∈ T := h (mem_map.mpr ⟨i,mi,rfl⟩)
      rw [e (p i) (by simp [mi])]
      simp [f,inT]
    · rw [e i (by simp [u])]
      simp only [f, ite_eq_right u]
      exact ⟨ok i u,(slot S).apply_symm_apply _⟩
