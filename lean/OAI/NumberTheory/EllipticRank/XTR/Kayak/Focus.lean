module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

open scoped Classical
variable {U : NSA.Obj.{0}}

/-- Supported operation on S columns not controlled by the exterior. -/
def Focus (g : HPerm (Packet U)) (S : HFinset U) :=
  Preserves g S ∧ ∀ x i, i ∉ S → g x i = x i

theorem Focus.pure {g : HPerm (Packet U)} {S} (m : Focus g S) : Pure g S :=
  ⟨m.1,.inr m.2⟩

theorem Focus.mono {g : HPerm (Packet U)} {S T} (m : Focus g S) (n : S ⊆ T) : Focus g T := by
  obtain ⟨p,h⟩ := m
  refine ⟨fun x y => ⟨fun a i it => ?_,fun a i it => ?_⟩,
    fun _ _ e => h _ _ (fun u => e (n u))⟩
  · by_cases e : i ∈ S
    · exact (p x y).mp (fun _ j => a _ (n j)) i e
    · rw [← h x i e, ← h y i e]; exact a i it
  · by_cases e : i ∈ S
    · exact (p x y).mpr (fun _ j => a _ (n j)) i e
    · rw [h x i e,h y i e]; exact a i it

/-- Permutative support. -/
def Local (p : HPerm U) (S : HFinset U) := ∀ i, i ∉ S → p i = i

theorem Local.sewFocus {p : HPerm U} {S} (m : Local p S) : Focus (sew p) S := by
  unfold Local at m; unfold Focus Preserves
  standardize with m
  simp [Equiv.arrowCongr_apply]
  have e i (k : i ∉ S) : p.symm i = i := p.symm_apply_eq.mpr (m i k).symm
  refine ⟨fun x y => ⟨fun h i k => ?_, fun h i k => ?_⟩,
    fun x i k => by rw [e i k]⟩
  · have a : p i ∈ S := by by_contra n; exact n (by rw [p.injective (m _ n)]; exact k)
    simpa using h _ a
  · apply h; by_contra n; exact n (by rw [p.symm.injective (e _ n)]; exact k)

theorem Focus.compatible {g} (m : Focus g deck) : compatible (align g) := by
  generalize d : deck = s at m
  unfold Kayak.compatible
  rw [d]; unfold Focus Preserves at m
  standardize with m
  intro x z
  ext r i
  · simp [Equiv.arrowCongr_apply]
    split
    · next a => exact (m.1 _ _).mpr (by simp +contextual) _ a
    · next a => rw [m.2 _ _ a]; simp [a]
  · rfl
