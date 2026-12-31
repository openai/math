module

public import OAI.NumberTheory.Langlands.LocalConditions
import OAI.NumberTheory.Langlands.FRep.TrivializedMap
import OAI.NumberTheory.Langlands.SelmerRestriction

/-!
# Detecting local conditions after restriction

In particular, no hypothesis that the representation (or extension of
local fields) is unramified is needed here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable {E G H : Type} [Field E] [CharZero E] [Group G] [Group H]
    [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalRing E]
    (X : FRep E G)

lemma resH1_mem_unramH1_iff (i : H →* G) (hi : Continuous i) [i.range.FiniteIndex]
    (c : X.H1) (I : Subgroup G) :
    X.resH1 i hi c ∈ (X.comp i).unramH1 (I.comap i) ↔ c ∈ X.unramH1 I := by
  let j : I.comap i →* I :=
    (i.comp (I.comap i).subtype).codRestrict I (fun h => h.property)
  have r : j.range = i.range.subgroupOf I := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h.val, rfl⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨h, show i h ∈ I from e.symm ▸ g.property⟩, Subtype.ext e⟩
  have : j.range.FiniteIndex := by rw [r]; infer_instance
  induction c using H1.inductionOn with
  | mk d =>
    rw [resH1_mkH1, mkH1_mem_unramH1, mkH1_mem_unramH1]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := coboundary_of_restrict (X.comp I.subtype).ρ (fun g => d g.val)
        (fun g g' => d.map_mul _ _) j x (fun h => hx _ h.property)
      exact ⟨y, fun g hg => hy ⟨g,hg⟩⟩
    · exact fun ⟨x,hx⟩ => ⟨x, fun h hh => hx _ hh⟩

lemma resH1_mem_awayCondition_iff (i : H →* G) (hi : Continuous i) [i.range.FiniteIndex]
    (c : X.H1) (I : Subgroup G) (b) :
    X.resH1 i hi c ∈ (X.comp i).awayCondition (I.comap i) b ↔ c ∈ X.awayCondition I b := by
  cases b with
  | e | strict => exact map_eq_zero_iff _ (X.injective_resH1 i hi)
  | f => exact X.resH1_mem_unramH1_iff ..
  | g | relaxed => exact ⟨fun _ => True.intro, fun _ => True.intro⟩

lemma resH1_mem_trivialized_iff {k A : Type} [Field k] [Algebra k E]
    [AddCommGroup A] [Module k A]
    (σ : Representation k G A) {a : A} (ha : ∀ g, σ g a = a)
    (i : H →* G) (hi : Continuous i) [i.range.FiniteIndex] (c : X.H1) :
    X.resH1 i hi c ∈ (X.comp i).trivialized (σ.comp i) a ↔ c ∈ X.trivialized σ a := by
  refine ⟨?_, fun h => resH1_mem_trivialized h i hi⟩
  induction c using H1.inductionOn with
  | mk d =>
    rw [resH1_mkH1, mkH1_mem_trivialized _ _ (fun h => ha (i h)), mkH1_mem_trivialized _ _ ha]
    rintro ⟨x,hx⟩
    exact coboundary_of_restrict (X.diag σ) (fun g => PT.tmul k E (d g) a)
      (fun g g' => by rw [d.map_mul, diag_tmul, ha, map_add]; rfl) i x hx

section
variable [PeriodRings] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]

lemma resH1_mem_pCondition_iff (i : H →* G) (hi : Continuous i) [i.range.FiniteIndex]
    (c : X.H1) (j : G →* Gp p) (b) :
    X.resH1 i hi c ∈ (X.comp i).pCondition (j.comp i) b ↔ c ∈ X.pCondition j b := by
  cases b with
  | strict => exact map_eq_zero_iff _ (X.injective_resH1 i hi)
  | relaxed => exact ⟨fun _ => True.intro, fun _ => True.intro⟩
  | e => exact X.resH1_mem_trivialized_iff (Be.rep j) (fun g => smul_one (j g)) i hi c
  | f => exact X.resH1_mem_trivialized_iff (BCris.rep j) (fun g => smul_one (j g)) i hi c
  | g => exact X.resH1_mem_trivialized_iff (BdR.rep j) (fun g => smul_one (j g)) i hi c

omit [CharZero E]

omit [PeriodRings] in
private lemma conj_le {A : Type} [AddCommGroup A] [Module ℚ_[p] A]
    (σ : Representation ℚ_[p] (Gp p) A) {a : A} (ha : ∀ g, σ g a = a)
    {i j : G →* Gp p} (s : Gp p) (hs : ∀ g, s * i g = j g * s) :
    X.trivialized (σ.comp i) a ≤ X.trivialized (σ.comp j) a := by
  refine trivialized_le (σ s) (fun g x => ?_) (ha s)
  simpa only [map_mul] using! congrArg (fun g => σ g x) (hs g)

private lemma pCondition_conj_le {i j : G →* Gp p} (s : Gp p)
    (hs : ∀ g, s * i g = j g * s) (b) :
    X.pCondition i b ≤ X.pCondition j b := by
  cases b with
  | strict => exact bot_le
  | relaxed => exact le_top
  | e =>
    exact conj_le X (Representation.ofDistribMulAction _ (Gp p) (Be p))
      (a := 1) (fun g => smul_one g) s hs
  | f =>
    exact conj_le X (Representation.ofDistribMulAction _ (Gp p) (BCris p))
      (a := 1) (fun g => smul_one g) s hs
  | g =>
    exact conj_le X (Representation.ofDistribMulAction _ (Gp p) (BdR p))
      (a := 1) (fun g => smul_one g) s hs

lemma pCondition_conj {i j : G →* Gp p} (s : Gp p)
    (hs : ∀ g, s * i g = j g * s) (b) :
    X.pCondition i b = X.pCondition j b := by
  refine le_antisymm (pCondition_conj_le X s hs b) (pCondition_conj_le X s⁻¹ ?_ b)
  intro g
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hs, mul_inv_cancel_right]

end

end OAI.NumberTheory.Langlands.FRep
