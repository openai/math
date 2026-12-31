module

public import OAI.Geometry.PlaneColoring.Parity.Tests

/-!
# Centers and their symmetries
-/

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Parity

open scoped ComplexConjugate

variable {H : Cover} {x : ℂ} {a b c d e : Color}

lemma card_centerFour : centerFour.card = 4 := by decide
lemma card_centerFive : centerFive.card = 5 := by decide

lemma mem_centerFive : a ∈ centerFive ↔ a ≠ 5 := by revert a; decide

lemma centerFive_image (σ : Equiv.Perm Color) (hσ : σ 5 = 5) :
    centerFive.image σ = centerFive := by
  ext a
  obtain ⟨a,rfl⟩ := σ.surjective a
  calc
    _ ↔ a ≠ 5 := by simp [mem_centerFive]
    _ ↔ σ a ≠ σ 5 := by simp
    _ ↔ _ := by rw [hσ,mem_centerFive]

lemma image_to {p q : Palette} (hp : p.card = q.card) :
    ∃ σ : Equiv.Perm Color, p.image σ = q := by
  let f : {a // a ∈ p} ≃ {a // a ∈ q} := Finset.equivOfCardEq hp
  refine ⟨f.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · refine Finset.image_subset_iff.mpr fun a ha => ?_
    rw [f.extendSubtype_apply_of_mem a ha]
    exact Subtype.property _
  · rw [Finset.card_image_of_injective _ f.extendSubtype.injective,hp]

/-- Given the names of A through E, relabel accordingly, fixing F. -/
lemma names (hm : centerFive = {a,b,c,d,e}) :
    ∃ σ : Equiv.Perm Color, σ 5 = 5 ∧ σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 ∧ σ e = 4 := by
  let f : Color → Color := ![a,b,c,d,e,5]
  have surj : Function.Surjective f := by
    intro i
    by_cases hi : i = 5
    · exact ⟨5,hi.symm⟩
    have := mem_centerFive.mpr hi
    rw [hm] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h|h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
  let τ := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  have k := τ.symm_apply_apply
  exact ⟨τ.symm,k 5,k 0,k 1,k 2,k 3,k 4⟩

lemma Bounded.relabel (h : Bounded H) (σ : Equiv.Perm Color) : Bounded (H.relabel σ) := by
  intro x
  rw [Cover.M_relabel, Finset.card_image_of_injective _ σ.injective]
  exact h x

lemma Bounded.reflect (h : Bounded H) : Bounded H.reflect := by
  intro x
  rw [Cover.M_reflect]
  exact h _

lemma HasBlockers.relabel (h : HasBlockers H) (σ : Equiv.Perm Color) :
    HasBlockers (H.relabel σ) := by
  intro x
  rw [Cover.M_relabel, Finset.card_image_of_injective _ σ.injective]
  intro hm
  obtain ⟨p,hp⟩ := h x hm
  exact ⟨p.image σ, (H.blocker_relabel ..).mpr hp⟩

lemma HasBlockers.reflect (h : HasBlockers H) : HasBlockers H.reflect := by
  intro x
  simpa using h (conj x)

lemma Five.relabel (h : Five H x) (σ : Equiv.Perm Color) (hσ : σ 5 = 5) :
    Five (H.relabel σ) x :=
  ⟨h.bound.relabel σ, h.blockers.relabel σ, by rw [Cover.M_relabel,h.center,centerFive_image σ hσ],
    h.bad.relabel σ⟩

lemma Five.reflect (h : Five H x) : Five H.reflect (conj x) :=
  ⟨h.bound.reflect,h.blockers.reflect,by simpa using h.center,h.bad.reflect⟩

lemma Shape.relabel (h : Shape H x a b c d e) (σ : Equiv.Perm Color) :
    Shape (H.relabel σ) x (σ a) (σ b) (σ c) (σ d) (σ e) := by
  simpa only [Shape,link_relabel] using h

lemma Shape.reflect (h : Shape H x a b c d e) :
    Shape H.reflect (conj x) a b c d e := by
  simpa only [Shape,link_reflect] using h

lemma Tests.arrange (T : Tests) [H.Good] (h : Five H x) :
    ∃ σ : Equiv.Perm Color, Five (H.relabel σ) x ∧ Shape (H.relabel σ) x 0 1 2 3 4 := by
  have hn := T.shape h
  unfold NoShape at hn
  push Not at hn
  obtain ⟨a,b,c,d,e,hm,hs⟩ := hn
  obtain ⟨σ,hσ,ha,hb,hc,hd,he⟩ := names (h.center.symm.trans hm)
  refine ⟨σ,h.relabel σ hσ,?_⟩
  simpa only [ha,hb,hc,hd,he] using hs.relabel σ

end OAI.Geometry.PlaneColoring.Parity
