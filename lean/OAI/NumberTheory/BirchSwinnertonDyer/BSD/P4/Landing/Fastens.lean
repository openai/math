module
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.Limits

/-!
# Gluing up high
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing
open FM

variable {C : Type*} [Category C] [Abelian C]
  {A B D X Y Z T : C}

/-- Vertical then horizontal = horizontal then vertical; a high quotient
isomorphism, expressed without choosing the quotient. -/
structure Fastens (f : A ⟶ B) (x : A ⟶ X) (y : B ⟶ Y) (g : X ⟶ Y) : Prop where
  comm : x ≫ g = f ≫ y
  test {u v} : ap g u = ap y v → ∃ a, ap x a = u ∧ ap f a = v
  high (n) : ∃ b u, ap y b + ap g u = n

namespace Fastens
attribute [reassoc] comm

variable {f : A ⟶ B} {x : A ⟶ X} {y : B ⟶ Y} {g : X ⟶ Y}
  (w : Fastens f x y g)
include w

lemma paste {f' : B ⟶ D} {g' : Y ⟶ Z} {z : D ⟶ Z}
    (w' : Fastens f' y z g') : Fastens (f ≫ f') x z (g ≫ g') where
  comm := by rw [w.comm_assoc, w'.comm, assoc]
  test h := by
    rw [ap_comp] at h
    obtain ⟨b, bx, rfl⟩ := w'.test h
    obtain ⟨a, ha, rfl⟩ := w.test bx.symm
    exact ⟨_, ha, ap_comp ..⟩
  high t := by
    obtain ⟨b, v, rfl⟩ := w'.high t
    obtain ⟨a, u, rfl⟩ := w.high v
    exact ⟨b + ap f' a, u,
      by rw [map_add, ap_comp, map_add, ← ap_comp f', ← w'.comm, ap_comp, add_assoc]⟩

lemma ext {h k : Y ⟶ T} (hl : y ≫ h = y ≫ k) (hr : g ≫ h = g ≫ k) : h = k := by
  refine ap_ext fun n => ?_
  obtain ⟨b, u, rfl⟩ := w.high n
  simp only [map_add, ← ap_comp, hl, hr]

lemma desc (h : B ⟶ T) (k : X ⟶ T) (e : x ≫ k = f ≫ h) :
    ∃ r, y ≫ r = h ∧ g ≫ r = k := by
  have : Epi (biprod.desc y g) := (FM.epi_iff_surjective _).mpr fun t => by
    obtain ⟨b, u, rfl⟩ := w.high t
    exact ⟨biPair b u, by simp⟩
  have test (b u) (hu : ap y b + ap g u = 0) : ap h b + ap k u = 0 := by
    obtain ⟨a, rfl, ha⟩ :=
      w.test (show ap g u = ap y (-b) by rwa [map_neg, eq_neg_iff_add_eq_zero, add_comm])
    rw [← ap_comp, e, ap_comp, ha, map_neg, add_neg_cancel]
  have hz : kernel.ι (biprod.desc y g) ≫ biprod.desc h k = 0 := by
    refine ap_ext fun t => ?_
    rw [ap_comp, ap_zero, ap_biprod_desc]
    apply test
    rw [← ap_biprod_desc, ← ap_comp, kernel.condition, ap_zero]
  have hr := Abelian.comp_epiDesc _ _ hz
  generalize Abelian.epiDesc _ _ hz = r at hr
  exact ⟨r, by rw [← biprod.inl_desc y g, assoc, hr, biprod.inl_desc],
    by rw [← biprod.inr_desc y g, assoc, hr, biprod.inr_desc]⟩

end Fastens

/-- Low or full presentation of the lattice by a short exact sequence. -/
structure Loadout (i : A ⟶ D) (f : A ⟶ B) (p : D ⟶ T) (q : B ⟶ T)
    (L : Subobject T) : Prop where
  zero : i ≫ p + f ≫ q = 0
  inj {a} : ap i a = 0 → ap f a = 0 → a = 0
  ker {d b} : ap p d + ap q b = 0 → ∃ a, ap i a = d ∧ ap f a = b
  range (v) : (∃ d b, ap p d + ap q b = v) ↔ v ∈ L

namespace Loadout

variable {f : A ⟶ B} {x : A ⟶ X} {y : B ⟶ Y} {g : X ⟶ Y}
  {i : A ⟶ D} {p : D ⟶ T} {q : B ⟶ T} {L : Subobject T}
  (h : Loadout i f p q L)
include h

lemma exact_pair (d b) : ap p d + ap q b = 0 ↔ ∃ a, ap i a = d ∧ ap f a = b := by
  refine ⟨h.ker, ?_⟩
  rintro ⟨a, rfl, rfl⟩
  rw [← ap_comp, ← ap_comp, ← ap_add, h.zero, ap_zero]

lemma fill (w : Fastens f x y g) (j : X ⟶ D) (e : x ≫ j = i) :
    ∃ r : Y ⟶ T, y ≫ r = q ∧ Loadout j g p r L := by
  obtain ⟨r, rq, rg⟩ := w.desc q (-(j ≫ p)) (by
    rw [Preadditive.comp_neg, ← assoc, e, neg_eq_iff_add_eq_zero]
    exact h.zero)

  have calcLow d b u : ap p d + ap r (ap y b + ap g u) =
      ap p (d - ap j u) + ap q b := by
    rw [map_add, ← ap_comp, ← ap_comp, rq, rg, ap_neg, ap_comp, map_sub]
    abel
  refine ⟨r, rq, by rw [rg, add_neg_cancel], ?_, ?_, ?_⟩
  · intro u hj hg
    obtain ⟨a, rfl, ha⟩ := w.test (hg.trans (map_zero (ap y)).symm)
    rw [← ap_comp, e] at hj
    rw [h.inj hj ha, map_zero]
  · intro d n hn
    obtain ⟨b, u, rfl⟩ := w.high n
    rw [calcLow] at hn
    obtain ⟨a, ha, rfl⟩ := h.ker hn
    exact ⟨ap x a + u,
      by rw [map_add, ← ap_comp, e, ha, sub_add_cancel],
      by rw [map_add, ← ap_comp, w.comm, ap_comp]⟩
  · intro v
    rw [← h.range]
    constructor
    · rintro ⟨d, n, rfl⟩
      obtain ⟨b, u, rfl⟩ := w.high n
      exact ⟨_, _, (calcLow ..).symm⟩
    · rintro ⟨d, b, rfl⟩
      exact ⟨d, ap y b, by rw [← ap_comp, rq]⟩

end Loadout
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
