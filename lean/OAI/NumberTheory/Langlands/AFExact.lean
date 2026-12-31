module

public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Exact additive functors

* `AF.rightExact_iff`/`AF.leftExact_iff`: test on short exact sequences.
* `AF.Exact.map_exact` etc.: preserve exactness.
* `AF.Faithful.of_map_exact` etc.: reflect exactness.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C}

/-- Sandwich criterion for exactness: vanishing on either side of the middle
implies vanishing of the outer composite. -/
theorem ExactA.iff_sandwich {f : Mor X Y} {g : Mor Y Z} :
    ExactA f g ↔ f ≫ₐ g = 0 ∧
      ∀ ⦃U V⦄ (l : Mor U Y) (r : Mor Y V), l ≫ₐ g = 0 → f ≫ₐ r = 0 → l ≫ₐ r = 0 := by
  simp_rw [iff_range, ← Mor.range_le_ker_iff]
  constructor
  · intro h
    refine ⟨h.le, fun _ _ _ _ h₁ h₂ => h₁.trans (h.ge.trans h₂)⟩
  · rintro ⟨h, h'⟩
    apply le_antisymm h
    simpa using h' g.ker.incl f.range.proj (by simp) (by simp)

section

variable {X' Y' Z' : C} {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
  {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}

theorem ExactA.transfer (h : ExactA f g)
    (hf : f ≫ₐ b = a ≫ₐ f') (hg : g ≫ₐ c = b ≫ₐ g')
    (ha : a.Epic) (hb : b.Epic) (hc : c.Monic) :
    ExactA f' g' := by
  intro y
  constructor
  · obtain ⟨x, rfl⟩ := hb y
    rw [← Mor.seq_apply, ← hg, Mor.seq_apply, hc.eq_zero, h]
    rintro ⟨u, rfl⟩
    exact ⟨a u, by rw [← Mor.seq_apply, ← hf, Mor.seq_apply]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := ha x
    rw [← Mor.seq_apply a, ← hf, Mor.seq_apply, ← Mor.seq_apply b, ← hg, Mor.seq_apply,
        h.apply_eq_zero, Mor.map_zero]

theorem Mor.Monic.of_iso (h : f.Monic) (a : IsoA X X') (b : IsoA Y Y')
    (hf : f ≫ₐ b.hom = a.hom ≫ₐ f') : f'.Monic := by
  rw [a.hom_seq_eq_iff.mp hf.symm]
  exact a.inv_monic.seq (h.seq b.hom_monic)

theorem Mor.Epic.of_iso (h : f.Epic) (a : IsoA X X') (b : IsoA Y Y')
    (hf : f ≫ₐ b.hom = a.hom ≫ₐ f') : f'.Epic := by
  rw [a.hom_seq_eq_iff.mp hf.symm]
  exact a.inv_epic.seq (h.seq b.hom_epic)

theorem ExactA.of_iso (h : ExactA f g)
    (a : IsoA X X') (b : IsoA Y Y') (c : IsoA Z Z')
    (hf : f ≫ₐ b.hom = a.hom ≫ₐ f') (hg : g ≫ₐ c.hom = b.hom ≫ₐ g') :
    ExactA f' g' := h.transfer hf hg a.hom_epic b.hom_epic c.hom_monic

theorem ShortExactA.of_iso (h : ShortExactA f g)
    (a : IsoA X X') (b : IsoA Y Y') (c : IsoA Z Z')
    (hf : f ≫ₐ b.hom = a.hom ≫ₐ f') (hg : g ≫ₐ c.hom = b.hom ≫ₐ g') :
    ShortExactA f' g' :=
  ⟨h.monic.of_iso a b hf, h.exact.of_iso a b c hf hg, h.epic.of_iso b c hg⟩

end

namespace AF

variable {D : Ac} [Abel D] {E : Ac} [Abel E]
variable {F G : AF C D} {H : AF D E}
variable {f : Mor X Y} {g : Mor Y Z}

/-! ### Faithful reflects exactness, monos, epis, isos -/

theorem Faithful.of_map_exact (h : F.Faithful) (he : ExactA (F.map f) (F.map g)) :
    ExactA f g := by
  obtain ⟨h₁, h₂⟩ := ExactA.iff_sandwich.mp he
  apply ExactA.iff_sandwich.mpr
  constructor
  · exact h (by simp [h₁])
  · intro U V l r hl hr
    apply h
    rw [map_zero, map_seq]
    exact h₂ _ _ (by rw [← map_seq, hl, map_zero]) (by rw [← map_seq, hr, map_zero])

theorem Faithful.of_map_monic (h : F.Faithful) (hf : (F.map f).Monic) : f.Monic := by
  apply Mor.monic_of_cancel
  intro Z a b he
  exact h (hf.cancel.mp (by rw [← map_seq, ← map_seq, he]))

theorem Faithful.of_map_epic (h : F.Faithful) (hf : (F.map f).Epic) : f.Epic := by
  apply Mor.epic_of_cancel
  intro Z a b he
  exact h (hf.cancel.mp (by rw [← map_seq, ← map_seq, he]))

theorem Faithful.of_map_isIso (h : F.Faithful) (hf : (F.map f).IsIso) : f.IsIso :=
  (h.of_map_monic hf.monic).isIso (h.of_map_epic hf.epic)

theorem Faithful.of_map_shortExact (h : F.Faithful)
    (he : ShortExactA (F.map f) (F.map g)) : ShortExactA f g :=
  ⟨h.of_map_monic he.monic, h.of_map_exact he.exact, h.of_map_epic he.epic⟩

/-! ### Criteria via short exact sequences -/

theorem RightExact.map_epic (h : F.RightExact) (hf : f.Epic) : (F.map f).Epic :=
  (h f.exact_ker hf).2

theorem LeftExact.map_monic (h : F.LeftExact) (hf : f.Monic) : (F.map f).Monic :=
  (h f.exact_range hf).2

theorem rightExact_iff :
    F.RightExact ↔ ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
      ShortExactA f g → ExactA (F.map f) (F.map g) ∧ (F.map g).Epic := by
  refine ⟨fun h _ _ _ _ _ he => h he.exact he.epic, ?_⟩
  intro h X Y Z f g he hg

  have h' : ShortExactA f.range.incl g :=
    ⟨f.range.incl_monic, ExactA.iff_range.mpr (by rw [Sb.range_incl, he.range]), hg⟩
  refine ⟨?_, (h h').2⟩
  rw [← f.factor_incl, map_seq]
  exact (ExactA.epi_seq (h f.short_factor).2).mpr (h h').1

theorem leftExact_iff :
    F.LeftExact ↔ ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
      ShortExactA f g → ExactA (F.map f) (F.map g) ∧ (F.map f).Monic := by
  refine ⟨fun h _ _ _ _ _ he => h he.exact he.monic, ?_⟩
  intro h X Y Z f g he hf
  have h' : ShortExactA f g.factor :=
    ⟨hf, ExactA.iff_range.mpr (by rw [Mor.ker_factor, he.range]), g.factor_epic⟩
  refine ⟨?_, (h h').2⟩
  rw [← g.factor_incl, map_seq]
  exact (ExactA.seq_mono (h g.range.short).2).mpr (h h').1

theorem Exact.rightExact (h : F.Exact) : F.RightExact :=
  rightExact_iff.mpr fun _ _ _ _ _ he => ⟨(h he).exact, (h he).epic⟩

theorem Exact.leftExact (h : F.Exact) : F.LeftExact :=
  leftExact_iff.mpr fun _ _ _ _ _ he => ⟨(h he).exact, (h he).monic⟩

theorem exact_iff_left_right : F.Exact ↔ F.LeftExact ∧ F.RightExact :=
  ⟨fun h => ⟨h.leftExact, h.rightExact⟩, fun h _ _ _ _ _ he =>
    ⟨h.1.map_monic he.monic, (h.1 he.exact he.monic).1, h.2.map_epic he.epic⟩⟩

theorem Exact.map_monic (h : F.Exact) (hf : f.Monic) : (F.map f).Monic :=
  h.leftExact.map_monic hf

theorem Exact.map_epic (h : F.Exact) (hf : f.Epic) : (F.map f).Epic :=
  h.rightExact.map_epic hf

theorem Exact.map_exact (h : F.Exact) (he : ExactA f g) : ExactA (F.map f) (F.map g) := by
  have he' : ExactA f.range.incl g := ExactA.iff_range.mpr (by rw [Sb.range_incl, he.range])
  rw [← f.factor_incl, map_seq]
  exact (ExactA.epi_seq (h.map_epic f.factor_epic)).mpr
    (h.leftExact he' f.range.incl_monic).1

theorem exact_iff :
    F.Exact ↔ ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
      ExactA f g → ExactA (F.map f) (F.map g) := by
  refine ⟨fun h _ _ _ _ _ he => h.map_exact he, ?_⟩
  intro h X Y Z f g he
  refine ⟨?_, h he.exact, ?_⟩
  · rw [(h f.exact_ker).monic_iff, f.exact_ker.monic_iff.mp he.monic, map_zero]
  · rw [(h g.exact_range).epic_iff, g.exact_range.epic_iff.mp he.epic, map_zero]

theorem Exact.faithful_iff (h : F.Exact) :
    F.Faithful ↔ ∀ ⦃X⦄, IsZeroA (F X) → IsZeroA X := by
  refine ⟨fun h' _ => h'.of_map_isZero, fun hz => AF.faithful_iff.mpr ?_⟩
  intro X Y f hf
  rw [← f.factor_incl, map_seq] at hf

  have hr : IsZeroA f.range.obj := by
    apply hz
    apply (h.map_monic f.range.incl_monic).cancel.mp
    apply (h.map_epic f.factor_epic).cancel.mp
    simpa using hf
  rw [← f.factor_incl, hr.eq_to f.factor, Mor.zero_seq]

/-! ### Composition and natural isomorphisms -/

theorem Exact.id (C : Ac) [Abel C] : (AF.id C).Exact := fun _ _ _ _ _ h => h

theorem Exact.seq (h : F.Exact) (k : H.Exact) : (F.seq H).Exact :=
  fun _ _ _ _ _ he => k (h he)

theorem Exact.of_seq (h : (F.seq H).Exact) (k : H.Faithful) : F.Exact :=
  fun _ _ _ _ _ he => k.of_map_shortExact (h he)

theorem Exact.of_iso (h : F.Exact) (α : AI F G) : G.Exact :=
  fun X Y Z _ _ he => (h he).of_iso (α.app X) (α.app Y) (α.app Z) (α.natural _) (α.natural _)

theorem RightExact.seq (h : F.RightExact) (k : H.RightExact) : (F.seq H).RightExact := by
  intro X Y Z f g he he'
  exact k (h he he').1 (h he he').2

theorem RightExact.of_seq (h : (F.seq H).RightExact) (k : H.Faithful) : F.RightExact := by
  intro X Y Z f g he he'
  exact ⟨k.of_map_exact (h he he').1, k.of_map_epic (h he he').2⟩

theorem LeftExact.seq (h : F.LeftExact) (k : H.LeftExact) : (F.seq H).LeftExact := by
  intro X Y Z f g he he'
  exact k (h he he').1 (h he he').2

theorem LeftExact.of_seq (h : (F.seq H).LeftExact) (k : H.Faithful) : F.LeftExact := by
  intro X Y Z f g he he'
  exact ⟨k.of_map_exact (h he he').1, k.of_map_monic (h he he').2⟩

theorem RightExact.of_iso (h : F.RightExact) (α : AI F G) : G.RightExact := by
  intro X Y Z f g he he'
  obtain ⟨h₁, h₂⟩ := h he he'
  exact ⟨h₁.of_iso (α.app X) (α.app Y) (α.app Z) (α.natural _) (α.natural _),
    h₂.of_iso (α.app Y) (α.app Z) (α.natural _)⟩

theorem LeftExact.of_iso (h : F.LeftExact) (α : AI F G) : G.LeftExact := by
  intro X Y Z f g he he'
  obtain ⟨h₁, h₂⟩ := h he he'
  exact ⟨h₁.of_iso (α.app X) (α.app Y) (α.app Z) (α.natural _) (α.natural _),
    h₂.of_iso (α.app X) (α.app Y) (α.natural _)⟩

end AF

end OAI.NumberTheory.Langlands
