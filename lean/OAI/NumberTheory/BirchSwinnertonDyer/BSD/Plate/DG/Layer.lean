module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pure

/-!
# Induced filtration on layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

namespace Sub

/-- Image of s∩u in s/t. -/
def layerSub (s t u : A.Sub) : (s.layer t).Sub :=
  (u.comap s.ι).map (s.π t)

variable {s t u u' : A.Sub}

theorem mem_layerSub {x} :
    x ∈ s.layerSub t u ↔ ∃ y : s.dg, (y : A) ∈ u ∧ s.π t y = x := Iff.rfl

theorem layerSub_deg {x} (hx : x ∈ s.layerSub t u) (dx : (s.layer t).Deg i x) :
    ∃ y : s.dg, (y : A) ∈ u ∧ A.Deg i y ∧ s.π t y = x := by
  obtain ⟨y,hy,dy,e⟩ := lift_mem_deg hx dx
  exact ⟨y,hy, dg_deg.mp (by simpa using dy),e⟩

theorem π_layerSub (t : A.Sub) {x : s.dg} (hx : (x : A) ∈ u) :
    s.π t x ∈ s.layerSub t u := ⟨x,hx,rfl⟩

theorem layerSub_mono (e : u ≤ u') : s.layerSub t u ≤ s.layerSub t u' :=
  map_mono (comap_mono e)

@[simp] theorem layerSub_top (s t : A.Sub) : s.layerSub t ⊤ = ⊤ := by
  rw [layerSub, comap_top, map_top, Hom.range_eq_top]
  exact surjective_π s t
theorem layerSub_bot_iff :
    s.layerSub t u = ⊥ ↔ s ⊓ u ≤ t := by
  constructor
  · rintro e x ⟨hs,hu⟩
    exact (s.π_eq_zero t (x := ⟨x,hs⟩)).mp (by
      rw [← mem_bot, ← e]
      exact π_layerSub t hu)
  · intro h
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact mem_bot.mpr ((s.π_eq_zero t).mpr (h ⟨x.property,hx⟩))

@[simp] theorem layerSub_bot (s t : A.Sub) : s.layerSub t ⊥ = ⊥ := by
  simp [layerSub_bot_iff]

theorem layerSub_top_of_le (e : s ≤ u) : s.layerSub t u = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨x,rfl⟩ := s.surjective_π t x
  exact π_layerSub t (e x.property)

instance {R : Type} [CommRing R] [Module R A] [s.Linear R] [t.Linear R] [u.Linear R] :
    (s.layerSub t u).Linear R :=
  linear_map (s.π_linear t R)

/-- Prove purity at the layer using a model for the layer. -/
theorem pure_layer {F G : ℤ → A.Sub} {F' G' : ℤ → B.Sub} {r}
    (q : s.dg.Hom B) (surj : Surjective q)
    (ker : ∀ x, q x = 0 ↔ (x : A) ∈ t)
    (ef : ∀ p, ((F p).comap s.ι).map q = F' p)
    (eg : ∀ p, ((G p).comap s.ι).map q = G' p) :
    (s.layer t).Pure r (fun p ↦ s.layerSub t (F p)) (fun p ↦ s.layerSub t (G p)) ↔
    B.Pure r F' G' := by
  let f := (s.π t).desc q (s.surjective_π t) fun x h ↦ (ker x).mpr ((s.π_eq_zero t).mp h)
  have e x : f (s.π t x) = q x := Hom.desc_apply ..
  have hf : Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero f]
      intro x
      obtain ⟨x,rfl⟩ := s.surjective_π t x
      rw [e, ker, π_eq_zero]
      exact fun h ↦ h
    · intro y
      obtain ⟨x,rfl⟩ := surj y
      exact ⟨_,e x⟩
  have iff (u : A.Sub) x :
      f x ∈ (u.comap s.ι).map q ↔ x ∈ s.layerSub t u := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,hf.1 ((e y).trans h)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(e x).symm⟩
  exact Pure.transfer_bijective f hf
    (fun p x ↦ by rw [← ef]; exact iff _ x)
    (fun p x ↦ by rw [← eg]; exact iff _ x)

end Sub

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

theorem Hom.layerSub {s s₀ u : A.Sub} {t t₀ v : B.Sub}
    (f : A.Hom B i) (h h₀) (hu : ∀ x ∈ s, x ∈ u → f x ∈ v) :
    ∀ x ∈ s.layerSub s₀ u, f.layer s s₀ t t₀ h h₀ x ∈ t.layerSub t₀ v := by
  rintro _ ⟨x,hx,rfl⟩
  rw [layer_π]
  exact π_layerSub _ (hu _ x.property hx)

theorem Pair.layerSub {s s₀ u : A.Sub} {t t₀ v : B.Sub} {r r₀ w : C.Sub}
    (p : A.Pair B C) (h l d)
    (hu : ∀ x ∈ s, x ∈ u → ∀ y ∈ t, y ∈ v → p x y ∈ w) :
    ∀ x ∈ s.layerSub s₀ u, ∀ y ∈ t.layerSub t₀ v,
      p.layer s s₀ t t₀ r r₀ h l d x y ∈ r.layerSub r₀ w := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [layer_π]
  exact π_layerSub _ (hu _ x.property hx _ y.property hy)

end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
