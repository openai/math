module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell

/-! # Whole-cube surjectivity and SES from live faces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

variable {C D E : Cell R ℕ} (f : C ⟶c D) (g : D ⟶c E)
  (p : ∀ s, C.live s ↔ D.live s)
  (q : ∀ s, C.live s ↔ E.live s)

include p

lemma map_surj
    (h : ∀ s a b, Surjective (f.app s a b).f) (s) : Surjective (f.map s).f := by
  intro y
  by_cases b : D.live s
  · obtain ⟨x, hx⟩ := h s ((p s).mpr b) b (y ⟨b⟩)
    exact ⟨fun _ => x, funext fun _ => hx⟩
  exact ⟨0, funext fun l => (b l.down).elim⟩

lemma total_surj (h : ∀ s a b, Surjective (f.app s a b).f) : Surjective f.total.f :=
  f.total_surjective (map_surj f p h)

lemma map_inj
    (h : ∀ s a b, Injective (f.app s a b).f) (s) : Injective (f.map s).f := by
  intro x y e
  funext ⟨a⟩
  exact h s a ((p s).mp a) (congrFun e ⟨_⟩)

lemma total_inj (h : ∀ s a b, Injective (f.app s a b).f) : Injective f.total.f :=
  f.total_injective (map_inj f p h)

include q

lemma total_exact (h : ∀ s a b c, Exact (f.app s a b).f (g.app s b c).f) :
    Exact f.total.f g.total.f := by
  apply Cell.total_exact
  intro s y
  constructor
  · intro e
    by_cases b : D.live s
    · have a := (p s).mpr b
      obtain ⟨x, hx⟩ := (h s a b ((q s).mp a) (y ⟨b⟩)).mp (congrFun e ⟨_⟩)
      exact ⟨fun _ => x, funext fun _ => hx⟩
    exact ⟨0, funext fun l => (b l.down).elim⟩
  · rintro ⟨x,rfl⟩
    funext ⟨c⟩
    have a := (q s).mpr c
    exact (h s a ((p s).mp a) c _).mpr ⟨x ⟨a⟩, rfl⟩

lemma total_ses (h : ∀ s a b c, SES (f.app s a b).f (g.app s b c).f) :
    SES f.total.f g.total.f where
  inj := total_inj f p fun s a b => (h s a b ((q s).mp a)).inj
  ex := total_exact f g p q fun s a b c => (h s a b c).ex
  surj := total_surj g (fun s => (p s).symm.trans (q s)) fun s b c =>
    (h s ((p s).mpr b) b c).surj

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
