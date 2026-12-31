module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Calibration on an observation tail
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Filter LatticeModifications

variable {T : Type} [Category* T] {A C : Type} [SmallCategory A] [SmallCategory C]

/-- Observed ticks charted from the left. -/
structure Decal (P : Portrait T C A) (live : T → Prop)
    (obj : T → A) (tick : ∀ {t u}, (t ⟶ u) → (obj t ⟶ obj u))
    (path : T → Brand A) (X : C) : Prop where
  high : ∀ᶠ t in P.high, live t
  ok (t) : live t → P.ok ((P.view.obj X).obj t)
  fits {t} : live t → Fits (path t) (obj t) ((P.view.obj X).obj t)
  ticked {t u} (k : t ⟶ u) : live t → live u →
    Across (path t) (path u) (tick k) ((P.view.obj X).map k)

namespace Decal

variable {P : Portrait T C A} {L : T → Prop}
  {x y : T → A} {u : ∀ {t s}, (t ⟶ s) → (x t ⟶ x s)}
  {v : ∀ {t s}, (t ⟶ s) → (y t ⟶ y s)}
  {a b : T → Brand A} {X Y : C}
variable (h : Decal P L x u a X)
include h

lemma lit : P.Lit X := h.high.mono h.ok

lemma lift (g : Decal P L y v b Y) (c : P.Clean) (f : ∀ t, x t ⟶ y t)
    (nat : ∀ ⦃t s⦄ (k : t ⟶ s), L t → L s → u k ≫ f s = f t ≫ v k) :
    ∃ F : X ⟶ Y, ∀ t, L t → Across (a t) (b t) (f t) ((P.view.map F).app t) := by
  choose q qh using fun t ht => (h.fits ht).reach (g.fits ht) (f t)
  have comm : ∀ {t s} (k : t ⟶ s) (ht : L t) (hs : L s),
      (P.view.obj X).map k ≫ q s hs = q t ht ≫ (P.view.obj Y).map k := by
    intro t s k ht hs
    apply ((h.ticked k ht hs).comp (qh _ hs)).unique
    rw [nat k ht hs]
    exact (qh _ ht).comp (g.ticked k ht hs)
  obtain ⟨F,Fh⟩ := c.full L h.high h.ok g.ok q comm
  exact ⟨F,fun t ht => by rw [Fh _ ht]; exact qh _ ht⟩

private lemma endo (c : P.Clean) (e : X ⟶ X)
    (he : ∀ t, L t → Across (a t) (a t) (𝟙 (x t)) ((P.view.map e).app t)) :
    e = 𝟙 _ := by
  refine c.faithful h.lit h.lit _ _ (h.high.mono fun t ht => (he t ht).unique ?_)
  rw [P.view.map_id,NatTrans.id_app]
  exact ⟨h.fits ht,h.fits ht,by simp⟩

lemma link (g : Decal P L x u b Y) (c : P.Clean) :
    ∃ w, Fits w X Y ∧ ∀ t, L t →
      a t * Brand.map (P.view ⋙ (evaluation _ _).obj t) w = b t := by
  obtain ⟨f,fh⟩ := h.lift g c (fun _ => 𝟙 _) (by intros; simp)
  obtain ⟨i,ih⟩ := g.lift h c (fun _ => 𝟙 _) (by intros; simp)
  let e : X ≅ Y := ⟨f,i,
    h.endo c _ (fun t ht => by simpa using (fh _ ht).comp (ih _ ht)),
    g.endo c _ (fun t ht => by simpa using (ih _ ht).comp (fh _ ht))⟩
  refine ⟨sig e,Brand.fits _,fun t ht => ?_⟩
  rw [← sig_map]
  have := (Across.sig_iff (h.fits ht) (g.fits ht) (Iso.refl _)
    ((P.view ⋙ (evaluation _ _).obj t).mapIso e)).mp (fh t ht)
  simpa using! this.symm

end Decal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
