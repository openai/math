module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.QC.BShort
import OAI.NumberTheory.Langlands.BShortKernel

/-! # Detection of short exact sequences of bundles -/

namespace OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit

open CategoryTheory QC

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

private lemma ker_ext {X : Space k} {M M' N P : QC X} {f : M ⟶ N} {f' : M' ⟶ N} {g : N ⟶ P}
    (e : BShort f g) (e' : BShort f' g) {a : M ⟶ M'} (ha : a ≫ f' = f) :
    IsIso a := by
  obtain ⟨b, hb⟩ := e.appSEPair.exists_lift f' e'.zero
  have := e.appSEPair.mono
  have := e'.appSEPair.mono
  exact ⟨b, (cancel_mono f).mp (by simp [hb, ha]), (cancel_mono f').mp (by simp [ha, hb])⟩

private def Holds {X Y : Space k} {M N P : QC Y} (f : M ⟶ N) (g : N ⟶ P) (j : X ⟶ Y) :=
  BShort ((pull j).map f) ((pull j).map g)

variable [AffineLimitLaw] [IsDirectedOrder ι] [Nonempty ι] {s : InvSystem k ι} {L : Space k}
    {π : ∀ i, L ⟶ s.obj i} (h : s.IsAffineLimit π) {i : ι} {M N P : QC (s.obj i)}
    (m : M.IsBundle) (n : N.IsBundle) (p : P.IsBundle) (f : M ⟶ N) (g : N ⟶ P)

include h m n p

private lemma step (e : Holds f g (π i)) (z : f ≫ g = 0) (u : Surjective g) :
    ∃ (j : ι) (a : i ≤ j), Holds f g (s.map a) := by
  obtain ⟨Q, b, hb⟩ := u.exists_bShort n p
  obtain ⟨w, hw⟩ := hb.appSEPair.exists_lift f z
  obtain ⟨j, a, ha⟩ := h.law.lift_isIso m hb.left
    (ker_ext e (hb.pull (π i)) (a := (pull _).map w) (by rw [← Functor.map_comp, hw]))
  subst f
  exact ⟨j, a, (hb.pull (s.map a)).of_iso (asIso ((pull (s.map a)).map w)).symm (.refl _) (.refl _)
      (by simp) (by simp)⟩

private lemma step' (e : Holds f g (π i)) (z : f ≫ g = 0) :
    ∃ (j : ι) (a : i ≤ j), Holds f g (s.map a) := by
  obtain ⟨j, a, ha⟩ := h.law.lift_surjective (f := g) (fun _ x => (p x).finite)
    (fun {_} x => (BShort.appSEPair e).surjective x)
  obtain ⟨k, b, hb⟩ := step h (m.pull _) (n.pull _) (p.pull _) ((pull (s.map a)).map f)
    ((pull (s.map a)).map g) (show Holds f g (π j ≫ s.map a) by rwa [h.comm])
    (by rw [← Functor.map_comp, z];rfl) ha
  exact ⟨k, a.trans b, by rw [← s.map_trans]; exact hb⟩

/-- Exactness in the filtered colimit of bundle categories. -/
public lemma bShort_iff :
    BShort ((pull (π i)).map f) ((pull (π i)).map g) ↔
    ∃ (j : ι) (a : i ≤ j), BShort ((pull (s.map a)).map f) ((pull (s.map a)).map g) := by
  constructor
  · intro e
    obtain ⟨j, a, ha⟩ := h.law.eq_hom m (f := f ≫ g) (g := 0) e.zero
    obtain ⟨k, b, hb⟩ := step' h (m.pull _) (n.pull _) (p.pull _) ((pull (s.map a)).map f)
      ((pull (s.map a)).map g) (show Holds f g (π j ≫ s.map a) by rwa [h.comm]) ha
    exact ⟨k, a.trans b, by rw [← s.map_trans]; exact hb⟩
  · rintro ⟨j, a, e⟩
    rw [← h.comm a]
    exact e.pull _

end OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit
