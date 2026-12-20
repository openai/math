module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

public section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
    {A B C : X.Mod} {i : A.Hom B} {p : B.Hom C}

lemma ShortExact.vb_right (h : ShortExact i p) (ha : A.QC) (hb : B.VB)
    (hi : ∀ x, ∃ r, r ∘ₗ i x = LinearMap.id) : C.VB := by
  intro x
  have := (hb x).free
  obtain ⟨l,e⟩ := (((h.exact x).split_tfae (h.inj x) (h.surj x)).out 2 1).mp (hi x)
  have : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  exact (h.fp_right ha hb.fp x).vbAt_of_flat (.of_retract l _ e)

lemma Hom.exists_coker_vb (i : A.Hom B) (ha : A.QC) (hb : B.VB)
    (hi : ∀ x, ∃ r, r ∘ₗ i x = LinearMap.id) :
    ∃ (C : X.Mod) (p : B.Hom C), C.VB ∧ ShortExact i p := by
  have hi' (x) : Injective (i x) := by
    obtain ⟨r,e⟩ := hi x
    exact LeftInverse.injective (g := r) (fun m => DFunLike.congr_fun e m)
  have h := i.shortExact_coker hi'
  exact ⟨_, _, h.vb_right ha hb hi, h⟩

end OAI.NumberTheory.Transcendence.ModSh
