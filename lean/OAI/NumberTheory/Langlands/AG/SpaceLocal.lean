module

public import OAI.NumberTheory.Langlands.AG.SpaceNear

/-!
# Local equality and local membership
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space

variable {X Y : Space k} {x y z : X A}

namespace LocEq

@[refl] lemma refl (x : X A) : LocEq x x :=
  ZLocal.of_forall fun _ => rfl

lemma of_eq (e : x = y) : LocEq x y := by cases e; exact refl _

@[symm] lemma symm (h : LocEq x y) : LocEq y x :=
  h.mono fun _ h => h.symm

lemma trans (h : LocEq x y) (h' : LocEq y z) : LocEq x z :=
  (h.and h').mono fun _ h => h.1.trans h.2

lemma map (h : LocEq x y) (φ : A ⟶ B) :
    LocEq (X.map φ x) (X.map φ y) :=
  (h.base φ).mono fun _ h => by simpa only [map_comp] using h

lemma app (h : LocEq x y) (f : X ⟶ Y) :
    LocEq (f.app x) (f.app y) :=
  h.mono fun _ h => by rw [← f.naturality, h, f.naturality]

lemma of_local (h : ZLocal A (fun φ => LocEq (X.map φ x) (X.map φ y))) :
    LocEq x y :=
  h.bind fun _ h => h.mono fun _ h => by simpa only [map_comp]

lemma eq [ZariskiSep X] (h : LocEq x y) : x = y :=
  ZariskiSep.eq_of_locEq h

lemma eq_of_localRing [IsLocalRing A] (h : LocEq x y) : x = y := by
  simpa only [map_id] using h.localRing

end LocEq

namespace Subsp

variable {S T : Subsp X}


lemma localMem_of_mem (S : Subsp X) (h : S.mem x) : S.LocalMem x :=
  ZLocal.of_forall fun φ => S.map φ h

namespace LocalMem

lemma of_le (h : S.LocalMem x) (e : S ≤ T) : T.LocalMem x :=
  h.mono fun _ h => e h

lemma of_locEq (h : S.LocalMem x) (e : LocEq x y) : S.LocalMem y :=
  (h.and e).mono fun _ h => h.2 ▸ h.1

lemma map (h : S.LocalMem x) (φ : A ⟶ B) : S.LocalMem (X.map φ x) :=
  (h.base φ).mono fun _ h => by rwa [← map_comp]

lemma of_local (h : ZLocal A (fun φ => S.LocalMem (X.map φ x))) :
    S.LocalMem x :=
  h.bind fun _ h => h.mono fun _ h => by rwa [map_comp]

lemma mem_of_localRing [IsLocalRing A] (h : S.LocalMem x) : S.mem x := by
  simpa only [map_id] using h.localRing

end LocalMem

lemma localMem_preimage (T : Subsp Y) (f : X ⟶ Y) (x : X A) :
    (T.preimage f).LocalMem x ↔ T.LocalMem (f.app x) := by
  simp only [LocalMem, preimage_mem, Hom.naturality]

lemma Covering.preimage (h : S.Covering) (f : Y ⟶ X) : (S.preimage f).Covering :=
  fun _ y => (localMem_preimage S f y).mpr (h _)

lemma Saturated.preimage (h : S.Saturated) (f : Y ⟶ X) : (S.preimage f).Saturated :=
  fun _ y hy => h ((localMem_preimage S f y).mp hy)


lemma covering_spec (S : Subsp (Spec A)) :
    S.Covering ↔ ZLocal A S.mem :=
  ⟨fun h => h (𝟙 A), fun h _ φ => h.base φ⟩

lemma localMem_iff (S : Subsp X) (x : X A) :
    S.LocalMem x ↔ (S.preimage (ofPoint x)).Covering :=
  (covering_spec (S.preimage (ofPoint x))).symm

lemma covering_iff (S : Subsp (Spec A)) :
    S.Covering ↔ ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, S.mem (toAway s) := by
  rw [covering_spec]
  refine ⟨fun h p => (h p).exists_away, fun h p => ?_⟩
  obtain ⟨s, hs, h⟩ := h p
  exact .of_away hs fun ψ => S.map ψ h

/-- Saturation for the Zariski topology. -/
@[simps]
def saturate (S : Subsp X) : Subsp X where
  mem := S.LocalMem
  map φ _ h := h.map φ

lemma saturated_saturate (S : Subsp X) : S.saturate.Saturated :=
  fun _ _ => LocalMem.of_local

lemma le_saturate (S : Subsp X) : S ≤ S.saturate :=
  fun _ _ => S.localMem_of_mem

lemma saturate_mono (h : S ≤ T) : S.saturate ≤ T.saturate :=
  fun _ _ hx => LocalMem.of_le hx h

lemma saturated_iff (S : Subsp X) : S.Saturated ↔ S.saturate ≤ S :=
  Iff.rfl

end Subsp
end OAI.NumberTheory.Langlands.AG
