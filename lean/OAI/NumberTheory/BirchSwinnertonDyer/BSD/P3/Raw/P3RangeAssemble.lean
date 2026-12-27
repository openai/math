module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Warm

/-!
# Final assembly of finite-coefficient comparison in actual mode

Stable Shapiro transfer, local globalization and sharp range via
omission. See also the formal-mode version.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

/-!
## Compact range from one bulk input
-/

section

variable {D : Sheet C} (live : (J : Set ℝ) ⊆ C.model.axes)
include live

private theorem shrink_compact {A : Atlas K S} (p : A.Partitions) (N : FRep (GalS K S))
    (big : ∀ L i, Stable.Room C L i → IsIso (A.alpha D L N i)) :
    Attains J.card (A.alpha D J N) := by
  obtain ⟨L, e, r⟩ := Atlas.larger live J.card
  rw [← funext (A.alpha_omit D e N)]
  exact (Attains.of_isIso (fun i l => big _ i (r.lower l))).comp
    ⟨p.isIso_compactOmit D e r.live N, p.mono_compactOmit D e r.live N⟩

lemma Bulk.rational_compact {N : FRep (GalS ℚ S)} (b : Bulk D N) :
    Attains J.card ((rational S).alpha D J N) :=
  shrink_compact live (rational_partitions S) N b.iso

lemma Bulk.geographic_compact
    {i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K}
    {h : FieldUnram ℚ K S} (r : Ref K) {N : FRep (GalS K S)}
    (b : Bulk D (N.coindRam i h)) :
    Attains J.card ((geographic i h r).alpha D J N) :=
  shrink_compact live (geographic_partitions i h r) N
    (fun L z room =>
      geographic.transfer_compact i h r N D L room.live z (by have := room.le; omega)
        (b.iso L z room))

end

namespace Atlas

variable {A : Atlas K S} {D : Sheet C}

private theorem finish
    (full : ∀ N : FRep (GalS K S), Admissible S N.obj → Attains J.card (A.alpha D J N))
    (low : ∀ w M, Attains (localRange J) (A.anyAlpha D J w M))
    (high : ∀ (v : FPlace K) (M : FRep (GalAbs (Place.finite v).Completion)),
      Nat.Coprime (Nat.card M.obj) v.p → Attains ((J.card : ℤ) - 1) (A.anyAlpha D J (.finite v) M)) :
    A.Comparison D J := by
  refine ⟨full, fun N n => ?_, low, high⟩
  have b : localRange J ≤ ↑J.card - 1 := min_le_right ..
  have c := full N n
  have g (w) : Attains (localRange J) (A.laurentAlpha D J N w) :=
    (A.attains_laurent_iff ..).mpr (low ..)
  have p : Attains (localRange J) (A.placesAlpha D J N) :=
    ⟨fun i l => (A.isIso_placesAlpha_iff_laurent ..).mpr
        (fun w => (g w.val).iso i l),
     fun i l => (A.mono_placesAlpha_iff_laurent ..).mpr
        (fun w => (g w.val).mono i l)⟩
  constructor
  · intro i l
    obtain ⟨j, rfl⟩ := show ∃ j, j + 1 = i from ⟨_, sub_add_cancel ..⟩
    have := p.iso j (by omega)
    exact ((N.obj.loc_exact₁ A.ref j).map D.PW).five
      ((N.obj.loc_exact₂ ..).map D.PW) ((N.obj.loc_exact₃ ..).map D.PW)
      (A.loc_exact₁ D J N j) (A.loc_exact₂ ..) (A.loc_exact₃ ..)
      _ _ _ _ _ (A.placesAlpha_toCompact ..) (A.alpha_fromCompact ..)
      (A.meroAlpha_loc ..) (A.placesAlpha_toCompact ..)
      inferInstance (c.iso _ (by omega)) (p.iso _ l) (c.mono _ (by omega))
  · intro i l
    obtain ⟨j, rfl⟩ := show ∃ j, j + 1 = i from ⟨_, sub_add_cancel ..⟩
    have := p.iso j (by omega)
    exact ((N.obj.loc_exact₁ A.ref j).map D.PW).four_mono
      ((N.obj.loc_exact₂ ..).map D.PW)
      (A.loc_exact₁ D J N j) (A.loc_exact₂ ..)
      _ _ _ _ (A.placesAlpha_toCompact ..) (A.alpha_fromCompact ..) (A.meroAlpha_loc ..)
      inferInstance (c.mono _ (by omega)) (p.mono _ l)

end Atlas

/-!
## Assemble
-/

variable (stable : ∀ ℓ, StableInput C ℓ)
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes)
include stable two live

open StableInput

lemma rational_assemble : (rational S).Comparison D J :=
  Atlas.finish
    (fun N n => (compact_stable stable two D N n).rational_compact live)
    (fun v M => (actualReach D).at_rational two live (min_le_right ..) v
      (input_low stable D v (min_le_left ..)) M (fun _ h => h))
    (fun v M m => (actualReach D).at_rational two live le_rfl _
      (input_high stable D v _) M (restrict_away _ m))

lemma geographic_assemble
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) :
    (geographic i h r).Comparison D J :=
  Atlas.finish
    (fun N n => (compact_stable stable two D _ (admissible_coind i h N n)).geographic_compact live r)
    (fun w M => (actualReach D).at_geographic two live (min_le_right ..) i h r w
      (input_low stable D _ (min_le_left ..)) M (fun _ h => h))
    (fun w M m => (actualReach D).at_geographic two live le_rfl i h r (.finite w)
      (input_high stable D (w.below ℚ) _) M (restrict_away _ (by rwa [FPlace.p_below])))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
