module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vanish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Bow

/-!
# Final assembly of finite-coefficient comparison in formal mode

Feed the rational stable range comparison through type change,
then through the same range machinery as in actual mode.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

lemma Bulk.fiso {N : FRep (GalS ℚ S)} {D : Sheet C} (b : Bulk D N)
    (L : Finset ℝ) (n) (r : Stable.Room C L (n+1)) :
    IsIso ((rational S).alphaC .f D L N n) :=
  have ne := Finset.card_pos.mp (by have := r.ten; omega : 0 < L.card)
  (Atlas.pass_compact (rational_partitions S) (vanish_rational D) r.live ne
    (n+1) (by have := r.le; omega) N b.adm
    (.of_isIso (fun i hi => b.iso L i (r.lower hi)))
  ).iso n (by omega)

/-!
## Compact range from one bulk input
-/

section

variable {D : Sheet C} (live : (J : Set ℝ) ⊆ C.model.axes)
include live

private theorem shrink_fcompact {A : Atlas K S} (p : A.Partitions) (N : FRep (GalS K S))
    (big : ∀ L i, Stable.Room C L (i+1) → IsIso (A.alphaC .f D L N i)) :
    Attains J.card (A.alphaC .f D J N) := by
  obtain ⟨L, e, r⟩ := Atlas.larger live (J.card+1)
  rw [← funext (A.alpha_omitC .f D e N)]
  exact (Attains.of_isIso (fun i l => big _ i (r.lower (by omega)))).comp
    ⟨p.isIso_compactOmitC .f D e r.live N, p.mono_compactOmitC .f D e r.live N⟩

lemma Bulk.rational_fcompact {N : FRep (GalS ℚ S)} (b : Bulk D N) :
    Attains J.card ((rational S).alphaC .f D J N) :=
  shrink_fcompact live (rational_partitions S) N b.fiso

lemma Bulk.geographic_fcompact
    {i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K}
    {h : FieldUnram ℚ K S} (r : Ref K) {N : FRep (GalS K S)}
    (b : Bulk D (N.coindRam i h)) :
    Attains J.card ((geographic i h r).alphaC .f D J N) :=
  shrink_fcompact live (geographic_partitions i h r) N
    (fun L z room =>
      geographic.transfer_compactC i h r N .f D L room.live z (by have := room.le; omega)
        (b.fiso L z room))

end

/-!
## Assemble
-/

variable (stable : ∀ ℓ, StableInput C ℓ)
    (two : ⟨2, Nat.prime_two⟩ ∈ S)
    (D : Sheet C)

open StableInput

include stable in
private lemma finput (v : Place ℚ) {a} (b : a ≤ 2) : (formalReach D).Input v id a :=
  fun T two hv L r N h =>
    have ten := r.ten
    have ne := Finset.card_pos.mp (by omega : 0 < L.card)
    have actual := low_stable stable two D N h L (r.low (by omega)) ⟨v,hv⟩
    have := actual.iso 1 (by decide)
    let B : Recovery.Block C := ⟨L,r.live,by omega⟩
    -- Replay recovery with the correction criterion (now automatic
    -- since the actual comparisons are already known).
    have one := Recovery.Scene.mono_ba (B:=B) (M:=N) (D:=D)
      (show 4 ≤ L.card by omega) hv (Recovery.Scene.openBar_of_epi hv
        (inferInstanceAs (Epi ((rational T).laurentAlpha D L N v 1))))
    ((rational T).attains_laurent_iffF ..).mp
      ((Atlas.pass_laurent (vanish_rational D) r.live ne ten v N one actual).lower b)

variable (live : (J : Set ℝ) ⊆ C.model.axes)
include live

include stable two

lemma rational_fassemble : (rational S).FComparison D J :=
  Atlas.of_compact_any
    (fun N n => (compact_stable stable two D N n).rational_fcompact live)
    (fun v M => (formalReach D).at_rational two live (min_le_right ..) v
      (finput stable D v (min_le_left ..)) M (fun _ h => h))

lemma geographic_fassemble
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) :
    (geographic i h r).FComparison D J :=
  Atlas.of_compact_any
    (fun N n => (compact_stable stable two D _ (admissible_coind i h N n)).geographic_fcompact live r)
    (fun w M => (formalReach D).at_geographic two live (min_le_right ..) i h r w
      (finput stable D _ (min_le_left ..)) M (fun _ h => h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
