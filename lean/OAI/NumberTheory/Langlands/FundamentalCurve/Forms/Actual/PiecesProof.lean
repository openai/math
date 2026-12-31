module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Pieces
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Partitions

/-!
# Splitting into constant pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open AG Space _root_.CategoryTheory

variable (k : Type) [Field k]

theorem pieces : Pieces k where
  split {R} z := by
    have ex (i : Set.range z) :
        ∃ e : R, ∀ p : PrimeSpectrum R, e ∉ p.asIdeal ↔ z p = i.val := by
      obtain ⟨e, he⟩ := PrimeSpectrum.isIdempotentElemEquivClopens.surjective
        ⟨_, z.isLocallyConstant.isClopen_fiber i.val⟩
      exact ⟨e, fun p => iff_of_eq (congrArg (fun U => p ∈ U) he)⟩
    choose e he using ex
    have hi (i : Set.range z) (p) : z (primeMap (toAway (e i)) p) = i.val :=
      (he i _).mp (isUnit_iff_primeMap.mp (isUnit_toAway _) p)
    refine ⟨fun i => AwayAlg (e i), fun i => toAway (e i), ring_bij _ ?_,
      fun i => LCQ.ext (hi i), ?_⟩
    · refine ⟨fun i => openImm_toAway _, ?_, ?_⟩
      · intro x
        obtain ⟨p, rfl⟩ := (ptSpec R).symm.surjective x
        let i : Set.range z := ⟨z p, p, rfl⟩
        obtain ⟨q, hq⟩ := exists_primeMap_toAway ((he i p).mpr rfl)
        exact ⟨i, (ptSpec _).symm q, by rw [ptMap_ptSpec_symm, hq]⟩
      · intro i j x y h
        apply Subtype.ext
        replace h := congrArg (ptSpec _) h
        rw [ptSpec_ptMap, ptSpec_ptMap] at h
        exact (hi i _).symm.trans ((congrArg z h).trans (hi j _))
    · intro S _ g c hc
      have h (p : PrimeSpectrum S) : z (primeMap g p) = c :=
        congrArg (fun z' : LCQ S => z' p) hc
      let i : Set.range z := ⟨c, _, h (Classical.ofNonempty)⟩
      obtain ⟨l, hl⟩ := exists_liftAway (e i) g
        (isUnit_iff_primeMap.mpr fun p => (he i _).mpr (h p))
      exact ⟨i, l, rfl, hl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
