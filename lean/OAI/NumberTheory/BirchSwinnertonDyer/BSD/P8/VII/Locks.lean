module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Threshold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gyre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Form.TwistLocal

/-!
# Local Kummer conditions pull back for all sign twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common Common.CRep

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    [NumberField K] [Places K] [NumberField F] [Places F]
    (A : AV K)

local notation "i" => algebraMap K F

open scoped PlaceNorm in
private lemma split_pull (x : A.S1 d₂)
    (hx : A.bcSlice _ i x ∈ (A.toGS.bc i).selSlice _)
    (v : Place K) (j : F →ₐ[K] v.Completion) :
    A.Wet v x := by
  let w := v.ofLocal ((algebraMap v.Completion (AlgebraicClosure v.Completion)).comp j.toRingHom)
  have hj (z) : ‖j.toRingHom z‖ = w.abs z := by
    unfold w
    rw [Place.abs_ofLocal, RingHom.comp_apply, norm_algebraMap']
  let k := w.extend j.toRingHom hj
  have e : (k.comp (algebraMap F _)).comp i = algebraMap K _ := by
    rw [show k.comp _ = j.toRingHom from RingHom.ext (w.extend_algebraMap _ _)]
    exact j.comp_algebraMap
  have hw := (GS.sel_wet _ _).mp hx w
  rw [GS.Wet, GS.coast_twice, GS.coast_bcSlice] at hw
  rw [GS.Wet, GS.coast_bcSlice]
  exact A.galBcH1_eq_zero_of_factor ((algebraMap F w.Completion).comp i) _ k e hw

private lemma unram_pull (x : A.S1 d₂)
    (hx : A.bcSlice _ i x ∈ (A.toGS.bc i).selSlice _)
    (v : FPlace K) (good : (A.bc (algebraMap K v.Completion)).Good)
    (odd : ((2 : ℕ) : LocalRes v.Completion) ≠ 0)
    (hu : ∀ w : FPlace F, w.below K = v → w.ramificationIdx K = 1) :
    A.Wet (.finite v) x := by
  obtain ⟨w,hw⟩ : ∃ w : FPlace F, w.below K = v := ⟨_, v.below_over IsAlgClosed.lift⟩
  let := w.completionAlg hw
  have hh := (w.isCompletionTower hw).localRam_eq.trans (hu w hw)
  exact good.unram_pull odd hh _
    ((A.wet_tower _ (.finite w) _ (w.completionMap_algebraMap hw) x).mp
      ((GS.sel_wet _ _).mp hx (.finite w)))

variable {A} [IsGalois K F] {χ : BSDSpec.P8.VII.Char Gal(F/K)}

/-- Comparing the local conditions. -/
lemma Room.pull (r : Room A F) (p : SymPol A) (hp : Odd p.degree)
    (T : Form A χ) (x : T.B.S1 d₂)
    (hx : T.B.bcSlice _ i x ∈ (T.B.toGS.bc i).selSlice _) :
    x ∈ T.B.selSlice d₂ := by
  rw [GS.sel_wet]
  rintro (v | v)
  · rcases r.doors v with hs|⟨good, oddle, hu⟩
    · exact split_pull _ x hx _ hs.some
    have odd : ((2 : ℕ):LocalRes v.Completion) ≠ 0 := by
      have := v.charP_localRes
      exact fun e => oddle ((Nat.prime_dvd_prime_iff_eq v.p.property Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff _ v.p.val _).mp e))
    rcases hu with h0|h1
    · have h := Door.ramified T p hp v odd h0
      rw [GS.Wet, show T.B.bcSlice d₂ _ x = 0 from h.elim _ _, map_zero]
    · exact unram_pull _ x hx v (T.unram v odd good h1) odd h1
  · exact split_pull _ x hx _ (r.arch v).some

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
