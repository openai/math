module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Sponsor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Cable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bonus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post

/-!
# Sponsoring the refined construction

We obtain an actual priced frame on the refined geometry, together with
a cable comparing it over ordinary poles with the integral studio. This is
for arbitrary finite coefficients killed by the given prime-power modulus.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut ENNReal

variable {I : Type} [Fintype I] [LinearOrder I]
variable {R : Realization} [R.World] {p : Nat.Primes}

namespace Sponsor

variable {z : ℝ} {ℓ : Nat.Primes}
variable {M : ModuleCat.{0} ℤ}

omit [Fintype I] [LinearOrder I] in
private lemma along : ((atlas Pole).rays I Seam).Along
    ((atlas (RefinedPole p)).rays I Seam) (embed p) :=
  fun i b x => ordTw_unary (RefinedPole p) i ((atlas Pole).ray b x)

variable [Finite M]

private lemma nn : 0 ≤ Real.log (Nat.card M) :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := M))

omit [R.World] in
private lemma receive_unit {m : ℕ} (S : Subring (End (R.Wmod m))) (k : m • 𝟙 M = 0) :
    elen ((Mic.receive k S).obj ((reps _).obj (vunit _))) =
      ENNReal.ofReal (Real.log (Nat.card M)) :=
  (elen_iso ((R.sat.applyReps (Mic.onRaw k S)).app (vunit _) ≪≫
    (Mic.cell k R _).unitIso)).trans (R.entropy_coeff M)

variable (N : Refinement R z ℓ p) (B : AxBlock (Refinement.Axis z) I) (n : ℕ)
variable (k : ℓ.val ^ n • 𝟙 M = 0)

private lemma quality :
    ∃ c, Eco (Mic.studio k ((N.fplus n).mat B)) c := by
  let F := Mic.receive k (N.palettePlus n B.s)
  have pos : 0 < mass (ordinary (RefinedPole p) R.ref) := by
    rw [RefinesPole.mass_ordinary]
    exact R.width_ref.symm ▸ R.b_pos
  have hp := (N.fplus n).priced_weigh B pos F _ nn (receive_unit _ k)
  refine ⟨_,⟨((N.fplus n).isSheaf B).push F, ?_,(N.frameBonus n B).push F,
    div_nonneg (nn (M := M)) (pow_nonneg pos.le (Fintype.card I))⟩⟩
  exact .of_weigh (((N.fplus n).frame B).push F) F hp (fun d _ => ⟨(Txn.push F _).app d⟩)

include N k in
private lemma construct : Nonempty (Sponsor R p B.ord M) := by
  obtain ⟨e⟩ := cable_of_txn (R.frame.isSheaf B.ord) ((N.fplus n).isSheaf B) along
    (N.pointTxn B n)
  obtain ⟨iso,comm⟩ := Mic.hookup k _ B.ord (N.reduce_mem B n) e
  obtain ⟨c,h⟩ := quality N B n k
  exact ⟨⟨_,c,h,Mic.turn k _,Mic.turn_id k _,Mic.turn_add k _,Mic.turn_comp k _,iso,comm⟩⟩

public theorem make (B : AxBlock (Refinement.Axis z) I)
    (k : ℓ.val ^ n • 𝟙 M = 0) : Nonempty (Sponsor R p B.ord M) :=
  construct (R.refining z ℓ p) B n k

end Sponsor
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
