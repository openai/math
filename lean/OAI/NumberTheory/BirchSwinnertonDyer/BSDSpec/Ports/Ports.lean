module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.VIII
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Modulus
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorArtin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ServiceB
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Restricted
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.RestrictedUnique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good

/-!
# Modulus by restricted torsion
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open BSD Common P4 P4.Spec Abelian

private lemma center_unique {X : Machine} {P : Pantry X.M} {S A ha b τ τ'}
    (h : P.center X S A ha b τ) (h' : P.center X S A ha b τ') : τ = τ' :=
  let ⟨_,_,k⟩ := h
  let ⟨_,_,k'⟩ := h'
  k.unique k'

public theorem paperVIII (B : Basin) : PaperVIII (machine B) pantry := by
  intro X hX
  let A : AV ℚ := hX.av
  change ∀ (b : A.spec.Coeff), _
  intro b hb
  refine ⟨projectionOk A b hb, fun D hD => ?_⟩
  obtain rfl := (isProj_iff A b hb D).mp hD
  erw [projRank_eq A]
  have hb' := hb.map (coeffEquiv A.toGS)
  obtain ⟨c,hc,hm⟩ := BSD.P8.projected_leading _ _ hb'
  refine ⟨P8.leading_unique _ _ ⟨c,hc⟩, fun S hs hx => ?_⟩
  obtain ⟨hg,-,hac,hgerm,hn,hnorm⟩ :=
    hm B S hs ((Entry.av_iff _ _).mpr ((goodOutside_qq A _).mp hx))
  let τ := P3.Dyad.τ (BSD.P8.restricted B A hs hg hb')
  have hτ : pantry.center (machine B) S A.spec A.spec_isAV b τ :=
    (center_iff B S A b _).mpr
      ⟨hs,hg,restricted' B hs hg (hb'.map A.Gact) hac⟩
  rw [gap_ofCovariant]
  refine ⟨hn, ⟨τ,hτ,fun _ h => center_unique h hτ⟩, fun t ht => ?_⟩
  rw [center_unique ht hτ]
  constructor
  · obtain ⟨f,hf,hf0,hφ⟩ := hgerm
    refine ⟨f,hf,hf0,?_⟩
    have he : pantry.marked (machine B) X hX b S = marked B A (coeffEquiv _ b) S :=
      marked_at B A b S
    rw [he]
    simp only [zero_mul, zero_add]
    exact hφ
  · intro d hd
    rw [← (hc.unique ((P8.leading_iff ..).mp hd)).2]
    exact hnorm

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
