module

import Mathlib.Algebra.Field.ZMod
public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Van
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sky
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Unit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ConstColim
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Probe
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.ClosedPB
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit

/-! # Acyclic test from closed fiber of a sky -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space IsLocalRing

public theorem Sky.test [Concrete] [IntegralBC] {ℓ : ℕ} [Fact ℓ.Prime]
    {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
    {X Y : Spc} [IsScheme X] [QcqsScheme Y]
    (p : etale.Pt X) (h : Sky etale p.x)
    {f : X ⟶ spec R} {v : Y ⟶ X} {g : Y ⟶ spec (ResidueField R)}
    (sq : IsPullback v g f (sp (residue R)))
    (z : ∀ M, Bijective ((Sh.const etale X M).pullH v 0))
    (van : ∀ i, Subsingleton ((Sh.const etale Y (Ab.ul (ZMod ℓ))).H (i+1)))
    (A : Sh etale X) (k : A.Killed ℓ) (a : A.Away f) :
    ∃ B : Sh etale X, B.Killed ℓ ∧ B.Away f ∧ (∀ i, Subsingleton (B.H i)) ∧
      ∃ b : A.Hom B, Injective (b.pt p) := by
  have ir : (residue R).IsIntegral := RingHom.isIntegral_of_surjective _ residue_surjective
  have hv := (integral_sp _ ir).base sq.flip
  have inj := pb_inj _ ir sq
  let q : etale.Pt (etale.space p.probe) := ⟨_,𝟙 _⟩
  let M := (A.pull p.x).H 0
  let C := Sh.const etale X M
  have kM : ∀ x : M, ℓ • x = 0 := (k.pull _).H _
  have kC : C.Killed ℓ := fun _ => kM
  refine ⟨(C.cutAway v).obj, kC.of_injective (C.cutAway v).injective, ?_, ?_, ?_⟩
  · intro r c
    obtain ⟨s,rfl⟩ := pb_lift _ ir sq r c
    exact C.cutAway_zero hv inj s
  · apply (C.pullH_iff_cutAway hv inj).mp
    rintro (_|i)
    · exact z _
    have l := h.zero _ ((A.pull p.x).split_vanish q (split_probe _ q)) i
    let := AddCommGroup.zmodModule kM
    have r := Sh.const_vanish (M := M) (S := etale) (X := Y) (n := i+1) (ZMod ℓ) (van i)
    exact ⟨fun _ _ _ => l.allEq ..,fun _ => ⟨0,r.allEq ..⟩⟩
  · obtain ⟨b, hb⟩ := h.inject A q
    refine ⟨(C.cutAway v).lift b ?_, fun _ _ e => hb (congrArg Subtype.val e)⟩
    intro r x
    by_cases t : ∃ s, Pt.map s v = r
    · obtain ⟨s,rfl⟩ := t
      rw [(a _ (pb_closed _ sq s)).allEq x 0, map_zero]
      exact AddSubgroup.zero_mem _
    · exact (IntegralBC.supported hv _ _ _ t).allEq _ _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
