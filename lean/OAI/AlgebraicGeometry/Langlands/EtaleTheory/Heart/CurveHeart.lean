module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DiagonalBeat
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Basis
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Assembling the curve constructibility theorem

The only missing input here is the first Chern class over spaces with a primitive root.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Sh Curve

/-- First Chern class, in bases for the Tate twist. -/
structure Heart where
  c {ℓ : ℕ} [Fact ℓ.Prime] {X : Spc} [IsScheme X] (b : Mu.Basis X ℓ) :
    Pic X →+ (residue etale X ℓ).H 2
  nom {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Spc} [IsScheme X] [IsScheme Y]
    (b : Mu.Basis X ℓ) (f : Y ⟶ X) (x) :
    (residue etale X ℓ).pullH f 2 (c b x) = c (b.pull f) (Pic.pull f x)
  ker {ℓ : ℕ} [Fact ℓ.Prime] {X : Spc} [IsScheme X] (b : Mu.Basis X ℓ) (x) :
    c b x = 0 → ∃ y, x = ℓ • y

namespace Heart

variable [CurveAPI] {ℓ : ℕ} [Fact ℓ.Prime] {X C : Spc}
variable {K : Type} [Field K] [IsAlgClosed K] (w : Heart)

omit [CurveAPI] in
private lemma scheme [IsScheme X] {f : C ⟶ X} (h : Curve f) : IsScheme C :=
  h.proper.finiteType.locallyFiniteType.representable.scheme

private lemma beat [IsScheme C] {f : C ⟶ spec K} [IsScheme (pb f f)]
    (h : Curve f) (b : Mu.Basis (pb f f) ℓ) :
    Residue.Beat (w.c b (ofDivisor (diagonal f))) := by
  constructor
  · intro U j hj d
    have := (show LocallyFiniteType j from hj.locally _).representable.scheme
    refine (w.nom b j _).trans ?_
    rw [(h.fst f).off rfl j d,map_zero]
    rfl
  · intro s e i l r hi
    have d := (w.nom b i _).symm.trans hi
    rw [h.slice e l r] at d
    obtain ⟨y,hy⟩ := w.ker _ _ d
    exact (Fact.out (p := ℓ.Prime)).not_dvd_one
      (h.order_general e ((one_smul ℕ _).trans hy))

variable [Concrete] [ResidueKunneth] [ProperBC]
include w

private lemma bounded [IsScheme X] {f : C ⟶ X} (h : Curve f) (b : Mu.Basis X ℓ) (i) :
    ((residue etale C ℓ).image f i).LocBounded ∧ (2 < i → ((residue etale C ℓ).image f i).Blank) := by
  have := scheme h
  have := scheme (h.fst f)
  let d := b.pull (double f)
  apply (residueDouble f ℓ).bounded (killed_residue _ _ ℓ)
    (ProperBC.mod_prime h.proper (killed_residue _ _ ℓ) b.inv)
    (ProperBC.mod_prime (show Proper (double f) from (h.fst f).proper.comp h.proper)
      (killed_residue _ _ ℓ) b.inv)
    (w.c d (ofDivisor (diagonal f)))
  intro q D r g sq
  have : IsScheme (etale.space q.probe) := inferInstanceAs (IsScheme (spec q.F))
  have hg := h.base sq
  have := scheme hg
  have := scheme (hg.fst g)
  have : NeZero (ℓ : q.F) := ⟨b.inv q⟩
  rw [w.nom,h.diagonal_base sq]
  exact (w.beat (K := q.F) hg _).wide hg.proper

theorem curveBeam : CurveBeam where
  beam {C X _ f} h {ℓ _} inv := by
    apply Beam.of_locBounded
    intro q
    obtain ⟨U,u,hu,⟨b⟩,p,e⟩ := Mu.near_basis q (inv q)
    have := (Concrete.et hu).smooth.locallyFinitePresentation.locallyFiniteType.representable.scheme
    exact ⟨U,u,hu,w.bounded (h.snd u) b,p,e⟩
  top {C K _ _ f} h hc {ℓ _} inv := by
    have := scheme h
    have := scheme (h.fst f)
    have : NeZero (ℓ : K) := ⟨inv ⟨GeoFld.of K,𝟙 _⟩⟩
    obtain ⟨ζ,s⟩ := Mu.primitive_exists ℓ this.out
    exact (w.beat h ((Mu.Basis.ofRoot ζ s).pull (double f))).top h.proper hc

end Heart
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
