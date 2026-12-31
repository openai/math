module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.EtaleAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.AIC

/-! # Smooth proper BC supplies specialization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open NumberTheory.Langlands.AG CategoryTheory IsLocalRing Space Function Cohomology

variable [Cohomology]

/-- Rational smooth proper specialization here in the geometry we need. -/
def SPBC : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
    [IsAlgClosed (ResidueField R)] {K : Type} [Field K] [IsAlgClosed K]
    {X : Var R} {Y : Var K} {d} (_ : FibersPureDim X.obj.hom d)
    {f : R →+* K} (y : X.BaseOver f Y)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : ResidueField R)] (i : ℕ),
      Bijective (act ℓ i y.top)

variable [FiniteDimensionality]

namespace SPBC

open NumberTheory.Langlands

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X : Var R} {M : Var S} {f : R →+* S} (m : X.BaseOver f M)

omit [Cohomology] [FiniteDimensionality] in
private def turn (σ : S →+* S) (hσ : σ.comp f = f) :
    M.obj.left ⟶ M.obj.left :=
  m.sq.lift m.top (M.obj.hom ≫ sp σ) (by
    rw [Category.assoc, ← sp_comp, hσ]; exact m.sq.w)

private lemma leg [IsLocalRing S] [StrictLocal S] [IsAlgClosed (ResidueField S)]
    (h : SPBC) {d} (hd : FibersPureDim M.obj.hom d)
    {Y : Var T} {g : R →+* T} (y : X.BaseOver g Y)
    {K : Type} [Field K] [Algebra T K] [IsAlgClosed K]
    (w : S →+* K) (hw : w.comp f = (algebraMap _ _).comp g)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)] [NeZero (ℓ : ResidueField S)] (i : ℕ) :
    ∃ e : space ℓ i M.obj.left ≃ₗ[ℚ_[ℓ]] Y.realization ℓ i K,
      (∀ t, Matches e (act ℓ i (m.lift t).left) (Var.pull ℓ i K (y.lift t)).toLinearMap) ∧
      (∀ σ hσ (τ : K ≃ₐ[T] K), (τ : K →+* K).comp w = w.comp σ →
        Matches e (act ℓ i (turn m σ hσ)) ((Y.realization ..).ρ τ)) := by
  let b := Y.changeOver (algebraMap _ K)
  obtain ⟨c, hc⟩ := m.factor (y.trans b) hw
  change c.top ≫ m.top = b.top ≫ y.top at hc
  let e := LinearEquiv.ofBijective _ (h hd c ℓ i)
  have step (a t) (hat : c.top ≫ a = t ≫ c.top) :
      Matches e (act ℓ i a) (act ℓ i t) := by
    have he := congrArg (act ℓ i) hat
    rw [act_comp, act_comp] at he
    exact LinearMap.congr_fun he
  refine ⟨e.trans (Y.actual ℓ i K).symm, ?_, ?_⟩
  · intro t
    let u := Var.fiberMap K (y.lift t)
    refine (step _ u (m.sq.hom_ext ?_ ?_)).trans (Y.actual_pull ℓ i K (y.lift t)).symm
    · erw [Category.assoc, Category.assoc, hc, m.lift_top, ← Category.assoc, hc,
        Category.assoc, ← y.lift_top]
      rfl
    · erw [Category.assoc, Category.assoc, Over.w, c.sq.w]
      rfl
  · intro σ hσ τ hτ
    let u := Y.galMap τ
    refine (step _ u (m.sq.hom_ext ?_ ?_)).trans (Y.actual_gal ℓ i K τ).symm
    · unfold turn
      erw [Category.assoc, Category.assoc, m.sq.lift_fst, hc]
      rfl
    · unfold turn
      erw [Category.assoc, Category.assoc, m.sq.lift_snd, ← Category.assoc, c.sq.w,
        Category.assoc, ← sp_comp, ← hτ]
      rfl

end

/-- Work over integers of the algebraic closure as strict local base:
the two specialization legs from the total cohomology are isomorphisms.
The action of a decomposition-group element is seen on both using
its action on the total space. -/
lemma comparison (h : SPBC) : Comparison := by
  constructor
  intro K _ _ _ _ X Y Z y z d hd ℓ _ _ i
  let L := AlgClosure K
  have : StrictLocal (integers L) :=
    StrictLocal.of_aic L Subtype.val_injective (fun x hx =>
      ⟨⟨x, (integers.isIntegral_iff x).mp hx⟩, rfl⟩)
  let f := algebraMap (integers K) (integers L)
  let m := X.changeOver f
  have dim := (family_dim y hd).base m.sq
  obtain ⟨a, ag, aa⟩ := leg m h dim y (algebraMap _ L)
    (RingHom.ext (fun x => integers.coe_algebraMap L x)) ℓ i
  obtain ⟨b, bg, bs⟩ := leg m h dim z (residue _)
    (RingHom.ext (fun x => (ResidueField.algebraMap_residue x).symm)) ℓ i
  refine ⟨(a.symm.trans b).baseChange .., ?_, fun g => ((ag g).symm.trans (bg g)).base _⟩
  intro σ
  let τ := integers.gal _ _ σ
  have E : (τ : _ →+* _).comp f = f := RingHom.ext τ.commutes
  have A := aa τ E σ (RingHom.ext fun _ => (integers.coe_gal ..).symm)
  have B := bs τ E (residueGal _ _ σ) (RingHom.ext fun _ => residueGal_residue ..)
  exact (A.symm.trans B).base _

end SPBC
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
