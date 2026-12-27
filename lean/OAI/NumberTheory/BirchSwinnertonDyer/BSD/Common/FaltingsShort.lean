module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
public import Mathlib.Algebra.Module.ZMod

/-!
# Torsion-level Galois representations

Here `G.Short n` is geometric n-torsion and `G.ρₙ n` acts via linear equivalences.
Galois action is the same as on all geometric points by definition.
The construction and functoriality parallel `G.Tp` in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS`.

See `GS.residual_faltings` for Faltings' theorem here and `AV/Inertia.lean`
for ramification and purity at prime levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Common

instance {A : Type*} [AddCommGroup A] {n : ℕ} : Module (ZMod n) (ntors A n) :=
  AddCommGroup.zmodModule ntors.smul

namespace GS

variable {K : Type} [Field K]

/-- Geometric n-torsion. -/
abbrev Short (G : GS K) (n : ℕ) : Type := ntors (G.pts (AlgebraicClosure K)) n

variable (G : GS K) (n : ℕ)

/-- Galois action on geometric n-torsion. -/
def ρₙ : GalAbs K →* (G.Short n ≃ₗ[ZMod n] G.Short n) where
  toFun σ :=
    let f (τ : GalAbs K) : G.Short n →ₗ[ZMod n] G.Short n :=
      (ntors.map n (DistribSMul.toAddMonoidHom _ τ)).toZModLinearMap n
    .ofLinearMap (f σ) (f σ⁻¹)
      (LinearMap.ext fun x => Subtype.ext (smul_inv_smul σ x.1))
      (LinearMap.ext fun x => Subtype.ext (inv_smul_smul σ x.1))
  map_one' := LinearEquiv.ext fun x => Subtype.ext (one_smul (GalAbs K) x.1)
  map_mul' σ τ := LinearEquiv.ext fun x => Subtype.ext (mul_smul σ τ x.1)

@[simp] lemma val_ρₙ (σ : GalAbs K) (x : G.Short n) :
    (G.ρₙ n σ x).val = σ • x.val := rfl

-- Finiteness: via the `ntors` instance in `GS/Finite.lean`.
lemma lc_ρₙ [G.FiniteType] [G.IsSmooth] [NeZero (n : K)] :
    IsLocallyConstant (G.ρₙ n) := by
  have h : ∀ᶠ σ in nhds (1 : GalAbs K), ∀ x : G.Short n, σ • x.val = x.val :=
    eventually_all.mpr fun x => G.gal_eventually_smul x.val
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ht : Tendsto (fun τ => σ⁻¹ * τ) (nhds σ) (nhds 1) := by
    rw [← inv_mul_cancel σ]
    exact tendsto_const_nhds.mul tendsto_id
  filter_upwards [ht.eventually h] with τ hτ
  have he : G.ρₙ n (σ⁻¹ * τ) = 1 := LinearEquiv.ext fun x => Subtype.ext (hτ x)
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at he

lemma card_short [G.IsAV] [NeZero (n : K)] :
    Nat.card (G.Short n) = n ^ (2 * G.dim) := by
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) n
  exact G.card_ntors _ n

lemma finrank_short [G.IsAV] [hp : Fact n.Prime] [NeZero (n : K)] :
    Module.finrank (ZMod n) (G.Short n) = 2 * G.dim := by
  have e := Module.natCard_eq_pow_finrank (K := ZMod n) (V := G.Short n)
  rw [Nat.card_zmod, G.card_short] at e
  exact (pow_right_strictMono₀ hp.out.one_lt).injective e.symm

variable {G} {H I : GS K}

/-- Action of a morphism on geometric n-torsion. -/
def NatHom.short (f : G ⟶ H) (n : ℕ) : G.Short n →ₗ[ZMod n] H.Short n :=
  (ntors.map n (f.onPts _)).toZModLinearMap n

@[simp] lemma val_short (f : G ⟶ H) (x : G.Short n) :
    (f.short n x).val = f.onPts _ x.val := rfl

lemma short_ρₙ (f : G ⟶ H) (σ : GalAbs K) (x : G.Short n) :
    f.short n (G.ρₙ n σ x) = H.ρₙ n σ (f.short n x) :=
  Subtype.ext (f.onPts_smul σ x.val)

@[simp] lemma short_id : (𝟙 G : G ⟶ G).short n = LinearMap.id := rfl

@[simp] lemma short_comp (f : G ⟶ H) (g : H ⟶ I) :
    (f ≫ g).short n = g.short n ∘ₗ f.short n := rfl

@[simp] lemma short_zero : (0 : G ⟶ H).short n = 0 := rfl

@[simp] lemma short_add (f g : G ⟶ H) :
    (f + g).short n = f.short n + g.short n := rfl

/-- `short`, as additive map on Hom. -/
def shortHom : (G ⟶ H) →+ (G.Short n →ₗ[ZMod n] H.Short n) where
  toFun f := f.short n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma shortHom_apply (f : G ⟶ H) : shortHom n f = f.short n := rfl

/-- Action on geometric n-torsion as a representation of the endomorphism ring. -/
def shortEnd : End G →+* Module.End (ZMod n) (G.Short n) where
  __ := shortHom n
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma shortEnd_apply (u : End G) : shortEnd n u = u.short n := rfl

@[simp] lemma short_neg (f : G ⟶ H) : (-f).short n = -f.short n := map_neg (shortHom n) _

@[simp] lemma short_sub (f g : G ⟶ H) :
    (f - g).short n = f.short n - g.short n :=
  map_sub (shortHom n) f g

@[simp] lemma short_nsmul (f : G ⟶ H) (m : ℕ) :
    (m • f).short n = m • f.short n :=
  map_nsmul (shortHom n) m f

@[simp] lemma short_zsmul (f : G ⟶ H) (m : ℤ) :
    (m • f).short n = m • f.short n :=
  map_zsmul (shortHom n) m f

/-- Isomorphism on geometric n-torsion. -/
def shortEquiv (e : G ≅ H) : G.Short n ≃ₗ[ZMod n] H.Short n :=
  .ofLinearMap (e.hom.short n) (e.inv.short n)
    (by rw [← short_comp, e.inv_hom_id, short_id])
    (by rw [← short_comp, e.hom_inv_id, short_id])

lemma shortEquiv_apply (e : G ≅ H) (x : G.Short n) :
    shortEquiv n e x = e.hom.short n x := rfl

@[simp] lemma shortEquiv_symm (e : G ≅ H) : (shortEquiv n e).symm = shortEquiv n e.symm := rfl

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
