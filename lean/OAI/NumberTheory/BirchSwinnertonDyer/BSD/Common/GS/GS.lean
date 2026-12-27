module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic

/-!
# Tate module representations

Integral, rational and complex versions. Also their functoriality on
morphisms, additively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation
namespace BSD.Common.GS

variable {K : Type} [Field K]

variable {G H I : GS K}

abbrev Tp (G : GS K) (p : Nat.Primes) := Tate p (G.pts (AlgebraicClosure K))

abbrev Vp (G : GS K) (p : Nat.Primes) := ℚ_[p] ⊗[ℤ_[p]] G.Tp p

abbrev VpC (G : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] := ℂ ⊗[ℚ_[p]] G.Vp p

/-- Galois representation on the Tate module of a commutative group scheme. -/
def ρT (G : GS K) (p : Nat.Primes) : Representation ℤ_[p] (GalAbs K) (G.Tp p) :=
  Tate.rep (Representation.ofDistribMulAction ℤ _ _)

@[simp] theorem ρT_apply_apply (p : Nat.Primes) (σ : GalAbs K) (x : G.Tp p) (n : ℕ) :
    G.ρT p σ x n = σ • x n := rfl

/-- Rational Tate module representation. -/
abbrev ρV (G : GS K) (p : Nat.Primes) : Representation ℚ_[p] (GalAbs K) (G.Vp p) :=
  (G.ρT p).baseChange ℚ_[p]

/-- Via a chosen embedding in ℂ. -/
abbrev ρVC (G : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    Representation ℂ (GalAbs K) (G.VpC p) :=
  (G.ρV p).baseChange ℂ

@[simp] theorem ρV_tmul (p : Nat.Primes) (σ : GalAbs K) (a : ℚ_[p]) (x : G.Tp p) :
    G.ρV p σ (a ⊗ₜ x) = a ⊗ₜ G.ρT p σ x := rfl

@[simp] theorem ρVC_tmul (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (σ : GalAbs K)
    (a : ℂ) (x : G.Vp p) :
    G.ρVC p σ (a ⊗ₜ x) = a ⊗ₜ G.ρV p σ x := rfl

section

/-- Morphism on integral Tate modules. -/
def NatHom.onTp (f : G ⟶ H) (p : Nat.Primes) : G.Tp p →ₗ[ℤ_[p]] H.Tp p :=
  Tate.map (f.onPts _)

variable (p : Nat.Primes)

@[simp] theorem onTp_apply (f : G ⟶ H) (x : G.Tp p) (n : ℕ) :
    f.onTp p x n = (f.onPts _) (x n) := rfl

@[simp] theorem onTp_comp (f : G ⟶ H) (g : H ⟶ I) :
    (f ≫ g).onTp p = g.onTp p ∘ₗ f.onTp p := rfl

@[simp] theorem onTp_id : (𝟙 G : G ⟶ G).onTp p = LinearMap.id := rfl

@[simp] theorem onTp_add (f g : G ⟶ H) :
    (f + g).onTp p = f.onTp p + g.onTp p := rfl

@[simp] theorem onTp_zero : (0 : G ⟶ H).onTp p = 0 := rfl

theorem onTp_comm (f : G ⟶ H) (σ : GalAbs K) :
    f.onTp p ∘ₗ G.ρT p σ = H.ρT p σ ∘ₗ f.onTp p := by
  ext x n
  exact f.onPts_smul σ (x n)

theorem onTp_intertwines (f : G ⟶ H) (σ : GalAbs K) (x : G.Tp p) :
    f.onTp p (G.ρT p σ x) = H.ρT p σ (f.onTp p x) :=
  LinearMap.congr_fun (onTp_comm p f σ) x

end

section

/-- Morphism on rational Tate modules. -/
def NatHom.onVp (f : G ⟶ H) (p : Nat.Primes) : G.Vp p →ₗ[ℚ_[p]] H.Vp p :=
  (f.onTp p).baseChange ℚ_[p]

variable (p : Nat.Primes)

@[simp] theorem onVp_tmul (f : G ⟶ H) (a : ℚ_[p]) (x : G.Tp p) :
    f.onVp p (a ⊗ₜ x) = a ⊗ₜ (f.onTp p x) := rfl

@[simp] theorem onVp_comp (f : G ⟶ H) (g : H ⟶ I) :
    (f ≫ g).onVp p = g.onVp p ∘ₗ f.onVp p := by
  unfold NatHom.onVp
  rw [onTp_comp, LinearMap.baseChange_comp]

@[simp] theorem onVp_id : (𝟙 G : G ⟶ G).onVp p = LinearMap.id := by
  unfold NatHom.onVp
  rw [onTp_id, LinearMap.baseChange_id]

@[simp] theorem onVp_add (f g : G ⟶ H) :
    (f + g).onVp p = f.onVp p + g.onVp p := by
  unfold NatHom.onVp
  rw [onTp_add, LinearMap.baseChange_add]

@[simp] theorem onVp_zero : (0 : G ⟶ H).onVp p = 0 := by
  unfold NatHom.onVp
  rw [onTp_zero, LinearMap.baseChange_zero]

theorem onVp_comm (f : G ⟶ H) (σ : GalAbs K) :
    f.onVp p ∘ₗ G.ρV p σ = H.ρV p σ ∘ₗ f.onVp p := by
  unfold NatHom.onVp ρV
  rw [Representation.baseChange_apply, Representation.baseChange_apply,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, onTp_comm]

theorem onVp_intertwines (f : G ⟶ H) (σ : GalAbs K) (x : G.Vp p) :
    f.onVp p (G.ρV p σ x) = H.ρV p σ (f.onVp p x) :=
  LinearMap.congr_fun (onVp_comm p f σ) x

end

section

/-- Morphism on complex Tate modules. -/
def NatHom.onVpC (f : G ⟶ H) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    G.VpC p →ₗ[ℂ] H.VpC p :=
  (f.onVp p).baseChange ℂ

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

@[simp] theorem onVpC_tmul (f : G ⟶ H) (a : ℂ) (x : G.Vp p) :
    f.onVpC p (a ⊗ₜ x) = a ⊗ₜ (f.onVp p x) := rfl

@[simp] theorem onVpC_comp (f : G ⟶ H) (g : H ⟶ I) :
    (f ≫ g).onVpC p = g.onVpC p ∘ₗ f.onVpC p := by
  unfold NatHom.onVpC
  rw [onVp_comp, LinearMap.baseChange_comp]

@[simp] theorem onVpC_id : (𝟙 G : G ⟶ G).onVpC p = LinearMap.id := by
  unfold NatHom.onVpC
  rw [onVp_id, LinearMap.baseChange_id]

@[simp] theorem onVpC_add (f g : G ⟶ H) :
    (f + g).onVpC p = f.onVpC p + g.onVpC p := by
  unfold NatHom.onVpC
  rw [onVp_add, LinearMap.baseChange_add]

@[simp] theorem onVpC_zero : (0 : G ⟶ H).onVpC p = 0 := by
  unfold NatHom.onVpC
  rw [onVp_zero, LinearMap.baseChange_zero]

theorem onVpC_comm (f : G ⟶ H) (σ : GalAbs K) :
    f.onVpC p ∘ₗ G.ρVC p σ = H.ρVC p σ ∘ₗ f.onVpC p := by
  unfold NatHom.onVpC ρVC
  rw [Representation.baseChange_apply ℂ, Representation.baseChange_apply ℂ,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, onVp_comm]

theorem onVpC_intertwines (f : G ⟶ H) (σ : GalAbs K) (x : G.VpC p) :
    f.onVpC p (G.ρVC p σ x) = H.ρVC p σ (f.onVpC p x) :=
  LinearMap.congr_fun (onVpC_comm p f σ) x

end

section
variable (p : Nat.Primes)

/-- On morphisms as an additive map. -/
def onTpAdd : (G ⟶ H) →+ (G.Tp p →ₗ[ℤ_[p]] H.Tp p) where
  toFun f := f.onTp p
  map_zero' := onTp_zero p
  map_add' := onTp_add p

@[simp] theorem onTp_nsmul (n : ℕ) (f : G ⟶ H) :
    (n • f).onTp p = n • f.onTp p := map_nsmul (onTpAdd p) _ _

@[simp] theorem onTp_zsmul (n : ℤ) (f : G ⟶ H) :
    (n • f).onTp p = n • f.onTp p := map_zsmul (onTpAdd p) _ _

@[simp] theorem onTp_neg (f : G ⟶ H) :
    (-f).onTp p = -f.onTp p := map_neg (onTpAdd p) _

@[simp] theorem onTp_sub (f g : G ⟶ H) :
    (f - g).onTp p = f.onTp p - g.onTp p := map_sub (onTpAdd p) _ _

/-- On endomorphisms as a ring homomorphism. -/
def onTpEnd : End G →+* Module.End ℤ_[p] (G.Tp p) where
  __ := onTpAdd p
  map_one' := onTp_id p
  map_mul' f g := onTp_comp p g f

@[simp] theorem onTpEnd_apply (u : End G) : onTpEnd p u = u.onTp p := rfl

/-- The equivalence of representations induced by an isomorphism. -/
def isoTp (e : G ≅ H) : G.ρT p ≃ᵣ H.ρT p :=
  .ofLinearEquiv (.ofLinearMap (e.hom.onTp p) (e.inv.onTp p)
    (by rw [← onTp_comp, e.inv_hom_id, onTp_id])
    (by rw [← onTp_comp, e.hom_inv_id, onTp_id]))
    (onTp_intertwines p e.hom)

@[simp] theorem isoTp_apply (e : G ≅ H) (x : G.Tp p) :
    isoTp p e x = e.hom.onTp p x := rfl

end

section
variable (p : Nat.Primes)

/-- On morphisms as an additive map. -/
def onVpAdd : (G ⟶ H) →+ (G.Vp p →ₗ[ℚ_[p]] H.Vp p) where
  toFun f := f.onVp p
  map_zero' := onVp_zero p
  map_add' := onVp_add p

@[simp] theorem onVp_nsmul (n : ℕ) (f : G ⟶ H) :
    (n • f).onVp p = n • f.onVp p := map_nsmul (onVpAdd p) _ _

@[simp] theorem onVp_zsmul (n : ℤ) (f : G ⟶ H) :
    (n • f).onVp p = n • f.onVp p := map_zsmul (onVpAdd p) _ _

@[simp] theorem onVp_neg (f : G ⟶ H) :
    (-f).onVp p = -f.onVp p := map_neg (onVpAdd p) _

@[simp] theorem onVp_sub (f g : G ⟶ H) :
    (f - g).onVp p = f.onVp p - g.onVp p := map_sub (onVpAdd p) _ _

/-- On endomorphisms as a ring homomorphism. -/
def onVpEnd : End G →+* Module.End ℚ_[p] (G.Vp p) where
  __ := onVpAdd p
  map_one' := onVp_id p
  map_mul' f g := onVp_comp p g f

@[simp] theorem onVpEnd_apply (u : End G) : onVpEnd p u = u.onVp p := rfl

/-- The equivalence of representations induced by an isomorphism. -/
def isoVp (e : G ≅ H) : G.ρV p ≃ᵣ H.ρV p :=
  .ofLinearEquiv (.ofLinearMap (e.hom.onVp p) (e.inv.onVp p)
    (by rw [← onVp_comp, e.inv_hom_id, onVp_id])
    (by rw [← onVp_comp, e.hom_inv_id, onVp_id]))
    (onVp_intertwines p e.hom)

@[simp] theorem isoVp_apply (e : G ≅ H) (x : G.Vp p) :
    isoVp p e x = e.hom.onVp p x := rfl

end

section
variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

/-- On morphisms as an additive map. -/
def onVpCAdd : (G ⟶ H) →+ (G.VpC p →ₗ[ℂ] H.VpC p) where
  toFun f := f.onVpC p
  map_zero' := onVpC_zero p
  map_add' := onVpC_add p

@[simp] theorem onVpC_nsmul (n : ℕ) (f : G ⟶ H) :
    (n • f).onVpC p = n • f.onVpC p := map_nsmul (onVpCAdd p) _ _

@[simp] theorem onVpC_zsmul (n : ℤ) (f : G ⟶ H) :
    (n • f).onVpC p = n • f.onVpC p := map_zsmul (onVpCAdd p) _ _

@[simp] theorem onVpC_neg (f : G ⟶ H) :
    (-f).onVpC p = -f.onVpC p := map_neg (onVpCAdd p) _

@[simp] theorem onVpC_sub (f g : G ⟶ H) :
    (f - g).onVpC p = f.onVpC p - g.onVpC p := map_sub (onVpCAdd p) _ _

/-- On endomorphisms as a ring homomorphism. -/
def onVpCEnd : End G →+* Module.End ℂ (G.VpC p) where
  __ := onVpCAdd p
  map_one' := onVpC_id p
  map_mul' f g := onVpC_comp p g f

@[simp] theorem onVpCEnd_apply (u : End G) : onVpCEnd p u = u.onVpC p := rfl

/-- The equivalence of representations induced by an isomorphism. -/
def isoVpC (e : G ≅ H) : G.ρVC p ≃ᵣ H.ρVC p :=
  .ofLinearEquiv (.ofLinearMap (e.hom.onVpC p) (e.inv.onVpC p)
    (by rw [← onVpC_comp, e.inv_hom_id, onVpC_id])
    (by rw [← onVpC_comp, e.hom_inv_id, onVpC_id]))
    (onVpC_intertwines p e.hom)

@[simp] theorem isoVpC_apply (e : G ≅ H) (x : G.VpC p) :
    isoVpC p e x = e.hom.onVpC p x := rfl

end

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
