module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Range

/-!
# Morphisms with coefficients acting on Tate modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.GS

variable {K : Type} [Field K] {G H : GS K}

section

variable (p : Nat.Primes)

/-- Additive realization on Tate modules. -/
def tpCoeff : CoeffRealization ℤ_[p] (fun G : GS K => G.Tp p) where
  map := onTpAdd p
  map_id _ := onTp_id p
  map_comp := onTp_comp p

@[simp] theorem tpCoeff_map (f : G ⟶ H) : (tpCoeff p).map f = f.onTp p := rfl

theorem tpCoeff_comm (f : ℤ_[p] ⊗[ℤ] (G ⟶ H)) (σ : GalAbs K) (x : G.Tp p) :
    (tpCoeff p).act f (G.ρT p σ x) = H.ρT p σ ((tpCoeff p).act f x) := by
  induction f with
  | add _ _ h k => simp [h, k]
  | tmul => simp [onTp_intertwines]

/-- Action of endomorphisms with coefficients. -/
def actTp (G : GS K) (p : Nat.Primes) :
    ℤ_[p] ⊗[ℤ] End G →ₐ[ℤ_[p]] Module.End ℤ_[p] (G.Tp p) :=
  (tpCoeff p).endAct

theorem actTp_eq (e : ℤ_[p] ⊗[ℤ] End G) :
    G.actTp p e = (tpCoeff p).act (endAsHom e) := rfl

@[simp] theorem actTp_tmul (x : ℤ_[p]) (u : End G) :
    G.actTp p (x ⊗ₜ u) = x • u.onTp p :=
  (tpCoeff p).endAct_tmul x u

theorem actTp_comm (e : ℤ_[p] ⊗[ℤ] End G) (σ : GalAbs K) (x : G.Tp p) :
    G.actTp p e (G.ρT p σ x) = G.ρT p σ (G.actTp p e x) :=
  tpCoeff_comm p (endAsHom e) σ x

/-- Projected representation (range). -/
def projρT (G : GS K) (p : Nat.Primes)
    (e : ℤ_[p] ⊗[ℤ] End G) :
    Representation ℤ_[p] (GalAbs K) (LinearMap.range (G.actTp p e)) :=
  rangeRep _ _ (actTp_comm p e)

@[simp] theorem projρT_val (e : ℤ_[p] ⊗[ℤ] End G) (σ : GalAbs K)
    (x : LinearMap.range (G.actTp p e)) :
    (G.projρT p e σ x : G.Tp p) = G.ρT p σ x := rfl

end

section

variable (p : Nat.Primes)

/-- Additive realization on Tate modules. -/
def vpCoeff : CoeffRealization ℚ_[p] (fun G : GS K => G.Vp p) where
  map := onVpAdd p
  map_id _ := onVp_id p
  map_comp := onVp_comp p

@[simp] theorem vpCoeff_map (f : G ⟶ H) : (vpCoeff p).map f = f.onVp p := rfl

theorem vpCoeff_comm (f : ℚ_[p] ⊗[ℤ] (G ⟶ H)) (σ : GalAbs K) (x : G.Vp p) :
    (vpCoeff p).act f (G.ρV p σ x) = H.ρV p σ ((vpCoeff p).act f x) := by
  induction f with
  | add _ _ h k => simp [h, k]
  | tmul => simp [onVp_intertwines]

/-- Action of endomorphisms with coefficients. -/
def actVp (G : GS K) (p : Nat.Primes) :
    ℚ_[p] ⊗[ℤ] End G →ₐ[ℚ_[p]] Module.End ℚ_[p] (G.Vp p) :=
  (vpCoeff p).endAct

theorem actVp_eq (e : ℚ_[p] ⊗[ℤ] End G) :
    G.actVp p e = (vpCoeff p).act (endAsHom e) := rfl

@[simp] theorem actVp_tmul (x : ℚ_[p]) (u : End G) :
    G.actVp p (x ⊗ₜ u) = x • u.onVp p :=
  (vpCoeff p).endAct_tmul x u

theorem actVp_comm (e : ℚ_[p] ⊗[ℤ] End G) (σ : GalAbs K) (x : G.Vp p) :
    G.actVp p e (G.ρV p σ x) = G.ρV p σ (G.actVp p e x) :=
  vpCoeff_comm p (endAsHom e) σ x

/-- Projected representation (range). -/
def projρV (G : GS K) (p : Nat.Primes)
    (e : ℚ_[p] ⊗[ℤ] End G) :
    Representation ℚ_[p] (GalAbs K) (LinearMap.range (G.actVp p e)) :=
  rangeRep _ _ (actVp_comm p e)

@[simp] theorem projρV_val (e : ℚ_[p] ⊗[ℤ] End G) (σ : GalAbs K)
    (x : LinearMap.range (G.actVp p e)) :
    (G.projρV p e σ x : G.Vp p) = G.ρV p σ x := rfl

end

section

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

/-- Additive realization on Tate modules. -/
def vpcCoeff : CoeffRealization ℂ (fun G : GS K => G.VpC p) where
  map := onVpCAdd p
  map_id _ := onVpC_id p
  map_comp := onVpC_comp p

@[simp] theorem vpcCoeff_map (f : G ⟶ H) : (vpcCoeff p).map f = f.onVpC p := rfl

theorem vpcCoeff_comm (f : ℂ ⊗[ℤ] (G ⟶ H)) (σ : GalAbs K) (x : G.VpC p) :
    (vpcCoeff p).act f (G.ρVC p σ x) = H.ρVC p σ ((vpcCoeff p).act f x) := by
  induction f with
  | add _ _ h k => simp [h, k]
  | tmul => simp [onVpC_intertwines]

/-- Action of endomorphisms with coefficients. -/
def actVpC (G : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    ℂ ⊗[ℤ] End G →ₐ[ℂ] Module.End ℂ (G.VpC p) :=
  (vpcCoeff p).endAct

theorem actVpC_eq (e : ℂ ⊗[ℤ] End G) :
    G.actVpC p e = (vpcCoeff p).act (endAsHom e) := rfl

@[simp] theorem actVpC_tmul (x : ℂ) (u : End G) :
    G.actVpC p (x ⊗ₜ u) = x • u.onVpC p :=
  (vpcCoeff p).endAct_tmul x u

theorem actVpC_comm (e : ℂ ⊗[ℤ] End G) (σ : GalAbs K) (x : G.VpC p) :
    G.actVpC p e (G.ρVC p σ x) = G.ρVC p σ (G.actVpC p e x) :=
  vpcCoeff_comm p (endAsHom e) σ x

/-- Projected representation (range). -/
def projρVC (G : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    (e : ℂ ⊗[ℤ] End G) :
    Representation ℂ (GalAbs K) (LinearMap.range (G.actVpC p e)) :=
  rangeRep _ _ (actVpC_comm p e)

@[simp] theorem projρVC_val (e : ℂ ⊗[ℤ] End G) (σ : GalAbs K)
    (x : LinearMap.range (G.actVpC p e)) :
    (G.projρVC p e σ x : G.VpC p) = G.ρVC p σ x := rfl

end

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
