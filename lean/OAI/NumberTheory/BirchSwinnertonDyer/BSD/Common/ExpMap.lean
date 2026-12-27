module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Functoriality of exponentials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {K L : Type} [RCLike K] [RCLike L]

namespace Arch

variable (i : K →+* L) (hi : Continuous i)

include hi

lemma hasDerivAt_curve (x : curves K) :
    HasDerivAt (i ∘ x.val) (i (deriv x.val 0)) 0 := by
  let f : K →L[ℝ] L :=
    { toFun := i
      map_add' := map_add i
      map_smul' := map_real_smul i hi
      cont := hi }
  exact f.hasFDerivAt.comp_hasDerivAt 0 (DifferentiableAt.hasDerivAt x.prop)

def curvesMap : curves K →+* curves L where
  toFun x := ⟨i ∘ x.val, (hasDerivAt_curve i hi x).differentiableAt⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero i)
  map_one' := Subtype.ext (funext fun _ => map_one i)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add i _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul i _ _)

lemma curvesJet_map :
    (curvesJet L).comp (curvesMap i hi) = (DualNum.map i).comp (curvesJet K) :=
  RingHom.ext fun x => TrivSqZeroExt.ext rfl (hasDerivAt_curve i hi x).deriv

end Arch

namespace GS

open Arch

variable {G H : GS K}

lemma HasVelocity.app {c : ℝ → G.pt (.id K)} {v : G.Lie}
    (hc : G.HasVelocity c v) (u : G ⟶ H) :
    H.HasVelocity (fun t => u.app (.id K) (c t)) (u.lie v) := by
  obtain ⟨x, hx, hv⟩ := hc
  refine ⟨u.app _ x, hx.mono (fun t ht => ?_), ?_⟩
  · rw [← u.naturality, ht]
  rw [← u.naturality, hv]
  rfl

lemma HasVelocity.baseChange {c : ℝ → G.pt (.id K)} {v : G.Lie}
    (hc : G.HasVelocity c v) (i : K →+* L) (hi : Continuous i) :
    (G.bc i).HasVelocity (fun t => G.map (g := i) i rfl (c t))
      (G.lieBaseChange i v) := by
  obtain ⟨x, hx, hv⟩ := hc
  refine ⟨G.map (curvesMap i hi) rfl x, hx.mono (fun t ht => ?_), ?_⟩
  · change G.map _ _ (G.map _ _ _) = _
    dsimp only
    rw [← ht, map_map, map_map]
    rfl
  change G.map _ _ (G.map _ _ _) = G.map _ _ v.val
  rw [← hv, map_map, map_map]
  exact G.map_congr (curvesJet_map i hi) x

lemma HasVelocity.eq_exp [G.IsSmooth]
    {c : ℝ → G.pt (.id K)} {v : G.Lie}
    (hc : G.HasVelocity c v) (h : ∀ s t, c (s+t) = c s + c t) :
    c 1 = G.exp v := by
  have h0 : c 0 = 0 := by simpa using (h 0 0).symm
  simpa using G.eq_exp_of_hasVelocity ⟨⟨c, h0⟩, h⟩ v hc 1

lemma IsExp.eq_exp [G.IsSmooth] {e : G.Lie →+ G.pt (.id K)}
    (he : G.IsExp e) : e = G.exp := by
  ext v
  have hv := (he v).eq_exp (fun s t => by rw [add_smul, map_add])
  simpa using hv

lemma NatHom.app_exp [G.IsSmooth] [H.IsSmooth] (u : G ⟶ H) (x : G.Lie) :
    u.app (.id K) (G.exp x) = H.exp (u.lie x) := by
  simpa using ((G.isExp_exp x).app u).eq_exp (fun s t => by
    rw [add_smul, map_add, map_add])

lemma baseChange_exp (G : GS K) [G.IsSmooth] (i : K →+* L)
    (hi : Continuous i) (x : G.Lie) :
    G.map (g := i) i rfl (G.exp x) = (G.bc i).exp (G.lieBaseChange i x) := by
  simpa using ((G.isExp_exp x).baseChange i hi).eq_exp (fun s t => by
    rw [add_smul, map_add, map_add])

variable {R : Type} [CommRing R] (X : GS R) {f : R →+* K} {g : R →+* L}

lemma map_exp [(X.bc f).IsSmooth]
    (i : K →+* L) (h : i.comp f = g) (hi : Continuous i)
    (x : (X.bc f).Lie) :
    X.map i h ((X.bc f).exp x) = (X.bc g).exp (X.lieMap i h x) := by
  subst g
  exact (X.bc f).baseChange_exp i hi x

lemma NatHom.app_exp_bc {X Y : GS R} [(X.bc f).IsSmooth] [(Y.bc f).IsSmooth]
    (u : X ⟶ Y) (x : (X.bc f).Lie) :
    u.app f ((X.bc f).exp x) = (Y.bc f).exp ((u.bc f).lie x) :=
  (u.bc f).app_exp x

section
variable [Algebra R K] [Algebra R L]

lemma mapPts_expOver [(X.bc (algebraMap R K)).IsSmooth] (i : K →ₐ[R] L)
    (hi : Continuous i) (x : X.LieOver K) :
    X.mapPts i (X.expOver K x) = X.expOver L (X.lieMapOver i x) :=
  X.map_exp _ i.comp_algebraMap hi x

lemma extend_expOver [(X.bc (algebraMap R K)).IsSmooth]
    [Algebra K L] [IsScalarTower R K L] [ContinuousSMul K L] (x : X.LieOver K) :
    X.extend K L (X.expOver K x) = X.expOver L (X.lieExtendOver K L x) :=
  X.mapPts_expOver (IsScalarTower.toAlgHom R K L) (continuous_algebraMap K L) x

lemma smul_expOver [(X.bc (algebraMap R K)).IsSmooth]
    (σ : K ≃ₐ[R] K) (hσ : Continuous σ) (x : X.LieOver K) :
    σ • X.expOver K x = X.expOver K (σ • x) :=
  X.mapPts_expOver σ.toAlgHom hσ x

lemma NatHom.onPts_expOver {X Y : GS R} [(X.bc (algebraMap R K)).IsSmooth]
    [(Y.bc (algebraMap R K)).IsSmooth] (u : X ⟶ Y) (x : X.LieOver K) :
    u.onPts K (X.expOver K x) = Y.expOver K (u.lieOver K x) :=
  u.app_exp_bc x


end

section
variable [G.IsSmooth] [H.IsSmooth]

/-- Action on period lattices. -/
def NatHom.onLattice (u : G ⟶ H) : G.lattice →ₗ[ℤ] H.lattice :=
  (u.lie.restrictScalars ℤ).restrict fun x hx => by
    change G.exp x = 0 at hx
    change H.exp (u.lie x) = 0
    rw [← u.app_exp, hx, map_zero]

@[simp] lemma NatHom.onLattice_coe (u : G ⟶ H) (x : G.lattice) :
    (u.onLattice x : H.Lie) = u.lie x := rfl

@[simp] lemma id_onLattice : (𝟙 G : G ⟶ G).onLattice = LinearMap.id := rfl

@[simp] lemma comp_onLattice {I : GS K} [I.IsSmooth] (u : G ⟶ H) (v : H ⟶ I) :
    (u ≫ v).onLattice = v.onLattice.comp u.onLattice := rfl

@[simp] lemma zero_onLattice : (0 : G ⟶ H).onLattice = 0 := rfl

@[simp] lemma add_onLattice (u v : G ⟶ H) :
    (u + v).onLattice = u.onLattice + v.onLattice := rfl

def latticeAddHom (G H : GS K) [G.IsSmooth] [H.IsSmooth] :
    (G ⟶ H) →+ (G.lattice →ₗ[ℤ] H.lattice) :=
  ⟨⟨NatHom.onLattice, zero_onLattice⟩, add_onLattice⟩

def latticeEquiv (e : G ≅ H) : G.lattice ≃ₗ[ℤ] H.lattice where
  __ := e.hom.onLattice
  invFun := e.inv.onLattice
  left_inv x := by
    change (e.hom ≫ e.inv).onLattice x = x
    simp
  right_inv x := by
    change (e.inv ≫ e.hom).onLattice x = x
    simp

@[simp] lemma latticeEquiv_apply (e : G ≅ H) (x : G.lattice) :
    latticeEquiv e x = e.hom.onLattice x := rfl

@[simp] lemma latticeEquiv_symm_apply (e : G ≅ H) (x : H.lattice) :
    (latticeEquiv e).symm x = e.inv.onLattice x := rfl

end

section
variable {X Y : GS R}

abbrev NatHom.onBetti [Algebra R ℂ] [X.IsSmooth] [Y.IsSmooth] (u : X ⟶ Y) :
    X.betti →ₗ[ℤ] Y.betti :=
  (u.bc (algebraMap R ℂ)).onLattice

@[simp] lemma NatHom.onBetti_coe [Algebra R ℂ] [X.IsSmooth] [Y.IsSmooth]
    (u : X ⟶ Y) (x : X.betti) :
    (u.onBetti x : Y.LieOver ℂ) = u.lieOver ℂ x := rfl

abbrev NatHom.onRealLattice [Algebra R ℝ] [X.IsSmooth] [Y.IsSmooth] (u : X ⟶ Y) :
    X.realLattice →ₗ[ℤ] Y.realLattice :=
  (u.bc (algebraMap R ℝ)).onLattice

@[simp] lemma NatHom.onRealLattice_coe [Algebra R ℝ] [X.IsSmooth] [Y.IsSmooth]
    (u : X ⟶ Y) (x : X.realLattice) :
    (u.onRealLattice x : Y.LieOver ℝ) = u.lieOver ℝ x := rfl

section
variable [Algebra R ℂ] {Z : GS R} [X.IsSmooth] [Y.IsSmooth] [Z.IsSmooth]

@[simp] lemma id_onBetti : (𝟙 X : X ⟶ X).onBetti = LinearMap.id := rfl

@[simp] lemma comp_onBetti (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).onBetti = v.onBetti.comp u.onBetti := rfl

@[simp] lemma zero_onBetti : (0 : X ⟶ Y).onBetti = 0 := rfl

@[simp] lemma add_onBetti (u v : X ⟶ Y) :
    (u + v).onBetti = u.onBetti + v.onBetti := rfl

def bettiAddHom (X Y : GS R) [X.IsSmooth] [Y.IsSmooth] :
    (X ⟶ Y) →+ (X.betti →ₗ[ℤ] Y.betti) :=
  ⟨⟨NatHom.onBetti, zero_onBetti⟩, add_onBetti⟩

def bettiEquiv (e : X ≅ Y) : X.betti ≃ₗ[ℤ] Y.betti :=
  latticeEquiv ((baseChange _).mapIso e)

@[simp] lemma bettiEquiv_apply (e : X ≅ Y) (x : X.betti) :
    bettiEquiv e x = e.hom.onBetti x := rfl

@[simp] lemma bettiEquiv_symm_apply (e : X ≅ Y) (x : Y.betti) :
    (bettiEquiv e).symm x = e.inv.onBetti x := rfl

end
end

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
