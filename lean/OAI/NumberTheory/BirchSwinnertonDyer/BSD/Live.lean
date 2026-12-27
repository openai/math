module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio

/-!
# The three-term version of continuous group cochains

We use good truncation: ordinary continuous cochains in degrees 0,1 and
**cocycles** in degree 2. Comparison API with the `CRep` library, including
both generic complex cohomology and low-degree crossed homomorphisms,
under semilinear change of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

open P6.LocalEps

variable {G R S : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [CommRing S] (M : CRep R G)

abbrev liveTrio : Trio R where
  X0 := M.Cochain 0
  X1 := M.Cochain 1
  X2 := LinearMap.ker (M.d 2)
  d0 := M.d 0
  d1 := (M.d 1).codRestrict _ fun x => M.d_sq x
  sq x := Subtype.ext (M.d_sq x)

lemma liveTrio_d0 (x) : M.liveTrio.d0 x = M.d 0 x := rfl

lemma liveTrio_d1 (y) : (M.liveTrio.d1 y).val = M.d 1 y := rfl

lemma live_d (n : ℕ) (x) :
    M.cochains.d n (n+1 : ℕ) x = M.d n x :=
  by rw [M.cochains_d]; rfl

lemma liveTrio_Z (x : M.liveTrio.Z) : M.cochains.d 1 (1+1) x.val = 0 :=
  (M.live_d 1 x.val).trans (congrArg Subtype.val (show M.liveTrio.d1 x.val = 0 from x.2))

def liveZ1 : M.liveTrio.Z ≃ₗ[R] M.Z1 where
  toFun x := M.from1 x (M.liveTrio_Z x)
  invFun z := ⟨M.to1 z, Subtype.ext <| (M.live_d 1 _).symm.trans (M.d_to1 z)⟩
  left_inv x := Subtype.ext (M.to1_from1 x (M.liveTrio_Z x))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma liveZ1_apply (x : M.liveTrio.Z) (g) :
    M.liveZ1 x g = x.val (fun _ => g) := rfl

lemma liveZ1_d (x) : M.liveZ1 (M.liveTrio.d0' x) = M.coboundary (M.to0.symm x) :=
  Z1.ext fun _ => M.d_zero _ _

def liveH1 : M.liveTrio.H1 ≃ₗ[R] M.H1 := by
  let f : M.liveTrio.H1 →ₗ[R] M.H1 :=
    M.liveTrio.lift1 (H1.mk.comp M.liveZ1.toLinearMap) (fun x => by
      change H1.mk (M.liveZ1 _) = 0
      rw [M.liveZ1_d, H1.mk_coboundary])
  apply LinearEquiv.ofBijective f
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := M.liveTrio.q1_surjective x
    change H1.mk (M.liveZ1 _) = 0 → _
    rw [H1.mk_eq_zero_iff, M.liveTrio.q1_eq_zero']
    rintro ⟨x₀, hx⟩
    exact ⟨M.to0 x₀, M.liveZ1.injective (by rw [M.liveZ1_d, M.to0.symm_apply_apply, hx])⟩
  · intro c
    cases c with
    | mk z =>
      obtain ⟨z,rfl⟩ := M.liveZ1.surjective z
      exact ⟨M.liveTrio.q1 z, rfl⟩

lemma liveH1_q (x) : M.liveH1 (M.liveTrio.q1 x) = H1.mk (M.liveZ1 x) := rfl

def liveH0 : M.liveTrio.H0 ≃ₗ[R] M.invariants where
  toFun x := ⟨M.to0.symm x.val, (M.d_to0_eq_zero_iff _).mp (by
    rw [M.to0.apply_symm_apply]
    exact (M.live_d 0 _).trans x.2)⟩
  invFun x := ⟨M.to0 x, (M.live_d 0 _).symm.trans ((M.d_to0_eq_zero_iff _).mpr x.2)⟩
  left_inv x := Subtype.ext (M.to0.apply_symm_apply x)
  right_inv x := Subtype.ext (M.to0.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma liveTrio_X2 (y : M.liveTrio.X2) : M.cochains.d 2 (2+1) y.val = 0 :=
  (M.live_d 2 _).trans y.2

def liveH2 : M.liveTrio.H2 ≃ₗ[R] (M.H 2) := by
  let c : M.liveTrio.X2 →ₗ[R] M.H 2 := (M.cochains.clsMap 2).comp <|
    (LinearMap.ker (M.d 2)).subtype.codRestrict _ M.liveTrio_X2
  have ce (y : M.liveTrio.X2) : c y = 0 ↔ M.liveTrio.q2 y = 0 := by
    change M.cochains.cls 2 y.val (M.liveTrio_X2 y) = 0 ↔ _
    rw [CochainComplex.cls_eq_zero_iff' _ 2 1 rfl, M.liveTrio.q2_eq_zero]
    exact exists_congr fun x => by
      rw [show M.cochains.d 1 2 x = (M.liveTrio.d1 x).val from M.live_d 1 x]
      exact Subtype.ext_iff.symm
  apply LinearEquiv.ofBijective (M.liveTrio.lift2 c (fun _ => (ce _).mpr (M.liveTrio.q2_d1 _)))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y
    obtain ⟨y,rfl⟩ := M.liveTrio.q2_surjective y
    exact (ce y).mp
  · intro y
    obtain ⟨y,hy,rfl⟩ := M.cochains.exists_cls 2 y
    exact ⟨M.liveTrio.q2 ⟨y,(M.live_d 2 y).symm.trans hy⟩, rfl⟩

lemma liveH2_q (y) : M.liveH2 (M.liveTrio.q2 y) =
    M.cochains.cls 2 y.val (M.liveTrio_X2 y) := rfl

namespace SHom
variable {M} {N : CRep S G} {σ : R →+* S} (f : SHom σ M N)

/-- Map cochains by a semilinear change of coefficients. -/
def cw (n : ℕ) : M.Cochain n →ₛₗ[σ] N.Cochain n := f.C n

lemma cw_apply (n : ℕ) (x) (g) : f.cw n x g = f (x g) := rfl

lemma d_cw (n : ℕ) (x) : N.d n (f.cw n x) = f.cw (n+1) (M.d n x) := by
  rw [← N.live_d, ← M.live_d]
  exact f.d_C _ _ _

def live : Trio.Map σ M.liveTrio N.liveTrio where
  f0 := f.cw 0
  f1 := f.cw 1
  f2 := (f.cw 2).restrict fun x hx =>
    (f.d_cw 2 x).trans <| by rw [(hx : M.d 2 x = 0), map_zero]
  comm0 := f.d_cw 0
  comm1 x := Subtype.ext (f.d_cw 1 x)

lemma live_f0 (x) (g) : f.live.f0 x g = f (x g) := rfl
lemma live_f1 (x) (g) : f.live.f1 x g = f (x g) := rfl
lemma live_f2 (x) (g) : (f.live.f2 x).val g = f (x.val g) := rfl

lemma live_H0 (x) : N.liveH0 (f.live.h0 x) = f.invts (M.liveH0 x) := rfl

lemma live_H1 (x) : N.liveH1 (f.live.h1 x) = f.H1 (M.liveH1 x) := by
  obtain ⟨x,rfl⟩ := M.liveTrio.q1_surjective x
  rw [f.live.h1_q1, N.liveH1_q, M.liveH1_q, f.H1_mk]
  rfl

lemma live_H2 (x) : N.liveH2 (f.live.h2 x) = f.H 2 (M.liveH2 x) := by
  obtain ⟨x,rfl⟩ := M.liveTrio.q2_surjective x
  rw [f.live.h2_q2, N.liveH2_q, M.liveH2_q, f.H_cls]
  rfl

end SHom

/-- Explicit degree two differential, for comparison arguments. -/
lemma d_two (f : M.Cochain 2) (g h k : G) :
    M.d 2 f ![g,h,k] = M.ρ g (f ![h,k]) - f ![g*h,k] + f ![g,h*k] - f ![g,h] := by
  rw [d_apply, Simplex.δ, Fin.sum_univ_four]
  have hv : walk 1 ![g,h,k] = ![1, g⁻¹, h⁻¹*g⁻¹, k⁻¹*(h⁻¹*g⁻¹)] := by
    ext i
    fin_cases i
    · rfl
    · exact mul_one _
    · exact congrArg (h⁻¹ * ·) (mul_one g⁻¹)
    · exact congrArg (fun t => k⁻¹ * (h⁻¹ * t)) (mul_one g⁻¹)
  rw [hv]
  let y := ![1, g⁻¹, h⁻¹*g⁻¹, k⁻¹*(h⁻¹*g⁻¹)]
  have g0 : 1 * g⁻¹⁻¹ = g := by simp
  have h0 : g⁻¹ * (h⁻¹*g⁻¹)⁻¹ = h := by simp
  have k0 : h⁻¹*g⁻¹ * (k⁻¹*(h⁻¹*g⁻¹))⁻¹ = k := by simp [mul_assoc]
  have egh : 1 * (h⁻¹*g⁻¹)⁻¹ = g*h := by simp
  have ehk : g⁻¹ * (k⁻¹*(h⁻¹*g⁻¹))⁻¹ = h*k := by simp [mul_assoc]
  have e0 : steps (y ∘ (0 : Fin 4).succAbove) = ![h,k] := by
    ext i; fin_cases i
    · exact h0
    · exact k0
  have h1 : steps (y ∘ (1 : Fin 4).succAbove) = ![g*h,k] := by
    ext i; fin_cases i
    · exact egh
    · exact k0
  have h2 : steps (y ∘ (2 : Fin 4).succAbove) = ![g,h*k] := by
    ext i; fin_cases i
    · exact g0
    · exact ehk
  have h3 : steps (y ∘ (3 : Fin 4).succAbove) = ![g,h] := by
    ext i; fin_cases i
    · exact g0
    · exact h0
  rw [e0,h1,h2,h3]
  simp [sub_eq_add_neg]

end BSD.Common.CRep

/-! ## Coefficient changes on the cyclotomic family -/

namespace BSD.P6.LocalEps

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S] [CompleteSpace S]

namespace Coord

def etCoeff (c : Coord V) (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w : R} {w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (hs : σ w = w') :
    CRep.SHom σ.toRingHom (c.et w hw) (c.et w' hw') where
  hom :=
    { toFun := fun x i => σ (x i)
      map_add' := fun _ _ => funext fun _ => σ.map_add _ _
      map_smul' := fun _ _ => funext fun _ => σ.map_mul _ _ }
  cont := continuous_pi fun i => hσ.comp (continuous_apply i)
  comm g x := funext fun i => by
    change σ (tw p w g * c.etAct g x i) = tw p w' g * c.etAct g (fun j => σ (x j)) i
    subst w'
    rw [map_mul, tw_map _ hw σ hσ hw']
    simp [etAct_apply]

variable (c : Coord V)

lemma etCoeff_apply (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w : R} {w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (hs : σ w = w') (x) (i) :
    c.etCoeff σ hσ hw hw' hs x i = σ (x i) := rfl

abbrev etMap (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w : R} {w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (hs : σ w = w') :=
  (c.etCoeff σ hσ hw hw' hs).live

open _root_.CategoryTheory CategoryTheory

def etIso : V ≅ c.et (0 : ℚ_[p]) (by simp) where
  hom := {
    hom := c.b.equivFun.toLinearMap
    comm g x := by
      change c.b.equivFun (V.ρ g x) = tw p (0 : ℚ_[p]) g • c.etAct g (c.b.equivFun x)
      rw [tw_zero, one_smul, c.repr_ρ]
    cont := IsModuleTopology.continuous_of_linearMap c.b.equivFun.toLinearMap }
  inv := {
    hom := c.b.equivFun.symm.toLinearMap
    comm g x := by
      change c.b.equivFun.symm (tw p (0 : ℚ_[p]) g • c.etAct g x) = V.ρ g (c.b.equivFun.symm x)
      apply c.b.equivFun.injective
      rw [tw_zero, one_smul, c.repr_ρ, c.b.equivFun.apply_symm_apply, c.b.equivFun.apply_symm_apply]
    cont := IsModuleTopology.continuous_of_linearMap c.b.equivFun.symm.toLinearMap }
  hom_inv_id := CRep.hom_ext c.b.equivFun.symm_apply_apply
  inv_hom_id := CRep.hom_ext c.b.equivFun.apply_symm_apply

lemma etIso_hom (x) : c.etIso.hom x = c.b.equivFun x := rfl

/-- Class over the field of definition at the origin. -/
def etHere : V.H1 ≃ₗ[ℚ_[p]] (c.et (0 : ℚ_[p]) (by simp)).liveTrio.H1 :=
  (CRep.h1Congr c.etIso).trans (CRep.liveH1 _).symm

variable (R) in
/-- Extended class. -/
def etLift : V.H1 →ₛₗ[algebraMap ℚ_[p] R] (c.et (0 : R) (by simp)).liveTrio.H1 :=
  let f := c.etMap (Algebra.ofId ℚ_[p] R) (continuous_algebraMap _ _)
    (w := 0) (w' := 0) (by simp) (by simp) (map_zero _)
  f.h1.comp c.etHere.toLinearMap

variable (R) in
lemma etLift_apply (x) :
    c.etLift R x = (c.etMap (Algebra.ofId ℚ_[p] R) (continuous_algebraMap _ _)
      (by simp) (by simp) (map_zero _)).h1 (c.etHere x) := rfl

lemma live_etHere (x) : (c.et _ _).liveH1 (c.etHere x) = c.etIso.hom.H1 x :=
  (CRep.liveH1 _).apply_symm_apply _

variable (R) in
lemma live_etLift (x) :
    (c.et _ _).liveH1 (c.etLift R x) =
    (c.etCoeff (Algebra.ofId ℚ_[p] R) (continuous_algebraMap _ _)
      (by simp) (by simp) (map_zero _)).H1 (c.etIso.hom.H1 x) := by
  rw [etLift_apply, etMap, CRep.SHom.live_H1, live_etHere]

/-- Extension of a cocycle. -/
def liftZ (z : V.Z1) : (c.et (0 : R) (by simp)).liveTrio.Z :=
  (CRep.liveZ1 _).symm <|
    (c.etCoeff (Algebra.ofId ℚ_[p] R) (continuous_algebraMap _ _)
      (by simp) (by simp) (map_zero _)).Z1 (c.etIso.hom.Z1 z)

lemma liftZ_apply (z : V.Z1) (g) (i) :
    (c.liftZ (R := R) z).val g i = algebraMap _ R (c.b.equivFun (z (g 0)) i) := rfl

lemma etLift_mk (z : V.Z1) :
    c.etLift R (CRep.H1.mk z) = (c.et _ _).liveTrio.q1 (c.liftZ z) := by
  apply (CRep.liveH1 _).injective
  rw [live_etLift, CRep.liveH1_q, liftZ, LinearEquiv.apply_symm_apply]
  rw [CRep.Hom.H1_mk, CRep.SHom.H1_mk]

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
