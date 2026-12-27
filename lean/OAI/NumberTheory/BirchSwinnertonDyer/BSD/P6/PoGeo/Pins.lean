module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.AntiBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Module

/-!
# Lattice pins on Betti cohomology

Realize `AntiBasis` arguments in the Betti API.

Given finite type space and an involution, choose integral pins
whose projections give an anti basis over any characteristic-zero
field. Compatible with additive coefficient changes. And obtain
lattice representations (also continuous adically) in that basis.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate Sing Matrix

variable {X : Type} [TopologicalSpace X] {d : X → X}

/-- Field bases from common integral pins which span all integral
classes in anti coordinates. -/
structure Pins (hd : Continuous d) (ι : Type) [DecidableEq ι] where
  point : ι → Betti X ℤ
  basis (K : Type) [Field K] [CharZero K] : AntiBasis K ι (bPull hd K)
  coord_point (K : Type) [Field K] [CharZero K] (i) :
    (basis K).coord (bCoeff X (Int.castRingHom K).toAddMonoidHom (point i)) =
      Pi.single i 1
  integral (K : Type) [Field K] [CharZero K] (x) :
    ∃ v : ι → ℤ, (basis K).coord (bCoeff X (Int.castRingHom K).toAddMonoidHom x) =
      fun i ↦ (v i : K)

namespace Pins

variable {ι K L : Type} [Fintype ι] [DecidableEq ι]
  [Field K] [CharZero K] [Field L] [CharZero L]

/-- Span all field classes by integral classes, consequence of
finite type. Also for torsion-free coefficients changes like ℤ₂. -/
@[expose] def Spans (X : Type) [TopologicalSpace X] (A : Type) [CommRing A] : Prop :=
  Submodule.span A (Set.range (bCoeff X (Int.castRingHom A).toAddMonoidHom)) = ⊤

variable {A B : Type} [CommRing A] [CommRing B]

theorem coeff_smul (c : A →+* B) (a : A) (x : Betti X A) :
    bCoeff X c.toAddMonoidHom (a • x) = c a • bCoeff X c.toAddMonoidHom x :=
  bCoeff_semilinear X _ c (c.map_mul) a x

theorem coeff_int (c : A →+* B) (x : Betti X ℤ) :
    bCoeff X c.toAddMonoidHom (bCoeff X (Int.castRingHom A).toAddMonoidHom x) =
      bCoeff X (Int.castRingHom B).toAddMonoidHom x := by
  rw [bCoeff_bCoeff]
  congr 2
  exact congrArg RingHom.toAddMonoidHom (Subsingleton.elim (c.comp (Int.castRingHom _)) _)

private theorem crush {M : Type} [AddCommGroup M]
    (f : M →+ A) (g : M →+ B) (h : A →+ B)
    (a : A) (b : B) (e : ∀ m, h (a * f m) = b * g m)
    (x : Betti X M) :
    bCoeff X h (a • bCoeff X f x) = b • bCoeff X g x := by
  rw [← bCoeff_scale,← bCoeff_scale,bCoeff_bCoeff,bCoeff_bCoeff,bCoeff_bCoeff]
  congr 2
  exact AddMonoidHom.ext e

omit [CharZero L] [CharZero K] in
private theorem crush_int (h : K →+ L) (a : K) (x : Betti X ℤ) :
    bCoeff X h (a • bCoeff X (Int.castRingHom K).toAddMonoidHom x) =
      h a • bCoeff X (Int.castRingHom L).toAddMonoidHom x := by
  refine crush _ _ _ _ _ (fun m ↦ ?_) x
  simpa [mul_comm] using map_zsmul h m a

private theorem crush_rat (h : K →+ ℚ) (a : K) (x : Betti X ℚ) :
    bCoeff X h (a • bCoeff X (Rat.castHom K).toAddMonoidHom x) =
      h a • x := by
  convert crush (Rat.castHom K).toAddMonoidHom (AddMonoidHom.id ℚ) h a (h a) _ x using 1
  · rw [bCoeff_id]; rfl
  · intro q
    let := Module.compHom K (Rat.castHom K)
    change h (a * q) = (h a) * q
    rw [mul_comm a,mul_comm (h a)]
    exact map_rat_smul h q a

variable (hd : Continuous d)

private def project : Betti X ℤ →+ Betti X ℚ :=
  AddMonoidHom.comp ((2⁻¹ : ℚ) • (AddMonoidHom.id _ - (bPull hd ℚ).toAddMonoidHom))
    (bCoeff X (Int.castRingHom ℚ).toAddMonoidHom).toAddMonoidHom

private theorem coeff_project (x) :
    bCoeff X (Rat.castHom K).toAddMonoidHom (project hd x) =
      (2⁻¹ : K) • (bCoeff X (Int.castRingHom K).toAddMonoidHom x -
        bPull hd _ (bCoeff X (Int.castRingHom K).toAddMonoidHom x)) := by
  change bCoeff X _ ((2⁻¹ : ℚ) • (bCoeff X (Int.castRingHom ℚ).toAddMonoidHom x -
    bPull hd ℚ (bCoeff X (Int.castRingHom ℚ).toAddMonoidHom x))) = _
  rw [coeff_smul, map_sub, ← bPull_bCoeff, coeff_int,map_inv₀,map_ofNat]

private theorem twice (hinv : Function.Involutive d) (x : Betti X A) :
    bPull hd _ (bPull hd _ x) = x := by
  rw [bPull_bPull,bPull_congr (hd.comp hd) continuous_id _ hinv,bPull_id]
  rfl

private theorem lift (hinv : Function.Involutive d) (p : ι → Betti X ℤ)
    (hi : LinearIndependent ℚ (project hd ∘ p))
    (hz : ∀ x, ∃ c : ι → ℤ, project hd x = ∑ i, c i • project hd (p i))
    (hs : Spans X K) :
    ∃ b : AntiBasis K ι (bPull hd K),
      (∀ i, b.coord (bCoeff X (Int.castRingHom K).toAddMonoidHom (p i)) = Pi.single i 1) ∧
      ∀ x, ∃ v : ι → ℤ, b.coord (bCoeff X (Int.castRingHom K).toAddMonoidHom x) =
        fun i ↦ (v i : K) := by
  exact without_expected_type AntiBasis.lift_pins (project hd) p hi hz
    (bPull_linear hd K K).map (twice hd hinv)
    (bCoeff X (Rat.castHom K).toAddMonoidHom).toAddMonoidHom
    (bCoeff X (Int.castRingHom K).toAddMonoidHom)
    (fun x ↦ (coeff_project hd x).symm)
    (fun f ↦ ⟨(bCoeff X f).toAddMonoidHom, crush_rat f⟩) hs

theorem nonempty [Module.Finite ℤ (Betti X ℤ)]
    (hinv : Function.Involutive d)
    (hs : ∀ (K : Type) [Field K] [CharZero K], Spans X K) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty (Pins hd ι) := by
  classical
  obtain ⟨ι,fin,p,hi,hz⟩ := AntiBasis.choose_pins (project hd)
  choose b hc hv using fun K [Field K] [CharZero K] ↦ lift hd hinv p hi hz (hs K)
  exact ⟨ι,fin,inferInstance,⟨⟨p,b,hc,hv⟩⟩⟩

variable {hd} (P : Pins hd ι)

theorem coeff_eval (h : K →+ L) (v) :
    bCoeff X h ((P.basis K).eval v) = (P.basis L).eval (h ∘ v) :=
  (P.basis K).eval_coeff (P.basis L) (bCoeff X h).toAddMonoidHom
    (fun x ↦ (bPull_bCoeff hd h x).symm)
    _ (P.coord_point K) _ (P.coord_point L)
    h (fun i a ↦ crush_int h a (P.point i)) v

omit [Fintype ι] in
theorem integral_coeff (c : A →+* K) (hs : Spans X A)
    (x : Betti X A) :
    ∃ v, c ∘ v = (P.basis K).coord (bCoeff X c.toAddMonoidHom x) :=
  AntiBasis.integral c (bCoeff X c.toAddMonoidHom).toAddMonoidHom (coeff_smul c)
    (bCoeff X (Int.castRingHom A).toAddMonoidHom) hs (P.basis K)
    (fun y ↦ by
      simp only [DG.Hom.coe_toAddMonoidHom, coeff_int]
      exact P.integral K y)
    x

theorem spans_int : Spans X ℤ := by
  unfold Spans
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim ..]
  change Submodule.span ℤ (Set.range (bCoeff X (.id ℤ))) = _
  rw [bCoeff_id]
  change Submodule.span ℤ (Set.range (id : Betti X ℤ → _)) = _
  rw [Set.range_id,Submodule.span_univ]

variable {G : Type*} [Monoid G]

theorem representation (c : A →+* K) (hc : Function.Injective c) (hs : Spans X A)
    (L : G → Betti X K →ₗ[K] Betti X K)
    (ho : ∀ x, L 1 x = x)
    (hm : ∀ g h x, L (g*h) x = L g (L h x))
    (hdeck : ∀ g x, L g (bPull hd K x) = bPull hd K (L g x))
    (hcL : ∀ g x, ∃ y, bCoeff X c.toAddMonoidHom y =
      L g (bCoeff X c.toAddMonoidHom x)) :
    ∃ R : G →* Matrix ι ι A, ∀ g v, (P.basis K).eval ((R g).map c *ᵥ v) =
      L g ((P.basis K).eval v) := by
  apply (P.basis K).rep c hc L hdeck ho hm
  intro g i
  obtain ⟨y,hy⟩ := hcL g (bCoeff X (Int.castRingHom A).toAddMonoidHom (P.point i))
  obtain ⟨v,hv⟩ := P.integral_coeff c hs y
  refine ⟨v, (P.basis K).injective ?_⟩
  rw [hv,hy,coeff_int,(P.basis K).eval_coord_map _ _ (hdeck g),P.coord_point,
    (P.basis K).eval_coord_eval _ _ (hdeck g)]

theorem continuous [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace G]
    (c : A →+* K) (hc : Topology.IsInducing c)
    (L : G → Betti X K → Betti X K)
    (hL : ∀ (e : Betti X K →ₗ[K] K) x, Continuous (fun g ↦ e (L g x)))
    (R : G →* Matrix ι ι A)
    (hr : ∀ g v, (P.basis K).eval ((R g).map c *ᵥ v) =
      L g ((P.basis K).eval v)) :
    Continuous R := by
  refine continuous_matrix fun i j ↦ hc.continuous_iff.mpr ?_
  refine (hL (LinearMap.proj i ∘ₗ (P.basis K).coord)
    ((P.basis K).eval (Pi.single j 1))).congr ?_
  intro g
  simp [←hr,(P.basis K).coord_eval]

/-- Check an evaluation identity on one field. -/
theorem extend (f : K →+* L) (R : Matrix ι ι K)
    (T : Betti X K → Betti X K) (S : Betti X L →ₗ[L] Betti X L)
    (ht : ∀ x, bCoeff X f.toAddMonoidHom (T x) = S (bCoeff X f.toAddMonoidHom x))
    (hr : ∀ v, (P.basis K).eval (R *ᵥ v) = T ((P.basis K).eval v)) (v) :
    (P.basis L).eval (R.map f *ᵥ v) = S ((P.basis L).eval v) := by
  have he (w : ι → K) :
      (P.basis L).eval (R.map f *ᵥ (f ∘ w)) = S ((P.basis L).eval (f ∘ w)) := by
    have hm : R.map f *ᵥ (f ∘ w) = f ∘ (R *ᵥ w) := (funext (f.map_mulVec R w)).symm
    rw [hm]
    change (P.basis L).eval (f.toAddMonoidHom ∘ (R *ᵥ w)) = _
    rw [← P.coeff_eval,hr,ht,P.coeff_eval]
    rfl
  obtain ⟨v,rfl⟩ : ∃ a : ι → L, ∑ i, a i • (f ∘ Pi.single i (1 : K)) = v := by
    refine ⟨v,funext fun j ↦ ?_⟩
    simp [Pi.single_apply]
  simp only [mulVec_sum, mulVec_smul,map_sum,map_smul,he]

/-- Gram matrix in the anti coordinates. -/
@[expose] def gram (β : Betti X K →ₗ[K] Betti X K →ₗ[K] K) : Matrix ι ι K :=
  .of fun i j ↦ β ((P.basis K).eval (Pi.single i 1)) ((P.basis K).eval (Pi.single j 1))

theorem pair (β : Betti X K →ₗ[K] Betti X K →ₗ[K] K) (v w) :
    v ⬝ᵥ P.gram β *ᵥ w = β ((P.basis K).eval v) ((P.basis K).eval w) := by
  have he (u : ι → K) : ∑ i, u i • Pi.single i (1 : K) = u := by ext; simp [Pi.single_apply]
  rw [← he v,← he w]
  simp only [map_sum,map_smul, sum_dotProduct,smul_dotProduct, mulVec_sum, mulVec_smul,
    dotProduct_sum,dotProduct_smul,LinearMap.sum_apply, LinearMap.smul_apply]
  simp [gram]

theorem gram_coeff (f : K →+* L)
    (β : Betti X K →ₗ[K] Betti X K →ₗ[K] K)
    (γ : Betti X L →ₗ[L] Betti X L →ₗ[L] L)
    (h : ∀ x y, f (β x y) = γ (bCoeff X f.toAddMonoidHom x) (bCoeff X f.toAddMonoidHom y)) :
    (P.gram β).map f = P.gram γ := by
  have he (i : ι) : f.toAddMonoidHom ∘ Pi.single i 1 = Pi.single i 1 := by
    ext
    simp [Pi.single_apply]
  ext
  simp only [gram, map_apply, of_apply, h, P.coeff_eval, he]

omit [CharZero K] in
theorem invariant (R B : Matrix ι ι K)
    (h : ∀ v w, (R *ᵥ v) ⬝ᵥ B *ᵥ R *ᵥ w = v ⬝ᵥ B *ᵥ w) :
    Rᵀ * B * R = B := by
  ext i j
  have he : (Pi.single i 1) ⬝ᵥ (Rᵀ * B * R) *ᵥ Pi.single j 1 =
      (Pi.single i 1) ⬝ᵥ B *ᵥ Pi.single j 1 := by
    rw [←h,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simpa using he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pins
