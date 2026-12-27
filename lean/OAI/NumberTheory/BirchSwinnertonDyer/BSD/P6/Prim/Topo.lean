module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauss
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.ZMod

/-!
# Product topology on the quadratic algebra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

section

variable {R S : Type*} [CommRing R] [TopologicalSpace R]

scoped instance : TopologicalSpace (Gauss R) :=
  .induced (QuadraticAlgebra.equivProd ..) inferInstance

def gaussProd : Gauss R ≃ₜ R × R :=
  (QuadraticAlgebra.equivProd ..).toHomeomorphOfIsInducing ⟨rfl⟩

@[fun_prop] theorem continuous_re : Continuous (fun z : Gauss R => z.re) :=
  gaussProd.continuous.fst

@[fun_prop] theorem continuous_im : Continuous (fun z : Gauss R => z.im) :=
  gaussProd.continuous.snd

theorem continuous_gauss [TopologicalSpace S] {f : S → Gauss R}
    (hre : Continuous (fun x => (f x).re)) (him : Continuous (fun x => (f x).im)) :
    Continuous f :=
  gaussProd.symm.continuous.comp (hre.prodMk him)

@[fun_prop] theorem continuous_mk [TopologicalSpace S] {f g : S → R}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (⟨f x, g x⟩ : Gauss R)) := continuous_gauss hf hg

scoped instance [T2Space R] : T2Space (Gauss R) :=
  gaussProd.symm.t2Space

scoped instance [DiscreteTopology R] : DiscreteTopology (Gauss R) :=
  gaussProd.symm.discreteTopology

scoped instance [CompactSpace R] : CompactSpace (Gauss R) :=
  gaussProd.symm.compactSpace

scoped instance [SMul S R] [TopologicalSpace S] [ContinuousSMul S R] :
    ContinuousSMul S (Gauss R) :=
  ⟨by apply continuous_gauss <;> simp <;> fun_prop⟩

scoped instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Gauss R) :=
  gaussProd.symm.totallyDisconnectedSpace

scoped instance [SecondCountableTopology R] : SecondCountableTopology (Gauss R) :=
  gaussProd.secondCountableTopology

scoped instance [Semiring S] [Module S R] [TopologicalSpace S] [IsModuleTopology S R] :
    IsModuleTopology S (Gauss R) :=
  .iso (A := R × R)
    { gaussProd.symm with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem continuous_gMap [CommRing S] [TopologicalSpace S] {f : R →+* S} (hf : Continuous f) :
    Continuous (gMap f) := continuous_gauss (hf.comp continuous_re) (hf.comp continuous_im)

theorem continuous_gUnits [CommRing S] [TopologicalSpace S] {f : R →+* S} (hf : Continuous f) :
    Continuous (gUnits f) := Units.continuous_map (continuous_gMap hf)

variable [IsTopologicalRing R]

scoped instance : IsTopologicalRing (Gauss R) where
  continuous_add := by apply continuous_gauss <;> simp <;> fun_prop
  continuous_mul := by apply continuous_gauss <;> simp <;> fun_prop
  continuous_neg := by apply continuous_gauss <;> simp <;> fun_prop

scoped instance : ContinuousStar (Gauss R) :=
  ⟨by apply continuous_gauss <;> simp <;> fun_prop⟩

@[fun_prop] theorem continuous_gauss_norm : Continuous (fun z : Gauss R => z.norm) := by
  simp [gN_formula]; fun_prop

@[fun_prop] theorem continuous_gN : Continuous (gN (R := R)) :=
  Units.continuous_map continuous_gauss_norm

@[fun_prop] theorem continuous_gTrace : Continuous (gTrace (R := R)) :=
  (continuous_const.mul continuous_re).add (continuous_const.mul continuous_im)

end

variable (p : Primes)

omit [Plate] in
theorem continuous_padic_zmod (n : ℕ) : Continuous (PadicInt.toZModPow n (p := p)) := by
  apply continuous_of_continuousAt_zero
  apply (continuousAt_const (y := 0)).congr
  have hp := p.prop.pos
  have he : (0 : ℝ) < (p.val : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp) _
  filter_upwards [Metric.closedBall_mem_nhds _ he] with x hx
  symm
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa using hx

@[fun_prop] theorem continuous_gRed (n : ℕ) : Continuous (gRed p n) :=
  continuous_gMap (continuous_padic_zmod p n)

@[fun_prop] theorem continuous_gRedOne : Continuous (gRedOne p) := by
  simp_rw [show ⇑(gRedOne p) = ⇑(gMod (dvd_pow_self p.val one_ne_zero)) ∘ gRed p 1 from
    (funext (gMod_red_one p _)).symm]
  exact continuous_of_discreteTopology.comp (continuous_gRed p 1)

@[fun_prop] theorem continuous_redLabel (n : ℕ) : Continuous (redLabel p n) :=
  Units.continuous_map (continuous_gRed p n)

@[fun_prop] theorem continuous_redLabelOne : Continuous (redLabelOne p) :=
  Units.continuous_map (continuous_gRedOne p)

theorem embedding_gRed : Topology.IsClosedEmbedding (fun z n => gRed p n z) :=
  (continuous_pi (continuous_gRed p)).isClosedEmbedding
    fun _ _ h => gRed_ext p (congrFun h)

theorem embedding_redLabel : Topology.IsClosedEmbedding (fun z n => redLabel p n z) :=
  (continuous_pi (continuous_redLabel p)).isClosedEmbedding
    fun _ _ h => redLabel_ext p (congrFun h)

theorem gCast_padic_dense : DenseRange (gCast ℤ_[p]) := by
  have h : DenseRange (Int.cast : ℤ → ℤ_[p]) := PadicInt.denseRange_intCast
  apply Dense.mono _ (gaussProd.symm.surjective.denseRange.comp (h.prodMap h)
    gaussProd.symm.continuous)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨⟨x, y⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
