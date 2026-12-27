module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes

/-!
Notation and basics of rational slashing, and naïve weight-two Hecke operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology
open Auto

instance : SlashAction ℤ GQ (ℍ → ℂ) :=
  monoidHomSlashAction GQ.real

namespace Auto.GQ

variable (k : ℤ) (f : ℍ → ℂ)

theorem slash_def (g : GQ) : f ∣[k] g = f ∣[k] g.real := rfl

theorem slash_int (γ : SL(2,ℤ)) : f ∣[k] (int γ) = f ∣[k] γ := by
  rw [slash_def,real_int]; rfl


theorem sigma_real (g : GQ) (x : ℂ) : σ g.real x = x := by
  rw [σ,_root_.ite_eq_left g.det_real_pos]; rfl

theorem smul_slash (c : ℂ) (g : GQ) : (c • f) ∣[k] g = c • f ∣[k] g := by
  rw [slash_def, ModularForm.smul_slash, sigma_real]; rfl

def slashLinear (k : ℤ) (g : GQ) : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f ∣[k] g
  map_add' _ _ := SlashAction.add_slash ..
  map_smul' _ _ := smul_slash ..

@[simp] theorem slashLinear_apply (g : GQ) : slashLinear k g f = f ∣[k] g := rfl

theorem moeb (g : GQ) (z : ℍ) :
    (↑(g.real • z) : ℂ) = (g 0 0 * z + g 0 1)/(g 1 0 * z + g 1 1) := by
  simp [coe_smul_of_det_pos g.det_real_pos,num,denom]

theorem slash_apply (g : GQ) (z : ℍ) :
    (f ∣[k] g) z = f (g.real • z) * (g.det : ℂ)^(k-1) *
      (g 1 0 * (z:ℂ) + g 1 1)^(-k) := by
  rw [slash_def, ModularForm.slash_apply, sigma_real,abs_of_pos g.det_real_pos, det_real]
  simp [denom]

theorem smul_scalar (c : ℚˣ) (z : ℍ) : (scalar c).real • z = z := by
  apply UpperHalfPlane.ext
  have : (↑(c:ℚ) : ℂ) ≠ 0 := by exact_mod_cast c.ne_zero
  simp [moeb,this]

theorem slash_scalar (c : ℚˣ) :
    f ∣[k] (scalar c) = ((↑(c:ℚ) : ℂ)^(k-2)) • f := by
  funext z
  have hc : (↑(c:ℚ) : ℂ) ≠ 0 := by exact_mod_cast c.ne_zero
  simp [slash_apply,smul_scalar,det_eq,mul_zpow]
  rw [← zpow_neg,mul_assoc, ← zpow_add₀ hc, ← zpow_add₀ hc,
    show k-1+(k-1)+ -k = k-2 by ring, mul_comm]

theorem smul_upper (x : ℚ) (z : ℍ) : (upper x).real • z = (x:ℝ) +ᵥ z := by
  apply UpperHalfPlane.ext
  simp [moeb, add_comm]

theorem slash_upper (x : ℚ) :
    f ∣[k] (upper x) = fun z => f ((x:ℝ) +ᵥ z) := by
  funext z; simp [slash_apply,smul_upper]

end Auto.GQ

variable {k : ℤ} {f : ℍ → ℂ} {a : ℕ → ℂ}

theorem Controlled.slashQ (h : Controlled f) (k : ℤ) (g : GQ) :
    Controlled (f ∣[k] g) :=
  h.slash k g.real

theorem Vanishing.slashQ (h : Vanishing k f) (g : GQ) :
    Vanishing k (f ∣[k] g) :=
  h.slash_rat g.gl

local notation "𝟚" => (2 : ℤ)
namespace Hecke

variable (ℓ : ℕ) [NeZero ℓ]

def vMat : GQ := GQ.of ℓ 0 0 1 (by simpa using NeZero.pos ℓ)

def uMat (b : ℚ) : GQ := GQ.of 1 b 0 ℓ (by simpa using NeZero.pos ℓ)

@[simp] theorem vMat_mat : (vMat ℓ).mat = !![(ℓ:ℚ), 0; 0, 1] := rfl

@[simp] theorem uMat_mat (b) : (uMat ℓ b).mat = !![(1:ℚ), b; 0, ℓ] := rfl

@[simp] theorem vMat_det : (vMat ℓ).det = ℓ := by simp [GQ.det_eq]

@[simp] theorem uMat_det (b) : (uMat ℓ b).det = ℓ := by simp [GQ.det_eq]

def V : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
  (vMat ℓ).slashLinear 𝟚

/-- We use representatives `0,..,ℓ-1` (with a plus sign). -/
def U : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
  ∑ b : ZMod ℓ, (uMat ℓ b.val).slashLinear 𝟚

def T : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) := U ℓ + V ℓ


variable (f)

theorem V_apply : V ℓ f = f ∣[𝟚] (vMat ℓ) := rfl

theorem U_apply : U ℓ f = ∑ b : ZMod ℓ, f ∣[𝟚] (uMat ℓ b.val) := by
  simp [U,LinearMap.sum_apply]

theorem T_apply : T ℓ f = U ℓ f + V ℓ f := rfl

theorem slash_uMat_congr {f : ℍ → ℂ} (hp : Period 1 f) {x y : ℤ}
    (hxy : (x : ZMod ℓ) = (y : ZMod ℓ)) :
    f ∣[k] (uMat ℓ x) = f ∣[k] (uMat ℓ y) := by
  have h : (ℓ:ℤ) ∣ x - y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,hxy,sub_self]
  obtain ⟨t,ht⟩ := h
  have e : uMat ℓ x = GQ.upper t * uMat ℓ y := by
    rw [sub_eq_iff_eq_add.mp ht]
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply]; ring
  have p : f ∣[k] (GQ.upper t) = f := by
    rw [GQ.slash_upper]; funext z
    simpa using hp.int_mul t z
  rw [e, SlashAction.slash_mul, p]

theorem vMat_smul (z : ℍ) : (↑((vMat ℓ).real • z) : ℂ) = ℓ * z := by
  simp [GQ.moeb]

theorem uMat_smul (b : ℚ) (z : ℍ) :
    (↑((uMat ℓ b).real • z) : ℂ) = ((z:ℂ) + b)/ℓ := by
  simp [GQ.moeb]

theorem slash_vMat (z : ℍ) :
    (f ∣[𝟚] (vMat ℓ)) z = ℓ * f ((vMat ℓ).real • z) := by
  simp [GQ.slash_apply, mul_comm]

theorem slash_uMat (b : ℚ) (z : ℍ) :
    (f ∣[𝟚] (uMat ℓ b)) z = (ℓ:ℂ)⁻¹ * f ((uMat ℓ b).real • z) := by
  have : (ℓ:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  simp [GQ.slash_apply]; field_simp

theorem U_eq_slice :
    U ℓ f = fun z => slice 1 (0 : ZMod ℓ) f ((uMat ℓ 0).real • z) := by
  funext z
  simp only [U_apply,slice,Pi.smul_apply,Finset.sum_apply,slash_uMat, neg_zero,mul_zero,
    AddChar.map_zero_eq_one,one_smul,one_mul,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  apply UpperHalfPlane.ext
  rw [coe_vadd,uMat_smul,uMat_smul]
  push_cast
  ring

end Hecke

open Hecke

variable (ℓ : ℕ) [NeZero ℓ]

theorem QSeries.heckeU (h : QSeries 1 f a) :
    QSeries 1 (U ℓ f) (fun n => a (ℓ*n)) := by
  rw [U_eq_slice]
  exact h.compress one_ne_zero (fun z => by simp [uMat_smul])

theorem QSeries.heckeV (h : QSeries 1 f a) :
    QSeries 1 (V ℓ f) (fun n => ℓ * (if ℓ ∣ n then a (n/ℓ) else 0)) := by
  rw [V_apply,funext (slash_vMat f ℓ)]
  exact (h.stretch (NeZero.pos ℓ) (vMat_smul ℓ)).smul ℓ

theorem QSeries.heckeT (h : QSeries 1 f a) :
    QSeries 1 (T ℓ f) (fun n => a (ℓ*n) + ℓ * (if ℓ ∣ n then a (n/ℓ) else 0)) :=
  (h.heckeU ℓ).add (h.heckeV ℓ)


namespace Controlled

theorem heckeU (h : Controlled f) : Controlled (U ℓ f) := by
  rw [U_apply]; exact sum fun _ _ => h.slashQ _ _

theorem heckeV (h : Controlled f) : Controlled (V ℓ f) := h.slashQ _ _

theorem heckeT (h : Controlled f) : Controlled (T ℓ f) :=
  (h.heckeU ℓ).add (h.heckeV ℓ)

end Controlled

namespace Vanishing

theorem heckeU (h : Vanishing 2 f) : Vanishing 2 (U ℓ f) := by
  rw [U_apply]; exact sum fun _ _ => h.slashQ _

theorem heckeV (h : Vanishing 2 f) : Vanishing 2 (V ℓ f) := h.slashQ _

theorem heckeT (h : Vanishing 2 f) : Vanishing 2 (T ℓ f) :=
  (h.heckeU ℓ).add (h.heckeV ℓ)

end Vanishing

namespace Hecke

variable {r : ℕ} [NeZero r]

theorem U_U_comm (h : QSeries 1 f a) (r) [NeZero r] :
    U ℓ (U r f) = U r (U ℓ f) := by
  apply ((h.heckeU r).heckeU ℓ).ext
  simpa only [mul_left_comm r ℓ] using (h.heckeU ℓ).heckeU r

theorem V_V_comm (ℓ r : ℕ) [NeZero ℓ] [NeZero r] (f) :
    V ℓ (V r f) = V r (V ℓ f) := by
  have e : vMat ℓ * vMat r = vMat r * vMat ℓ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,mul_comm]
  simp only [V_apply,← SlashAction.slash_mul,e]

variable {ℓ}

theorem U_V_comm (h : QSeries 1 f a) (hc : ℓ.Coprime r) :
    U ℓ (V r f) = V r (U ℓ f) := by
  apply ((h.heckeV r).heckeU ℓ).ext
  convert (h.heckeU ℓ).heckeV r using 1
  funext n
  have hh : r ∣ ℓ*n ↔ r ∣ n := ⟨hc.symm.dvd_of_dvd_mul_left,(dvd_mul_of_dvd_right · _)⟩
  simp only [hh]
  split
  · rw [Nat.mul_div_assoc _ ‹r ∣ n›]
  · rfl

theorem U_T_comm (h : QSeries 1 f a) (hc : ℓ.Coprime r) :
    U ℓ (T r f) = T r (U ℓ f) := by
  rw [T_apply,map_add,U_U_comm ℓ h,U_V_comm h hc,T_apply]

theorem V_T_comm (h : QSeries 1 f a) (hc : ℓ.Coprime r) :
    V ℓ (T r f) = T r (V ℓ f) := by
  rw [T_apply,map_add,← U_V_comm h hc.symm,V_V_comm,T_apply]

theorem T_comm (h : QSeries 1 f a) (hc : ℓ.Coprime r) :
    T ℓ (T r f) = T r (T ℓ f) := by
  rw [T_apply,U_T_comm h hc,V_T_comm h hc,← map_add]
  rfl

end Hecke


variable {Γ : Subgroup SL(2,ℤ)}

theorem Invariant.slash_rat (h : Invariant Γ k f) (g : GQ) :
    Invariant (conjGL Γ g.real) k (f ∣[k] g) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx
  rw [GQ.slash_def,ModularForm.SL_slash,← SlashAction.slash_mul,
    ← inv_mul_cancel_right (g.real * (x : GL (Fin 2) ℝ)) g.real, ← e,
    SlashAction.slash_mul, ← ModularForm.SL_slash, h _ hy]

/-- Union over congruence levels. -/
def CongForm (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ IsForm (Gamma N) k f

theorem IsForm.cong (h : IsForm Γ k f) (hc : IsCongruenceSubgroup Γ) : CongForm k f := by
  obtain ⟨N,hn,le⟩ := hc
  exact ⟨N,hn,h.mono le⟩

namespace CongForm

theorem controlled (h : CongForm k f) : Controlled f := by
  obtain ⟨_,_,h⟩ := h
  exact h.controlled

theorem slash (h : CongForm k f) (g : GQ) : CongForm k (f ∣[k] g) := by
  obtain ⟨N,hN,h⟩ := h
  have : NeZero N := ⟨hN⟩
  exact IsForm.cong ⟨h.controlled.slashQ _ _, h.invariant.slash_rat g⟩
    ((Gamma_is_cong_sub N).conjGL g.gl)

variable {k' : ℤ} {g : ℍ → ℂ}

theorem zero : CongForm k 0 := ⟨1, one_ne_zero, IsForm.zero⟩

theorem pair (hf : CongForm k f) (hg : CongForm k' g) :
    ∃ N : ℕ, N ≠ 0 ∧ IsForm (Gamma N) k f ∧ IsForm (Gamma N) k' g := by
  obtain ⟨m,hm,hf⟩ := hf
  obtain ⟨n,hn,hg⟩ := hg
  exact ⟨m*n,mul_ne_zero hm hn,hf.mono (gamma_mono (dvd_mul_right ..)),
    hg.mono (gamma_mono (dvd_mul_left ..))⟩

theorem add (hf : CongForm k f) (hg : CongForm k g) : CongForm k (f+g) := by
  obtain ⟨n,hn,hf,hg⟩ := hf.pair hg
  exact ⟨n,hn,hf.add hg⟩

theorem smul (hf : CongForm k f) (c : ℂ) : CongForm k (c • f) := by
  obtain ⟨n,hn,hf⟩ := hf
  exact ⟨n,hn,hf.smul _⟩

theorem mul (hf : CongForm k f) (hg : CongForm k' g) : CongForm (k+k') (f*g) := by
  obtain ⟨n,hn,hf,hg⟩ := hf.pair hg
  exact ⟨n,hn,hf.mul hg⟩

def submodule (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | CongForm k f}
  zero_mem' := zero
  add_mem' := add
  smul_mem' _ _ h := smul h _

end CongForm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
