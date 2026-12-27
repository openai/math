module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Monodromy correction

The signs and phases of this factor use determinants of **minus** geometric
Frobenius. We'll take phases, so can use Frobenius on Tate from start to finish
(the shift is positive real).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P8.Bearings

open Common Module

attribute [local instance] padicComplex acAlg

variable {A : AV ℚ} {p : Nat.Primes}

def geom (p : Nat.Primes) := (ratPlace p).frob true

/-- Inertial restriction via our local map. -/
def wire (p) (x : GalAbs ℚ →* ℂ) : IGroup p →* ℂ :=
  x.comp ((ratPlace p).loc.toMonoidHom.comp (IGroup p).subtype)

def Unram (p) (x : GalAbs ℚ →* ℂ) := wire p x = 1

namespace Seed

variable (s : Seed A p) (x : GalAbs ℚ →* ℂ)

def L := (s.w.twist (wire p x)).invariants
def K := LinearMap.ker s.N ⊓ s.L x

lemma mem_L (y) : y ∈ s.L x ↔ ∀ g, wire p x g • s.w g y = y := .rfl

private lemma fi_wire (g : IGroup p) : wire p x (fi p g) = wire p x g := by
  let σ := (localFrob (ratPlace p).Completion)
  let t := x.comp (ratPlace p).loc.toMonoidHom
  change t (σ * g.val * σ⁻¹) = t _
  rw [map_mul,map_mul,mul_comm (t σ),←map_mul,←map_mul,mul_inv_cancel_right]
  rfl

variable {x}

def Stable (P : Submodule ℂ (V A p)) :=
  ∀ ⦃y⦄, y ∈ P → fro A p y ∈ P

lemma l_stable : Stable (s.L x) := by
  intro y hy
  rw [mem_L] at *
  intro g
  rw [← End.mul_apply,s.fw,End.mul_apply,←map_smul,←fi_wire x g,hy]

lemma k_stable : Stable (s.K x) := by
  rintro y ⟨hy,h⟩
  refine ⟨?_,s.l_stable h⟩
  change s.N _ = 0 at hy ⊢
  rw [← End.mul_apply,s.fn,LinearMap.smul_apply,End.mul_apply,hy,map_zero,smul_zero]

def minusF (P : Submodule ℂ (V A p)) (h : Stable P) : End ℂ P :=
  (-fro A p).restrict (fun _ hy => P.neg_mem (h hy))

/-- The monodromy correction. -/
def correction (x : GalAbs ℚ →* ℂ) :=
  LinearMap.det (x (geom p) • minusF (s.L x) s.l_stable) /
  LinearMap.det (x (geom p) • minusF (s.K x) s.k_stable)

lemma l_one : s.L 1 = s.w.invariants := by
  ext y
  rw [mem_L]
  change (∀ g, (1:ℂ) • s.w g y = y) ↔ (∀ g, s.w g y = y)
  simp

lemma k_one : s.K 1 = inert A p := by rw [K,l_one,ker_eq]

def excess : ℕ := finrank ℂ (s.L 1) - finrank ℂ (s.K 1)

lemma ex_add : s.excess + finrank ℂ (s.K 1) = finrank ℂ (s.L 1) :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_right)

private lemma nz {P : Submodule ℂ (V A p)} (h : Stable P) :
    LinearMap.det (minusF P h) ≠ 0 := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  have i : Function.Injective (-(fro A p)) := by
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,full]
    exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
  exact fun _ _ e => Subtype.ext (i (congrArg Subtype.val e))

private lemma congr {P Q : Submodule ℂ (V A p)} (h : Stable P) (k : Stable Q) (e : P = Q) :
    LinearMap.det (minusF P h) = LinearMap.det (minusF Q k) := by cases e; rfl

lemma c_one : s.correction 1 =
    LinearMap.det (minusF (s.L 1) s.l_stable) /
      LinearMap.det (minusF (s.K 1) s.k_stable) := by simp [correction]

lemma unram (h : Unram p x) :
    s.correction x / s.correction 1 = x (geom p)^s.excess := by
  have l : s.L x = s.L 1 := by
    unfold Unram at h
    unfold L
    rw [h]
    rfl
  have k : s.K x = s.K 1 := by rw [K,K,l]
  have n : x (geom p) ≠ 0 := ((Group.isUnit _).map _).ne_zero
  rw [c_one,correction,LinearMap.det_smul,LinearMap.det_smul,
    congr _ s.l_stable l, congr _ s.k_stable k, l,k,←s.ex_add,pow_add]
  field_simp [nz]

open Polynomial

lemma k_det :
    LinearMap.det (minusF (s.K 1) s.k_stable) =
      (A.euler (ratPlace p)).coeff 0 := by
  have h : Stable (inert A p) := s.k_one ▸ s.k_stable
  rw [congr _ h s.k_one]
  change _ = (frobPoly true (rep A p) _).coeff 0
  rw [frobPoly_eq, coeff_zero_eq_eval_zero,LinearMap.eval_charpoly,map_zero]
  exact congrArg LinearMap.det (zero_sub (frobOp true (rep A p) (ratPlace p))).symm

lemma coeff_ne : (A.euler (ratPlace p)).coeff 0 ≠ 0 := by
  obtain ⟨s⟩ := seed_exists A p
  rw [←s.k_det]
  exact nz _

lemma l_top (hp : Plain A p) : s.L 1 = ⊤ := by
  rw [l_one]
  exact top_unique fun y _ g => by rw [s.trivial hp g]; rfl

lemma l_det (hp : Plain A p) :
    LinearMap.det (minusF (s.L 1) s.l_stable) =
      ((p.val : ℂ)^A.dim)⁻¹ := by
  have h : Stable (⊤ : Submodule ℂ (V A p)) := fun _ _ => True.intro
  rw [congr _ h (s.l_top hp), ← full A p,
    ← LinearMap.det_conj _ (Submodule.topEquiv)]
  congr 1

lemma twisted_ram {χ : DirichletCharacter ℂ p} (hp : Plain A p) (h : Ram χ) :
    s.correction χ.geo = 1 := by
  obtain ⟨_,⟨g,hg,rfl⟩,ne⟩ := h
  have z : s.L χ.geo = ⊥ := by
    refine le_bot_iff.mp fun y hy => ?_
    have a := (s.mem_L _ y).mp hy ⟨g,hg⟩
    rw [s.trivial hp, End.one_apply] at a
    exact (smul_eq_zero.mp (show
      (wire p χ.geo ⟨g,hg⟩ - 1) • y = 0 by rw [sub_smul,one_smul,a,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
  rw [correction, LinearMap.det_eq_one_of_finrank_eq_zero,
    LinearMap.det_eq_one_of_finrank_eq_zero, div_one]
  · rw [K,z,inf_bot_eq,finrank_bot]
  · rw [z,finrank_bot]

end Seed

lemma phase_mul (x y : ℂ) : phase (x*y) = phase x * phase y := by
  rw [phase,phase,phase,div_mul_div_comm, norm_mul,Complex.ofReal_mul]

lemma phase_same {x : ℂ} (hx : ‖x‖ = 1) : phase x = x := by simp [phase,hx]

lemma sign_ne (A p) : sign A p ≠ 0 :=
  div_ne_zero Seed.coeff_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr Seed.coeff_ne))

lemma Seed.ram {χ : DirichletCharacter ℂ p} (s : Seed A p) (hp : Plain A p) (h : Ram χ) :
    phase (s.correction χ.geo / s.correction 1) = sign A p := by
  rw [s.twisted_ram hp h, s.c_one,s.k_det,s.l_det hp,one_div,inv_div,div_inv_eq_mul,phase_mul]
  have ph : phase ((p.val : ℂ)^A.dim) = 1 := by
    rw [phase,norm_pow,Complex.norm_natCast,Complex.ofReal_pow,Complex.ofReal_natCast]
    exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
  rw [ph,mul_one,sign]

end BSD.P8.Bearings

end

/-!
# The price of a twist

The Weil conductor plus the excess (monodromy contribution) is
the ordinary codimension integral. In particular natural-number-valued,
independent of seed, and zero almost everywhere.
-/

@[expose] public noncomputable section
namespace BSD.P8.Bearings

open Common Module MeasureTheory Filter

attribute [local instance] padicComplex acAlg

variable (A : AV ℚ) (p : Nat.Primes)

def profile (r : ℝ) : ℝ :=
  finrank ℂ (V A p) -
    finrank ℂ (inertiaSpace (rep A p) ((ratPlace p).absUpper r))

def price := ⌊∫ r in Set.Ioi (-1 : ℝ), profile A p r⌋₊

abbrev J (r : ℝ) := (localUpper _ r).subgroupOf (IGroup p)

namespace Seed

variable {A p} (s : Seed A p)

def fee (r : ℝ) : ℝ :=
  finrank ℂ (V A p) - finrank ℂ (inertiaSpace s.w (J p r))

def artin := ⌊∫ r in Set.Ioi (-1 : ℝ), s.fee r⌋₊

lemma exact_area : IntegrableOn s.fee (Set.Ioi (-1)) ∧
    (∫ r in Set.Ioi (-1 : ℝ), s.fee r) = (s.artin : ℝ) := by
  have h : Duty.Whole s.fee := Duty.inertia (FiniteRep.of s.w) s.open_kernel
  obtain ⟨n,hn⟩ := h.nat (fun _ => sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _)))
  exact ⟨h.integrable, by rw [artin,hn,Nat.floor_natCast]⟩

lemma tame {r} (hr : r ≤ 0) :
    profile A p r = s.fee r + s.excess := by
  have e : inertiaSpace s.w (J p r) = s.L 1 := by
    rw [l_one]
    ext y
    exact ⟨fun h g => h ⟨g, show g.val ∈ localUpper _ r by rw [localUpper_nonpos _ hr];exact g.2⟩,
      fun h g => h g⟩
  unfold profile fee
  rw [e,FPlace.absUpper,localUpper_nonpos _ hr]
  change _ - (finrank ℂ (inert A p) : ℝ) = _
  rw [←s.ex_add,s.k_one,Nat.cast_add]
  ring

lemma wild_fee {r} (hr : 0 < r) : profile A p r = s.fee r := by
  have e : inertiaSpace s.w (J p r) = inertiaSpace (rep A p) ((ratPlace p).absUpper r) := by
    ext y
    constructor
    · rintro h ⟨_,g,hg,rfl⟩
      have t : s.w ⟨g,localUpper_le_inertia _ _ hg⟩ y = y := h ⟨_,hg⟩
      rw [s.read_wild _ (localUpper_le_wild _ hr hg)] at t
      exact t
    · intro h g
      change s.w g y = y
      rw [s.read_wild _ (localUpper_le_wild _ hr g.2)]
      exact h ⟨_,g.val,g.2,rfl⟩
  rw [profile,fee,e]

open Set in
lemma integral : IntegrableOn (profile A p) (Ioi (-1)) ∧
    (∫ r in Ioi (-1 : ℝ), profile A p r) = (↑(s.artin + s.excess) : ℝ) := by
  let f := (Iic (0 : ℝ)).indicator (fun _ => (s.excess : ℝ))
  have fi : IntegrableOn f (Ioi (-1)) := by
    unfold f
    rw [integrableOn_indicator_iff measurableSet_Iic,
      inter_comm,Ioi_inter_Iic]
    exact integrableOn_const (by simp)
  have e : profile A p = fun r => s.fee r + f r := by
    funext r
    unfold f
    rcases le_or_gt r 0 with h | h
    · rw [s.tame h,indicator_of_mem (mem_Iic.mpr h)]
    · rw [s.wild_fee h,indicator_of_notMem (show r ∉ Iic 0 from h.not_ge),add_zero]
  rw [e, integral_add s.exact_area.1 fi,s.exact_area.2,
    setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,setIntegral_const]
  exact ⟨s.exact_area.1.add fi,by simp⟩

lemma amount : price A p = s.artin + s.excess := by
  rw [price,s.integral.2,Nat.floor_natCast]

end Seed

lemma price_exact : (∫ r in Set.Ioi (-1 : ℝ), profile A p r) = (price A p : ℝ) := by
  obtain ⟨s⟩ := seed_exists A p
  rw [s.integral.2,s.amount]

lemma coast : ∀ᶠ p in cofinite, price A p = 0 := by
  have ev : ∀ᶠ p : Nat.Primes in cofinite, A.GoodAt (ratPlace p) := A.eventually_goodAt
  filter_upwards [ev] with p hp
  have e (r) : profile A p r = 0 := by
    have top : inertiaSpace (rep A p) ((ratPlace p).absUpper r) = ⊤ := by
      apply top_unique
      rintro y - ⟨_,g,hg,rfl⟩
      exact DFunLike.congr_fun (A.unram_ρVC _ hp _ (auxPrime_ne _)
        (show _ ∈ _ from ⟨g,localUpper_le_inertia _ _ hg,rfl⟩)) y
    rw [profile, top,finrank_top, sub_self]
  simp [price,e]

variable (q : Nat.Primes)

def pack (p : Nat.Primes) := if p = q then 0 else price A p
def slot (p : Nat.Primes) := p.val ^ pack A q p
def M := ∏ᶠ p, slot A q p

lemma bays : Function.HasFiniteMulSupport (slot A q) := by
  change ∀ᶠ p in cofinite, slot A q p = 1
  filter_upwards [coast A] with p hp
  simp [slot,pack,hp]

lemma filled (p) : slot A q p ≠ 0 := pow_ne_zero _ p.2.ne_zero

instance : NeZero (M A q) := ⟨finprod_ne_zero (filled A q)⟩

lemma distinct {p q : Nat.Primes} (h : p ≠ q) : p.val ≠ q.val :=
  fun e => h (Subtype.ext e)

lemma M_p (p) : (M A q).factorization p.val = pack A q p := by
  let s := ((bays A q).insert p)
  rw [M,finprod_eq_prod_of_mulSupport_subset _ (s := s.toFinset) (by simp),
    Nat.factorization_prod (fun x _ => filled A q x),Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem p (by simp)]
  · rw [slot,p.2.factorization_pow,Finsupp.single_eq_same]
  · intro x _ h
    rw [slot,x.2.factorization_pow,Finsupp.single_eq_of_ne (distinct h.symm)]

lemma M_unit : (M A q : ZMod q) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro h
  have t := q.2.factorization_pos_of_dvd (NeZero.ne (M A q)) h
  simp [M_p,pack] at t

variable (E : EC ℚ)

lemma profile_ec (r : ℝ) : profile E.toAV p r = E.codim p r := by
  let v := ((E.ρV (ell p)).pull ((ratPlace p).absUpper r).subtype)
  have h := (v.baseChangeInvariants ℂ).finrank_eq
  rw [Module.finrank_baseChange] at h
  rw [profile,dim,E.dim_eq_one,mul_one,Nat.cast_ofNat]
  exact congrArg (fun n : ℕ => (2 : ℝ) - n) h.symm

lemma charge : E.conductorExp p = (price E.toAV p : ℝ) := by
  rw [← price_exact]
  simp_rw [profile_ec,EC.conductorExp]

lemma manifest :
    E.HasConductor (q.val ^ price E.toAV q * M E.toAV q) := by
  have n := pow_ne_zero (price E.toAV q) q.2.ne_zero
  constructor
  · exact Nat.pos_of_ne_zero (mul_ne_zero n (NeZero.ne _))
  intro p
  rw [Nat.factorization_mul n (NeZero.ne _),Finsupp.add_apply,M_p,pack,
    q.2.factorization_pow,charge]
  split
  · subst p; rw [Finsupp.single_eq_same,add_zero]
  · rename_i h
    rw [Finsupp.single_eq_of_ne (distinct h),zero_add]

lemma freight : E.conductor.factorization p = price E.toAV p := by
  rw [← (manifest p E).eq]
  exact Nat.cast_injective (((manifest p E).factorization p).trans (charge p E))

end BSD.P8.Bearings

end
end OAI.NumberTheory.BirchSwinnertonDyer
