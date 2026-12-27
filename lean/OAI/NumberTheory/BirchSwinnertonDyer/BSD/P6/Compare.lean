module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Harmonics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Admitted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.MakeRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.KummerPin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.Hold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Unison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Harmonics: numerical regulator formulas and cyclotomic interpolation

Specification linked to the P6 internal theorem via Notes and the
zeta system comparison. Use a single input combining both parities.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Comparator.Kato Common
open Patch Brand
open BirchSwinnertonDyer.BSDSpec.Kato hiding Γ Λ Branch
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix Real

namespace Pinch

variable {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes}

open Common.EC

section
variable (R : Rig E W p)

lemma pairing {e : ℤ} (he : e = 1 ∨ e = -1) :
    E.brace (R.F.y e) (R.F.X e) = 2 := by
  rw [brace_int]
  exact (R.F.signs e he).2.2.1

lemma both {e : ℤ} (he : e = 1 ∨ e = -1) :
    R.F.pair (R.F.y e) (R.F.X 1 + R.F.X (-1)) = 2 := by
  have h := E.brace_int_conj (R.F.y e) (R.F.X (-e))
  rw [(R.vane _ he).conj,R.X_sign _ (by omega),neg_neg,
    brace_smul_left,brace_smul_right] at h
  have e₁ := pairing R he
  change R.F.y e ⬝ᵥ (E.luff *ᵥ _) = 2
  rw [← brace_int,brace_add_right]
  rcases he with rfl|rfl <;> simp at h <;> omega

include R in
lemma fixed_support :
    ∃ S, E.Eligible p S ∧
      ∀ q : Primes, q ≠ p → (W.baseChange (ZMod q)).Δ ≠ 0 → q ∉ S := by
  obtain ⟨D,h⟩ := E.exists_eligible p
  obtain ⟨hp,hq⟩ := (R.support D).mpr h
  refine ⟨D.filter (fun q => q = p ∨ (W.baseChange (ZMod q)).Δ = 0),
    (R.support _).mp ⟨by simp [hp], ?_⟩, ?_⟩
  · intro q nh hz
    exact hq q (fun hD => nh (Finset.mem_filter.mpr ⟨hD,Or.inr hz⟩)) hz
  · exact fun q h₁ h₂ h => (Finset.mem_filter.mp h).2.elim h₁ h₂

end

open P4
section Deligne
variable {n : ℕ} (R : Rig E W p)

lemma arch {x : Symbol (E.cof.shift n)}
    (hx : E.Signed (R.F.y ((-1)^n)) n ∅ x) (i) :
    (star (x.arch i) - x.arch i) / 2 =
      deriv E.entireL (1 - n) / (2 * π * Complex.I) *
        (R.F.X ((-1)^n) i / 2 : ℂ) := by
  have he : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := neg_one_pow_eq_or ℤ n
  let X := R.F.X ((-1)^n)
  have hX : (E.cof.shift n).conj *ᵥ X = -X := by
    rw [Coeff.shift_conj,Matrix.smul_mulVec,R.X_sign _ he]
    rcases he with h|h <;> simp [h,X]
  let u : E.cofShape → ℂ := fun i => (X i : ℂ)
  have hu : (E.cof.shift n).conj.castInt ℂ *ᵥ u = -u := by
    funext j
    have h := congrArg (Int.castRingHom ℂ) (congrFun hX j)
    rw [RingHom.map_mulVec,Pi.neg_apply,map_neg] at h
    exact h
  let c := deriv E.entireL (1 - n) / (2 * π * Complex.I)
  have k := ((R.vane _ he).fixed_shift (x.arch + (c / 2) • u)).mpr (by
    rw [brace_add_right,brace_smul_right,hx.arch, ← brace_cast, pairing R he,
      show E.patchL ∅ = E.entireL by ext; simp [patchL]]
    unfold c
    push_cast
    field_simp
    simp)
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,hx.backed.arch_real,hu] at k
  have ki : star (x.arch i) + c / 2 * -u i = x.arch i + c / 2 * u i := congrFun k i
  change _ = c * (u i / 2)
  linear_combination ki / 2
end Deligne

section Finite
variable {n : ℕ} (R : Rig E W p)

include R in
lemma price (hn : 1 ≤ n) :
    (E.pFactor p (-(n:ℤ)) : ℚ_[p]) =
      Polynomial.aeval ((p.val : ℚ_[p])^(n-1)) (euler W p) := by
  rw [R.euler,E.pFactor_eq,neg_neg,← show (↑(n - 1):ℤ) = ↑n - 1 by simpa using Int.ofNat_sub hn,zpow_natCast]
  rw [show ∀ r : ℚ, (r : ℚ_[p]) = algebraMap ℚ ℚ_[p] r by simp]
  rw [← Polynomial.aeval_algebraMap_apply,map_pow,map_natCast]

lemma finite {x : Symbol (E.cof.shift n)}
    (hx : E.Note (R.F.y ((-1)^n)) n ∅ x) (hn : 1 ≤ n)
    (T : Split p) {b : ℤ_[p]} {z : Γ → E.cofShape → T.Ω}
    {S}
    (hz : E.Kato S n (R.F.y (sign (n : Branch p))) (2 * b) (rinse (T.cut n) z))
    : ∃ f : T.Ω →ₐ[ℤ_[p]] ℤ_[p], Continuous f ∧ (∀ u, f (T.ψ u) = u.val ^ n) ∧
      ∃ w, ∀ g i, (f (z g i) : ℚ_[p]) / (2 * b) =
        Polynomial.aeval ((p.val : ℚ_[p]) ^ (n-1)) (euler W p) * x.z p g i +
          post ((E.cof.shift n).actQ p) w g i := by
  let w : Λ p →ₐ[ℤ_[p]] ℤ_[p] := { weight p n with commutes' := weight_base p n }
  refine ⟨w.comp (T.cut n), (continuous_weight p n).comp (T.continuous_cut n), ?_, ?_⟩
  · intro u
    rw [AlgHom.comp_apply,T.cut_ψ]
    change weight p n _ = _
    simpa using weight_char p n u
  rw [sign_nat] at hz
  have ne : ((2 * b : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hz.ne
  have h := (hx.positive hz).smul (((2 * b : ℤ_[p]) : ℚ_[p]))⁻¹
  have hfare : E.fare p (wind (n : Branch p)) (insert p ∅) = 1 := by simp [fare_def]
  rw [inv_smul_smul₀ ne,hfare,one_smul,ite_eq_right (Finset.notMem_empty p),price R hn] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun g i => ?_⟩
  push_cast at hv
  rw [div_eq_inv_mul]
  exact congrFun (congrFun hv g) i

end Finite

open SampleSpec

variable (c : Comparator.Kato.Chart E W p) (Z : c.Systems)

local notation "u" => c.R.F.X 1 + c.R.F.X (-1)

lemma cuts {S : Finset Primes} (hs : E.Eligible p S) (τ : Branch p) :
    E.Kato S τ (c.y τ) (2*Z.b) (rinse (c.T.cut τ) (Z.z (lift u))) := by
  have h := c.good_int hs τ Z u
  rw [c.weight_int,both c.R (sign_cases τ),Int.cast_ofNat] at h
  exact ⟨hs,c.vane τ,mul_ne_zero two_ne_zero Z.ne,crewRelative _ h.1,h.2⟩

def pitch (cal : KummerPin c.R.F c.pin) : Pitch W placesQ p E.cofShape :=
  ⟨c.R.F,c.pin,cal,c.T.toTower,Z.b,Z.ne,Z.z (lift u),
    ((c.base.mem_Z _).mp (Z.mem _)).1,
    fun q hq good g hg => funext fun i => c.T.cut_inj fun τ => by
      obtain ⟨S,hs,hmin⟩ := fixed_support c.R
      rw [Pi.zero_apply,map_zero]
      exact congrFun ((cuts c Z hs τ).relative.quiet q (hmin q hq good) _ ⟨g,hg,rfl⟩) i,
    Z.rule u⟩

lemma registers (cal : KummerPin c.R.F c.pin) (n : ℕ) (hn : 1 ≤ n) (x)
    (hx : E.Note (c.R.F.y ((-1)^n)) n ∅ x) :
    (pitch c Z cal).Registers E.entireL n (Equiv.refl _) (markEquiv _ x) := by
  obtain ⟨S,hS⟩ := E.exists_eligible p
  have hs := hx.toSigned
  refine ⟨?_,⟨hs.backed.continuous p,fun g h =>
    (hs.backed.cocycle p g h).trans (add_comm ..)⟩,
    arch c.R hs, finite c.R hx hn c.T (cuts c Z hS _)⟩
  intro g i j
  exact congrFun (congrFun (E.cof.shift_act n p g) i) j

lemma one (R : Rig E W p) (kummer : ∀ d, KummerPin R.F d) :
    ∃ t : Pitch W placesQ p E.cofShape, t.F = R.F ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x, E.Note (R.F.y ((-1)^n)) n ∅ x →
        t.Registers E.entireL n (Equiv.refl _) (markEquiv _ x) := by
  obtain ⟨c,rfl⟩ := R.chart_quay
  obtain ⟨Z⟩ := c.exists_system
  exact ⟨pitch c Z (kummer _),rfl,registers c Z (kummer _)⟩

end Pinch

open SampleSpec

public theorem harmonicsAt : HarmonicsAt atlas := by
  intro W hE hm
  let E := Cubic.ec (W.baseChange ℚ)
  obtain ⟨R,hspeed,htor,hconst⟩ := many_rigs W hm
  choose t ht using fun p => Pinch.one (R p) ((R p).kummerPin (hspeed p) (htor p))
  let q : Primes := ⟨2,Nat.prime_two⟩
  refine ⟨_,_,_,t,E.entireL,?_,E.entireL_differentiable,?_,?_⟩
  · intro p r
    obtain ⟨y,X⟩ := hconst p r
    rw [(ht p).1,(ht r).1]
    refine ⟨(hspeed p).trans (hspeed r).symm,AddMonoidHom.ext fun x => ?_,y,X,rfl⟩
    rw [(R p).period,(R r).period]
  · intro s hs
    rw [E.entireL_eq_L hs]
    refine ⟨E.eulerCompatible.good.L_ne_zero (by simp; linarith),
      (E.hasProd_L hs).congr_fun fun r => ?_⟩
    rw [(R q).euler,E.D_eq,Complex.cpow_neg,one_div]
  · intro n hn
    constructor
    · rw [show (1 : ℂ) - n = - ((n-1 : ℕ) : ℂ) by
        rw [Nat.cast_sub hn,Nat.cast_one]; ring]
      exact E.entireL_neg_nat _
    have hy := (R q).vane ((-1)^n) (neg_one_pow_eq_or ℤ n)
    obtain ⟨x,hx⟩ := EC.exists_note hy hn ∅
    have hs := hx.toSigned
    refine ⟨_,Equiv.refl _,markEquiv _ x,aligned _,(admitted_iff x).mpr ⟨hs.backed,hx.bk⟩,
      hs.nonreal_of_ne hy hn (by simp [EC.dues]),fun p => (ht p).2 n hn x ?_⟩
    rwa [show (R p).F.y = (R q).F.y from (hconst p q).1]

public theorem harmonics : Harmonics :=
  ⟨_,harmonicsAt⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
