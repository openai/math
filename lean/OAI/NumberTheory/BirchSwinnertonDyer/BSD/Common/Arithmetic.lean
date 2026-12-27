module

-- `torus_three` computes the degree-three rank for the Tate module of a split torus.

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FlowBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateModPow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RatNormPrescribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fares
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochArithmetic.ArithmeticAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open Function

namespace Share
namespace Coupon

/-!
Suppose a group E (our characters) has an exact sequence

    0 → B[p^∞] → E → D → 0

for D rows of shares; Γ acts on B,E (implicitly acts trivially on D).
Suppose the connecting map is Kummer for m times the basis section of
B^Γ in these coordinates. Compute its kernel and count E^Γ.
-/

open BlochArithmetic

variable {Γ ι : Type} {p : Nat.Primes}
    {A B E D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup E] [AddCommGroup D]

def send (p : Nat.Primes) (g : A →+ B) : pri A p →+ pri B p :=
  AddMonoidHom.mk'
    (fun x => ⟨g x.val,x.prop.imp fun _ h => by rw [← map_nsmul,h,map_zero]⟩)
    (fun x y => Subtype.ext (g.map_add x.val y.val))

section Boundary

variable (ext : A →+ B) (ρ : Γ → B →+ B) (act : Γ → E →+ E)
    (hi : Injective ext) (fix : ∀ x, (∀ σ, ρ σ x = x) ↔ x ∈ ext.range)
    (j : pri B p →+ E) (k : E →+ D)
    (hj : Injective j) (ex : Exact j k)
    (hjρ : ∀ σ z, act σ (j z) = j (send p (ρ σ) z))

/-- The lift has obstruction cocycle identified with the Kummer cocycle
from a pⁿ-division y. This is a condition on the connecting class as
we are free to choose the lift and division. -/
def Caught (d : D) (n : ℕ) (a : A) : Prop :=
  ∃ e y, k e = d ∧ p.val^n • y = ext a ∧
    ∃ z : Γ → pri B p, (∀ σ, act σ e - e = j (z σ)) ∧ (∀ σ, ρ σ y - y = (z σ).val)

lemma caught_add (n d d' a a')
    (h : Caught ext ρ act j k d n a) (h' : Caught ext ρ act j k d' n a') :
    Caught ext ρ act j k (d + d') n (a + a') := by
  obtain ⟨e,y,rfl,hy,z,he,hz⟩ := h
  obtain ⟨e',y',rfl,hy',z',he',hz'⟩ := h'
  refine ⟨e + e', y + y', map_add ..,by rw [smul_add,hy,hy',map_add],z+z',fun σ => ?_,fun σ => ?_⟩
  · rw [map_add,add_sub_add_comm,he,he',Pi.add_apply,map_add]
  · rw [map_add,add_sub_add_comm,hz,hz']; rfl

lemma caught_all [DecidableEq ι] [Fintype ι] (a : (ι → ℤ) →+ A) (d : (ι → ℤ) →+ D) (n : ℕ)
    (h : ∀ i, Caught ext ρ act j k (d (Pi.single i 1)) n (a (Pi.single i 1))) (x) :
    Caught ext ρ act j k (d x) n (a x) := by
  let S : AddSubgroup (ι → ℤ) := {
    carrier := {x | Caught ext ρ act j k (d x) n (a x)}
    zero_mem' := by
      simp only [_root_.Set.mem_ofPred_eq,map_zero]
      exact ⟨0,0,map_zero _, by simp,0,by simp,by simp⟩
    add_mem' := by
      intro y z hy hz
      simp only [_root_.Set.mem_ofPred_eq,map_add]
      exact caught_add _ _ _ _ _ _ _ _ _ _ hy hz
    neg_mem' := by
      rintro w ⟨e,y,he,hy,z,he',hz⟩
      simp only [_root_.Set.mem_ofPred_eq,map_neg]
      refine ⟨-e,-y,by rw [map_neg,he],by rw [smul_neg,hy,map_neg],-z,fun σ => ?_,fun σ => ?_⟩
      · rw [map_neg,Pi.neg_apply,map_neg,← he']
        abel
      · show _ = -(z σ).val
        rw [map_neg,← hz]
        abel }
  have : x ∈ S := by
    rw [← Finset.univ_sum_single x]
    refine S.sum_mem fun i _ => ?_
    simpa only [← Pi.single_smul, zsmul_eq_mul, Int.cast_id, id_eq,mul_one] using S.zsmul_mem (h i) (x i)
  exact this

variable (X : Frame ι A) (m : ℕ) (s : Share p (ι → ℤ_[p]) D)
    (h : ∀ n a, Caught ext ρ act j k (s.integral.q n a) n (X.sec (m • a)))

include hi fix hj ex hjρ h

lemma kernel (d : D) :
    (∃ e, k e = d ∧ ∀ σ, act σ e = e) ↔ m • d = 0 := by
  obtain ⟨n,a,rfl⟩ := s.integral.cover d
  obtain ⟨e,y,he,hy,z,hz,hz'⟩ := h n a
  -- Changing lift by a torsion point w shifts division by w.
  have iff (w : pri B p) :
      (∀ σ, act σ (e - j w) = e - j w) ↔ y - w.val ∈ ext.range := by
    rw [← fix]
    refine forall_congr' fun σ => ?_
    rw [map_sub,map_sub,hjρ,sub_eq_sub_iff_sub_eq_sub, hz, ← map_sub, hj.eq_iff]
    conv_rhs => rw [sub_eq_sub_iff_sub_eq_sub,hz']
    exact Subtype.ext_iff
  rw [← map_nsmul,s.integral.ker]
  constructor
  · rintro ⟨e',he',hf⟩
    obtain ⟨w,hw⟩ := (ex (e-e')).mp (by rw [map_sub,he,he',sub_self])
    obtain ⟨x,hx⟩ := (iff w).mp (by rw [hw,sub_sub_cancel]; exact hf)
    obtain ⟨r,hr⟩ := w.prop
    have t : p.val^r • (p.val^n • x) = p.val^r • X.sec (m • a) := by
      apply hi
      rw [map_nsmul,map_nsmul,hx,map_nsmul,smul_sub,hy,smul_sub,smul_comm _ _ w.val,hr,smul_zero,sub_zero]
    have t' := congrArg X.coord t
    rw [map_nsmul,map_nsmul,map_nsmul,X.leftInv _] at t'
    exact ⟨_, nsmul_right_injective (pow_ne_zero _ p.prop.ne_zero) t'⟩
  · rintro ⟨b,hb⟩
    let w : pri B p := ⟨y - ext (X.sec b),n,by
      rw [smul_sub,hy,← map_nsmul,← map_nsmul,hb,sub_self]⟩
    exact ⟨e - j w,by rw [map_sub,he,(ex _).mpr ⟨_,rfl⟩,sub_zero],
      (iff w).mpr ⟨_,(sub_sub_cancel ..).symm⟩⟩

variable (S : AddSubgroup E) (mem : ∀ e, e ∈ S ↔ ∀ σ, act σ e = e)
include mem

lemma card_invariants :
    Nat.card S = Nat.card (pri X.coord.ker p) * Nat.card (ntors D m) := by
  have kv := kernel ext ρ act hi fix j k hj ex hjρ X m s h
  have memj (z) : j z ∈ S ↔ z.val ∈ ext.range := by
    rw [mem,← fix]
    exact forall_congr' fun σ => by rw [hjρ,hj.eq_iff]; exact Subtype.ext_iff
  let f := (j.comp (send p (ext.comp X.coord.ker.subtype))).codRestrict S
    (fun _ => (memj _).mpr ⟨_,rfl⟩)
  let g := (k.comp S.subtype).codRestrict (ntors D m)
    (fun e => (kv _).mp ⟨_,rfl,(mem _).mp e.prop⟩)
  refine card_of_exact (show Exact f g from ?_) ?_ ?_
  · rintro ⟨e,he⟩
    constructor
    · intro h0
      obtain ⟨z,rfl⟩ := (ex e).mp (congrArg Subtype.val h0)
      obtain ⟨x,hx⟩ := (memj z).mp he
      obtain ⟨n,hn⟩ := z.prop
      have hx0 : p.val^n • x = 0 := hi (by rw [map_nsmul,hx,hn,map_zero])
      have hx' : X.coord x = 0 := nsmul_right_injective (pow_ne_zero n p.prop.ne_zero)
        (by beta_reduce; rw [← map_nsmul,hx0,map_zero,smul_zero])
      exact ⟨⟨⟨x,hx'⟩,n,Subtype.ext hx0⟩,Subtype.ext (congrArg j (Subtype.ext hx))⟩
    · rintro ⟨x,hx⟩
      rw [← hx]
      exact Subtype.ext ((ex _).mpr ⟨_,rfl⟩)
  · intro x y h
    exact Subtype.ext (Subtype.ext (hi (congrArg Subtype.val (hj (congrArg Subtype.val h)))))
  · intro d
    obtain ⟨e,he,hf⟩ := (kv _).mpr d.prop
    exact ⟨⟨e,(mem _).mpr hf⟩,Subtype.ext he⟩

lemma alog_invariants [Finite ι] (hm : m ≠ 0) :
    Finite S ∧ alog p S = padicValNat p (m^Nat.card ι * Nat.card X.coord.ker) := by
  have h := card_invariants ext ρ act hi fix j k hj ex hjρ X m s h S mem
  rw [s.card_int m hm,mul_comm] at h
  have hp := pow_ne_zero (padicValNat p m) p.prop.ne_zero
  refine ⟨Nat.finite_of_card_ne_zero (by rw [h]; exact mul_ne_zero (pow_ne_zero _ hp) Nat.card_pos.ne'),?_⟩
  rw [alog,h,padicValNat.mul (pow_ne_zero _ hp) Nat.card_pos.ne',
    padicValNat.mul (pow_ne_zero _ hm) Nat.card_pos.ne',PPrimary.card,
    padicValNat.pow,padicValNat.pow,padicValNat.self p.prop.one_lt,mul_one,padicValNat.pow]

end Boundary

lemma from_columns [Fintype ι] [DecidableEq ι]
    (ext : A →+ B) (ρ : Γ → B →+ B) (act : Γ → E →+ E)
    (hi : Injective ext) (fix : ∀ x, (∀ σ, ρ σ x = x) ↔ x ∈ ext.range)
    (S : AddSubgroup E) (mem : ∀ e, e ∈ S ↔ ∀ σ, act σ e = e)
    (X : Frame ι A) (m : ℕ) (hm : m ≠ 0)
    {Y L : Type} [AddCommGroup Y] [AddCommGroup L]
    (y : Share p Y (pri B p)) (t : Share p L E) (s : Share p (ι → ℤ_[p]) D)
    (α : Γ → Y → Y) (β : Γ → L → L)
    (hy : ∀ σ n a, ρ σ (y.q n a).val = (y.q n (α σ a)).val)
    (ht : ∀ σ n z, act σ (t.q n z) = t.q n (β σ z))
    (i : Y →+ L) (π : L →+ (ι → ℤ_[p]))
    (inj : Injective i) (ex : Exact i π) (sur : Surjective π)
    (ia : ∀ σ a, i (α σ a) = β σ (i a))
    (col : ∀ a, ∃ (z : L) (τ : Γ → Y),
      π z = Pi.single a 1 ∧ (∀ σ, β σ z - z = i (τ σ)) ∧
      ∀ n, ∃ b, p.val^n • b = ext (m • X.sec (Pi.single a 1)) ∧
        ∀ σ, ρ σ b - b = (y.q n (τ σ)).val) :
    Finite S ∧ alog p S = padicValNat p (m^Nat.card ι * Nat.card X.coord.ker) := by
  obtain ⟨j,k,ji,kπ,jinj,jex,-⟩ := y.push_ses t s i π inj ex sur
    (fun n _ h => nsmul_right_injective (pow_ne_zero _ p.prop.ne_zero)
      (h.trans (smul_zero (p.val^n)).symm))
  have jr (σ z) : act σ (j z) = j (send p (ρ σ) z) := by
    obtain ⟨n,a,rfl⟩ := y.cover z
    rw [ji,ht,← ia,← ji]
    exact congrArg j (Subtype.ext (hy σ n a).symm)
  refine alog_invariants ext ρ act hi fix j k jinj jex jr X m s (fun n => ?_) S mem hm
  let f : (ι → ℤ) →+ A := X.sec.comp (nsmulAddMonoidHom m)
  refine caught_all ext ρ act j k f (s.integral.q n) n (fun a => ?_)
  obtain ⟨z,τ,hπ,hz,hh⟩ := col a
  obtain ⟨b,hb,hτ⟩ := hh n
  refine ⟨t.q n z,b,?_,hb.trans (congrArg ext (map_nsmul X.sec ..).symm),
    fun σ => y.q n (τ σ),fun σ => ?_,hτ⟩
  · rw [kπ,hπ,s.integral_q]
    exact congrArg _ (funext fun _ => by simp [Pi.single_apply])
  · rw [ht,ji,← map_sub,hz]

end Coupon
end Share

namespace AV
open _root_.CategoryTheory CategoryTheory Share BlochArithmetic
open scoped BSD.ModuleTop

lemma fareInv_bloch {K : Type} [Field K] [CharZero K] (A : AV K) (p : Nat.Primes)
    {ι : Type} [Fintype ι] [DecidableEq ι] (X : Frame ι (A.dual.pts K))
    (m : ℕ) (hm : m ≠ 0) (q : ι → A.dual.pts K)
    (hq : ∀ a, q a = m • X.sec (Pi.single a 1)) :
    let T := (A.bloch q).TpRep p
    Finite T.fareInv ∧ alog p T.fareInv = padicValNat p (m^Nat.card ι * Nat.card X.coord.ker) := by
  intro T
  obtain ⟨i,π,h,-,-,col⟩ := Cartier.tp A p (A.bloch_smoothExact q) q (Iso.refl _) (by simp) (by simp)
  obtain ⟨s⟩ := (CRep.fareInv_torus ι (K := K) (p := p)).1
  refine Coupon.from_columns (A.dual.extend K (AlgebraicClosure K))
    (DistribSMul.toAddMonoidHom _) T.fareAct
    (A.dual.extend_injective ..) (fun x =>
      ⟨A.dual.gal_descend x, by rintro ⟨_,rfl⟩ σ; exact A.dual.smul_extend ..⟩)
    _ (fun _ => Iff.rfl) X m hm (tate (A.dual.surjective_nsmul_ac p))
    T.fareShare s (fun σ => A.dual.ρT p σ) (fun σ => T.tilted.ρ σ)
    (fun _ _ _ => rfl) T.fareShare_act i.hom.toAddMonoidHom π.hom.toAddMonoidHom
    h.injective h.exact h.surjective i.comm (fun a => ?_)
  obtain ⟨τ,z,hk,-,hz,hρ⟩ := col a
  refine ⟨z,τ,hz,hρ,fun n => ?_⟩
  rw [hq a] at hk
  obtain ⟨b,hb,hτ⟩ := hk.proj n
  exact ⟨b,hb,fun σ => (hτ σ).symm⟩

end AV
end BSD.Common

namespace BSD.Common.BlochArithmetic

open _root_.CategoryTheory CategoryTheory Function Filter

section Torus

variable {ι : Type} [Finite ι]

lemma torus_mem (p : Nat.Primes) (x : (GS.splitTorus ℚ ι).pts ℚ_[p]) :
    x ∈ (GS.splitTorus ℚ ι).boundedOver ℚ_[p] ↔ ∀ i,
      ‖(Additive.toMul (x i) : ℚ_[p]ˣ).val‖ = 1 :=
  GS.splitTorus_mem_bounded_iff _

public lemma torus_approx : (GS.splitTorus ℚ ι).DivApproximation := by
  intro x hx
  have h (i : ι) : {p : Nat.Primes | ‖(Additive.toMul (x p i) : ℚ_[p]ˣ).val‖ ≠ 1}.Finite :=
    hx.mono fun p hp => (torus_mem p _).mp hp i
  choose y hy using fun i => exists_rat_prescribe_norm _ (h i)
  refine ⟨fun i => Additive.ofMul (y i), fun p => (torus_mem p _).mpr fun i => ?_⟩
  let z : ℚ_[p]ˣ := Additive.toMul (x p i)
  show ‖((z / Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (y i)).val)‖ = 1
  rw [Units.val_div_eq_div_val,norm_div]
  show _ / ‖algebraMap ℚ ℚ_[p] (y i).val‖ = _
  rw [hy]
  exact div_self (norm_ne_zero_iff.mpr z.ne_zero)

private lemma sign_iff (x : ℚˣ) :
    (∀ p : Nat.Primes, ‖algebraMap ℚ ℚ_[p] x.val‖ = 1) ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have h := Place.product_formula x.ne_zero
    rw [finprod_eq_single _ (.infinite ratInf)] at h
    · change ‖(x.val : ℝ)‖ ^ Module.finrank ℝ ℝ = 1 at h
      rw [Module.finrank_self,pow_one,Real.norm_eq_abs,abs_eq zero_le_one] at h
      exact h.imp (fun h => Units.ext (show x.val = 1 by exact_mod_cast h))
        (fun h => Units.ext (show x.val = -1 by exact_mod_cast h))
    · rintro (p|v) hv
      · exact (congrArg (· ^ _) (hx p)).trans (one_pow _)
      · exact (hv rfl).elim
  · rintro (rfl|rfl) p <;> simp

public lemma torus_allBounded_iff (x : (GS.splitTorus ℚ ι).pts ℚ) :
    x ∈ (GS.splitTorus ℚ ι).allBounded ↔ ∀ i,
      (Additive.toMul (x i) : ℚˣ) = 1 ∨ (Additive.toMul (x i) : ℚˣ) = -1 := by
  simp_rw [GS.mem_allBounded,GS.mem_boundedAt,torus_mem,← sign_iff]
  exact forall_comm

public lemma card_torus : Nat.card (GS.splitTorus ℚ ι).allBounded = 2 ^ Nat.card ι := by
  let s : Bool → ℚˣ := fun b => if b then 1 else -1
  have hs : Function.Injective s := by
    intro a b h
    have := congrArg Units.val h
    cases a <;> cases b <;> norm_num [s] at *
  let f : (ι → Bool) → (GS.splitTorus ℚ ι).allBounded := fun x =>
    ⟨fun i => Additive.ofMul (s (x i)), (torus_allBounded_iff _).mpr fun i => by
      show s (x i) = 1 ∨ s (x i) = -1
      cases x i <;> simp [s]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ?_), Nat.card_fun]
  · simp
  constructor
  · exact fun _ _ h => funext fun i => hs (congrArg (fun x => Additive.toMul (x.val i)) h)
  · rintro ⟨y,hy⟩
    have h (i) : ∃ b, s b = Additive.toMul (y i) := by
      rcases (torus_allBounded_iff y).mp hy i with h | h
      · exact ⟨true,h.symm⟩
      · exact ⟨false,h.symm⟩
    choose x hx using h
    exact ⟨x,Subtype.ext (funext hx)⟩

end Torus

variable {S : Finset Nat.Primes} {p : Nat.Primes}
  (hp : p ∈ S) (M : CRep ℤ_[p] (GalS ℚ S))

open Module hiding Finite Injective

section
variable [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [IsTorsionFree ℤ_[p] M] (r : Ref ℚ)
include hp

public lemma torus_three {ι : Type} [Finite ι] (e : M.absGal ≅ (GS.splitTorus ℚ ι).TpRep p) :
    finrank ℤ_[p] (M.Hc r 3) = Nat.card ι ∧ IsTorsionFree ℤ_[p] (M.Hc r 3) := by
  have := M.fg_Hc r hp 3
  rw [← FGP.eventually_card_free_iff]
  obtain ⟨⟨s⟩,h⟩ := CRep.fareInv_torus ι (K := ℚ) (p := p)
  exact Eventually.of_forall (fun n => by rw [M.fareInv_trivial hp r e s h,pow_mul])

end

variable (A : AV ℚ) [A.BlochSetup]
variable [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [IsTorsionFree ℤ_[p] M]
include hp

public lemma bloch_three (r : Ref ℚ) (e : M.absGal ≅ A.G.TpRep p) :
    Finite (M.Hc r 3) ∧ alog p (M.Hc r 3) =
      padicValNat p (A.blochMult ^ A.rank * A.dual.torsCount) := by
  obtain ⟨X,hX,cX⟩ := Frame.exists_of_basis _ A.isMWBasis_blochQ A.dual.torsCount_pos.ne'
  obtain ⟨hf,h⟩ := A.fareInv_bloch p X A.blochMult A.blochMult_pos.ne' A.classG
    (fun i => by rw [A.classG_apply,hX,linComb_single])
  rw [Nat.card_fin,cX] at h
  have k := M.fareInv_finite hp r e _ Nat.card_pos.ne' rfl
  exact ⟨Nat.finite_of_card_ne_zero (by rw [k]; exact Nat.card_pos.ne'),
    (congrArg _ k).trans h⟩

end BSD.Common.BlochArithmetic

end OAI.NumberTheory.BirchSwinnertonDyer
