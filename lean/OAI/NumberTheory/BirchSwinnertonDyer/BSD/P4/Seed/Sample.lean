module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Ember
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adjust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Sampling place forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open P2 P3 _root_.MeasureTheory MeasureTheory Filter Common.Hodge
open scoped NNRat

abbrev Sample (p : Nat.Primes) := SimpleFunc (Phase p) (Phase p)

namespace Sample
variable {p : Nat.Primes}

/-- Samples with uniformly close Galois representatives. -/
def fine (p : Nat.Primes) : Filter (Sample p) where
  sets := {S | ∃ (α : Type) (f : GalAbs ℚ → α), IsLocallyConstant f ∧
    ∀ s : Sample p, (∀ q, f (s q).rep.g = f q.rep.g) → s ∈ S}
  univ_sets := ⟨_,_,.const (),fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨_,_,l,h⟩ j
    exact ⟨_,_,l,fun s t => j (h s t)⟩
  inter_sets := by
    rintro _ _ ⟨_,_,l,h⟩ ⟨_,_,m,k⟩
    exact ⟨_,_,l.prodMk m,fun s t =>
      ⟨h s (fun q => congrArg Prod.fst (t q)),k s (fun q => congrArg Prod.snd (t q))⟩⟩

lemma eventually_lc {α : Type} {f : GalAbs ℚ → α} (l : IsLocallyConstant f) :
    ∀ᶠ s in fine p, ∀ q, f (s q).rep.g = f q.rep.g :=
  ⟨_,_,l,fun _ t => t⟩


instance : (fine p).NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨α,f,l,h⟩ := show ∅ ∈ fine p by simp [e]
  let y : SimpleFunc (Phase p) α :=
    { toFun := fun q => f q.rep.g
      measurableSet_fiber' := fun _ =>
        (l _).measurableSet.preimage (by fun_prop)
      finite_range' := l.range_finite.subset (Set.range_comp_subset_range _ _) }
  exact h (y.map (Function.invFun y)) (fun q => Function.invFun_eq (f := y) (Set.mem_range_self q))


lemma eventually_hear (z : Qbar) :
    ∀ᶠ s in fine p, ∀ q, (s q).readRep z = q.readRep z := by
  have lc : IsLocallyConstant (fun g : GalAbs ℚ => g⁻¹ z) :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr (fun g => gal_eventually_eq g z)).comp_continuous continuous_inv
  filter_upwards [eventually_lc lc] with s hs q
  rw [Phase.readRep_apply,Phase.readRep_apply,hs]


variable (s : Sample p)

/-- Sample an integral place form, numerator or denominator. -/
def take : C(PhasePlace p,AInf p) →+* Mist p where
  toFun f := s.map (fun q => q.adjust⁻¹ • f q.place)
  map_one' := by ext q; simp
  map_zero' := by ext q; simp
  map_mul' _ _ := by ext q; simp [smul_mul']
  map_add' _ _ := by ext q; simp

@[simp] lemma take_apply (f q) : s.take f q = (s q).adjust⁻¹ • f (s q).place := rfl


def root (f : C(PhasePlace p,AInf p)) (i m : ℕ) : C(PhasePlace p,AInf p) where
  toFun w := AInf.teich (TiltInt.phi.symm^[m] ((f w).digit i))
  continuous_toFun := AInf.continuous_teich.comp
    ((AInf.continuous_root.iterate m).comp ((AInf.digit_continuous _).comp f.continuous))

lemma root_next (f) (i m) :
    root (p := p) f i (m+1) ^ p.val = root f i m := by
  ext w
  rw [ContinuousMap.pow_apply]
  simp only [root, ContinuousMap.coe_mk, ← map_pow, Function.iterate_succ_apply']
  exact congrArg _ (TiltInt.phi.symm_apply_apply _)


def coal (r : ℚ≥0) : Mist p := s.take (.const _ (AInf.zPow p r))

lemma coal_hot (r) : Kindle (s.coal r) r :=
  kindle (fun q => ⟨(s q).adjust⁻¹,rfl⟩)

lemma coal_mul (r n) : s.coal (r * (n : ℕ)) = s.coal r ^ n := by
  ext q
  simp [coal,AInf.zPow_mul_natCast,smul_pow']


@[simp] lemma coal_zero : s.coal 0 = 1 := by ext q; simp [coal]

lemma coal_add (r t) : s.coal (r+t) = s.coal r * s.coal t := by
  ext q
  simp [coal,AInf.zPow_add,smul_mul']

lemma digits (f) (n) :
    Mist.red p n (s.take f) = Mist.red p n (s.take
      (∑ i ∈ Finset.range n, (p.val ^ i : ℕ) • root f i 0)) := by
  ext q
  rw [Mist.red_apply,Mist.red_apply, take_apply, take_apply, ← sub_eq_zero, ← map_sub,
    WInt.map_eq_zero, ← smul_sub]
  let w := (s q).place
  rw [ContinuousMap.sum_apply]
  have : (p.val : AInf p)^n ∣ f w - ∑ i ∈ Finset.range n, ((p.val ^ i : ℕ) • root f i 0) w := by
    cases n with
    | zero => simp
    | succ k =>
      rw [show Finset.range (k+1) = Finset.Iic k by ext; simp]
      simpa [root, nsmul_eq_mul, mul_comm] using (AInf.digit_sum (f w) k)
  obtain ⟨x,e⟩ := this
  rw [e, smul_mul', smul_pow', show (s q).adjust⁻¹ • (p.val : AInf p) = _ from
    map_natCast (MulSemiringAction.toRingHom _ _ (s q).adjust⁻¹) p.val]
  exact dvd_mul_right ..

end Sample


open Sample _root_.CategoryTheory CategoryTheory

abbrev PlaceForm (p : Nat.Primes) := C(PhasePlace p,AInf p)

def slim (p : Nat.Primes) (r : ℚ≥0) (m : ℕ) := r / p.val^m

@[simp] lemma slim_zero (p r) : slim p r 0 = r := by simp [slim]

lemma slim_next (p r m) : slim p r (m+1) * p.val = slim p r m := by
  have : (p.val : ℚ≥0) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [slim, slim, pow_succ, ← div_div, div_mul_cancel₀ _ this]

namespace Twig
variable {R : Realization} [R.World] {p : Nat.Primes}
variable (T : Twig R p) (n : ℕ) (K : Skin p) (s : Sample p) (r : ℚ≥0) (f : PlaceForm p)

/-- Place form divided by z^r, masked at K. -/
def flint : End (T.grove n) :=
  T.frac n (coin K * s.take f) (s.coal r)

lemma mul_flint :
    T.sap n (s.coal r) * T.flint n K s r f = T.sap n (coin K * s.take f) :=
  T.mul_frac n (s.coal_hot r) _

lemma loss_flint : Loss (T.flint n K s r f) (scorch p r) :=
  T.loss_frac n (s.coal_hot r) _

lemma flint_through {a : End (T.grove n)} (h : ∀ b, Commute a (T.sap n b)) :
    Commute a (T.flint n K s r f) :=
  T.through_frac n (s.coal_hot r) h _


lemma flint_pow (i m) :
    T.flint n K s (slim p r (m+1)) (root f i (m+1)) ^ p.val =
      T.flint n K s (slim p r m) (root f i m) := by
  have idem : coin K ^ p.val = coin K := by
    ext q
    simp only [SimpleFunc.pow_apply,coin_apply]
    split
    · rw [one_pow]
    · rw [zero_pow p.prop.ne_zero]
  apply (T.unit_sap n (s.coal_hot (slim p r m))).mul_right_inj.mp
  rw [T.mul_flint,← slim_next _ r m,s.coal_mul,map_pow,
    ← (T.flint_through n K s _ _ (T.commute_sap n _)).mul_pow,
    T.mul_flint,← map_pow,mul_pow,idem,← map_pow,root_next]

lemma flint_digits :
    T.flint n K s r f = ∑ i ∈ Finset.range n,
      (p.val^i : ℕ) • T.flint n K s r (root f i 0) := by
  have e := T.sap_congr n (s.digits f n)
  simp only [flint, frac, map_mul]
  rw [e, map_sum, map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,map_nsmul,← mul_assoc,← mul_assoc]
  exact map_nsmul (AddMonoidHom.mulLeft _) _ _

lemma flint_mask (J) :
    T.flint n (J ⊓ K) s r f = T.flint n K s r f * T.sap n (coin J) := by
  rw [flint, flint, frac, frac,mul_assoc,← map_mul,coin_inf,
    mul_assoc,mul_comm (coin J)]


lemma flint_split (J) :
    T.flint n (J ⊓ K) s r f + T.flint n (Jᶜ ⊓ K) s r f =
      T.flint n K s r f := by
  rw [T.flint_mask,T.flint_mask,coin_compl,← mul_add, ← map_add,add_sub_cancel, map_one,mul_one]

lemma flint_zero :
    T.flint n K s 0 f = T.sap n (coin K * s.take f) := by
  simpa only [coal_zero,map_one,one_mul] using T.mul_flint n K s 0 f

end Twig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
