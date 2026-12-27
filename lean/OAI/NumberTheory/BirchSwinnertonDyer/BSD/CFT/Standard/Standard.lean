module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Rational
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Standard additive character

Define it via trace to the rationals; deduce self-duality and compactness from
the rational case. The archimedean components use positive-sign trace.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct
open Module
open scoped FiberAlg
variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Standard

instance : CompactSpace (AQ K) := by
  obtain ⟨f,c,h⟩ := aq_recon (finBasis ℚ K)
  apply Function.Surjective.compactSpace (f:=f) c
  intro z
  obtain ⟨x,rfl⟩ := open_qa.surjective z
  exact ⟨_,h x⟩

def ψ (w : Place K) : AddChar w.Completion ℂ :=
  letI := w.completionAlg (K:=ℚ) rfl
  (Rational.standard.ψ _).compAddMonoidHom
    (Algebra.trace (w.below ℚ).Completion _).toAddMonoidHom

variable {w : Place K}

lemma ψ_tower {v : Place ℚ} [a : NormedAlgebra v.Completion w.Completion]
    (h : v.IsCompletionTower w) (x) :
    ψ w x = Rational.standard.ψ v (Algebra.trace v.Completion _ x) := by
  obtain rfl := h.below
  rw [h.eq_completionAlg]
  rfl

lemma arch (w : IPlace K) (x : w.Completion) :
    ψ (.infinite w) x = wave (Algebra.trace ℝ _ x) :=
  ψ_tower w.isCompletionTower_rat x

lemma small (w : FPlace K) (x : w.Completion) (hx : ‖x‖ ≤ 1) :
    ψ (.finite w) x = 1 :=
  (ψ_tower w.isCompletionTower_rat x).trans
    (Rational.standard.small _ _ (tower_O_trace w.isCompletionTower_rat hx))

def phases : Phases K where
  ψ := ψ
  cont w := by
    let := w.completionAlg (K:=ℚ) rfl
    have := (w.isCompletionTower (K:=ℚ) rfl).finiteDimensional
    exact (Rational.standard.cont _).comp
      (Algebra.trace (w.below ℚ).Completion w.Completion).continuous_of_finiteDimensional
  norm w x := by
    let := w.completionAlg (K:=ℚ) rfl
    exact Rational.standard.norm _ (Algebra.trace (w.below ℚ).Completion _ x)
  small := small

lemma char_sum {A ι : Type*} [AddCommMonoid A] (c : AddChar A ℂ)
    (x : ι → A) (s : Finset ι) :
    c (∑ i ∈ s, x i) = ∏ i ∈ s, c (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h,Finset.prod_insert h,
      AddChar.map_add_eq_mul,ih]

lemma ψ_block (v : Place ℚ) (x : Block K v) :
    ∏ w, ψ w.1 (x w) = Rational.standard.ψ v (Block.trace v x) := by
  exact (Finset.prod_congr rfl fun w _ => ψ_tower (fiberTower w) _).trans
    (char_sum _ _ _).symm

lemma e_trace (x : Ade K) :
    phases.e x = Rational.standard.e (adeTrace ℚ x) :=
  (fiber_finprod (Place.below ℚ) (phases.fs x)).trans
    (finprod_congr fun v => ψ_block v (block v x))

theorem exact : (phases (K:=K)).Exact := by
  intro x; constructor
  · intro h
    have t (y) : qa (adeTrace ℚ (x * diag K y)) = 0 := by
      obtain ⟨z,hz⟩ := (Rational.exact_standard (adeTrace ℚ (x * diag K y))).mp (fun u => by
        rw [mul_comm, ← adeTrace_mul, ← e_trace,adeMap_diag,mul_comm, mul_assoc, ← map_mul]
        exact h _)
      rw [hz,qa_zero]
    have : qa x = 0 := by
      obtain ⟨f,_,r⟩ := aq_recon (finBasis ℚ K)
      rw [← r]
      simp_rw [t]
      exact f.map_zero
    obtain ⟨y,h⟩ := (QuotientAddGroup.eq_zero_iff _).mp this
    exact ⟨y,h.symm⟩
  · rintro ⟨y,rfl⟩ z
    rw [e_trace, ← map_mul,adeTrace_diag,Rational.e_diag]

lemma finite_iff (v : FPlace K) (x : K)
    (h : ∀ w : FPlace K, w ≠ v → ‖algebraMap K w.Completion x‖ ≤ 1) :
    ψ (.finite v) (algebraMap K _ x) = 1 ↔ ∃ z : ℤ, Algebra.trace ℚ K x = z := by
  let a := Place.infinite ratInf
  let e : IPlace K ≃ Fiber K a :=
    (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim ..)).symm.trans
      (Place.infiniteFiberEquiv K ratInf)
  have i : (∏ᶠ w : IPlace K, phases.ψ (.infinite w) (diag K x _)) =
      wave (Algebra.trace ℚ K x) := by
    have p := ψ_block a (Block.d a x)
    rw [Block.trace_d] at p
    let := Fintype.ofFinite (IPlace K)
    rw [finprod_eq_prod_of_fintype]
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans p
  have m := e_trace (diag K x)
  rw [adeTrace_diag,Rational.e_diag] at m
  have j := (Place.finprod_split _ (phases.fs (diag K x))).symm.trans m
  rw [i,finprod_eq_single (fun w => phases.ψ (.finite w) (diag K x _)) v (fun w hw => small w _ (h w hw))] at j
  have f : ψ (.finite v) (algebraMap K _ x) = 1 ↔ wave (Algebra.trace ℚ K x) = 1 :=
    ⟨fun e => by change phases.ψ (.finite v) (diag K x _) = 1 at e; rwa [e,one_mul] at j,
     fun e => by rwa [e,mul_one] at j⟩
  rw [f,wave_one]
  exact exists_congr fun _ => by norm_cast

open IsDedekindDomain NumberField

/-! To identify finite conductor of Ψ at v we evaluate it at field elements y with all other
finite components integral; every v-value occurs this way (lemma clear). Thus by global
triviality Ψ_v(y)=1 iff Tr y is integral. Vanishing on y times local integers is detected
on y times global integers (density), i.e. equivalent to y lying in global codifferent,
i.e. y times global different integral everywhere. Only v matters; choose largest d in
different at v. Thus ann(O_v)=d⁻¹ O_v, as required. We first show that in any ideal we
can choose largest elements at each place with product of moduli the reciprocal of the
absolute ideal norm; for a prime this follows from our normalization. -/

private structure Largest (I : Ideal (𝓞 K)) (v : FPlace K) (x : 𝓞 K) : Prop where
  mem : x ∈ I
  bound (y : 𝓞 K) : y ∈ I → v.abs y ≤ v.abs x

private lemma largest_self (v : FPlace K) : ∃ x, Largest v.asIdeal v x ∧
    v.abs x ^ v.localDegree = (v.asIdeal.absNorm : ℝ)⁻¹ := by
  obtain ⟨x,hx⟩ := v.toPrime.valuation_exists_uniformizer' K
  change v.toPrime.valuation K (x : K) = _ at hx
  have iff (y : 𝓞 K) : v.abs y ≤ v.abs x ↔ y ∈ v.asIdeal := by
    rw [FPlace.abs_apply,FPlace.abs_apply,v.norm_algebraMap_le_iff,hx]
    change v.toPrime.valuation K (algebraMap _ K y) ≤ _ ↔ _
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    simpa only [pow_one, Nat.cast_one] using v.toPrime.intValuation_le_pow_iff_mem y 1
  refine ⟨x,⟨(iff _).mp le_rfl,fun _ => (iff _).mpr⟩,?_⟩
  rw [FPlace.abs_apply,v.norm_pow_localDegree,FinitePlace.mk_apply,
    FinitePlace.norm_embedding,HeightOneSpectrum.adicAbv_def,hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp

private lemma largest_ne {v w : FPlace K} (h : v ≠ w) :
    ∃ x, Largest v.asIdeal w x ∧ w.abs x = 1 := by
  have ne : ¬ v.asIdeal ≤ w.asIdeal := fun e =>
    h (FPlace.asIdeal_injective ((inferInstance : v.asIdeal.IsMaximal).eq_of_le
      w.toPrime.isPrime.ne_top e))
  obtain ⟨x,hx,n⟩ := Set.not_subset.mp ne
  have e : w.abs x = 1 := le_antisymm (w.norm_algebraMap_int_le x)
    (not_lt.mp (mt (w.norm_algebraMap_int_lt x).mp n))
  exact ⟨x,⟨hx,fun y _ => e.symm ▸ w.norm_algebraMap_int_le y⟩,e⟩

private lemma Largest.mul {v : FPlace K} {I J : Ideal (𝓞 K)} {x y}
    (h : Largest I v x) (g : Largest J v y) : Largest (I * J) v (x * y) := by
  refine ⟨Ideal.mul_mem_mul h.mem g.mem, fun z hz => ?_⟩
  refine Submodule.mul_induction_on hz (C:=fun z : 𝓞 K => v.abs z ≤ _) ?_ ?_
  · intro a ha b hb
    change v.abs ((a:K)*b) ≤ v.abs ((x:K)*y)
    rw [map_mul,map_mul]
    exact mul_le_mul (h.bound a ha) (g.bound b hb) (v.abs.nonneg _) (v.abs.nonneg _)
  · intro a b ha hb
    exact (v.isNonarchimedean_abs _ _).trans (max_le ha hb)

private lemma largest_tail {I : Ideal (𝓞 K)} (h : I ≠ 0) {x : FPlace K → 𝓞 K}
    (hx : ∀ w, Largest I w (x w)) :
    ∀ᶠ w : FPlace K in cofinite, w.abs (x w) = 1 := by
  obtain ⟨a,ha,n⟩ := Submodule.ne_bot_iff I |>.mp h
  filter_upwards [FPlace.eventually_norm_eq_one (show (a:K) ≠ 0 from fun e => n (Subtype.ext e))]
    with w hw
  exact le_antisymm (w.norm_algebraMap_int_le _) (hw ▸ (hx w).bound a ha)

private lemma largest_fs {I : Ideal (𝓞 K)} (h : I ≠ 0) {x : FPlace K → 𝓞 K}
    (hx : ∀ w, Largest I w (x w)) :
    Function.HasFiniteMulSupport (fun w : FPlace K => w.abs (x w) ^ w.localDegree) := by
  change ∀ᶠ w in cofinite, _
  filter_upwards [largest_tail h hx] with w hw
  rw [hw,one_pow]

private lemma largest_grid (I : Ideal (𝓞 K)) (h : I ≠ 0) :
    ∃ x : FPlace K → 𝓞 K, (∀ w : FPlace K, Largest I w (x w)) ∧
      ∏ᶠ w : FPlace K, w.abs (x w) ^ w.localDegree = (I.absNorm : ℝ)⁻¹ := by
  classical
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ I hi =>
    obtain rfl : I = ⊤ := Ideal.isUnit_iff.mp hi
    refine ⟨fun _ => 1, fun w => ⟨by simp,fun y _ => ?_⟩, by simp⟩
    change _ ≤ w.abs 1
    rw [map_one]
    exact w.norm_algebraMap_int_le _
  | h₃ I P hi hp ih =>
    obtain ⟨y,hy,ey⟩ := ih hi
    obtain ⟨v,hv⟩ := FPlace.equivPrime.surjective
      ⟨P,(Ideal.prime_iff_isPrime hp.ne_zero).mp hp,hp.ne_zero⟩
    obtain rfl : P = v.asIdeal := (congrArg HeightOneSpectrum.asIdeal hv).symm
    have a (w : FPlace K) : ∃ x, Largest v.asIdeal w x ∧
        w.abs x ^ w.localDegree = if w = v then (v.asIdeal.absNorm : ℝ)⁻¹ else 1 := by
      split
      · subst w; exact largest_self v
      · rename_i h
        obtain ⟨x,hx,e⟩ := largest_ne (Ne.symm h)
        exact ⟨x,hx,by rw [e,one_pow]⟩
    choose x hx ex using a
    refine ⟨fun w => x w * y w, fun w => (hx w).mul (hy w), ?_⟩
    change ∏ᶠ w : FPlace K, w.abs ((x w:K)*y w) ^ w.localDegree = _
    rw [map_mul,Nat.cast_mul,mul_inv]
    simp_rw [map_mul,mul_pow]
    rw [finprod_mul_distrib (largest_fs hp.ne_zero hx) (largest_fs hi hy),ey]
    rw [finprod_eq_single _ v (fun w hw => (ex w).trans (_root_.ite_eq_right hw)),ex,_root_.ite_eq_left rfl]

open FractionalIdeal
local notation "D" => differentIdeal ℤ (𝓞 K)
local notation "Frac" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K

private lemma int_iff (x : K) : x ∈ (1 : Frac) ↔ ∀ v : FPlace K, v.abs x ≤ 1 := by
  rw [mem_one_iff]
  refine ⟨by rintro ⟨y,rfl⟩ v; exact v.norm_algebraMap_int_le y, fun h =>
    HeightOneSpectrum.mem_integers_of_valuation_le_one K x (fun p => ?_)⟩
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective p
  exact (v.norm_le_one_iff x).mp (h v)

private lemma trace_iff {v : FPlace K} {z} (hz : Largest D v z)
    (x : K) (h : ∀ w : FPlace K, w ≠ v → w.abs x ≤ 1) :
    (∀ a : 𝓞 K, ∃ m : ℤ, Algebra.trace ℚ K (x * a) = m) ↔ v.abs x * v.abs z ≤ 1 := by
  have ht : x ∈ (D : Frac)⁻¹ ↔ (∀ a : 𝓞 K, ∃ m : ℤ, Algebra.trace ℚ K (x * a) = m) := by
    rw [coeIdeal_differentIdeal ℤ ℚ K, inv_inv, mem_dual (show (1 : Frac) ≠ 0 from one_ne_zero)]
    simp only [mem_one_iff, Algebra.traceForm_apply]
    constructor
    · intro g a
      obtain ⟨m,e⟩ := g _ ⟨a,rfl⟩
      rw [algebraMap_int_eq] at e
      exact ⟨m,e.symm⟩
    · rintro g _ ⟨a,rfl⟩
      obtain ⟨m,e⟩ := g a
      exact ⟨m,by rw [algebraMap_int_eq]; exact e.symm⟩
  have nz : (D : Frac) ≠ 0 := by simp [differentIdeal_ne_bot]
  rw [← ht, mem_inv_iff nz]
  simp only [mem_coeIdeal, int_iff, map_mul]
  refine ⟨fun g => g _ ⟨_,hz.mem,rfl⟩ v, ?_⟩
  rintro g _ ⟨a,ha,rfl⟩ w
  by_cases e : w = v
  · subst w; exact (mul_le_mul_of_nonneg_left (hz.bound a ha) (v.abs.nonneg _)).trans g
  · exact _root_.le_trans (_root_.mul_le_of_le_one_left (w.abs.nonneg _) (h w e)) (w.norm_algebraMap_int_le _)

private lemma clear (v : FPlace K) (x : v.Completion) :
    ∃ y : K, v.abs y = ‖x‖ ∧ ∀ w : FPlace K, w ≠ v → w.abs y ≤ 1 := by
  classical
  by_cases hx : x = 0
  · subst x; exact ⟨0,by simp,by simp⟩
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp v.dense x _ (norm_pos_iff.mpr hx)
  have e : v.abs a = ‖x‖ := by
    rw [FPlace.abs_apply]
    rw [dist_comm, ← dist_zero_right x] at ha
    rw [← dist_zero_right,IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ x _ ha.ne,
      max_eq_right ha.le,dist_zero_right]
  have f : {w : FPlace K | ¬ w.abs a ≤ 1}.Finite := FPlace.eventually_norm_le_one a
  suffices ∀ S : Finset (FPlace K), ∀ b : K, v.abs b = ‖x‖ →
      (∀ w : FPlace K, w ≠ v → w ∉ S → w.abs b ≤ 1) →
      ∃ y : K, v.abs y = ‖x‖ ∧ ∀ w : FPlace K, w ≠ v → w.abs y ≤ 1 from
    this f.toFinset a e (fun w _ h => by simpa using h)
  intro S
  induction S using Finset.induction with
  | empty => exact fun b e h => ⟨b,e,fun w hw => h w hw (by simp)⟩
  | @insert w S _ ih =>
    intro b eb h
    by_cases g : w = v
    · subst w; exact ih b eb (fun u hu m => h u hu (by simp [hu,m]))
    obtain ⟨d,hd,ed⟩ := largest_ne g
    have t : w.abs d < 1 := (w.norm_algebraMap_int_lt d).mpr hd.mem
    obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (w.abs.nonneg _) t).const_mul
      (w.abs b)).eventually (ge_mem_nhds (show _ < (1:ℝ) by simp))).exists
    refine ih (b * (d:K)^n) (by rw [map_mul,map_pow,ed,one_pow,mul_one,eb]) (fun u hu m => ?_)
    rw [map_mul,map_pow]
    by_cases k : u = w
    · subst u; exact hn
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (pow_nonneg (u.abs.nonneg _) _) (h u hu (by simp [k,m])))
      (pow_le_one₀ (u.abs.nonneg _) (u.norm_algebraMap_int_le _))

private def Ann (v : FPlace K) (x : v.Completion) : Prop :=
  ∀ t : v.Completion, ‖t‖ ≤ 1 → ψ (.finite v) (x*t) = 1

private lemma ann_mono {v : FPlace K} {x y : v.Completion} (e : ‖x‖ = ‖y‖)
    (h : Ann v x) : Ann v y := by
  by_cases k : x = 0
  · subst x
    rw [norm_zero] at e
    rw [norm_eq_zero.mp e.symm]
    exact h
  intro t ht
  rw [← mul_div_cancel₀ (y*t) k]
  exact h _ (by rw [norm_div,div_le_one (norm_pos_iff.mpr k),norm_mul,e]
                exact mul_le_of_le_one_right (norm_nonneg _) ht)

private lemma ann {v : FPlace K} {z} (hz : Largest D v z) (x : v.Completion) :
    Ann v x ↔ ‖x‖ * v.abs z ≤ 1 := by
  obtain ⟨y,e,h⟩ := clear v x
  have a (t : 𝓞 K) :
      ψ (.finite v) (algebraMap K v.Completion y * (v.intMap t : v.Completion)) = 1 ↔
      ∃ m : ℤ, Algebra.trace ℚ K (y * t) = m := by
    rw [v.coe_intMap, ← map_mul]
    exact finite_iff v _ (fun w hw => by
      rw [map_mul,norm_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (h w hw)) (w.norm_algebraMap_int_le _))
  rw [← e, ← trace_iff hz y h]
  constructor
  · intro b t
    exact (a t).mp (ann_mono e.symm b _ (v.norm_algebraMap_int_le t))
  · intro b
    refine ann_mono e ?_
    intro t ht
    exact v.denseRange_intMap.induction_on
      (p:=fun t => ψ (.finite v) (algebraMap K v.Completion y * (t : v.Completion)) = 1)
      ⟨t,ht⟩ (isClosed_eq ((phases.cont _).comp
        (continuous_const.mul continuous_subtype_val)) continuous_const)
      (fun t => (a t).mpr (b t))

variable (K)

/-- Generators of finite local differents, characterized via the additive
character. Their norms give exactly the discriminant. -/
structure Differentials where
  d (v : FPlace K) : v.Completionˣ
  tail : ∀ᶠ v in cofinite, ‖(d v : v.Completion)‖ = 1
  prod : ∏ᶠ v : FPlace K, modAt (.finite v) (d v) = |(discr K : ℝ)|⁻¹
  iff (v : FPlace K) (x : v.Completion) :
    (∀ t : v.Completion, ‖t‖ ≤ 1 → ψ (.finite v) (x * t) = 1) ↔ ‖(d v : v.Completion) * x‖ ≤ 1

instance : Nonempty (Differentials K) := by
  obtain ⟨z,hz,p⟩ := largest_grid D differentIdeal_ne_bot
  have nz (v) : algebraMap K v.Completion (z v : K) ≠ 0 := by
    obtain ⟨a,ha,n⟩ := Submodule.ne_bot_iff D |>.mp differentIdeal_ne_bot
    have t : 0 < v.abs a := norm_pos_iff.mpr ((_root_.map_ne_zero (algebraMap K v.Completion)).mpr (fun e => n (Subtype.ext e)))
    exact norm_pos_iff.mp (t.trans_le ((hz v).bound a ha))
  refine ⟨⟨fun v => Units.mk0 _ (nz v), largest_tail differentIdeal_ne_bot hz,
    p.trans ?_, fun v x => (ann (hz v) x).trans ?_⟩⟩
  · rw [absNorm_differentIdeal K]
    simp
  · rw [norm_mul,mul_comm]
    rfl

end Standard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
