module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Val
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.UniformRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.EpsVal

noncomputable section
@[expose] public section

/-!
# Separable subfields in a completed algebraic closure

Auxiliary lemmas for the cyclotomic chart.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Cyc

open Polynomial

variable {C : Type*}

section Field

variable [Field C] {F F' : Subfield C}

/-- Separable closure, as a subfield. -/
def sep (F : Subfield C) : Subfield C :=
  (separableClosure F C).toSubfield

/-- Algebraic closure, as a subfield. -/
def alg (F : Subfield C) : Subfield C :=
  (algebraicClosure F C).toSubfield

lemma mem_sep {x : C} : x ∈ sep F ↔ IsSeparable F x := Iff.rfl

lemma mem_alg {x : C} : x ∈ alg F ↔ IsAlgebraic F x := mem_algebraicClosure_iff

instance (F : Subfield C) [IsAlgClosed C] : IsAlgClosed (alg F) :=
  show IsAlgClosed (algebraicClosure F C) from IsAlgClosure.isAlgClosed F

lemma sep_le_alg : sep F ≤ alg F := fun _ h =>
  mem_alg.mpr (mem_sep.mp h).isIntegral.isAlgebraic

lemma le_sep : F ≤ sep F := fun x h =>
  mem_sep.mpr (isSeparable_algebraMap (K := C) (⟨x, h⟩ : F))

lemma mapsTo_sep (σ : C →+* C)
    (h : Set.MapsTo σ F F') : Set.MapsTo σ (sep F) (sep F') := by
  let σ' : F →+* F' :=
    (σ.comp F.subtype).codRestrict F' fun x => h x.property
  intro x hx
  apply mem_sep.mpr
  have hm : (minpoly F x).Separable := mem_sep.mp hx
  apply (hm.map (f := σ')).of_dvd
  apply minpoly.dvd
  rw [aeval_def, eval₂_map,
    show (algebraMap F' C).comp σ' = σ.comp (algebraMap F C) from rfl,
    ← eval₂_map, eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]

lemma sep_mono (h : F ≤ F') : sep F ≤ sep F' :=
  mapsTo_sep (.id C) h

end Field

section Density

variable [NormedField C] [IsAlgClosed C]

private lemma near_root (f : C[X]) (hm : f.Monic) (x : C) {ε : ℝ} (hε : 0 < ε)
    (hlt : ‖f.eval x‖ < ε ^ f.natDegree) :
    ∃ y : C, f.eval y = 0 ∧ ‖x-y‖ < ε := by
  have hs := IsAlgClosed.splits f
  by_contra! hn
  rw [hs.eval_eq_prod_roots_of_monic hm, hs.natDegree_eq_card_roots] at hlt
  refine hlt.not_ge ?_
  suffices h : ∀ s : Multiset C, (∀ y ∈ s, ε ≤ ‖x-y‖) →
      ε ^ s.card ≤ ‖(s.map (x - ·)).prod‖ from
    h _ fun y hy => hn y ((mem_roots hm.ne_zero).mp hy)
  intro s
  induction s using Multiset.induction with
  | empty => simp
  | cons y s ih =>
    intro h
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
      (by positivity) (norm_nonneg _)

/-- If the algebraic closure is dense then so is the separable closure. -/
theorem dense_sep {F : Subfield C} (a : F) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (h : Dense (alg F : Set C)) : Dense (sep F : Set C) := by
  suffices hc : (alg F : Set C) ⊆ closure (sep F : Set C) from
    fun x => closure_minimal hc isClosed_closure (h x)
  intro x hx
  by_cases hs : x ∈ sep F
  · exact subset_closure hs
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ix := (mem_alg.mp hx).isIntegral
  let f := minpoly F x
  have hf : f.Monic := minpoly.monic ix
  have hd : 1 < f.degree := by
    have hn := minpoly.natDegree_pos ix
    have hne : f.natDegree ≠ 1 := by
      intro heq
      obtain ⟨b, rfl⟩ := minpoly.natDegree_eq_one_iff.mp heq
      exact hs (le_sep b.property)
    rw [degree_eq_natDegree hf.ne_zero, ← Nat.cast_one, Nat.cast_lt]
    exact lt_of_le_of_ne hn hne.symm
  have hder : derivative f = 0 :=
    not_not.mp (mt (separable_iff_derivative_ne_zero (minpoly.irreducible ix)).mpr hs)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε ^ f.natDegree / (‖x‖+1) by positivity) ha'
  let b := a^n
  have hb : b ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp ha)
  let g := f + Polynomial.C b * X
  have lt := (degree_C_mul_X_le b).trans_lt hd
  have hg : g.Monic := hf.add_of_left lt
  have hgsep : g.Separable := by
    refine (separable_def' _).mpr ⟨0, Polynomial.C b⁻¹, ?_⟩
    simp [g, hder, ← map_mul, hb]
  have small : ‖(g.map (algebraMap F C)).eval x‖ <
      ε ^ (g.map (algebraMap F C)).natDegree := by
    rw [hg.natDegree_map, eval_map, ← aeval_def]
    dsimp only [g]
    rw [natDegree_add_eq_left_of_degree_lt lt, map_add, show aeval x f = 0 from minpoly.aeval _ _,
      zero_add, map_mul, aeval_X, aeval_C, norm_mul]
    rw [lt_div_iff₀ (by positivity), ← norm_pow] at hn
    exact (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ ‖x‖+1 by simp) (norm_nonneg b)).trans_lt hn
  obtain ⟨y, hy, hy'⟩ := near_root _ (hg.map _) x hε small
  rw [eval_map, ← aeval_def] at hy
  exact ⟨y, hgsep.of_dvd (minpoly.dvd _ _ hy), by rwa [dist_eq_norm]⟩

end Density

open Topology

section Fixed

private lemma extend_dense {K : Type*} [NormedField K] [NormedField C] [CompleteSpace C]
    (i : K →+* C) (hi : Isometry i) (hd : DenseRange i)
    (f : K →+* C) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    ∃ g : C →+* C, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x, g (i x) = f x := by
  have fi : Isometry f :=
    Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, hf, dist_eq_norm]
  let g := IsDenseInducing.extendRingHom hi.isUniformInducing hd fi.uniformContinuous
  have hg : ∀ x, g (i x) = f x :=
    IsDenseInducing.extend_eq (hi.isUniformInducing.isDenseInducing hd) fi.continuous
  have gc : Continuous g :=
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd fi.uniformContinuous).continuous
  refine ⟨g, fun y => hd.induction_on y (isClosed_eq gc.norm continuous_norm) fun x => ?_, hg⟩
  rw [hg, hf]
  simpa using (hi.dist_eq x 0).symm

variable [NormedField C] [CompleteSpace C] [IsAlgClosed C] [IsUltrametricDist C]

omit [IsAlgClosed C] in
theorem extend_sep {F : Subfield C} (hF : IsClosed (F : Set C)) (hn : ∃ a : F, 1 < ‖a‖)
    (hd : Dense (sep F : Set C))
    (f : sep F →+* sep F) (hf : ∀ x : sep F, x.val ∈ F → f x = x) :
    ∃ g : C →+* C, (∀ x, ‖g x‖ = ‖x‖) ∧ (∀ y ∈ F, g y = y) ∧
      ∀ x : sep F, g x.val = (f x).val := by
  let : NontriviallyNormedField F := .mk hn
  have : CompleteSpace F := hF.completeSpace_coe
  let S := separableClosure F C
  let i : S →+* C := S.val.toRingHom
  let u : S →ₐ[F] S := { f with commutes' := fun x => hf _ x.property }
  let σ := AlgEquiv.ofBijective u (Algebra.IsAlgebraic.algHom_bijective u)
  let : NormedAlgebra F S := .mk fun r a => (norm_mul (r : C) (i a)).le
  have ns (a : S) : ‖σ a‖ = ‖a‖ := by
    rw [NormedAlgebra.norm_eq_spectralNorm F, NormedAlgebra.norm_eq_spectralNorm F a]
    exact (spectralNorm_eq_of_equiv σ a).symm
  obtain ⟨g, ng, hg⟩ := extend_dense i (fun _ _ => rfl) hd.denseRange_val
    (i.comp σ.toRingHom) ns
  have hh (y : F) : g y = y := by
    simpa [σ.commutes] using! hg (algebraMap F S y)
  exact ⟨g, ng, fun _ hy => hh ⟨_, hy⟩, hg⟩

/-- If the separable closure is dense, its automorphisms over complete F extend
to isometric endomorphisms of C, so the fixed part locks down to F. -/
theorem mem_of_fixed {F : Subfield C} (hF : IsClosed (F : Set C)) (hn : ∃ a : F, 1 < ‖a‖)
    (hd : Dense (sep F : Set C)) {x : C} (hx : x ∈ sep F)
    (hf : ∀ g : C →+* C, (∀ y, ‖g y‖ = ‖y‖) → (∀ y ∈ F, g y = y) → g x = x) :
    x ∈ F := by
  let S := separableClosure F C
  let z : S := ⟨x, hx⟩
  let i : S →+* C := S.val.toRingHom
  suffices z ∈ (⊥ : IntermediateField F S) by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp this
    have e : y.val = x := congrArg i hy
    exact e ▸ y.property
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro σ
  let f : sep F →+* sep F := σ.toRingHom
  obtain ⟨g, ng, hh, hg⟩ := extend_sep hF hn hd f fun _ hy => σ.commutes ⟨_, hy⟩
  apply i.injective
  exact (hg z).symm.trans (hf g ng hh)

end Fixed
end BSD.P3.Cyc

/-!
# The cyclotomic coordinate and its separable closure
-/

namespace BSD.P3.Cyc

open Common Common.Hodge

variable (p : Nat.Primes)

/-- The cyclotomic parameter. -/
def param : TiltInt p := epsilon p - 1

/-- The valuation of the cyclotomic parameter. -/
def depth : ℝ := (p : ℕ) / ((p : ℕ) - (1 : ℝ))

lemma one_lt_depth : 1 < depth p := by
  have hp : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
  unfold depth
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma v_param : v (param p) = ↑(depth p) := v_epsilon_sub_one p

lemma depth_pos : 0 < depth p := zero_lt_one.trans (one_lt_depth p)

lemma param_small : ‖(param p).val‖ < 1 := by
  apply (valp_pos p).mp
  rw [← v_eq, v_param]
  exact WithTop.coe_pos.mpr (depth_pos p)

lemma param_ne_zero : param p ≠ 0 := ne_zero_of_v (v_param p)

lemma v_epsPow_ge {a b : ℤ_[p]} (n : ℕ) :
    ↑((p : ℕ)^n * depth p) ≤ v (epsPow p a - epsPow p b) ↔
    PadicInt.toZModPow n a = PadicInt.toZModPow n b :=
  v_epsPow_sub_ge p n

lemma p_gt : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt

/-- The closed cyclotomic field Fp((ε−1)) inside the tilt. -/
def F : Subfield (Tilt p) :=
  (Subfield.closure {(epsilon p).val}).topologicalClosure

lemma F_eq : F p = (Subfield.closure {(epsilon p).val}).topologicalClosure := rfl

lemma isClosed_F : IsClosed (F p : Set (Tilt p)) := isClosed_closure

lemma epsilon_mem : (epsilon p).val ∈ F p :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure rfl)

lemma epsPow_mem (a : ℤ_[p]) : (epsPow p a).val ∈ F p := by
  change _ ∈ (F p : Set (Tilt p))
  rw [← (isClosed_F p).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (param_small p)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (N:ℝ) (p_gt p)
  let y : ℕ := (PadicInt.toZModPow n a).val
  refine ⟨(epsPow p y).val, ?_, ?_⟩
  · rw [epsPow_natCast]
    exact (F p).pow_mem (epsilon_mem p) _
  · rw [dist_eq_norm]
    rw [← norm_pow] at hN
    refine lt_of_le_of_lt ((v_le_iff (x := param p ^ N) (y := epsPow p a - epsPow p y)).mp ?_) hN
    rw [v_pow (v_param p)]
    apply le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hn.le (depth_pos p).le))
    rw [v_epsPow_ge]
    simp [y]

lemma param_mem : (param p).val ∈ F p :=
  (F p).sub_mem (epsPow_mem p 1) (F p).one_mem

variable {p}

lemma F_le {L : Subfield (Tilt p)} (hc : IsClosed (L : Set (Tilt p)))
    (he : (epsilon p).val ∈ L) : F p ≤ L :=
  Subfield.topologicalClosure_minimal _
    (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr he)) hc

lemma fix_epsilon_iff (g : Gp p) :
    g • epsilon p = epsilon p ↔ ∀ x ∈ F p, g • x = x := by
  refine ⟨fun he => ?_, fun h => Subtype.ext (h _ (epsilon_mem p))⟩
  let σ := MulSemiringAction.toRingHom (Gp p) (Tilt p) g
  change F p ≤ σ.eqLocusField (.id _)
  exact F_le (isClosed_eq (continuous_const_smul g) continuous_id)
    (congrArg Subtype.val he)

lemma F_nontriv {L : Subfield (Tilt p)} (h : F p ≤ L) :
    ∃ a : L, 1 < ‖a‖ := by
  have hpos : 0 < ‖(param p).val‖ :=
    norm_pos_iff.mpr fun e => param_ne_zero p (Subtype.ext e)
  let a : L := ⟨_, h (param_mem p)⟩
  use a⁻¹
  rw [norm_inv]
  exact (one_lt_inv₀ (show 0 < ‖a‖ from hpos)).mpr (param_small p)

lemma smul_mem_F (g : Gp p) {x : Tilt p} (hx : x ∈ F p) : g • x ∈ F p := by
  let σ := MulSemiringAction.toRingHom (Gp p) (Tilt p) g
  have h : F p ≤ (F p).comap σ := by
    refine F_le ((isClosed_F p).preimage (continuous_const_smul g)) ?_
    change (g • epsPow p 1).val ∈ F p
    rw [smul_epsPow]
    exact epsPow_mem _ _
  exact h hx

lemma smul_mem_sep (g : Gp p) {x : Tilt p} (hx : x ∈ sep (F p)) :
    g • x ∈ sep (F p) :=
  mapsTo_sep (MulSemiringAction.toRingHom (Gp p) (Tilt p) g)
    (fun _ => smul_mem_F g) hx

end BSD.P3.Cyc

/-!
# The complete base

Over any coefficient field inside the valuation ring, the closed field
generated by the coefficient field and the parameter is discretely valued.
-/

namespace BSD.P3.Cyc

open Topology Filter Polynomial
open Common Common.Hodge

lemma fraction_of_mem_closure {R C : Type*} [CommRing R] [Field C] (f : R →+* C)
    {s : Set C} (hs : s ⊆ Set.range f)
    {x : C} (hx : x ∈ Subfield.closure s) :
    ∃ a b, f b ≠ 0 ∧ f a = f b * x := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hs hx
    exact ⟨a,1, by simp⟩
  | one => exact ⟨1,1, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨a,b,b0,e⟩ := h
    obtain ⟨c,d,d0,e'⟩ := k
    refine ⟨d*a+b*c,b*d, by simp [b0,d0], ?_⟩
    rw [map_add, map_mul, map_mul, e, e', map_mul]
    ring
  | neg x _ h =>
    obtain ⟨a,b,b0,e⟩ := h
    exact ⟨-a,b,b0, by rw [map_neg, e, mul_neg]⟩
  | inv x _ h =>
    obtain ⟨a,b,b0,e⟩ := h
    by_cases hx : x = 0
    · exact ⟨0,b,b0, by simp [hx]⟩
    exact ⟨b,a, e.symm ▸ mul_ne_zero b0 hx, by rw [e, mul_inv_cancel_right₀ hx]⟩
  | mul x y _ _ h k =>
    obtain ⟨a,b,b0,e⟩ := h
    obtain ⟨c,d,d0,e'⟩ := k
    exact ⟨a*c,b*d, by simp [b0,d0], by rw [map_mul, e, e', map_mul, mul_mul_mul_comm]⟩

variable {p : Nat.Primes} {k : Type*} [Field k] (i : k →+* TiltInt p) (t : TiltInt p)

/-- The complete discretely valued base inside the tilt. -/
def completeBase : Subfield (Tilt p) :=
  (Subfield.closure (Set.range fun f : k[X] => (f.eval₂ i t).val)).topologicalClosure

lemma isClosed_completeBase : IsClosed (completeBase i t : Set (Tilt p)) := isClosed_closure

lemma mem_completeBase (a : k) : (i a).val ∈ completeBase i t :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨C a, by simp⟩)

lemma eval_mem_completeBase (f : k[X]) :
    (f.eval₂ i t).val ∈ completeBase i t :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨f, rfl⟩)

lemma F_le_completeBase : F p ≤ completeBase i (param p) := by
  apply F_le (isClosed_completeBase _ _)
  have := eval_mem_completeBase i (param p) (X+1)
  rwa [eval₂_add, eval₂_X, eval₂_one, param, sub_add_cancel] at this

variable {t} {w : ℝ}

private lemma eval_unit (ht : 0 < v t) (f : k[X]) (hf : f.coeff 0 ≠ 0) :
    v (f.eval₂ i t) = 0 := by
  have hv : v (i (f.coeff 0)) = 0 := v_eq_zero.mpr ((isUnit_iff_ne_zero.mpr hf).map i)
  rw [← f.divX_mul_X_add, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
  rw [v.map_add_eq_of_lt_right, hv]
  rw [hv, v.map_mul]
  exact ht.trans_le (le_add_of_nonneg_left (v_nonneg _))

private lemma eval_frac (ht : 0 < v t) (ht0 : t ≠ 0) (x : TiltInt p) (a b : k[X])
    (hb : b ≠ 0) (he : a.eval₂ i t = b.eval₂ i t * x) (n : ℕ) :
    ∃ f : k[X], t^n ∣ x - f.eval₂ i t := by
  obtain ⟨d, e, hd⟩ := b.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hb 0
  rw [map_zero, sub_zero] at e hd
  rw [e] at he
  generalize rootMultiplicity 0 b = m at he
  induction m generalizing a with
  | succ m ih =>
    rw [pow_succ', mul_assoc, eval₂_mul, eval₂_X, mul_assoc] at he
    have hp : 0 < v (a.eval₂ i t) := by
      rw [he, v.map_mul]
      exact ht.trans_le (le_add_of_nonneg_right (v_nonneg _))
    obtain ⟨a,rfl⟩ := X_dvd_iff.mpr (not_not.mp (mt (eval_unit i ht a) hp.ne'))
    rw [eval₂_mul, eval₂_X] at he
    exact ih _ (mul_left_cancel₀ ht0 he)
  | zero =>
    rw [pow_zero, one_mul] at he
    have hc : IsCoprime (X^n) d := (irreducible_X.coprime_iff_not_dvd.mpr hd).pow_left
    obtain ⟨f,g,h⟩ := hc
    refine ⟨g*a, f.eval₂ i t * x, ?_⟩
    have hv := congrArg (eval₂ i t) h
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one] at hv
    rw [eval₂_mul, he]
    linear_combination -x*hv

lemma completeBase_precision (ht : 0 < v t) (ht0 : t ≠ 0) {x : TiltInt p}
    (h : x.val ∈ completeBase i t) (r : ℝ) :
    ∃ f : k[X], ↑r ≤ v (x - f.eval₂ i t) := by
  let E := (localSubring (Tilt p)).subtype.comp (eval₂RingHom i t)
  obtain ⟨w,hw⟩ := v_real ht0
  obtain ⟨n,hn⟩ := exists_nat_gt (r/w)
  have hr : ↑r ≤ v (t^n) := by
    rw [v_pow hw, WithTop.coe_le_coe]
    exact ((div_lt_iff₀ (WithTop.coe_pos.mp (hw ▸ ht))).mp hn).le
  change x.val ∈ closure (Subfield.closure (Set.range E) : Set (Tilt p)) at h
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.mp h _ (show 0 < ‖(t^n).val‖ from
    norm_pos_iff.mpr fun he => pow_ne_zero n ht0 (Subtype.ext he))
  rw [dist_eq_norm, ← valp_lt_valp_iff p] at hy'
  have hv : 0 ≤ Tilt.v y := by
    rw [← sub_sub_cancel x.val y]
    exact (le_min (v_nonneg x) ((v_nonneg (t^n)).trans hy'.le)).trans (Tilt.v.map_sub _ _)
  let z : TiltInt p := ⟨y, (valp_nonneg p).mp hv⟩
  obtain ⟨a,b,hb,he⟩ := fraction_of_mem_closure E Set.Subset.rfl hy
  obtain ⟨f,hf⟩ := eval_frac i ht ht0 z a b (fun h => hb (by rw [h, map_zero])) (Subtype.ext he) n
  exact ⟨f, hr.trans (le_v_sub_trans hy'.le (v_le_iff_dvd.mpr hf))⟩

lemma value_completeBase (ht : v t = ↑w) (hw : 0 < w) {x : TiltInt p}
    (hx : x ≠ 0) (h : x.val ∈ completeBase i t) :
    ∃ n : ℕ, v x = ↑(n*w) := by
  have hv : 0 < v t := ht.symm ▸ WithTop.coe_pos.mpr hw
  obtain ⟨r,hr⟩ := v_real hx
  obtain ⟨f,hf⟩ := completeBase_precision i hv (ne_zero_of_v ht) h (r+1)
  have he := v_eq_of_lt_sub (hr.trans_lt ((WithTop.coe_lt_coe.mpr
    (show r < r+1 by linarith)).trans_le hf))
  have hn : f ≠ 0 := fun h => by simp [h,hr] at he
  obtain ⟨g, e, hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
  rw [map_zero, sub_zero] at e hg
  rw [X_dvd_iff] at hg
  rw [e, eval₂_mul, eval₂_pow, eval₂_X, v.map_mul, v_pow ht, eval_unit i hv _ hg, add_zero] at he
  exact ⟨_, he.symm⟩

end BSD.P3.Cyc

end OAI.NumberTheory.BirchSwinnertonDyer
