module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Products

import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# A cyclotomic block

For constant profiles on degree zero at height p^j, the shifted
bottom-chart sample may take exactly one of each cyclotomic unit
modulo the matching prime power. Its product satisfies the
congruence comparing leg equations, by direct polynomial
factorization after evaluation at one leg.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open WeilGroup Common.Hodge Filter Topology MeasureTheory

variable (p : Nat.Primes)

abbrev UnitsN (n : ℕ) := (ZMod ((p:ℕ)^(n+1)))ˣ


variable {p}

private lemma lift_unit {n} (a : UnitsN p n) :
    ∃ g : WeilGroup p, g.deg = 0 ∧ (χ g).val = a.val.val := by
  have h : IsUnit (a.val.val : ℤ_[p]) := by
    by_contra hn
    change _ ∈ IsLocalRing.maximalIdeal ℤ_[p] at hn
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast] at hn
    have u := a.isUnit.map (ZMod.castHom (dvd_pow_self (p:ℕ) (Nat.succ_ne_zero n)) (ZMod p))
    rw [← ZMod.natCast_zmod_val a.val,map_natCast,hn] at u
    simp at u
  obtain ⟨g,hg,e⟩ := Common.cyc_surjective_localInertia p h.unit
  exact ⟨ofInertia ⟨g,hg⟩,rfl, congrArg Units.val e⟩

section
variable {n : ℕ}

def pickUnit (a : UnitsN p n) := (lift_unit a).choose

lemma deg_pickUnit (a : UnitsN p n) : (pickUnit a).deg = 0 :=
  (lift_unit a).choose_spec.1

lemma χ_pickUnit (a : UnitsN p n) : (χ (pickUnit a)).val = a.val.val :=
  (lift_unit a).choose_spec.2

lemma χn_pickUnit (a : UnitsN p n) : χn (n+1) (pickUnit a) = a := by
  apply Units.ext
  rw [χn_val,χ_pickUnit,map_natCast,ZMod.natCast_zmod_val]

lemma Chart.eventually_read {A : Chart p} {S : Set (WeilGroup p)} (hs : IsCompact S)
    {f : WeilGroup p → ℝ} (hf : A.GoodTest f) :
    ∀ᶠ c in atTop, ∀ x ∈ S, ∀ y ∈ S, c ≤ A.contact c x y → f x = f y := by
  have aux : ∀ᶠ c in atTop, ∀ r ∈ f '' S, ∀ x ∈ S, f x = r →
      ∀ y ∈ S, c ≤ A.contact c x y → f x = f y := by
    apply (eventually_all_finite (image_finite hs hf.1)).mpr
    intro r _
    have h := hf.1.isClopen_fiber r
    obtain ⟨b,hb⟩ := A.separation (hs.inter_right h.isClosed) (hs.inter_right h.compl.isClosed)
      (by
        intro x hx y hy m
        have e := hf.2 _ m x
        rw [mul_inv_cancel_left] at e
        exact hy.2 (e.trans hx.2))
    filter_upwards [eventually_gt_atTop b] with c hc x hx he y hy h
    by_contra ne
    have := hb x ⟨hx,he⟩ y ⟨hy,fun e => ne (he.trans (Eq.symm e))⟩
    exact hc.not_ge (WithTop.coe_le_coe.mp (((A.le_contact).mp h).2.trans this))
  exact aux.mono fun _ h x hx => h _ ⟨x,hx,rfl⟩ x hx rfl

lemma cutoff_large (d : ℤ) : Tendsto (cutoff p d) atTop atTop := by
  exact ((tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).atTop_mul_const (depth_pos p)).atTop_mul_const
    (scale_pos _)

end
variable (p) (j : ℤ)

@[expose] def block (n : ℕ) : Sample p :=
  ⟨(n+1:ℕ)-j, (Finset.univ (α := UnitsN p n)).val.map pickUnit⟩

@[expose] def baseProf := EdgeProfile.constant p 0 ((p:ℝ)^j)

lemma stable_degree (d : ℤ) (r : ℝ) (A : Chart p) :
    A.Stable (EdgeProfile.constant p d r) :=
  fun _ hg x => by simp [EdgeProfile.constant_apply,hg.1]

lemma beta_block (n : ℕ) :
    (⊥ : Chart p).beta (block p j n).n * Fintype.card (UnitsN p n) = (p:ℝ)^j := by
  have hp := zero_lt_one.trans (p_gt p)
  have hn : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr (p_gt p)).ne'
  simp only [Chart.beta,scale,block,neg_sub,zpow_sub₀ hp.ne',zpow_natCast,pow_succ,Chart.bot_wt,
    depth,UnitsN,card_units]
  field_simp

lemma vol_χ_cell {n : ℕ} (a : UnitsN p n) :
    (Fintype.card (UnitsN p n):ℝ) * volume.real (cell (χn (n+1)) 0 a) = 1 :=
  vol_cell _ (loc_χn _) (fun a => ⟨_,deg_pickUnit a,χn_pickUnit a⟩) _

lemma tendsto_block :
    Tendsto (block p j) atTop ((⊥ : Chart p).sampling (baseProf p j)) := by
  have hj := zpow_pos (zero_lt_one.trans (p_gt p)) j
  have he (x) : rho (baseProf p j) x = if x.deg = 0 then (p:ℝ)^j else 0 := by
    by_cases hx : x.deg = 0 <;>
      simp [rho,baseProf,EdgeProfile.constant_apply,hx,scale,hj.le]
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat _
  apply Chart.sample
  · exact tendsto_atTop_add_const_right _ (-j) (tendsto_natCast_atTop_atTop.comp ht)
  · apply Eventually.of_forall; intro n x hx
    obtain ⟨a,-,rfl⟩ := Multiset.mem_map.mp hx
    simpa [EdgeProfile.mem_support, baseProf,EdgeProfile.constant_apply,deg_pickUnit] using hj
  intro f hf
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((cutoff_large 0).comp ht).eventually
    (Chart.eventually_read (isCompact_deg 0) hf)] with n hn
  dsimp only [Function.comp_apply] at hn
  let S (a : UnitsN p n) := cell (χn (n+1)) 0 a
  let g (a : UnitsN p n) := (S a).indicator (fun _ => (p:ℝ)^j * f (pickUnit a))
  have hc (a) : IsCompact (S a) := compact_cell _ (loc_χn _) _ _
  have eq (x) : rho (baseProf p j) x * f x = ∑ a, g a x := by
    rw [Finset.sum_eq_single (χn (n+1) x)]
    · rw [he]
      split_ifs with hx
      · let a := χn (n+1) x
        have H := (cutoff_bot ((deg_pickUnit a).trans hx.symm) (n+1)).mpr (χn_pickUnit a).symm
        rw [hx] at H
        rw [hn x hx _ (deg_pickUnit a) H]
        symm; exact Set.indicator_of_mem (show x ∈ S a from ⟨hx,rfl⟩) _
      rw [zero_mul]
      symm; exact Set.indicator_of_notMem (show x ∉ S _ from fun h => hx h.1) _
    · intro a _ ne
      exact Set.indicator_of_notMem (show x ∉ S a from fun h => ne h.2.symm) _
    · simp
  simp only [moment,eq]
  rw [integral_finsetSum, Chart.emp, show (block p j n).labels =
    (Finset.univ (α := UnitsN p n)).val.map pickUnit from rfl,ms_map,ms_val,Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold g
    rw [integral_indicator (hc a).measurableSet,setIntegral_const,smul_eq_mul,
      ← beta_block p j n]
    have hv : (Fintype.card (UnitsN p n):ℝ) * volume.real (S a) = 1 := vol_χ_cell p a
    rw [← mul_assoc,mul_comm (volume.real _),mul_assoc _ _ (volume.real _), hv,mul_one]
  · exact fun a _ => (integrable_indicator_iff (hc a).measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact (hc a))

open Polynomial
variable {p}

private lemma cyclo_prod {K : Type*} [CommRing K] [IsDomain K] {z : K} {m : ℕ} [NeZero m]
    (hz : IsPrimitiveRoot z m) :
    cyclotomic m K = ∏ a : (ZMod m)ˣ, (X - C (z ^ a.val.val)) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz]
  symm
  refine Finset.prod_bij (fun a _ => z ^ a.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => (mem_primitiveRoots (NeZero.pos m)).mpr
      (hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
  · intro a _ b _ e
    have he := hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e
    apply Units.ext
    rw [← ZMod.natCast_zmod_val a.val,he,ZMod.natCast_zmod_val]
  · intro b hb
    obtain ⟨i,hi,hc,e⟩ := hz.isPrimitiveRoot_iff.mp
      ((mem_primitiveRoots (NeZero.pos m)).mp hb)
    exact ⟨ZMod.unitOfCoprime i hc, Finset.mem_univ _, by simpa [ZMod.val_natCast_of_lt hi]⟩

variable (p) (n : ℕ)

@[expose] def B := AInf.teich (root (block p j n).n (epsilon p))

private lemma leg_B : IsPrimitiveRoot (AInf.leg j (B p j n)) ((p:ℕ)^(n+1)) := by
  rw [AInf.leg_apply,B,root,← AInf.phi_zpow_teich,← RingAut.mul_apply,← zpow_add,
    show -j + -(block p j n).n = -((n+1:ℕ):ℤ) by simp [block]; omega]
  refine IsPrimitiveRoot.of_map_of_injective (f := (localSubring (Cp p)).subtype)
    ?_ Subtype.val_injective
  change IsPrimitiveRoot (AInf.θ _).val _
  rw [AInf.phi_inv_teich_coord,epsilon_coord]
  exact (zeta_primitive ..).map_of_injective (algebraMap (PadicAlgCl (p : ℕ)) (Cp p)).injective

private lemma eval_B :
    (cyclotomic ((p:ℕ)^(n+1)) (AInf p)).eval (B p j n) = AInf.xi p j := by
  have e : (B p j n)^((p:ℕ)^n) = (AInf.phi^(j-1)) (AInf.u p) := by
    rw [B,← map_pow,show (block p j n).n = -(j-1)+n by simp [block]; omega,
      root_add,root,neg_neg,AInf.u,AInf.phi_zpow_teich]
  rw [cyclotomic_prime_pow_eq_geom_sum p.2,eval_finsetSum]
  simp only [eval_pow,eval_X,e,AInf.xi]

private def factors : Polynomial (AInf p) :=
  ∏ a : UnitsN p n, (X - C (B p j n ^ a.val.val))

private lemma diff_B :
    ∃ W : Polynomial (AInf p), W.eval (B p j n) = 1 ∧
      cyclotomic ((p:ℕ)^(n+1)) (AInf p) - factors p j n = C (AInf.xi p j) * W := by
  have hzero : (cyclotomic ((p:ℕ)^(n+1)) (AInf p) - factors p j n).map (AInf.leg j) = 0 := by
    simp [factors,Polynomial.map_prod,map_cyclotomic,cyclo_prod (leg_B p j n),UnitsN]
  obtain ⟨W,e⟩ := (C_dvd_iff_dvd_coeff (AInf.xi p j)
    (cyclotomic ((p:ℕ)^(n+1)) (AInf p) - factors p j n)).mpr (fun i => by
      rw [← AInf.leg_eq_zero,← coeff_map,hzero,coeff_zero])
  refine ⟨W,?_,e⟩
  apply mul_left_cancel₀ (AInf.xi_ne_zero p j)
  have hf : (factors p j n).eval (B p j n) = 0 := by
    have : Fact (1 < (p:ℕ)^(n+1)) := ⟨one_lt_pow₀ p.2.one_lt (by omega)⟩
    rw [factors,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : UnitsN p n))
    simp [ZMod.val_one]
  simpa only [eval_sub,hf,eval_B,eval_mul,eval_C,sub_zero,mul_one] using
    congrArg (eval (B p j n)) e.symm

variable {R : Type*} [CommRing R] {p}
variable (D : Axes p R)

private lemma factors_eval :
    (factors p j n).eval₂ D.x (D.y (B p j n)) =
      (⊥ : Chart p).product D true (block p j n) := by
  rw [eval₂_eq_eval_map, factors, Polynomial.map_prod, eval_prod, Chart.product,
    show (block p j n).labels = (Finset.univ (α := UnitsN p n)).val.map pickUnit from rfl,
    mp_map, mp_val]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Polynomial.map_sub,map_X,map_C, eval_sub,eval_X,eval_C,
    Chart.factor, Chart.input, _root_.ite_eq_left rfl, Chart.bot_t]
  have he : epsilon p = 1 + param p := by simp [param]
  have e : (pickUnit a).hatTilt (epsilon p) = epsilon p ^ a.val.val := by
    rw [he,map_add,map_one,hatTilt_inertia _ (deg_pickUnit a),param_smul,χ_pickUnit,
      epsPow_natCast, ← he]
    simp
  have r (i) : 1 + root i (param p) = root i (epsilon p) := by rw [he,map_add,map_one]
  rw [B,r,hat_root,e,map_pow (root _), map_pow AInf.teich]

lemma block_product :
    ∃ w, (⊥ : Chart p).product D true (block p j n) =
      D.y (AInf.xi p j) - D.x (AInf.xi p j) * w ∧
      D.y (B p j n) - D.x (B p j n) ∣ w - 1 := by
  obtain ⟨W,h1,h2⟩ := diff_B p j n
  refine ⟨W.eval₂ D.x (D.y (B p j n)),?_,?_⟩
  · have h := congrArg (eval₂ D.x (D.y (B p j n))) h2
    rwa [eval₂_sub,eval₂_mul,eval₂_C,factors_eval,
      eval₂_eq_eval_map,map_cyclotomic, ← map_cyclotomic _ D.y,
      ← eval₂_eq_eval_map,eval₂_at_apply,eval_B,sub_eq_iff_eq_add',eq_comm, ← eq_sub_iff_add_eq] at h
  · have h := sub_dvd_eval_sub (D.y (B p j n)) (D.x (B p j n)) (W.map D.x)
    rwa [← eval₂_eq_eval_map, ← eval₂_eq_eval_map,eval₂_at_apply,h1,map_one] at h

lemma B_sub_one_nil (f : AInf p →+* R) (hp : IsNilpotent (p:R))
    (hx : IsNilpotent (f (AInf.z p))) : IsNilpotent (f (B p j n) - 1) := by
  let q := Ideal.Quotient.mk (nilradical R)
  have ep : (p : R ⧸ nilradical R) = 0 := by
    rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem]
    exact mem_nilradical.mpr hp
  have hk := (modp_kills (q.comp f) ep).mpr (hx.map q)
  have hv : 0 < v (root (block p j n).n (epsilon p) - 1) := by
    rw [← map_one (root (block p j n).n (p := p)), ← map_sub]
    change 0 < v (root _ (param p))
    rw [← Chart.bot_t,Chart.v_root,WithTop.coe_pos]
    exact Chart.beta_pos _ _
  have h := hk.nil hv
  rw [map_sub,map_one,modp_apply,RingHom.comp_apply] at h
  have hd : IsNilpotent (q (f (B p j n)-1)) := by rwa [map_sub,map_one]
  obtain ⟨m,hm⟩ := hd
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,mem_nilradical] at hm
  exact IsNilpotent.of_pow hm

lemma block_assoc (hp : IsNilpotent (p:R))
    (hx : IsNilpotent (D.x (AInf.z p))) (hy : IsNilpotent (D.y (AInf.z p)))
    (hz : (⊥ : Chart p).product D true (block p j n) = 0) :
    Associated (D.x (AInf.xi p j)) (D.y (AInf.xi p j)) := by
  obtain ⟨w,hw,hd⟩ := block_product j n D
  have hn := (nilradical R).sub_mem (mem_nilradical.mpr (B_sub_one_nil j n D.y hp hy))
    (mem_nilradical.mpr (B_sub_one_nil j n D.x hp hx))
  rw [sub_sub_sub_cancel_right] at hn
  have hu : IsNilpotent (w-1) :=
    mem_nilradical.mp ((nilradical R).mem_of_dvd hd hn)
  have hu : IsUnit w := by simpa using hu.isUnit_one_add
  exact ⟨hu.unit, (sub_eq_zero.mp (hw.symm.trans hz)).symm⟩

@[expose] def copies (r : ℕ) (s : Sample p) : Sample p := ⟨s.n,r • s.labels⟩

lemma tendsto_copies (r : ℕ) (A : Chart p) (h : EdgeProfile p) :
    Tendsto (copies r) (A.sampling h) (A.sampling (h.scale r)) := by
  apply A.sample
  · exact A.mesh _
  · refine (A.eventually_on h).mono (fun s hs g hg => ?_)
    obtain ⟨ne,m⟩ := Multiset.mem_nsmul.mp hg
    rw [EdgeProfile.mem_support,EdgeProfile.scale_apply _ (Nat.cast_nonneg r)]
    exact mul_pos (by positivity) (h.mem_support.mp (hs _ m))
  · intro f hf
    rw [moment_scale _ _ (Nat.cast_nonneg r)]
    simpa [Chart.emp,ms_nsmul,copies,mul_left_comm (r:ℝ)] using (A.test h hf).const_mul (r:ℝ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
