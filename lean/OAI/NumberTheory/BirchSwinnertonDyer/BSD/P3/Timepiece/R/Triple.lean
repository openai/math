module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R.Thin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Layers
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}


/-!
# Triple ratios by ramified extensions

For each multiplier in a discrete cyclotomic layer, we produce
nearby inertia triples on a new uniformizer, with that exact ratio of
offsets. Use the finite additive shift polynomial. Transitivity and
minimality obtained together by a valuation-of-product argument.
-/

namespace ShiftPoly

open Polynomial

variable {K G : Type*} [Field K] [IsAlgClosed K] [AddCommGroup G] [Fintype G]

private theorem lift {B : Subfield K} (v : G →+ K) (hv : Function.Injective v)
    (h : ∀ g, v g ∈ sep B) {b : K} (hb : b ∈ sep B) :
    ∃ t ∈ sep B, ∏ g, (t - v g) = b ∧
      ∀ u : K, ∏ g, (u - v g) = b → ∃ g, u = t - v g := by
  classical
  let L := separableClosure B K
  let P : K[X] := ∏ g, (Polynomial.X - C (v g)) - C b
  have hd : P.natDegree = Fintype.card G := by
    unfold P
    rw [natDegree_sub_C, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hd' : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hd ▸ Fintype.card_pos)
  have hn := ne_zero_of_degree_gt hd'
  have he (t) : t ∈ P.roots ↔ ∏ g, (t - v g) = b := by
    rw [mem_roots hn]
    simp [P, IsRoot, eval_prod, sub_eq_zero]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hd'.ne'
  have eqn := (he t).mp ((mem_roots hn).mpr ht)
  let S := Finset.univ.image fun g => t - v g
  have hc : S.card = P.roots.card := by
    unfold S
    rw [Finset.card_image_of_injective _ (fun _ _ e => hv (sub_right_injective e)),
      Finset.card_univ, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  have hall : S = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ (hc.symm ▸ Multiset.toFinset_card_le _)
    intro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, he, ← eqn]
    exact Fintype.prod_equiv (Equiv.addLeft a) _ _ fun g => by simp [sub_sub]
  have hp : P.Separable :=
    (nodup_roots_iff_of_splits hn (IsAlgClosed.splits P)).mp
      (Multiset.toFinset_card_eq_card_iff_nodup.mp (by rwa [← hall]))
  refine ⟨t, ?_, eqn, fun u hu => ?_⟩
  · let Q : Polynomial L :=
      ∏ g, (Polynomial.X - C ⟨v g, h g⟩) - C ⟨b,hb⟩
    have eq : Q.map (algebraMap L K) = P := by simp [Q, P, Polynomial.map_prod]
    have hq : Q.Separable := (separable_map (algebraMap L K)).mp (by rwa [eq])
    have he : aeval t Q = 0 := by rwa [aeval_def, ← eval_map, eq]
    have hs : t ∈ separableClosure L K := mem_separableClosure_iff.mpr
      (hq.of_dvd (minpoly.dvd _ _ he))
    rw [separableClosure.separableClosure_eq_bot] at hs
    obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hs
    exact hx ▸ x.property
  · obtain ⟨a,_,e⟩ := Finset.mem_image.mp (show u ∈ S from
      hall.symm ▸ Multiset.mem_toFinset.mpr ((he _).mpr hu))
    exact ⟨a,e.symm⟩

end ShiftPoly

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem liftInt (o : G →+ TiltInt p) (ho : Function.Injective o)
    (h : ∀ g, o g ∈ SepInt p) {b : TiltInt p} (hb : b ∈ SepInt p) :
    ∃ t ∈ SepInt p, ∏ g, (t - o g) = b ∧
      ∀ u : TiltInt p, ∏ g, (u - o g) = b → ∃ g, u = t - o g := by
  let i := (localSubring (Tilt p)).subtype
  obtain ⟨t,ht,e,all⟩ := ShiftPoly.lift (B := F p) (i.toAddMonoidHom.comp o)
    (Subtype.val_injective.comp ho) h (show i b ∈ sep (F p) from hb)
  change ∏ g, (t - i (o g)) = i b at e
  have hi : t ∈ localSubring (Tilt p) := by
    by_contra hn
    have high (g : G) : 1 < ‖t - i (o g)‖ := by
      by_contra! h
      exact hn (sub_add_cancel t (i (o g)) ▸ (localSubring _).add_mem _ _ h (o g).property)
    apply (show ‖i b‖ ≤ 1 from b.property).not_gt
    rw [← e, norm_prod]
    simpa using Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one)
      (fun g _ => high g) Finset.univ_nonempty
  refine ⟨⟨t,hi⟩,ht,?_,fun u hu => ?_⟩
  · apply Subtype.ext
    change i _ = i b
    simp only [map_prod,map_sub]
    exact e
  · have he := congrArg i hu
    simp only [map_prod,map_sub] at he
    obtain ⟨g,hg⟩ := all _ he
    exact ⟨g, Subtype.ext hg⟩

variable {A : Chart p}

/-- Norm bound as in the discreteness proof in Cyc.Layers. -/
private theorem norm_bound {T : Subgroup (WeilGroup p)} (U : Reps A.H T)
    {x : TiltInt p} (hx : x ∈ layer (T : Set (WeilGroup p))) (hp : 0 < v x) :
    ↑(A.wt / Fintype.card U.ι) ≤ v x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨r,hr⟩ := v_real hx0
  have h := A.minimal _ (layer_mono A.subset_H (U.norm_mem hx))
  rw [A.v_t, v_prod] at h
  simp only [v_smul, hr, Finset.sum_const, Finset.card_univ, ← WithTop.coe_nsmul,
    WithTop.coe_pos, WithTop.coe_le_coe, nsmul_eq_mul] at h
  rw [hr, WithTop.coe_pos] at hp
  rw [hr, WithTop.coe_le_coe, div_le_iff₀' (by positivity)]
  exact h (by positivity)

/-- Representatives for fixing the new root. -/
private theorem reps {t : TiltInt p} (ht : t ∈ SepInt p) :
    Nonempty (Reps A.H (A.H ⊓ fix t)) := by
  apply exists_reps A.compact
  filter_upwards [ev_fix ht] with g hg h
  exact ⟨h, hg (A.H_le_J h)⟩

/-- If the possible images are few enough, all are realized and t
is of minimal valuation in its layer. -/
private theorem orbit {I : Type*} [Fintype I] [Nonempty I]
    {t : TiltInt p} (ht : t ∈ SepInt p)
    (hv : v t = ↑(A.wt/Fintype.card I))
    (c : I → TiltInt p)
    (h : ∀ g ∈ A.H, ∃ i, gal g • t = c i) :
    (∃ z : Chart p, z.t = t) ∧
    ∀ i, ∃ g : WeilGroup p, g.deg = 0 ∧ gal g • t = c i := by
  let T := A.H ⊓ fix t
  obtain ⟨U⟩ := reps (A := A) ht
  have hx : t ∈ layer (T : Set (WeilGroup p)) := ⟨ht, fun _ h => h.2.2⟩
  have hp : 0 < A.wt / Fintype.card I := div_pos A.pos (by positivity)
  have hv' : 0 < v t := by rwa [hv, WithTop.coe_pos]
  have lower := norm_bound U hx hv'
  choose label eqn using fun i => h _ (U.mem i)
  have inj : Function.Injective label := by
    intro i j e
    have hm := A.H.mul_mem (A.H.inv_mem (U.mem i)) (U.mem j)
    apply U.inj
    refine ⟨hm,hm.1,?_⟩
    rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff,eqn,eqn,e]
  rw [hv, WithTop.coe_le_coe, div_le_div_iff_of_pos_left A.pos (by positivity) (by positivity),
    Nat.cast_le] at lower
  have card := le_antisymm (Fintype.card_le_of_injective label inj) lower
  constructor
  · refine ⟨⟨T, fun _ h => A.H_le_J h.1, t, hx, _, hv, hp, ?_⟩, rfl⟩
    intro y hy hy'
    rw [hv, ← card]
    exact norm_bound U hy hy'
  · intro i
    obtain ⟨j,rfl⟩ := ((Fintype.bijective_iff_injective_and_card label).mpr ⟨inj,card⟩).2 i
    exact ⟨_, (U.mem j).1, eqn j⟩

private theorem approx {t₀ t : TiltInt p} {k : ℕ} {d : ℝ}
    (card : Fintype.card G = (p:ℕ)^k)
    (o : G → TiltInt p)
    (deep : ∀ g, ↑(Fintype.card G * d) ≤ v (o g))
    (eqn : ∏ g, (t - o g) = t₀ ^ Fintype.card G) (g : G) :
    ↑d ≤ v ((t-o g)-t₀) := by
  have h : ↑(Fintype.card G * d) ≤ v (((t-o g)-t₀)^Fintype.card G) := by
    conv_rhs => rw [card, sub_pow_char_pow, ← card]
    rw [← eqn, ← trunc_eq_iff, map_prod, map_pow]
    simp_rw [map_sub, fun g => trunc_zero.mpr (deep g)]
    simp
  by_cases hz : t - o g - t₀ = 0
  · simp [hz]
  obtain ⟨r,hr⟩ := v_real hz
  rw [v_pow hr, WithTop.coe_le_coe, mul_le_mul_iff_right₀ (by positivity)] at h
  rwa [hr, WithTop.coe_le_coe]

private theorem cluster {a t₀ : TiltInt p} {k : ℕ} (c : G →+ TiltInt p)
    (inj : Function.Injective c) (inLayer : ∀ g, c g ∈ layer A.S)
    (both : ∀ b, b = 1 ∨ b = a → ∃ g, c g = b)
    (card : Fintype.card G = (p:ℕ)^k)
    (pow0 : t₀ ^ Fintype.card G = A.t)
    (v0 : v t₀ = ↑(A.wt / Fintype.card G))
    (i : WeilGroup p) (hi : i.deg = 0) :
    Cluster a t₀ (gal i • t₀) := by
  intro d
  obtain ⟨r,dr,high⟩ : ∃ r : ℝ, d ≤ r ∧ A.wt / Fintype.card G < r :=
    ⟨_,le_max_left _ (_ + 1), (lt_add_one _).trans_le (le_max_right ..)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (Fintype.card G * r / A.wt)
  let s := A.t ^ n
  have sne : s ≠ 0 := pow_ne_zero _ A.ne
  let o : G →+ TiltInt p := {
    toFun := fun g => c g * s
    map_zero' := by simp
    map_add' := by simp [add_mul] }
  have layer_o g : o g ∈ layer A.S := mul_mem (inLayer _) (pow_mem A.mem _)
  obtain ⟨t,ht,eqn,root⟩ := liftInt o (fun _ _ e => inj (mul_right_cancel₀ sne e))
    (fun _ => (layer_o _).1) A.sep
  have deep g : ↑(Fintype.card G * r) ≤ v (o g) := calc
    _ ≤ v s := by
      rw [v_pow A.v_t, WithTop.coe_le_coe]
      exact ((div_lt_iff₀ A.pos).mp hn).le
    _ ≤ _ := v_le_iff_dvd.mpr (dvd_mul_left ..)
  have near := approx card o deep (eqn.trans pow0.symm)
  have main : ↑r ≤ v (t-t₀) := by simpa using near 0
  have vt : v t = ↑(A.wt / Fintype.card G) := by
    refine Eq.trans (v_eq_of_lt_sub ?_) v0
    rw [v0, v.map_sub_swap]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr high) main
  have h (j) (hj : j ∈ A.H) : ∃ g, gal j • t = t - o g := by
    apply root
    have e := congrArg (gal j • ·) eqn
    rw [Finset.smul_prod',hj.2] at e
    simpa only [smul_sub, fun g => (A.H_le_fix (layer_o g) hj).2] using e
  obtain ⟨⟨z, rfl⟩, hall⟩ := orbit ht vt _ h
  have hit := (WithTop.coe_le_coe.mpr dr).trans main
  refine ⟨z.t,gal i • z.t,s,sne,⟨z,1,i,by simp,hi,by simp,rfl⟩,hit,?_,?_⟩
  · rwa [← smul_sub, v_smul]
  · intro b hb
    obtain ⟨g,rfl⟩ := both _ hb
    obtain ⟨j,hj,e⟩ := hall g
    exact ⟨⟨z,j,i,hj,hi,e,rfl⟩, (WithTop.coe_le_coe.mpr dr).trans (near g)⟩

private theorem infinite (A : Chart p) :
    ∃ i : ℕ → WeilGroup p, (∀ n, (i n).deg = 0) ∧
      Function.Injective (fun n => gal (i n) • A.t) := by
  -- As in Cyc.Block's lift_unit
  have h (n : ℕ) : ∃ g : WeilGroup p, g.deg = 0 ∧
      (χ g).val = 1 + (p:ℤ_[p]) * n := by
    have hu : IsUnit (1 + (p:ℤ_[p]) * n) := by
      by_contra k
      change _ ∈ IsLocalRing.maximalIdeal ℤ_[p] at k
      rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at k
      simp at k
    obtain ⟨g,hg,e⟩ := cyc_surjective_localInertia p hu.unit
    exact ⟨ofInertia ⟨g,hg⟩, rfl, congrArg Units.val e⟩
  choose i deg_i e using h
  refine ⟨i,deg_i,?_⟩
  intro n m k
  have hm : (i m)⁻¹ * i n ∈ A.H :=
    (A.hat_eq ..).mp (by rwa [hatTilt_inertia _ (deg_i _), hatTilt_inertia _ (deg_i _)])
  have hχ := (mem_J.mp (A.H_le_J hm)).2
  rw [map_mul,map_inv,inv_mul_eq_one] at hχ
  have kχ := congrArg Units.val hχ
  rw [e,e,add_right_inj,mul_right_inj' (Nat.cast_ne_zero.mpr p.2.ne_zero), Nat.cast_inj] at kχ
  exact kχ.symm

private theorem ratio_of {a : TiltInt p} {k : ℕ} (c : G →+ TiltInt p)
    (inj : Function.Injective c) (inLayer : ∀ g, c g ∈ layer A.S)
    (both : ∀ b, b = 1 ∨ b = a → ∃ g, c g = b)
    (card : Fintype.card G = (p:ℕ)^k) :
    Ratio a := by
  obtain ⟨i, hi, inj_i⟩ := infinite A
  obtain ⟨t, eqn⟩ := (iterateFrobeniusEquiv _ (p:ℕ) k).surjective A.t
  have pow0 : t ^ Fintype.card G = A.t := by rw [card]; exact eqn
  have ht : v t = ↑(A.wt / Fintype.card G) := by
    obtain ⟨r,hr⟩ := v_real (show t ≠ 0 from fun e => A.ne
      (by rw [← pow0,e,zero_pow Fintype.card_ne_zero]))
    have k := v_pow hr (Fintype.card G)
    rw [pow0, A.v_t, WithTop.coe_eq_coe] at k
    rw [hr, WithTop.coe_eq_coe, eq_div_iff (by positivity), mul_comm, ← k]
  refine ⟨_,t,fun n => gal (i n) • t, div_pos A.pos (by positivity), ht,
    fun n => (v_smul ..).trans ht, ?_,
    fun n => cluster c inj inLayer both card pow0 ht _ (hi n)⟩
  intro n m e
  apply inj_i
  dsimp only at e ⊢
  rw [← pow0, smul_pow', smul_pow', e]

/-- Take offsets indexed by the prime-field span. -/
private theorem layer_ratio {a : TiltInt p} (ha : a ∈ layer A.S) : Ratio a := by
  let R := layer A.S
  have : CharP R p := (CharP.charP_iff_prime_eq_zero p.2).mpr (Subtype.ext (by
    change R.subtype p = R.subtype 0
    rw [map_natCast,map_zero,CharP.cast_eq_zero]))
  let := ZMod.algebra R (p:ℕ)
  let z : R := ⟨a,ha⟩
  let W := Submodule.span (ZMod p) {1, z}
  have : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (Set.toFinite _)
  have : Finite W := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite W
  refine ratio_of (R.subtype.toAddMonoidHom.comp W.subtype.toAddMonoidHom)
    (Subtype.val_injective.comp Subtype.val_injective) (A := A)
    (fun g => g.val.property) ?_ (k := Module.finrank (ZMod p) W) ?_
  · rintro _ (rfl|rfl)
    · exact ⟨⟨1,Submodule.subset_span (by simp)⟩,rfl⟩
    · exact ⟨⟨z,Submodule.subset_span (by simp)⟩,rfl⟩
  · rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

theorem dense_ratio (a : TiltInt p) (s : ℝ) :
    ∃ b, ↑s ≤ v (b-a) ∧ Ratio b := by
  obtain ⟨A,b,hb,h⟩ := (Chart.eventually_dense a s).exists
  exact ⟨b,h,layer_ratio hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
