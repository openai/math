module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Layers


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge WeilGroup
variable {p : Nat.Primes} {R : Type*} [CommRing R]

section Interpolation
open Polynomial
variable {ι : Type*} {z : ι → TiltInt p} {g : TiltInt p →+* R}

private lemma interpolate (hz : Function.Injective z) (hg : Kills g) (s : Finset ι) (d : ℝ) :
    ∃ c : ℝ, ∀ P : (TiltInt p)[X], (∀ i ∈ s, ↑c ≤ v (P.eval (z i))) →
      ∃ Q : (TiltInt p)[X],
        trunc p d (P.eval 0) = trunc p d ((∏ i ∈ s, -z i) * Q.eval 0) ∧
        ∀ x, (P.map g).eval x = (∏ i ∈ s, (x - g (z i))) * (Q.map g).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun P _ => ⟨P, by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := hg
    have hex (j : s) := v_real (sub_ne_zero.mpr (hz.ne
      (show j.val ≠ i from fun e => hi (e ▸ j.property))))
    choose w hw using hex
    obtain ⟨m,hm⟩ := (Set.finite_range w).bddAbove
    refine ⟨max (m+a) (max d b), fun P hp => ?_⟩
    let u := P.eval (z i)
    obtain ⟨P',e⟩ : X - C (z i) ∣ P - C u := dvd_iff_isRoot.mpr (by simp [u])
    simp only [WithTop.coe_max,max_le_iff] at hp
    obtain ⟨hu,hd,hb'⟩ := hp i (by simp)
    obtain ⟨Q,hQ,hQ'⟩ := ha P' (fun j hj => by
      apply le_v_of_mul (x := z j - z i) (r := m)
      · have hv := (le_min (hp j (by simp [hj])).1 hu).trans (v.map_sub _ _)
        have he := congrArg (eval (z j)) e
        rw [eval_sub, eval_C, eval_mul, eval_sub, eval_X, eval_C] at he
        exact he ▸ hv
      · exact (hw ⟨j,hj⟩).trans_le (WithTop.coe_le_coe.mpr (hm (Set.mem_range_self _))))
    refine ⟨Q, ?_, fun x => ?_⟩
    · rw [sub_eq_iff_eq_add.mp e, eval_add, eval_C, _root_.map_add, trunc_zero.mpr hd,
        add_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub, Finset.prod_insert hi,
        _root_.map_mul, hQ, ← _root_.map_mul, ← mul_assoc]
    · rw [sub_eq_iff_eq_add.mp e, Polynomial.map_add, map_C, eval_add, eval_C, hb _ hb', add_zero,
        Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X, eval_C, hQ',
        ← mul_assoc, Finset.prod_insert hi]

private lemma unit_of_eval_zero (Q : (TiltInt p)[X]) (hu : IsUnit (Q.eval 0))
    (g : TiltInt p →+* R) {x : R} (hn : IsNilpotent x) : IsUnit ((Q.map g).eval x) := by
  obtain ⟨b,hb⟩ := (Q.map g).evalSubFactor x (g 0)
  rw [eval_map_apply, map_zero, sub_zero] at hb
  rw [sub_eq_iff_eq_add.mp hb]
  exact (hn.smul b).isUnit_add_right_of_commute (hu.map g) (Commute.all ..)

/-- If the roots already account for the valuation of the constant
coefficient, division leaves a unit factor. -/
private lemma factor [Fintype ι] (hz : Function.Injective z) (hg : Kills g)
    {a : ℝ} (ha : ↑a ≤ v (∏ i, z i)) :
    ∃ c : ℝ, ∀ P : (TiltInt p)[X], (∀ i, ↑c ≤ v (P.eval (z i))) → v (P.eval 0) ≤ ↑a →
      ∀ x, IsNilpotent x →
        Associated ((P.map g).eval x) (∏ i, (x - g (z i))) := by
  obtain ⟨d,hd⟩ := exists_gt a
  obtain ⟨c,hc⟩ := interpolate hz hg Finset.univ d
  refine ⟨c, fun P hP h0 x hn => ?_⟩
  obtain ⟨Q,hQ,hg⟩ := hc P (fun i _ => hP i)
  have hv := v_eq_of_lt_sub ((h0.trans_lt (WithTop.coe_lt_coe.mpr hd)).trans_le
    (trunc_eq_iff.mp hQ))
  rw [v.map_mul, v_prod] at hv
  simp only [AddValuation.map_neg, ← v_prod] at hv
  have hu : IsUnit (Q.eval 0) := by
    apply v_eq_zero.mp
    refine le_antisymm ?_ (v_nonneg _)
    apply (WithTop.add_le_add_iff_left (show (a : WithTop ℝ) ≠ ⊤ by simp)).mp
    rw [add_zero]
    exact (add_le_add ha le_rfl).trans (hv.le.trans h0)
  exact Associated.symm ⟨(unit_of_eval_zero Q hu g hn).unit, (hg x).symm⟩

end Interpolation

namespace Chart
open Polynomial

variable {A B : Chart p}

private lemma inj (U : Reps A.H B.H) :
    Function.Injective (fun i => gal (U.elt i) • B.t) := by
  intro i j h
  apply U.inj
  rwa [← hat_eq,
    hatTilt_inertia _ (U.mem i).1, hatTilt_inertia _ (U.mem j).1, eq_comm]

private lemma norm_le (U : Reps A.H B.H) :
    ↑A.wt ≤ v (∏ i, gal (U.elt i) • B.t) := by
  rw [← A.v_t]
  apply A.minimal
  · have hb : B.t ∈ layer B.H := ⟨B.sep,fun _ h => h.2⟩
    exact layer_mono A.subset_H (U.norm_mem hb)
  rw [v_prod]
  simp only [v_smul, B.v_t, Finset.sum_const, Finset.card_univ,
    ← WithTop.coe_nsmul, WithTop.coe_pos, nsmul_eq_mul]
  exact mul_pos (by positivity) B.pos


private lemma base_val (A : Chart p) (P : Poly p) :
    v ((P.map (algebraMap _ _) - C A.t).eval 0) ≤ ↑A.wt := by
  let i := algebraMap (k0 p) (TiltInt p)
  rw [eval_sub, eval_C, ← map_zero i, eval_map_apply, ← A.v_t]
  by_cases h : P.eval 0 = 0
  · rw [h, map_zero, zero_sub, v.map_neg]
  have hv := v_eq_zero.mpr ((isUnit_iff_ne_zero.mpr h).map i)
  rw [v.map_sub_eq_of_lt_left (hv.trans_lt A.v_pos), hv]
  exact v_nonneg _

private lemma move_val (P : Poly p) (g : WeilGroup p) (hg : g ∈ A.H) (x : TiltInt p) :
    v ((P.map (algebraMap _ _) - C A.t).eval (gal g • x)) = v (A.t - aeval x P) := by
  let f := g.hatTilt.toRingHom
  let i := algebraMap (k0 p) (TiltInt p)
  have hi : f.comp i = i := RingHom.ext g.hatTilt_k0
  rw [eval_sub, eval_C, ← hatTilt_inertia _ hg.1]
  conv_rhs =>
    rw [show A.t - aeval x P = -(aeval x P - A.t) by ring, v.map_neg,
      ← v_smul (gal g), ← hatTilt_inertia _ hg.1]
  change v ((P.map i).eval (f x) - A.t) = v (f _)
  rw [_root_.map_sub f, map_aeval, hi,
    show f A.t = A.t from (A.hat_self_iff g).mpr hg]

/-- Change of layer and uniformizer. -/
public theorem split (h : A ≤ B) (U : Reps A.H B.H)
    {f g : TiltInt p →+* R} (hf : Kills f) (hg : Kills g)
    (he : ∀ a : k0 p, f (algebraMap _ _ a) = g (algebraMap _ _ a)) :
    Associated (f A.t - g A.t)
      (∏ i, (f B.t - g (gal (U.elt i) • B.t))) := by
  obtain ⟨c,hc⟩ := factor (inj U) hg (norm_le U)
  have hn := hf.nil B.v_pos
  obtain ⟨r,hr⟩ := hf
  obtain ⟨P,hP⟩ := B.expand (layer_le h A.mem) (max c r)
  rw [WithTop.coe_max, max_le_iff] at hP
  have e := hr _ hP.2
  have k : f.comp (algebraMap (k0 p) _) = g.comp _ := RingHom.ext he
  rw [_root_.map_sub, sub_eq_zero, map_aeval, k] at e
  have hu := hc _ (fun i => (move_val P _ (U.mem i) B.t).symm ▸ hP.1) (base_val A P) _ hn
  rwa [Polynomial.map_sub, map_map, map_C, eval_sub, eval_C, ← e] at hu

private lemma val_assoc {x y : TiltInt p}
    (h : ∀ r, Associated (trunc p r x) (trunc p r y)) : v x = v y :=
  le_antisymm (v_le_of_dvd_trunc fun r => (h r).dvd)
    (v_le_of_dvd_trunc fun r => (h r).dvd')

public lemma val_split (h : A ≤ B) (U : Reps A.H B.H) (x y : WeilGroup p) :
    v (x.hatTilt A.t - y.hatTilt A.t) =
      ∑ i, v (x.hatTilt B.t - (y*U.elt i).hatTilt B.t) := by
  rw [← v_prod]
  refine val_assoc fun r => ?_
  rw [_root_.map_sub, _root_.map_prod]
  have hu := split h U ((trunc_kills (r := r)).pre_equiv x.hatTilt)
    (trunc_kills.pre_equiv y.hatTilt) (fun a => by
      change trunc p r (x.hatTilt _) = trunc p r (y.hatTilt _)
      rw [hatTilt_k0, hatTilt_k0])
  convert! hu using 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [_root_.map_sub, hatTilt_mul, RingAut.mul_apply,
    hatTilt_inertia _ (U.mem i).1]
  rfl

public lemma wt_split (h : A ≤ B) (U : Reps A.H B.H) :
    A.wt = Fintype.card U.ι * B.wt := by
  obtain ⟨y,hy⟩ := deg_surjective (p := p) (-1)
  have hv (C : Chart p) (g : WeilGroup p) (hg : g.deg = -1) :
      v (C.t - g.hatTilt C.t) = ↑C.wt := by
    rw [v.map_sub_eq_of_lt_left, C.v_t]
    rw [C.v_t, v_eq, g.v_hatTilt C.v_t, hg, neg_neg, zpow_one, WithTop.coe_lt_coe]
    exact lt_mul_of_one_lt_right C.pos (p_gt p)
  have he := val_split h U 1 y
  simp only [hatTilt_one, RingAut.one_apply, hv _ _ hy,
    fun i => hv B (y*U.elt i) (by rw [deg_mul, hy, (U.mem _).1, add_zero])] at he
  rwa [Finset.sum_const, Finset.card_univ, ← WithTop.coe_nsmul,
    nsmul_eq_mul, WithTop.coe_eq_coe] at he

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
