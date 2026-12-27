module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Block

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# At and near inertia

Leg congruence for thickened edges supported on inertia,
and approximation modulo p on small clopens.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge
variable {p : Nat.Primes} (h : EdgeProfile p)

private lemma emb_x_xi (j : ℤ) : (L h).Embedded (h.x (AInf.xi p j)) := by
  have hd := (AInf.associated_xi p j).dvd
  have e : ∃ n : ℕ, AInf.zPow p ((p:ℚ≥0)^j) ∣ AInf.z p ^ n := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((p:ℚ≥0)^j : ℚ≥0)
    refine ⟨n,?_⟩
    rw [AInf.z,AInf.zPow,← map_pow]
    apply map_dvd
    rw [← v_le_iff_dvd,v_pFlatPow,v_pFlat_pow,WithTop.coe_le_coe]
    exact_mod_cast hn.le
  obtain ⟨n,r,en⟩ := e
  obtain ⟨c,hc⟩ := hd
  apply emb_of_mem (n := n)
  rw [EdgeProfile.X, ← map_pow,en,sub_eq_iff_eq_add.mp hc,map_mul,map_add,map_mul,map_natCast]
  exact Ideal.mem_span_pair.mpr ⟨h.x r,h.x c * h.x r,by ring⟩

lemma nil_Y (i) : IsNilpotent ((L h).π i h.Y) := by
  obtain ⟨n,d⟩ := X_dvd_pow_Y h
  have d := map_dvd ((L h).π i) d
  rw [map_pow] at d
  exact IsNilpotent.of_pow (mem_nilradical.mp ((nilradical _).mem_of_dvd d
    (mem_nilradical.mpr (nil_X _ _))))

lemma xi_dvd_pow (j : ℤ) (m : ℕ)
    (le : h ≤ EdgeProfile.constant p 0 ((m:ℝ)*(p:ℝ)^j)) :
    h.x (AInf.xi p j) ∣ h.y (AInf.xi p j)^m := by
  apply (emb_x_xi h j).dvd
  intro i
  have e : (baseProf p j).scale m = EdgeProfile.constant p 0 ((m:ℝ)*(p:ℝ)^j) := by
    ext g
    rw [EdgeProfile.scale_apply _ (Nat.cast_nonneg m), baseProf,
      EdgeProfile.constant_apply,EdgeProfile.constant_apply]
    have hp : 0 < (p:ℝ) := zero_lt_one.trans (p_gt p)
    split
    · rw [max_eq_left (by positivity),max_eq_left (by positivity)]
    · rw [mul_zero]
  have t := (tendsto_copies m _ _).comp (tendsto_block p j)
  rw [e] at t
  have hf := (i.openIdeal.profile le).falls_self ⊥ (stable_degree _ _ _ _)
  obtain ⟨n,hn⟩ := (t.eventually hf).exists
  let D := (amb p).map i.q
  have z : ((⊥ : Chart p).product D true (block p j n))^m = 0 := by
    have eq : (⊥ : Chart p).product D true (copies m (block p j n)) =
        ((⊥ : Chart p).product D true (block p j n))^m := mp_nsmul ..
    rw [← eq, ← Chart.map_product, i.zero_iff]
    exact hn true
  obtain ⟨w,eq,_⟩ := block_product j n D
  rw [pi_x,map_pow,pi_y]
  have dv : D.x (AInf.xi p j) ∣ D.y (AInf.xi p j) - (⊥ : Chart p).product D true (block p j n) := by
    rw [eq, sub_sub_cancel]; exact dvd_mul_right ..
  simpa only [z,sub_zero] using! dv.trans (sub_dvd_pow_sub_pow _ _ m)

lemma associated_xi (hd : h.OnDegree 0) (j : ℤ) (hj : h.height 0 ≤ (p : ℝ)^j) :
    Associated (h.x (AInf.xi p j)) (h.y (AInf.xi p j)) := by
  have le : h ≤ baseProf p j := by
    apply hd.le_constant.trans
    intro g
    simp only [baseProf,EdgeProfile.constant_apply]
    split_ifs
    · gcongr
    · exact le_rfl
  have hh (i) : Associated ((L h).π i (h.x (AInf.xi p j))) ((L h).π i (h.y (AInf.xi p j))) := by
    have hf := (i.openIdeal.profile le).falls_self ⊥ (stable_degree _ _ _ _)
    obtain ⟨n,hn⟩ := ((tendsto_block p j).eventually hf).exists
    rw [pi_x,pi_y]
    refine block_assoc j n ((amb p).map i.q) ?_ ?_ ?_ ?_
    · rw [← map_natCast ((L h).π i)]
      exact nil_p h i
    · change IsNilpotent (i.q ((amb p).x _))
      rw [← pi_x]
      exact nil_X h i
    · change IsNilpotent (i.q ((amb p).y _))
      rw [← pi_y]
      exact nil_Y h i
    · rw [← Chart.map_product, i.zero_iff]
      exact hn true
  have hx := emb_x_xi h j
  have d i := (hh i).symm.dvd
  obtain ⟨u,e⟩ := hx.dvd (fun i => (hh i).dvd)
  obtain ⟨v,e'⟩ := (hx.of_dvd d).dvd d
  have hu : IsUnit u := IsUnit.of_mul_eq_one v (hx.regular.left (by
    dsimp only
    rw [← mul_assoc, ← e, ← e',mul_one]))
  exact ⟨hu.unit,e.symm⟩

open WeilGroup TopologicalSpace Filter MeasureTheory

section
variable {A : Chart p} {s : Sample p} {N : ℕ} {R : Type*} [CommRing R]

private lemma factor_zero (D : Axes p R) (hp : (p:R) = 0) (hx : D.X^N = 0)
    (hs : A.product D false s = 0)
    (hc : s.labels.card * A.beta s.n < A.wt/2) (hn : 0 ≤ s.n)
    (g : WeilGroup p)
    (near : ∀ x ∈ s.labels, ↑(2*N+2:ℝ) ≤ v (x.hatTilt A.t - g.hatTilt A.t)) :
    A.factor D false 0 g = 0 := by
  let f := A.factor D false s.n g
  let S (r : ℝ) (z : R) := ∃ k : ℕ, r = k*scale p s.n ∧ z = f^k
  have H : S 1 (A.factor D false 0 g) := by
    obtain ⟨n,e⟩ : ∃ n : ℕ, s.n = n := ⟨_,(Int.toNat_of_nonneg hn).symm⟩
    refine ⟨(p:ℕ)^n, ?_, ?_⟩
    · rw [e,Nat.cast_pow,scale,zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero _
        (zero_lt_one.trans (p_gt p)).ne')]
    · unfold f
      rw [← A.factor_raise _ _ hp 0 n,zero_add,e]
  have hd : 0 < (2*N+2:ℝ) := by positivity
  suffices hh : modp D.x hp (pFlat p^N) ∣ A.factor D false 0 g by
    simpa [modp_pFlat, show (D.x (AInf.z p))^N = 0 from hx] using hh
  have hb := scale_pos (p := p) s.n
  refine trade (modp D.x hp).toMonoidHom hb (inv_pos.mpr hd) hs S ?_ H (v_pFlat_pow p N) ?_
  · rintro x mx _ _ hr ⟨(_|k),rfl,rfl⟩
    · simp at hr; linarith
    · refine ⟨f^k,1,x.hatTilt (root s.n A.t) - g.hatTilt (root s.n A.t),
        ⟨k,by push_cast; ring,rfl⟩, ?_, ?_⟩
      · rw [hat_root,hat_root, ← map_sub,div_inv_eq_mul, mul_comm]
        exact (v_phi_ge ..).mpr (near x mx)
      · unfold f
        rw [pow_succ, A.factor_eq _ _ hp, A.factor_eq _ _ hp]
        simp
  · have h1 : s.labels.card * scale p s.n < 1/2 := by
      rw [← mul_lt_mul_iff_of_pos_left A.pos, mul_left_comm]
      simpa [Chart.beta,div_eq_mul_inv] using hc
    have h2 : (2*(N:ℝ)+2)⁻¹ * N < 1/2 := by
      rw [inv_mul_eq_div,div_lt_iff₀ hd]
      linarith
    linarith

private lemma near_zero (D : Axes p R) (hp : (p:R) = 0) (hx : D.X^N = 0)
    (hs : A.product D false s = 0) (deg : ∀ x ∈ s.labels, x.deg = 0)
    (hc : s.labels.card * A.beta s.n < min (A.wt/2) 1) (hn : 0 ≤ s.n)
    (g : WeilGroup p) (hg : g.deg = 0)
    (near : ∀ x ∈ s.labels, ↑(2*N+2:ℝ) ≤ v (x.hatTilt A.t - g.hatTilt A.t))
    (a : AInf p) {z : TiltInt p} (hz : z ∈ layer A.S)
    (ha : ↑(N+1:ℝ) ≤ v (AInf.red a - z)) :
    D.y a - D.x (gal g • a) = 0 := by
  obtain ⟨hc,h1⟩ := lt_min_iff.mp hc
  have reg : IsNilpotent (D.x (AInf.z p)) := ⟨_,hx⟩
  have reg' := A.nil_of_product D false hp reg hs
  have e := A.factor_dvd D false hp reg reg' hz 0 g
  rw [factor_zero D hp hx hs hc hn g near,zero_dvd_iff,hatTilt_inertia g hg] at e
  simp only [root,neg_zero,zpow_zero,RingAut.one_apply] at e
  have vs := v_pFlat_pow p N
  have dy := (trade_sample A D s hs le_rfl
    (fun x mx => by simp [deg x mx,scale]) ha vs (by rw [div_one]; linarith)).1
  have dx : pFlat p^N ∣ gal g • (AInf.red a - z) := by
    rw [← v_le_iff_dvd,v_smul,vs]
    exact le_trans (WithTop.coe_le_coe.mpr (by linarith : (N:ℝ) ≤ N+1)) ha
  have ux : modp D.x hp (pFlat p^N) = 0 := by rw [map_pow,modp_pFlat]; exact hx
  rw [← modp_apply _ hp,← modp_apply _ hp,ux,zero_dvd_iff,map_sub,modp_red,sub_eq_zero] at dy
  have dx := map_dvd (modp D.x hp) dx
  rw [ux,zero_dvd_iff,smul_sub,map_sub,← AInf.red_smul,modp_red,sub_eq_zero] at dx
  rwa [dy,dx]

end

private lemma exists_clopen {A : Chart p} (hh : A.Stable h)
    (g : WeilGroup p) (hg : g.deg = 0) (d : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ U : Clopens (WeilGroup p), g ∈ U ∧ (∀ x ∈ U, x.deg = 0) ∧
      A.Stable (h.restrict U) ∧ (h.restrict U).mass < r ∧
      ∀ x ∈ U, ∀ y ∈ U, ↑d ≤ v (x.hatTilt A.t - y.hatTilt A.t) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (h g/r / ((p:ℝ)-1)) (p_gt p)
  let k : UnitsN p n := χn (n+1) g
  let S := cell (χn (n+1)) 0 k
  have hc := compact_cell _ (loc_χn _) 0 k
  let U : Clopens (WeilGroup p) := ⟨
    S ∩ ({x | h x = h g} ∩ {x | A.contact d g x = d}),
    ((loc_deg.isClopen_fiber _).inter ((loc_χn _).isClopen_fiber _)).inter
      ((h.loc.isClopen_fiber _).inter ((A.loc_contact d g).isClopen_fiber _))⟩
  refine ⟨U, ⟨⟨hg,rfl⟩,rfl,le_antisymm A.contact_le (A.le_contact.mpr (by simp))⟩,
    fun _ hx => hx.1.1, ?_, ?_, ?_⟩
  · intro i hi x
    obtain ⟨e,eχ⟩ := mem_J.mp (A.H_le_J hi)
    have en : χn (n+1) i = 1 := Units.ext (by rw [χn_val, eχ]; simp)
    have mu : x*i ∈ U ↔ x ∈ U := by
      simp [U,S,cell,e,en,hh _ hi,A.stable_contact d g _ hi]
    by_cases hx : x ∈ U
    · simpa [hx, mu.mpr hx] using hh _ hi x
    · simp [mu,hx]
  · rw [h.mass_restrict, setIntegral_congr_fun U.isOpen.measurableSet (f := h)
      (g := fun _ => h g) (fun x hx => hx.2.1),setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (measureReal_mono (show (U:Set _) ⊆ S from
      fun _ hx => hx.1) hc.measure_lt_top.ne) (h.nonneg _)).trans_lt ?_
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (Fintype.card (UnitsN p n) : ℝ) by positivity)
    rw [← mul_assoc, vol_χ_cell, one_mul,card_units]
    exact (div_lt_iff₀ hr).mp ((div_lt_iff₀ (sub_pos.mpr (p_gt p))).mp hn)
  · intro x hx y hy
    exact (A.le_contact.mp (A.contact_trans ((A.contact_comm d x g).trans hx.2.2).ge
      hy.2.2.ge)).2

theorem small_clopen (hd : h.OnDegree 0) (g : WeilGroup p) (hg : g ∈ h.support)
    (a : AInf p) (N : ℕ) :
    ∃ U : Clopens (WeilGroup p), g ∈ U ∧ ∀ g' ∈ U,
      (h.restrict U).y a - (h.restrict U).x (WeilGroup.gal g' • a) ∈
        Ideal.span {(p : (h.restrict U).R), (h.restrict U).X^N} := by
  obtain ⟨A,hh,z,hz,ha⟩ := ((Chart.stable_profile h).and
    (Chart.eventually_dense (AInf.red a) (N+1))).exists
  obtain ⟨U,mu,degree,stable,hm,near⟩ := exists_clopen h hh g (hd g hg) (2*N+2)
    (lt_min (half_pos A.pos) zero_lt_one)
  have hd' := hd.mono (h.restrict_le U)
  rw [← width_eq _ hd'] at hm
  refine ⟨U,mu,fun g' hg' => closed_pair _ _ _ fun i => ?_⟩
  obtain ⟨s,hs,hc,hn,ho⟩ := ((i.openIdeal.falls_self A stable).and
    (((tendsto_width (h.restrict U) A).eventually (gt_mem_nhds hm)).and
      (((A.mesh _).eventually (eventually_ge_atTop 0)).and (A.eventually_on _)))).exists
  rw [pi_X,map_sub,pi_y,pi_x]
  let I := Ideal.span {(p:i.Q),(i.q (amb p).X)^N}
  let q := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub]
  refine near_zero (N := N) ((amb p).map (q.comp i.q)) ?_ ?_ ?_ (fun x hx => hd' x (ho x hx)) hc hn g'
    (degree g' hg') ?_ a hz ?_
  · rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  · rw [Axes.map_X,RingHom.comp_apply, ← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  · rw [← Chart.map_product, RingHom.comp_apply,i.zero_iff.mpr (hs false), map_zero]
  · intro x hx
    have m := ho x hx
    rw [h.support_restrict] at m
    exact near _ m.1 _ hg'
  · rwa [← neg_sub,v.map_neg]

/-! ### Vertical special fibre -/

open IsLocalRing

private def vert (p) : Axes p (TiltInt p) where
  x := ((algebraMap (k0 p) _).comp TiltInt.res).comp AInf.red
  y := AInf.red
  agree a := by simp [AInf.red_wk0,TiltInt.res_algebraMap]

private lemma vert_pos {a : AInf p} (ha : 0 < v (AInf.red a)) : (vert p).x a = 0 := by
  have e := TiltInt.res_eq_zero.mpr ((valp_pos p).mp ha)
  simp [vert,e]

private lemma vert_x {a} (ha : a ∈ maximalIdeal (AInf p)) : (vert p).x a = 0 := by
  apply vert_pos
  by_contra! hn
  exact ha ((isUnit_map_iff AInf.red a).mp (v_eq_zero.mp (le_antisymm hn (v_nonneg _))))

private lemma vert_P (A : Chart p) (s : Sample p) :
    v ((vert p).eval (A.P false s)) = ↑(s.labels.card * A.beta s.n) := by
  have e (g) : A.factor (vert p) false s.n g = root s.n A.t := by
    rw [Chart.factor,vert_pos]
    · simp [vert,Chart.input]
    · rw [AInf.red_teich]
      change 0 < v (g.hatTilt (root s.n A.t))
      rw [A.v_hat_root]
      exact WithTop.coe_pos.mpr (mul_pos (A.beta_pos _) (scale_pos _))
  rw [Chart.P,Axes.eval_product, Chart.product, mp_congr (fun g _ => e g),
    mp_const, v_pow (A.v_root _)]


private lemma vert_open (r : ℝ) (hr : r < width h) :
    Open h ((vIdeal p r).comap (vert p).eval) := by
  have ev : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1), r < width (h.scale t) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      mem_nhdsWithin_of_mem_nhds ((continuous_id.mul continuous_const).continuousAt
        (lt_mem_nhds (show r < 1 * width h by simpa)))] with t ht et
    rwa [width,moment_scale _ _ ht.1.le]
  obtain ⟨t,e,ht⟩ := ((ev_strict h).and ev).exists
  obtain ⟨A,hA⟩ := (Chart.stable_profile (h.scale t)).exists
  refine Open.of_frequent (a := 1) (b := 1) ⟨?_,?_⟩ e hA ?_
  · rw [pow_one,Ideal.mem_comap,map_natCast,CharP.cast_eq_zero]; exact Ideal.zero_mem _
  · rw [pow_one,Ideal.mem_comap,Axes.eval_X,Axes.X,vert_pos]
    · exact Ideal.zero_mem _
    · simp
  apply Eventually.frequently
  filter_upwards [(tendsto_width (h.scale t) A).eventually (le_mem_nhds ht)] with s hs
  refine ⟨false, Ideal.mem_comap.mpr ?_⟩
  change ↑r ≤ v _
  rwa [vert_P,WithTop.coe_le_coe]

theorem width_le_of_y_mem (a : AInf p)
    (ha : h.y a ∈ Ideal.map h.x (maximalIdeal (AInf p))) :
    ↑(width h) ≤ v (AInf.red a) := by
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := WithTop.lt_iff_exists_coe_btwn.mp hn
  let i : (basis h).Stage := ⟨_,vert_open h r (WithTop.coe_lt_coe.mp hr')⟩
  have le : Ideal.map h.x (maximalIdeal (AInf p)) ≤ RingHom.ker ((L h).π i) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap,RingHom.mem_ker,pi_x,i.zero_iff]
    exact Ideal.mem_comap.mpr (by rw [Axes.eval_x,vert_x hx]; exact Ideal.zero_mem _)
  have := le ha
  rw [RingHom.mem_ker,pi_y,i.zero_iff] at this
  have hy := Ideal.mem_comap.mp this
  rw [Axes.eval_y] at hy
  exact hr.not_ge hy

theorem mass_le_of_y_mem (hd : h.OnDegree 0) (a : AInf p)
    (ha : h.y a ∈ Ideal.map h.x (maximalIdeal (AInf p))) :
    (h.mass : WithTop ℝ) ≤ Tilt.v (AInf.red a).val := by
  rw [← width_eq h hd]
  exact width_le_of_y_mem h a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
