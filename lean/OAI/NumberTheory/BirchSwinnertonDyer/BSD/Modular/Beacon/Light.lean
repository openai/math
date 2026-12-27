module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Solution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.WeakAPI

/-!
# Cyclotomic averaging for modular arcs
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Modular.Beacon

open Filter Topology Common Sch GF Honda PowerSeries Auto UpperHalfPlane
open scoped LaurentSeries MatrixGroups

variable (σ : ℂ ≃+* ℂ)

abbrev relabel : ℂ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map σ.toRingHom

lemma relabel_coeff (s) (n) : coeff n (relabel σ s) = σ (coeff n s) := coeff_map ..

lemma relabel_laurent (s) :
    coeffMap σ (s : ℂ⟦X⟧) = (relabel σ s : ℂ⸨X⸩) := by
  ext n
  simp [PowerSeries.coeff_coe,apply_ite σ]

lemma relabel_constant (s) :
    constantCoeff (relabel σ s) = σ (constantCoeff s) := by
  rw [← coeff_zero_eq_constantCoeff,relabel_coeff]

lemma relabel_chain {f s} (hf : f ∈ swarm rats) (h : constantCoeff s = 0) :
    relabel σ (chain f s) = chain f (relabel σ s) := by
  ext n
  rw [relabel_coeff,coeff_chain h,coeff_chain (by rw [relabel_constant,h,map_zero]),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q,e⟩ := mem_swarm.mp hf i
  rw [map_mul,← map_pow,relabel_coeff,← e]
  simp

lemma rescale_laurent (c : ℂˣ) (s : ℂ⟦X⟧) :
    scale c s = (rescale (c : ℂ) s : ℂ⸨X⸩) := by
  ext n
  by_cases hn : n < 0
  · simp [scale_coeff,PowerSeries.coeff_coe,hn]
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    simp [scale_coeff,LaurentSeries.coeff_coe_powerSeries,coeff_rescale,mul_comm]

lemma rescale_constant (c : ℂ) (s) :
    constantCoeff (rescale c s) = constantCoeff s := by
  rw [← coeff_zero_eq_constantCoeff,coeff_rescale]; simp

lemma rescale_chain (c : ℂ) (f) {s} (h : constantCoeff s = 0) :
    rescale c (chain f s) = chain f (rescale c s) := by
  ext n
  rw [coeff_rescale,coeff_chain h,coeff_chain (by rw [rescale_constant,h]),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_pow,coeff_rescale,mul_left_comm]

variable {G : GS ℚ}

abbrev twist : Arc G →+ Arc G := move (relabel σ)
abbrev permute : G.pts F →+ G.pts F := move (F.gal σ).toRingHom

lemma Record.galois {P : G.pts F} {t d} [NeZero d] (h : Record d P t) :
    Record d (permute σ P) (twist σ t) :=
  h.transform _ _ fun _ s k => (relabel_laurent σ s) ▸ F.q_gal σ k

lemma center_twist (t : Arc G) :
    center (twist σ t) = move σ.toRingHom (center t) :=
  square (relabel_constant σ) _

lemma twist_still (x : G.pts ℂ) :
    twist σ (still x) = still (move σ.toRingHom x) :=
  square (fun _ => PowerSeries.map_C ..) _

namespace Wind

variable {E : EC ℚ} {W : Wind E} {P : E.pts F} {t : Arc E.toGS} {s : ℂ⟦X⟧}

lemma Script.galois (k : W.Script t s) (h : Record 1 P t) :
    W.Script (twist σ t) (relabel σ s) := by
  obtain ⟨r,hr⟩ := W.script_exists (h.galois σ) (by rw [center_twist,k.origin,map_zero])
  have e := hr.wave_unique (r := relabel σ s)
    (by rw [relabel_constant,k.constant,map_zero]) (fun i => by
      rw [twist,footprint _ k.chart.1,k.chart.2,
        relabel_chain σ (W.P.wave_rational ..) k.constant])
  exact e ▸ hr

lemma Navigates.galois (h : W.Navigates s) : W.Navigates (relabel σ s) := by
  obtain ⟨_,_,h,k⟩ := h
  exact ⟨_,_,h.galois σ,k.galois σ h⟩

lemma Navigates.rotate (h : W.Navigates s) (q : ℚ) :
    W.Navigates (rescale (qp 1 q) s) := by
  obtain ⟨P,t,h,k⟩ := h
  have h' : Record 1 (turn (GQ.upper q) P) (move (rescale (qp 1 q)) t) :=
    h.transform _ _ fun f x hx => by
      change (F.slash _ f).mer.HasQ _ _
      rw [F.mer_slash]
      exact rescale_laurent (Units.mk0 _ (qp_ne (d := 1) q)) x ▸ hx.upper q
  obtain ⟨r,hr⟩ := W.script_exists h'
    ((E.map_map_eq (RingHom.ext fun x => rescale_constant _ x) t).trans k.origin)
  have e := hr.wave_unique (r := rescale (qp 1 q) s)
    (by rw [rescale_constant,k.constant]) (fun i => by
      rw [footprint _ k.chart.1,k.chart.2,rescale_chain _ _ k.constant])
  exact ⟨_,_,h',e ▸ hr⟩

lemma Navigates.rotate_root (h : W.Navigates s) (m : ℕ) (j : ℕ) :
    W.Navigates (rescale (qp m 1 ^ j) s) := by
  convert h.rotate (j/m) using 2
  rw [qp,qp,Function.Periodic.qParam,Function.Periodic.qParam,
    ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

variable (N : ℕ) [NeZero N]

def Fixed (s : ℂ⟦X⟧) :=
  ∀ τ, cyc N τ = 1 → relabel τ s = s

lemma start (W : Wind E) (hne : ∀ x, flat x ≠ P)
    (hfix : ∀ τ, cyc N τ = 1 → permute τ P = P) :
    ∃ s, W.Navigates s ∧ Fixed N s ∧ s ≠ 0 := by
  obtain ⟨d,hd,-,t,h⟩ := recorded P
  obtain ⟨Q,hq⟩ := (h.sub (record_still d (center t))).unit_width
  obtain ⟨s,k⟩ := W.script_exists hq (by rw [map_sub,center_still,sub_self])
  refine ⟨s,⟨_,_,hq,k⟩,fun τ hτ => ?_,?_⟩
  · have e := h.galois τ
    rw [hfix τ hτ] at e
    have f := e.unique h
    have r := k.galois τ hq
    rw [map_sub,twist_still,← center_twist,f] at r
    exact r.unique k
  · rintro rfl
    have e := sub_eq_zero.mp (k.ext .zero)
    exact hne _ ((record_still ..).ext (by rwa [← e]))

variable {N}

lemma Fixed.coeff_eq (h : Fixed N s) {τ} (he : cyc N σ = cyc N τ) (n : ℕ) :
    σ (coeff n s) = τ (coeff n s) := by
  have k := relabel_coeff (τ⁻¹*σ) s n
  rw [h _ (by simp [he])] at k
  exact (τ.symm_apply_eq).mp k.symm

lemma cyc_one_iff : cyc N σ = 1 ↔ σ (qp N 1) = qp N 1 := by
  have e := cyc_unique N σ (qp_primitive N) 1
  have r : qp N 1 ^ (1 : ZMod N).val = qp N 1 := by simpa [GF.root] using (root_nat N 1)
  rw [r] at e
  exact Units.ext_iff.trans e

lemma Fixed.rotate (h : Fixed N s) (m : ℕ) [NeZero m] (hd : N ∣ m) (j : ℕ) :
    Fixed m (rescale (qp m 1 ^ j) s) := by
  intro τ hτ
  have f : cyc N τ = 1 := Units.ext (by rw [← cast_cyc N τ hd,hτ,Units.val_one,map_one]; rfl)
  ext n
  rw [relabel_coeff,coeff_rescale,map_mul,map_pow,map_pow,(cyc_one_iff τ).mp hτ,
    ← relabel_coeff,h τ f]

lemma Fixed.trace_rat (h : Fixed N s)
    (g : (ZMod N)ˣ → ℂ ≃+* ℂ) (hg : ∀ a, cyc N (g a) = a) :
    (∑ a, relabel (g a) s) ∈ swarm rats := by
  refine mem_swarm.mpr fun n => rat_of_fixed _ fun τ => ?_
  rw [map_sum,map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (cyc N τ)) _ _ fun a => by
    rw [relabel_coeff,relabel_coeff]
    exact h.coeff_eq (τ * g a) (by simp [hg]) n

/-- Twisting a nonzero cyclotomic coefficient can force nonzero trace. -/
private lemma fourier (b : ℂ) (hb : b ≠ 0) (h : ∀ τ, cyc N τ = 1 → τ b = b)
    {ι : Type} [Fintype ι] (g : ι → ℂ ≃+* ℂ) (h1 : ∃ a, cyc N (g a) = 1) :
    ∃ j : ℕ, ∑ a, g a (qp N 1 ^ j * b) ≠ 0 := by
  classical
  let z := qp N 1
  have hz := (qp_primitive N).pow_eq_one
  have inner (τ : ℂ ≃+* ℂ) :
      ∑ j ∈ Finset.range N, τ (z ^ j * b) / z ^ j =
        if cyc N τ = 1 then N * b else 0 := by
    simp_rw [map_mul,map_pow,mul_div_right_comm _ (τ b),← div_pow,← Finset.sum_mul]
    split
    · rename_i e
      rw [show τ z = z from (cyc_one_iff τ).mp e, div_self (qp_ne _), h _ e]
      simp
    · have ne : τ z / z ≠ 1 := by
        rwa [Ne, div_eq_one_iff_eq (qp_ne _), ← cyc_one_iff]
      rw [geom_sum_eq ne,div_pow,← map_pow,hz,map_one]
      simp
  by_contra! hh
  let S := Finset.univ.filter fun a => cyc N (g a) = 1
  have hp : 0 < S.card := Finset.card_pos.mpr
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.choose_spec⟩⟩
  have nz : (S.card : ℂ) * (N * b) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hp.ne') (mul_ne_zero (by exact_mod_cast NeZero.ne N) hb)
  apply nz
  rw [← nsmul_eq_mul,← Finset.sum_const]
  unfold S
  rw [Finset.sum_filter]
  simp_rw [← inner]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div,z,hh,zero_div,Finset.sum_const_zero]

lemma light (W : Wind E) (hne : ∀ x, flat x ≠ P)
    (hfix : ∀ τ, cyc N τ = 1 → permute τ P = P) :
    ∃ s, W.Navigates s ∧ s ∈ swarm rats ∧ s ≠ 0 := by
  obtain ⟨s,h,k,ns⟩ := W.start N hne hfix
  obtain ⟨n,hn⟩ : ∃ n, coeff n s ≠ 0 := by
    by_contra! hh; apply ns; ext; simp [hh]
  have nn : n ≠ 0 := by rintro rfl; simp [h.constant] at hn
  let m := N*n
  have hd : N ∣ m := dvd_mul_right ..
  let : NeZero m := ⟨mul_ne_zero (NeZero.ne _) nn⟩
  choose g hg using cyc_surjective m
  have e : cyc N (g 1) = 1 := Units.ext (by
    rw [← cast_cyc N _ hd,hg,Units.val_one,map_one]; rfl)
  obtain ⟨j,hj⟩ := fourier (N := N) _ hn
    (fun τ hτ => by rw [← relabel_coeff,k τ hτ]) g ⟨1,e⟩
  refine ⟨_,navigates_sum _ (fun a => (h.rotate_root m j).galois (g a)) _,
    (k.rotate m hd j).trace_rat g hg,?_⟩
  have hz : qp m 1 ^ n = qp N 1 := by
    rw [qp,qp,Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_nat_mul]
    congr 1
    have hu : (n : ℂ) ≠ 0 := by exact_mod_cast nn
    unfold m; push_cast
    field_simp
  intro eq
  apply_fun coeff n at eq
  simp only [map_sum,relabel_coeff,coeff_rescale,map_zero] at eq
  rw [← pow_mul,mul_comm j n,pow_mul,hz] at eq
  exact hj eq

end Wind
end BSD.Modular.Beacon

end


/-!
# From cyclotomic modular point to weak modularity
-/

@[expose] public noncomputable section

namespace BSD.Modular.Beacon

open Filter Topology Common Sch GF Honda PowerSeries Auto UpperHalfPlane
open scoped LaurentSeries MatrixGroups

open IntermediateField

private lemma related (f : F) (h : IsAlgebraic (RatFunc ℚ) f) :
    ¬ AlgebraicIndependent ℚ (fun i : Option Unit => i.elim f (fun _ => F.j⁻¹)) := by
  let K := ℚ⟮F.j⁻¹⟯
  have hle : ℚ⟮F.j⟯ ≤ K := adjoin_simple_le_iff.mpr (by
    simpa using K.inv_mem (mem_adjoin_simple_self ℚ F.j⁻¹))
  let : Algebra (RatFunc ℚ) K :=
    ((algebraMap (RatFunc ℚ) F).codRestrict K
      (fun x => hle (F.baseQ_range.mp ⟨_,rfl⟩))).toAlgebra
  have : IsScalarTower (RatFunc ℚ) K F :=
    .of_algebraMap_eq (fun _ => rfl)
  intro ha
  have hx : AlgebraicIndependent ℚ (fun _ : Unit => F.j⁻¹) :=
    ha.comp some (fun _ _ _ => Subsingleton.elim ..)
  rw [hx.option_iff_transcendental,Set.range_const] at ha
  exact ha (isAlgebraic_adjoin_iff.mp (h.tower_top K))

private lemma transfer {ι : Type} (x : ι → F) (y : ι → ℂ⟦X⟧)
    (h : ∀ i, (x i).mer.HasQ 1 (y i))
    (ha : AlgebraicIndependent ℚ y) :
    AlgebraicIndependent ℚ x := by
  let u (i : ι) : basin 1 := ⟨x i,(mem_basin ..).mpr (h i).period⟩
  have hu : AlgebraicIndependent ℚ u := by
    apply AlgebraicIndependent.of_comp (view 1).toRingHom.toRatAlgHom
    convert ha.map (f := (algebraMap ℂ⟦X⟧ ℂ⸨X⸩).toRatAlgHom)
      (IsFractionRing.injective ℂ⟦X⟧ ℂ⸨X⸩).injOn using 1
    exact funext fun i => F.qexp_eq (h i)
  exact hu.map (f := (basin 1).val.toRingHom.toRatAlgHom) (RingHom.injective _).injOn

lemma j_inv_exp : ∃ s : ℂ⟦X⟧, (F.j⁻¹).mer.HasQ 1 s ∧
    s ∈ swarm (⊥ : Subring ℂ) ∧ constantCoeff s = 0 ∧ coeff 1 s = 1 := by
  let r := (F.qexp 1 F.j)⁻¹
  have hr : Good r 1 := F.good_j.inv
  let s : ℂ⟦X⟧ := PowerSeries.mk fun n => r.coeff n
  have e : (s : ℂ⸨X⸩) = r := by
    ext n
    by_cases hn : n < 0
    · rw [hr.zero (by omega),PowerSeries.coeff_coe,_root_.ite_eq_left hn]
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
      rw [LaurentSeries.coeff_coe_powerSeries,coeff_mk]
  refine ⟨s,?_,mem_swarm.mpr (fun n => ?_),?_,?_⟩
  · rw [map_inv₀,e]; exact F.q_j.inv
  · rw [coeff_mk]; exact hr.integral _
  · rw [← coeff_zero_eq_constantCoeff,coeff_mk]; exact hr.zero (by decide)
  · rw [coeff_mk]; exact hr.coeff

lemma guarded (f : F) (s : ℂ⟦X⟧) (h : f.mer.HasQ 1 s) (hr : s ∈ swarm rats) :
    Guarded s := by
  obtain ⟨x,hx,hi,h0,h1⟩ := j_inv_exp
  have hg : Guarded x := .of_forall fun _ => swarm_mono bot_le hi
  refine guarded_of_pair hg hr (series_transcendental (by rintro rfl; simp at h1) h0)
    (fun ha => related f ((F.algebraic_iff_coeff h).mpr ?_) (transfer _ _ ?_ ha))
  · intro n
    rw [PowerSeries.coeff_coe]
    split
    · exact isAlgebraic_zero
    · obtain ⟨q,e⟩ := mem_swarm.mp hr n.natAbs
      rw [← e]
      exact isAlgebraic_algebraMap q
  · rintro (_|_)
    · exact h
    · exact hx

namespace Wind

variable {E : EC ℚ} {W : Wind E} {P : E.pts F} {t : Arc E.toGS} {s : ℂ⟦X⟧}

lemma whole (h : Record 1 P t) (k : W.Script t s) (hr : s ∈ swarm rats) :
    ∀ᶠ p in cofinite, W.P.Whole W.v p s := by
  refine eventually_all.mpr fun i => guarded (W.P.c.coord (W.P.w i) P) _ ?_
    (chain_swarm k.constant (W.P.wave_rational ..) hr)
  rw [← k.chart.2]
  exact (h.chart _ k.chart.1).2 _

lemma conclude
    (hc : ∀ᶠ p in cofinite, ∀ a, MatchFactor E p a → W.P.Criterion W.v p a)
    (hs : W.Navigates s) (hr : s ∈ swarm rats) (hne : s ≠ 0) :
    Weak E := by
  obtain ⟨P,t,h,k⟩ := hs
  obtain ⟨n,hn,hl,-⟩ := recorded P
  let b (j : ℕ) := coeff j s * j
  have hf := W.form_cusp hl
  have hq := W.form_series h k
  refine weak_of_form (NeZero.pos n) (u := b) hf hq ?_ ?_
  · by_contra! he
    apply hne
    ext j
    rw [map_zero]
    by_cases hj : j = 0
    · simp [hj,k.constant]
    · exact (mul_eq_zero.mp (he j)).resolve_right (Nat.cast_ne_zero.mpr hj)
  · have hp : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
      (Function.Injective.tendsto_cofinite Subtype.val_injective).eventually
        (eventually_cofinite.mpr (by simpa only [not_lt] using! Set.finite_Iic n))
    filter_upwards [hc, whole h k hr,hp] with p cp hw lt a ea i
    have pass : Pass p a s := by
      obtain ⟨H,ha,h0,rfl,-⟩ := k
      exact (cp a ea H ha h0).mp hw
    let d (j) := b (p.val*j) - a * b j +
      if p.val ∣ j then p.val * b (j/p.val) else 0
    have e := precise (a := b) (d := d) (Nat.not_dvd_of_pos_of_lt (NeZero.pos n) lt)
      hf hq a (fun j => by unfold d; split <;> ring)
      (pass.upgrade (b := b) (fun _ => rfl)) i
    unfold d at e
    linear_combination e

end Wind

theorem from_beacon (E : EC ℚ) (N : ℕ) [NeZero N] (P : E.pts F)
    (hnc : ∀ x, flat x ≠ P)
    (hfix : ∀ σ, cyc N σ = 1 → permute σ P = P) :
    Weak E := by
  obtain ⟨c,v,hv,h⟩ := solution E
  let W : Wind E := ⟨c,v,hv.nonzero⟩
  obtain ⟨s,hs,hr,hne⟩ := W.light hnc hfix
  exact Wind.conclude (W := W) h hs hr hne

end BSD.Modular.Beacon

end
end OAI.NumberTheory.BirchSwinnertonDyer
