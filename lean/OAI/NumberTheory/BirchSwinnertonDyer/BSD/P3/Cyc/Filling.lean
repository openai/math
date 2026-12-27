module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Rounding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc

open Common Common.Hodge P2 Topology Filter
noncomputable section
variable {p : Nat.Primes}

private lemma via_integer (K : Level) {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1)
    (h : ∀ g : Gp p, K.res ((ratPlace p).loc g) = 1 → g x = x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ z : Qbar, z ∈ K.toIntermediateField ∧ IsIntegral ℤ z ∧
      dist x ((ratPlace p).prolong z) < ε := by
  let v := ratPlace p
  let i := K.toIntermediateField.val
  let w : FPlace K := v.over i
  let : NormedAlgebra ℚ_[p] w.Completion := w.completionAlg (v.below_over i)
  have hw := w.isCompletionTower (v.below_over i)
  have : FiniteDimensional ℚ_[p] w.Completion := hw.finiteDimensional
  obtain ⟨j,hj⟩ : ∃ j : w.Completion →ₐ[ℚ_[p]] PadicAlgCl p,
      ∀ z : K, j (algebraMap K _ z) = v.prolong z :=
    hw.exists_embedding_of_over i rfl
  have hm : x ∈ j.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup j.fieldRange]
    intro g
    apply h
    ext z
    rw [K.coe_res]
    apply v.prolong.injective
    exact ((Place.finite v).loc_apply g.val z).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property _ ⟨_,hj z⟩)
  obtain ⟨y,rfl⟩ : ∃ y, j y = x := hm
  rw [norm_algHom] at hx
  obtain ⟨z,hz⟩ := Metric.denseRange_iff.mp w.denseRange_intMap ⟨y,hx⟩ _ he
  refine ⟨_,z.val.property,z.property.map i,?_⟩
  rw [← hj,dist_eq_norm,← map_sub,norm_algHom, ← dist_eq_norm]
  exact hz

private lemma near_identity {U : Set (Gp p)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ K : Level in atTop, ∀ n g,
      (K.cycloTower p n).res ((ratPlace p).loc g) = 1 → g ∈ U ∧ Cong n g := by
  let f := (ratPlace p).loc
  let S (K : Level) := {g : Gp p | K.res (f g) ≠ 1}
  have hs : Monotone S := fun _ _ h _ hg e => hg ((Level.le_iff_ker.mp h) e)
  have ho (K : Level) : IsOpen (S K) :=
    isOpen_ne_fun (K.continuous_res.comp (map_continuous f)) continuous_const
  have hc : (interior U)ᶜ ⊆ ⋃ K, S K := by
    intro g hg
    by_contra hn
    simp only [S, Set.mem_iUnion, _root_.Set.mem_ofPred, not_exists, not_not] at hn
    have e : g = 1 := by
      apply (ratPlace p).loc_injective
      rw [map_one]
      ext z
      obtain ⟨K,hz⟩ := Level.exists_mem z
      exact (K.coe_res (f g) ⟨z,hz⟩).symm.trans (by rw [hn]; rfl)
    subst g
    exact hg (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨K,hK⟩ := isOpen_interior.isClosed_compl.isCompact.elim_directed_cover S ho hc hs.directed_le
  filter_upwards [eventually_ge_atTop K] with L h n g he
  obtain ⟨h₁,h₂⟩ := (Level.res_cycloTower_eq_one ..).mp he
  refine ⟨interior_subset (by_contra fun ne => hs h (hK ne) h₁),?_⟩
  rw [cycMod_loc] at h₂
  rw [Cong,cyc_toZModPow]
  exact congrArg Units.val h₂

private lemma gain (x y : CpInt p) (h : ↑(1/2:ℝ) ≤ Cp.v (x.val - y.val)) :
    dist (x.val^(p:ℕ)) (y.val^(p:ℕ)) ≤ (p.val : ℝ)⁻¹ := by
  rw [dist_eq_norm, ← Padic.norm_p, ← norm_algebraMap' (Cp p) (p.val : ℚ_[p]),map_natCast,
    ← valp_le_valp_iff p,valp_p]
  change 1 ≤ Cp.v (x ^ (p:ℕ) - y ^ (p:ℕ)).val
  obtain ⟨r,e⟩ := exists_add_pow_prime_eq p.2 (x-y) y
  rw [sub_add_cancel,mul_assoc,mul_assoc] at e
  rw [e,add_right_comm,add_sub_cancel_right]
  apply le_trans _ (Cp.v.map_add _ _)
  refine le_min ?_ ?_
  · change 1 ≤ Cp.v ((x.val - y.val)^(p:ℕ))
    rw [Cp.v.map_pow]
    refine le_trans ?_ (nsmul_le_nsmul_right h p)
    rw [← WithTop.coe_nsmul,← WithTop.coe_one,WithTop.coe_le_coe,nsmul_eq_mul]
    have : (2:ℝ) ≤ p.val := by exact_mod_cast p.2.two_le
    linarith
  · change 1 ≤ valp p ((p.val:Cp p) * _)
    rw [AddValuation.map_mul,valp_p]
    exact le_add_of_nonneg_right ((valp_nonneg p).mpr ((x-y)*(y*r)).property)

private lemma neg_slice (n : ℕ) (t : TiltInt p) :
    TiltInt.sharp ((TiltInt.phi ^ (1-(n:ℤ))) t) = (slice n t)^(p:ℕ) := by
  have e (x : TiltInt p) (m : ℕ) : x^((p:ℕ)^m) = (TiltInt.phi ^ m) x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,ih,pow_succ', RingAut.mul_apply,TiltInt.phi_apply]
  rw [sub_eq_add_neg,zpow_add,zpow_one,RingAut.mul_apply,TiltInt.phi_apply,map_pow,
    ← slice_pow _ n,e, ← RingAut.mul_apply, ← zpow_natCast, ← zpow_add,
    add_neg_cancel,zpow_zero,RingAut.one_apply]

/-- Input for `ViaLevel`. -/
public lemma Chart.approx_integer (A : Chart p) :
    ∀ᶠ K : Level in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ z : Qbar, z ∈ (K.cycloTower p N).toIntermediateField ∧ IsIntegral ℤ z ∧
        dist (TiltInt.sharp ((TiltInt.phi ^ (1-(N:ℤ))) A.t)).val
          (algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong z)) ≤ (p.val : ℝ)⁻¹ := by
  obtain ⟨U,hu,h⟩ := approx A.sep
  filter_upwards [near_identity hu] with K hK
  filter_upwards [h] with N hN
  obtain ⟨y,hy,hv,hfix⟩ := hN
  let i := algebraMap (PadicAlgCl p) (Cp p)
  obtain ⟨z,hz,hzi,hzy⟩ := via_integer (K.cycloTower p N) (x := y^(p:ℕ))
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
    (fun g hg => by rw [map_pow,hfix g (.inl (hK N g hg).1) (hK N g hg).2])
    (inv_pos.mpr (zero_lt_one.trans (p_gt p)))
  refine ⟨z,hz,hzi,?_⟩
  refine (IsUltrametricDist.dist_triangle_max _ (i (y^(p:ℕ))) _).trans (max_le ?_ ?_)
  · rw [map_pow,neg_slice]
    exact gain (slice N A.t) ⟨i y,(norm_algebraMap' _ _).trans_le hy⟩ hv
  rw [dist_eq_norm, ← map_sub,norm_algebraMap',← dist_eq_norm]
  exact hzy.le

namespace Chart
open WeilGroup MeasureTheory

variable {h : EdgeProfile p} {d : ℤ} (A : Chart p)

private def grid (h : EdgeProfile p) (K : Level) : Grid h where
  κ := K.G
  key g := K.res ((ratPlace p).loc (gal g))
  loc := fun _ => (isOpen_discrete _).preimage
    (K.continuous_res.comp ((map_continuous (ratPlace p).loc).comp (map_continuous gal)))

private lemma reads (hd : h.OnDegree d) :
    ∃ K : Level, ∀ᶠ n in atTop, ∀ x ∈ h.support, ∀ y ∈ h.support,
      (grid h (K.cycloTower p (n+1))).key x = (grid h (K.cycloTower p (n+1))).key y →
        cutoff p d n ≤ A.contact (cutoff p d n) x y := by
  obtain ⟨U,hu,hm⟩ := exists_motion A.sep
  obtain ⟨K,hK⟩ := (near_identity hu).exists
  refine ⟨K,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hm] with n hn x hx y hy e
  obtain ⟨h₁,h₂⟩ := hK (n+1) ((gal y)⁻¹ * gal x) (by
    rw [map_mul,map_mul,map_inv,map_inv,inv_mul_eq_one]; exact e.symm)
  rw [le_contact,and_iff_right le_rfl,cutoff, ← hd x hx,
    v_hat_sub_ge ((hd y hy).trans (hd x hx).symm),
    ← v_smul (gal y)⁻¹,smul_sub,inv_smul_smul, ← mul_smul]
  apply le_trans _ (hn _ h₁ h₂)
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.2.two_le
  rw [WithTop.coe_le_coe,pow_succ]
  gcongr
  exact div_le_self (by positivity) (by linarith)

/-- Residual product after specialization to the X-axis at label x. -/
@[expose] public def specialized (s : Sample p) (x : WeilGroup p) : TiltInt p :=
  mp s.labels (fun y => x.hatTilt (root s.n A.t) - y.hatTilt (root s.n A.t))

private lemma emp_bound (s : Sample p) (x : WeilGroup p) (c : ℝ) :
    ↑(A.emp s (A.contact c x) / A.wt) ≤ v (A.specialized s x) := by
  obtain ⟨n,l⟩ := s
  simp only [emp,specialized,beta]
  induction l using Multiset.induction with
  | empty => simp
  | cons y l ih =>
      rw [ms_cons,mp_cons,mul_add,add_div,WithTop.coe_add,v.map_mul]
      refine add_le_add ?_ ih
      rw [hat_root,hat_root,← map_sub,mul_assoc,mul_div_cancel_left₀ _ A.pos.ne',
        mul_comm,scale,root,v_phi_ge]
      exact A.contact_le_v

private lemma lower_constant (hd : h.OnDegree d) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x ∈ h.support, h x = a) (st : A.Stable h) :
    ∃ C : ℝ, ∀ x ∈ h.support, ∀ n : ℕ,
      a * (n-C) * A.wt ≤ moment h (A.contact (cutoff p d n) x) := by
  obtain ⟨C,hC⟩ := A.piece_lower h.clopen hd
    (fun g hg x => by simp [h.mem_support,st g hg x])
  refine ⟨C, fun x hx n => ?_⟩
  have hp : 0 < scale p d := scale_pos d
  rw [show a * (n-C) * A.wt = a / scale p d * ((n-C) * (A.wt * scale p d)) by field_simp]
  apply (mul_le_mul_of_nonneg_left (hC x hx n) (div_nonneg ha hp.le)).trans
  rw [← integral_const_mul, ← integral_indicator h.compact.measurableSet,moment]
  apply le_of_eq
  congr; ext y
  by_cases hy : y ∈ h.support
  · rw [Set.indicator_of_mem hy,rho,hd y hy,hu y hy]
  · rw [Set.indicator_of_notMem hy,rho,h.notMem_support.mp hy,zero_div,zero_mul]

private lemma scale_error (h : EdgeProfile p) (m : ℕ → ℕ) (K : Level) :
    Tendsto (fun j => Fintype.card (grid h (K.cycloTower p (m j))).idx *
      A.beta (m j + j)) atTop (𝓝 0) := by
  have ht := (A.tendsto_beta.comp tendsto_natCast_atTop_atTop).const_mul (Nat.card K.G : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero (fun j => mul_nonneg (by positivity) (A.beta_pos _).le) ?_ ht
  intro j
  let L := K.cycloTower p (m j)
  have hc : (Fintype.card (grid h L).idx : ℝ) ≤ (Nat.card K.G : ℝ) * (p.val:ℝ)^(m j) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast le_trans (Nat.card_le_card_of_injective _ Subtype.val_injective)
      (K.card_cycloTower p (m j))
  refine (mul_le_mul_of_nonneg_right hc (A.beta_pos _).le).trans (le_of_eq ?_)
  dsimp [beta,scale]
  have hp := zero_lt_one.trans (p_gt p)
  rw [zpow_neg,zpow_add₀ hp.ne',zpow_natCast,zpow_neg]
  have hn := zpow_pos hp (j:ℤ)
  field_simp

/-- At mesh m+1+j we can sample with specialization shift at least
a(m-C) uniformly on all labels in support. -/
public lemma fill_special (hd : h.OnDegree d) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x ∈ h.support, h x = a) (st : A.Stable h)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ s : ℕ → Sample p, Tendsto s atTop (A.sampling h) ∧
      (∀ j, (s j).n = m j + 1 + (j:ℤ)) ∧
      ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ h.support,
        ↑(a * (m j - C)) ≤ v (A.specialized (s j) x) := by
  obtain ⟨K,hK⟩ := A.reads hd
  let G (j : ℕ) := grid h (K.cycloTower p (m j+1))
  let s (j : ℕ) := (G j).fill A (↑(m j+1) + (j:ℤ))
  obtain ⟨C,hC⟩ := A.lower_constant hd ha hu st
  refine ⟨s, ?_, fun j => by simp [s], C, ?_⟩
  · apply A.sample
    · refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℤ))
      intro j
      simp [s]
      positivity
    · exact Eventually.of_forall (fun j => (G j).fill_on _ _)
    intro f hf
    obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn hf.1.continuous.continuousOn
    have ht := (A.scale_error h (fun j => m j+1) K).mul_const M
    rw [zero_mul] at ht
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hm.eventually hK,
      ((cutoff_large (p := p) d).comp hm).eventually (eventually_read h.compact hf),
      ht.eventually (gt_mem_nhds hε)] with j hj hr he
    rw [Real.dist_eq]
    exact ((G j).fill_error A _ (fun x hx y hy e => hr x hx y hy (hj x hx y hy e)) hM).trans_lt he
  filter_upwards [hm.eventually hK] with j hj x hx
  refine le_trans ?_ (A.emp_bound (s j) x (cutoff p d (m j)))
  rw [WithTop.coe_le_coe,le_div_iff₀ A.pos]
  refine (hC x hx _).trans ((G j).fill_ge A _ ?_ (fun _ _ => A.contact_nonneg (cutoff_pos _ _).le))
  intro y hy z hz e
  rw [A.contact_comm,A.contact_eq (hj y hy z hz e),A.contact_comm]

private lemma decay (p : Nat.Primes) (D M C : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hC : 0 < C) :
    Tendsto (fun j : ℕ => C * Real.exp (-((p.val:ℝ)^j) / (C * (1 + (D*j+M)))) * (D*j+M))
      atTop (𝓝 0) := by
  have hp := zero_lt_one.trans (p_gt p)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (p_gt p)).const_mul
    (C^2 * (1 + (D+M))^2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (by intros; positivity)) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  let P := (p.val:ℝ)^j
  let w := D*j+M
  have hP : 0 < P := pow_pos hp _
  have hw : 0 ≤ w := by unfold w; positivity
  let z := P / (C * (1 + w))
  have hz : Real.exp (-z) ≤ z⁻¹ := by
    rw [Real.exp_neg, ← one_div, ← one_div z]
    exact one_div_le_one_div_of_le (by unfold z; positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp z))
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hb : 1 + w ≤ (1 + (D+M)) * j := by unfold w; nlinarith
  rw [neg_div]
  calc
    C * Real.exp (-z) * w
      ≤ C * z⁻¹ * (1 + w) := by gcongr; linarith
    _ ≤ C * (C * ((1 + (D+M))*j) / P) * ((1 + (D+M))*j) := by unfold z; rw [inv_div]; gcongr
    _ = _ := by unfold P; ring

/-- Balancing sample depth and guard cost. `w N` is the extended
window needed to split contacts all the way to level N. If its
slope b is below the profile height times the minimum duration
factor r, can both pay it and still have linear slack for
adjugate decay (index j). -/
public theorem balance (hd : h.OnDegree d) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x ∈ h.support, h x = a) (st : A.Stable h)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hlt : b < a * r)
    (w : ℕ → NNReal) {M : ℝ} (hw : ∀ N, w N = (b * N + M : ℝ)) :
    ∃ (s : ℕ → Sample p) (N : ℕ → ℕ),
      Tendsto s atTop (A.sampling h) ∧ Tendsto N atTop atTop ∧
      (∀ j : ℕ, (j:ℤ) + (1 - N j) = -(s j).n) ∧
      (∀ᶠ j in atTop, ∀ x ∈ h.support,
        ↑((w (N j):ℝ) / r) ≤ v (A.specialized (s j) x)) ∧
      (∀ C : ℝ, 0 < C → Tendsto
        (fun j => C * Real.exp (-((p.val:ℝ)^j) / (C * (1 + w (N j)))) * w (N j))
        atTop (𝓝 0)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*b / (a*r-b))
  have hp : 1 ≤ L := Nat.succ_le_of_lt (by
    exact_mod_cast (div_nonneg (by positivity) (sub_pos.mpr hlt).le).trans_lt hL)
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hL
  have hm : Tendsto (L * ·) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hp) tendsto_id
  obtain ⟨s,hs,hn,F,hF⟩ := A.fill_special hd ha hu st hm
  let N (j : ℕ) := (L+2)*j+2
  have he (j) : w (N j) = (b*(L+2)*j + (M+2*b) : ℝ) := by
    rw [hw]; unfold N; push_cast; ring
  refine ⟨s,N,hs,tendsto_atTop_mono (fun j => by unfold N; rw [add_mul]; omega) hm,
    fun j => by rw [hn]; unfold N; push_cast; ring, ?_, ?_⟩
  · have ht := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hL)
    filter_upwards [hF, ht.eventually (eventually_ge_atTop (M+2*b+a*r*F))] with j hj ht x hx
    apply le_trans _ (hj x hx)
    rw [WithTop.coe_le_coe,div_le_iff₀ hr,he]
    push_cast
    linarith
  · intro C hC
    simp_rw [he]
    have h0 := (w 0).property
    change 0 ≤ (w 0:ℝ) at h0
    rw [hw] at h0
    apply decay _ _ _ _ (by positivity) (by push_cast at h0; linarith) hC

end Chart
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
