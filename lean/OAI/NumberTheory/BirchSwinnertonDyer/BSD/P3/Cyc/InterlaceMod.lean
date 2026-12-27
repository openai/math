module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Flotilla

/-!
# Interlacing in characteristic p
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open WeilGroup Common.Hodge
open Filter Topology MeasureTheory

variable {p : Nat.Primes}
variable {h k u : EdgeProfile p}
variable {ι : Type*} {l : Filter ι} {P Q : ι → Flotilla p}

public section
/-- Strict on support. -/
@[expose] def Strict (h k : EdgeProfile p) : Prop := ∀ x ∈ h.support, h x < k x

namespace Strict

lemma le (he : Strict h k) : h ≤ k := fun x => by
  by_cases hx : x ∈ h.support
  · exact (he x hx).le
  · simp [h.notMem_support.mp hx]

lemma right (he : Strict h k) (e : k ≤ u) : Strict h u :=
  fun x hx => (he x hx).trans_le (e x)

lemma left (he : Strict h k) (e : u ≤ h) : Strict u k :=
  fun x hx => (e x).trans_lt (he x (EdgeProfile.support_mono e hx))

lemma to_scale {a : ℝ} (ha : 1 < a) : Strict h (h.scale a) := by
  intro x hx
  rw [h.scale_apply (zero_le_one.trans ha.le)]
  exact lt_mul_of_one_lt_left (h.mem_support.mp hx) ha

lemma of_scale {a b : ℝ} (ha : 0 < a) (hab : a < b) : Strict (h.scale a) (h.scale b) := by
  intro x hx
  rw [h.scale_apply ha.le, h.scale_apply (ha.trans hab).le]
  rw [h.support_scale ha] at hx
  exact mul_lt_mul_of_pos_right hab (h.mem_support.mp hx)

lemma enlarge (he : Strict h k) : ∃ t > 1, Strict (h.scale t) k := by
  have ho : IsOpen {z : WeilGroup p × ℝ | z.2 * h z.1 < k z.1} :=
    isOpen_lt (continuous_snd.mul (h.continuous.comp continuous_fst)) (k.continuous.comp continuous_fst)
  obtain ⟨_,_,_,hv,hs,h1,H⟩ := generalized_tube_lemma h.compact (isCompact_singleton (x := 1)) ho
    (by rintro ⟨x,t⟩ ⟨hx,rfl : t = 1⟩; simpa using he x hx)
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (h1 rfl))))).exists
  refine ⟨t,ht,fun x hx => ?_⟩
  have ht' := zero_lt_one.trans ht
  rw [h.scale_apply ht'.le]
  rw [h.support_scale ht'] at hx
  exact H (a := (x,t)) ⟨hs hx,hm⟩

lemma blocks (he : Strict h k) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Strict (h.scale (m:ℝ)⁻¹) (k.scale ((m+a:ℕ):ℝ)⁻¹) := by
  obtain ⟨t,ht,H⟩ := he.enlarge
  obtain ⟨m,hm⟩ := exists_nat_gt ((a:ℝ)/(t-1))
  have ht1 : 0 < t - 1 := by linarith
  have hm0 : 0 < (m:ℝ) := (by positivity : 0 ≤ (a:ℝ)/(t-1)).trans_lt hm
  have hm1 : 0 < m := by exact_mod_cast hm0
  refine ⟨m,hm1,fun x hx => ?_⟩
  rw [h.support_scale (by positivity)] at hx
  have ht0 := zero_lt_one.trans ht
  have hh := H x (by rwa [h.support_scale ht0])
  rw [h.scale_apply ht0.le] at hh
  rw [h.scale_apply (by positivity), k.scale_apply (by positivity), Nat.cast_add,
    inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hm0 (by positivity)]
  have hc := (div_lt_iff₀ ht1).mp hm
  calc
    _ ≤ h x * (m*t) := mul_le_mul_of_nonneg_left (by linarith) (h.nonneg _)
    _ = (t*h x)*m := by ring
    _ < _ := mul_lt_mul_of_pos_right hh hm0

lemma lt_of_mem (he : Strict h k) {x} (hx : x ∈ k.support) : h x < k x := by
  by_cases hp : x ∈ h.support
  · exact he x hp
  rw [h.notMem_support.mp hp]
  exact k.mem_support.mp hx

end Strict
end

private lemma rho_mono (he : Strict h k) (x) : rho h x ≤ rho k x :=
  div_le_div_of_nonneg_right (he.le x) (scale_pos _).le

private lemma cont_rho (h : EdgeProfile p) : Continuous (rho h) :=
  (h.loc.div (loc_deg.comp (scale p))).continuous

namespace Chart
variable {A B : Chart p}

private lemma gap_deg (hh : A.Stable k) (he : Strict h k) (M : ℝ)
    (d : ℤ) (hd : d ∈ k.degrees) :
    ∀ᶠ c in atTop, ∀ x ∈ k.support, x.deg = d →
      M < moment k (A.contact c x) - moment h (A.contact c x) := by
  let S := k.support ∩ {x | x.deg = d}
  have hs : IsClopen S := k.clopen.inter (loc_deg.isClopen_fiber d)
  have hc : IsCompact S := k.compact.inter_right (loc_deg.isClopen_fiber d).isClosed
  have hne : S.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := k.mem_degrees.mp hd
    exact ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hne
    ((cont_rho k).sub (cont_rho h)).continuousOn
  let δ := rho k z - rho h z
  have hδ : 0 < δ := sub_pos.mpr (div_lt_div_of_pos_right (he.lt_of_mem hz.1) (scale_pos _))
  obtain ⟨b,hb⟩ := A.piece_lower hs (fun _ h => h.2) (fun g hg x => by
    simp only [S, Set.mem_inter_iff, _root_.Set.mem_ofPred_eq, hh.support _ hg, A.stable_deg _ hg])
  let w := A.wt * scale p d
  obtain ⟨n,hn⟩ := exists_nat_gt (M/δ/w + b)
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (mul_pos A.pos (scale_pos d)), div_lt_iff₀ hδ] at hn
  filter_upwards [eventually_ge_atTop (cutoff p d n)] with c hcap x hx hxd
  refine (hn.trans_le (mul_le_mul_of_nonneg_right (hb x ⟨hx,hxd⟩ n) hδ.le)).trans_le ?_
  have hi (l) := integrable_rho_mul l (A.loc_contact c x)
  have hp := (cutoff_pos (p := p) d n).le
  rw [mul_comm _ δ, ← integral_const_mul, moment, moment, ← integral_sub (hi k) (hi h)]
  have hi' := (hi k).sub (hi h)
  refine le_trans ?_ (setIntegral_le_integral (s := S) hi' (Eventually.of_forall fun y =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (rho_mono he y) (A.contact_nonneg (hp.trans hcap)))))
  refine setIntegral_mono_on ((A.integr_contact hc _ _).const_mul _) hi'.integrableOn
    hc.measurableSet (fun y hy => ?_)
  simp only [← sub_mul]
  exact mul_le_mul (hmin hy) (A.contact_mono hcap) (A.contact_nonneg hp)
    (sub_nonneg.mpr (rho_mono he y))

private lemma gap (ht : Teems l P h) (hu : Teems l Q k)
    (hh : A.Stable k) (he : Strict h k) (M : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in l, ∀ x ∈ k.support,
      M ≤ (Q i).score (A.contact c x) - (P i).score (A.contact c x) := by
  obtain ⟨c,hc,hg⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_all_finset k.degrees).mpr (gap_deg hh he M))).exists
  let F := A.contact c '' k.support
  have hf : F.Finite := image_finite k.compact (A.loc_rows c)
  have hevent : ∀ᶠ i in l, ∀ f ∈ F,
      M ≤ (Q i).score f - (P i).score f := by
    apply (eventually_all_finite hf).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ((hu.test (A.loc_contact c x)).sub (ht.test (A.loc_contact c x))).eventually
      (le_mem_nhds (hg _ (k.mem_degrees.mpr ⟨x,hx,rfl⟩) _ hx rfl))
  exact ⟨c,hc,hevent.mono fun _ hz x hx => hz _ ⟨x,hx,rfl⟩⟩

end Chart

universe v
section Compare

/- Elementary replacement for the partial fractions argument. -/
variable {α : Type*} {R : Type v} [CommRing R]

private lemma compare (c : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ c x y)
    (hu : ∀ x y z, c z y ≤ c x y → c z y ≤ c z x)
    (f : α → R) (φ : TiltInt p →+* R)
    (diff : ∀ x y, ∃ z, ↑(c x y) ≤ v z ∧ f y = f x + φ z)
    (M : ℝ) (cut : ∀ z, ↑M ≤ v z → φ z = 0)
    (s t : Multiset α) (r : ℝ) (a : TiltInt p) (ha : ↑r ≤ v a)
    (gap : ∀ x ∈ s, M + ms s (c x) ≤ r + ms t (c x)) :
    mp s f ∣ φ a * mp t f := by
  classical
  induction t using Multiset.induction_on generalizing s r a with
  | empty =>
      by_cases h : s = 0
      · simp [h]
      obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
      have hmr : M ≤ r := by
        simpa using (le_add_of_nonneg_right (ms_nonneg (fun i _ => hn x i))).trans (gap x hx)
      rw [cut a ((WithTop.coe_le_coe.mpr hmr).trans ha)]
      simp
  | @cons y t ih =>
      by_cases h : s = 0
      · simp [h]
      obtain ⟨x,hx,hmax⟩ := s.toFinset.exists_max_image (fun x => c x y) (by simpa)
      simp only [Multiset.mem_toFinset] at hx hmax
      obtain ⟨z,hz,hf⟩ := diff x y
      rw [mp_cons, hf, add_mul, mul_add]
      apply dvd_add
      · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hx
        rw [mp_cons, mul_left_comm]
        apply mul_dvd_mul_left
        refine ih _ r a ha (fun w hw => ?_)
        have hw' : w ∈ x ::ₘ s := Multiset.mem_cons.mpr (.inr hw)
        have h₁ := gap w hw'
        rw [ms_cons,ms_cons] at h₁
        linarith [hu x y w (hmax w hw')]
      · rw [← mul_assoc, ← map_mul]
        refine ih _ _ _ (le_v_mul ha hz) (fun w hw => ?_)
        have h₁ := gap w hw
        rw [ms_cons] at h₁
        linarith [hmax w hw]

end Compare

namespace Chart
variable {A B : Chart p} {R : Type v} [CommRing R]

private lemma mesh_dvd (D : Axes p R) (hp : (p:R) = 0) (b : ℕ)
    (hx : D.x (AInf.z p) ^ b = 0) {c : ℝ} (hc : 0 ≤ c)
    (s t : Sample p) (hm : s.n = t.n)
    (g : ∀ x ∈ s.labels, b * A.wt ≤ A.emp t (A.contact c x) - A.emp s (A.contact c x)) :
    A.product D false s ∣ A.product D false t := by
  obtain ⟨n,s⟩ := s
  obtain ⟨m,t⟩ := t
  obtain rfl : n = m := hm
  let φ := modp D.x hp
  let r (x y) := A.contact c x y * scale p n
  rw [← one_mul (A.product _ _ ⟨_,t⟩), ← map_one φ]
  refine compare r (fun _ _ => mul_nonneg (A.contact_nonneg hc) (scale_pos _).le)
    ?_ _ _ ?_ b ?_ _ _ 0 _ (by simp) ?_
  · intro x y z
    simp only [r, mul_le_mul_iff_left₀ (scale_pos _)]
    intro h
    exact A.contact_trans le_rfl (h.trans_eq (A.contact_comm ..))
  · intro x y
    refine ⟨root n (x.hatTilt A.t - y.hatTilt A.t),
      (v_phi_ge _ _ _).mpr A.contact_le_v, ?_⟩
    dsimp [φ]
    rw [A.factor_eq _ _ hp, A.factor_eq _ _ hp, map_sub (root n), map_sub,
      hat_root, hat_root]
    ring
  · intro z hz
    have hd : pFlat p ^ b ∣ z := v_le_iff_dvd.mp (by simpa using hz)
    simpa [φ,modp_pFlat,hx] using map_dvd φ hd
  · intro x hx
    have hg := g x hx
    simp only [emp,beta] at hg
    simp only [r,ms_mul_const,zero_add]
    apply (mul_le_mul_iff_right₀ A.pos).mp
    linarith

section Refine
variable (D : Axes p R) (hp : (p:R) = 0)
    (hx : IsNilpotent (D.x (AInf.z p))) (hy : IsNilpotent (D.y (AInf.z p)))
include hp hx hy

private lemma row (a : Atom p) (ha : a.chart ≤ A) {m : ℤ} (hm : a.n ≤ m)
    {s : Set (WeilGroup p)} (hs : a.In s) :
    ∃ M : Multiset (WeilGroup p), (∀ g ∈ M, g ∈ s) ∧
      Associated (a.factor D) (A.product D false ⟨m,M⟩) ∧
      ∀ f, A.GoodTest f → A.emp ⟨m,M⟩ f = a.score f := by
  let U := a.chart.reps A
  let t : Sample p := ⟨a.n,Finset.univ.val.map (fun i => a.g * U.elt i)⟩
  obtain ⟨⟨n,M⟩,rfl : n = _,sub,prod,emp⟩ := A.raise D false hp t hm
  refine ⟨M,fun g hg => ?_,?_,fun f hf => ?_⟩
  · obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp (sub hg)
    exact hs _ (U.mem i)
  · rw [prod,product]
    dsimp only [t]
    rw [mp_map, mp_val]
    exact factor_refine D a.sh hp hx hy ha U false _ _
  · rw [emp,Atom.score]
    simp only [Chart.emp,t,ms_map,ms_val, ← a.chart.avg_trace U hf, Atom.wt,
      beta, wt_split ha U]
    ring

private lemma rows (F : Flotilla p) (ha : ∀ a ∈ F, a.chart ≤ A)
    {s : Set (WeilGroup p)} (hs : F.In s) :
    ∀ᶠ m in atTop, ∃ M : Multiset (WeilGroup p), (∀ g ∈ M, g ∈ s) ∧
      Associated (F.product D) (A.product D false ⟨m,M⟩) ∧
      ∀ f, A.GoodTest f → A.emp ⟨m,M⟩ f = F.score f := by
  induction F using Multiset.induction_on with
  | empty => exact .of_forall fun _ => ⟨0, by simp [product,emp,Flotilla.product,Flotilla.score]⟩
  | @cons a F ih =>
    simp only [Flotilla.In,Multiset.mem_cons,forall_eq_or_imp] at ha hs
    filter_upwards [ih ha.2 hs.2,eventually_ge_atTop a.n] with m hm hn
    obtain ⟨M,hM,assocM,empM⟩ := row D hp hx hy a ha.1 hn hs.1
    obtain ⟨N,hN,assocN,empN⟩ := hm
    refine ⟨M+N,fun g hg => (Multiset.mem_add.mp hg).elim (hM g) (hN g),?_,fun f hf => ?_⟩
    · rw [Flotilla.product,mp_cons,product]
      dsimp only
      rw [mp_add]
      exact assocM.mul_mul assocN
    · rw [Flotilla.score,ms_cons]
      simp only [emp,ms_add,mul_add]
      exact congrArg₂ _ (empM _ hf) (empN _ hf)

end Refine
end Chart

public lemma Teems.interlace_modp (ht : Teems l P h) (hu : Teems l Q k)
    (he : Strict h k) (onQ : ∀ᶠ i in l, (P i).In k.support) (b : ℕ) :
    ∀ᶠ i in l, ∀ (R : Type v) [CommRing R] (D : Axes p R),
      (p:R) = 0 → D.x (AInf.z p) ^ b = 0 → (P i).product D ∣ (Q i).product D := by
  obtain ⟨A,hA⟩ := ht.bounded
  obtain ⟨B,hB⟩ := hu.bounded
  obtain ⟨C,hC,e,f⟩ := ((Chart.stable_profile k).and
    ((eventually_ge_atTop A).and (eventually_ge_atTop B))).exists
  obtain ⟨c,hc,gap⟩ := Chart.gap ht hu hC he (b*C.wt)
  filter_upwards [hA,hB,onQ,gap] with i ht hu onQ gap R _ D hp hx
  let I := Ideal.span {(P i).product D}
  let q := Ideal.Quotient.mk I
  let E := D.map q
  have test (x : R) : q x = 0 ↔ (P i).product D ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hp' : (p:R ⧸ I) = 0 := by simpa using congrArg q hp
  have hx' : E.x (AInf.z p) ^ b = 0 := by
    change q _ ^ b = 0
    rw [← map_pow,hx,map_zero]
  have xn : IsNilpotent (E.x (AInf.z p)) := ⟨b,hx'⟩
  have hz : (P i).product E = 0 :=
    ((P i).map_product D q).symm.trans ((test _).mpr dvd_rfl)
  have yn := (P i).nil_of_product E (by simp [hp']) xn hz
  obtain ⟨m,⟨M,hM,assocM,empM⟩,⟨N,_,assocN,empN⟩⟩ :=
    ((Chart.rows E hp' xn yn (P i) (fun _ h => (ht _ h).trans e) onQ).and
      (Chart.rows E hp' xn yn (Q i) (fun _ h => (hu _ h).trans f)
        (s := Set.univ) (fun _ _ _ _ => trivial))).exists
  rw [← test,Flotilla.map_product]
  apply zero_dvd_iff.mp
  rw [← hz]
  refine assocM.dvd.trans ((Chart.mesh_dvd E hp' b hx' hc ⟨m,M⟩ ⟨m,N⟩ rfl ?_).trans assocN.dvd')
  intro x hx
  have good : C.GoodTest (C.contact c x) := ⟨C.loc_contact _ _, C.stable_contact _ _⟩
  rw [empM _ good,empN _ good]
  exact gap x (hM x hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
