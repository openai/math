module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Tower.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Depth.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal

/-!
# Depth at a rational prime of a normal compositum

If detected by fields of relative degree ≤ B over a common normal base F,
depth costs a constant multiple of log q + log B plus q-log part of [F:ℚ].
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Tower

open Common P2
private lemma val (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    LocalFld.val ℚ_[p] n = WithZero.exp (-(n.factorization p : ℤ)) := by
  let x : ℚ_[p]ˣ := Units.mk0 n (by exact_mod_cast hn)
  rw [Nat.factorization_def n p.prop, ← Padic.valuation_natCast]
  change LocalFld.val _ (x : ℚ_[p]) = WithZero.exp (-(x : ℚ_[p]).valuation)
  rw [LocalFld.val_eq_exp_neg_ord, LocalFld.ord_padic]

private lemma cost_depth (q : Nat.Primes) {d e A B C : ℕ}
    (ha : 0 < A) (hde : 0 < d * e)
    (hd : d ∣ A*C) (hc : ¬ q.val ∣ C) (he : e ≤ B) :
    ((d*e).factorization q : ℝ) * Real.log q ≤ Real.log A + Real.log B := by
  have he' : 0 < e := Nat.pos_of_mul_pos_left hde
  have hpow := (Nat.ordProj_dvd (d*e) q.val).trans (mul_dvd_mul_right hd _)
  rw [mul_right_comm A] at hpow
  have hle := (Nat.le_of_dvd (mul_pos ha he')
    ((q.prop.coprime_iff_not_dvd.mpr hc).pow_left _ |>.dvd_of_dvd_mul_right hpow)).trans
    (Nat.mul_le_mul_left A he)
  have hb := he'.trans_le he
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr q.prop.pos) _) (by exact_mod_cast hle)

variable {F L : Level} {A B C : ℕ}

/-- Any movement in the upper filtration. -/
private lemma moved (h : Cover F L B) (v : FPlace L)
    (ha : 0 < A) (hf : F.degree ∣ A*C) (hc : ¬ v.p.val ∣ C)
    {r : ℝ} (hr : -1 < r) {τ : L.G} (ht : τ ∈ v.upper ℚ r) (hn : τ ≠ 1) :
    (r+1) * Real.log v.p ≤ 2 * (Real.log A + Real.log B + Real.log v.p) := by
  let t := v.isCompletionTower_rat
  let := t.isGalois_fin
  rw [← t.toGlobal_upper] at ht
  obtain ⟨σ,hσ,rfl⟩ := ht
  let := LocalFld.finiteDimensional (ratPlace v.p).Completion v.Completion
  let I := localLower (ratPlace v.p).Completion v.Completion 0
  have hi : σ ∈ I := (isLower_localLower _ _).anti (Nat.zero_le _) hσ
  obtain ⟨J,hj,d,e,hde,hd,he⟩ := h.moves (t.toGlobal.comp I.subtype) (σ := ⟨σ,hi⟩) hn
  let K := J.map I.subtype
  have hk : K ≤ I := by rintro _ ⟨x,-,rfl⟩; exact x.property
  have heq : K.subgroupOf I = J := Subgroup.comap_map_eq_self_of_injective I.subtype_injective _
  have hσ' : σ ∉ K := by
    rw [← heq] at hj
    exact hj
  have hidx : K.relIndex I = d*e := by rw [Subgroup.relIndex, heq, hde]
  have pos : 0 < d*e := hde ▸ (Nat.card_pos (α := I ⧸ J))
  have hb := Depth.bound _ _ hr hσ K hk hσ' _ hidx _ (val v.p pos.ne')
  have hc' := cost_depth v.p ha pos (hd.trans hf) hc he
  have hlog := Real.log_pos (Nat.one_lt_cast (α := ℝ) |>.mpr v.p.prop.one_lt)
  exact (mul_le_mul_of_nonneg_right hb hlog.le).trans (by linarith)

lemma Cover.diff (h : Cover F L B) (hb : 0 < B) (p : Nat.Primes)
    (ha : 0 < A) (hf : F.degree ∣ A*C) (hc : ¬ p.val ∣ C) :
    logDiff L p ≤ 2 * (Real.log A + Real.log B + Real.log p) := by
  obtain ⟨v,rfl⟩ : ∃ v : FPlace L, v.p = p :=
    ⟨_, (Above.root p).place_p L.toIntermediateField⟩
  let y := 2 * (Real.log A + Real.log B + Real.log v.p)
  let x := y / Real.log v.p - 1
  have hlog := Real.log_pos (Nat.one_lt_cast (α := ℝ) |>.mpr v.p.prop.one_lt)
  have hy : 0 ≤ y := by
    have := Real.log_nonneg ((Nat.one_le_cast (α := ℝ)).mpr ha)
    have := Real.log_nonneg ((Nat.one_le_cast (α := ℝ)).mpr hb)
    unfold y; positivity
  have hx : -1 ≤ x := by exact le_sub_iff_add_le.mpr (by simpa using div_nonneg hy hlog.le)
  refine (logDiff_le v hx ?_).trans_eq ?_
  · intro t ht
    refine bot_unique (fun τ hτ => ?_)
    change τ = 1
    by_contra hn
    exact ht.not_ge (le_sub_iff_add_le.mpr ((le_div_iff₀ hlog).mpr
      (moved h v ha hf hc (hx.trans_lt ht) hτ hn)))
  · change _ = y
    rw [show x + 1 = _ from sub_add_cancel _ _, mul_div_cancel₀ _ hlog.ne']

lemma Powers.two (v : FPlace L) (hp : 2 < v.p.val) (h : Powers (Gal L) v.p 2) :
    v.ramificationIdx ℚ ≤ 2 := by
  let t := v.isCompletionTower_rat
  let := t.isGalois_fin
  let := LocalFld.finiteDimensional (ratPlace v.p).Completion v.Completion
  rw [← FPlace.card_inertiaOver, ← FPlace.lower_zero, ← t.toGlobal_lower,
    Subgroup.card_map_of_injective t.toGlobal_injective]
  apply Depth.card_le_two
  · intro σ hσ
    let c : GChart L.toIntermediateField := GChart.standard _
    obtain ⟨u,hu⟩ := c.exists_frames v rfl
    have eq : (Fiber.res L u).finite = v := (u.place_level L).symm.trans hu.place
    have hg := (t.toGlobal_mem_lower σ 0).mpr hσ
    have hi : t.toGlobal σ ∈ v.inertiaOver ℚ := by rwa [← FPlace.lower_zero]
    have e := u.map_inertia L
    rw [eq] at e
    obtain ⟨τ,hτ,eτ⟩ := e.ge hi
    apply t.toGlobal_injective
    rw [map_pow, ← eτ, ← map_pow, map_one]
    exact mem_gal_iff.mp (h u _ hτ)
  · have : ¬ v.p.val ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    have e := val v.p (n := 2) (by decide)
    rw [Nat.factorization_eq_zero_of_not_dvd this] at e
    simp at e; exact e

lemma Powers.one (p : Nat.Primes) (h : Powers (Gal L) p 1) : L.Unram p :=
  ((Above.root p).inertia_le_iff L).mp fun _ hs => by simpa using h _ _ hs

open MeasureTheory

lemma charge (d : Pole) (hd : 0 ≤ d) (T : Finset Nat.Primes)
    (s : ∀ q, Set (Above q))
    (hs : ∀ q ∈ T, ∀ u ∈ s q, Real.log q ≤ d (.inl u.val)) :
    ∑ q ∈ T, Real.log q * (Above.μ q).real (s q) ≤ d.width := by
  let m (v : Place ℚ) := ∫ x, d (.inl x.val) ∂PlaceOver.μ v
  have hm (v) : 0 ≤ m v := integral_nonneg (fun _ => hd _)
  rw [Pole.width_eq_add, AbsPlace.integral_eq_tsum d.integrable_inl]
  refine le_add_of_le_of_nonneg ?_ (integral_nonneg (fun _ => hd _))
  obtain ⟨hi,hsum⟩ := AbsPlace.integrable_iff.mp d.integrable_inl
  have hsum' : Summable m := by
    refine hsum.congr (fun v => integral_congr_ae (.of_forall fun _ => ?_))
    exact Real.norm_of_nonneg (hd _)
  let e : Nat.Primes ↪ Place ℚ := ⟨fun q => Place.finite (ratPlace q),
    fun _ _ h => Place.finite.inj h⟩
  refine le_trans ?_ (hsum'.sum_le_tsum (T.map e) (fun v _ => hm v))
  rw [Finset.sum_map]
  refine Finset.sum_le_sum (fun q hq => ?_)
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (by exact .of_forall (fun _ => hd _))
    (hi (e q)) (Real.log q))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (hs q hq))
    (Real.log_pos (Nat.one_lt_cast.mpr q.prop.one_lt)).le

variable {X : Surface} {k : Knob} {s : Stage k} {S : Finset Nat.Primes} {p ℓ : Nat.Primes}

private lemma good_d (h : Params X S s p ℓ) {q : Nat.Primes} (hq : q ∉ S) :
    ¬ q.val ∣ s.D := by
  rw [Stage.D, Stage.pow_two_eq]
  exact fun hh => Nat.not_dvd_of_pos_of_lt (by decide) (h.odd hq)
    (q.prop.dvd_of_dvd_pow hh)

/-- The cost of a license. Charge actual inertia movement against
the mark; the valuation gap is paid at a fixed factor two. -/
lemma cost (h : Params X S s p ℓ)
    {x} (d : License X S p ℓ s F x B) (hd : d.J ≤ L.toIntermediateField)
    (hv : ∀ v : FPlace L, v.p ∉ S → v.p ≠ ℓ → v.ramificationIdx ℚ ≤ 2)
    (T : Finset Nat.Primes) (ht : ∀ q ∈ T, q ∉ S ∧ q ≠ ℓ) :
    ∑ q ∈ T, Real.log q * (Above.μ q).real
      {u | ∃ σ : Gal X.K, σ.val ∈ u.inertia ∧ X.act σ x ≠ x} ≤ s.P ^ (B+1) := by
  obtain ⟨r,hr,hn,hh,hm⟩ := d.mark
  let a := (2 : ℝ) • ((s.P^B) • Pole.H - Pole.growth r)
  have ha : 0 ≤ a := by
    have h := (Pole.fits_iff hn).mp hh
    rw [(Pole.isPin_H.smul _).pin_eq] at h
    intro x
    unfold a
    rw [Pole.smul_apply, Pole.sub_apply]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h x))
  have ha' : a.width ≤ s.P ^ (B+1) := by
    rw [pow_succ']
    have hp : 2 ≤ s.P := by rw [Stage.P]; exact_mod_cast (show 2 ≤ s.base from s.one_lt_base)
    simpa [a] using mul_le_mul_of_nonneg_right hp (pow_nonneg s.P_pos.le B)
  refine le_trans (charge a ha T _ ?_) ha'
  rintro q hq u ⟨σ,hσ,hx⟩
  obtain ⟨hq,hq'⟩ := ht q hq
  have hgap := u.gap L.toIntermediateField (hd hr)
    (hm _ hq hq' _ (fun hi =>
      hx ((h.good hq).inertia_fix hσ (good_d h hq) (d.over _ (hi hσ)))))
  have eq := u.place_p L.toIntermediateField
  have hv' := hv _ (eq.symm ▸ hq) (eq.symm ▸ hq')
  have hlog : Real.log (u.abs r) ≤ -(2⁻¹ : ℝ) * Real.log q := by
    refine (Real.log_le_log ((u.abs.pos_iff).mpr hn) hgap).trans ?_
    have hq1 : 1 < (q : ℝ) := Nat.one_lt_cast.mpr q.prop.one_lt
    rw [Real.log_rpow (zero_lt_one.trans hq1)]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀
      (Nat.cast_pos.mpr (FPlace.ramificationIdx_pos ..)) (by exact_mod_cast hv')))
      (Real.log_pos hq1).le
  have hh : 0 ≤ ((s.P ^ B) • Pole.H) (.inl u.val) := by
    rw [Pole.smul_apply, Pole.H_inl]; split <;> positivity
  unfold a
  rw [Pole.smul_apply, Pole.sub_apply, Pole.growth_inl]
  linarith

/-- Complete field construction, after core and numerical inequalities. -/
lemma raw (h : Params X S s p ℓ)
    {d : Atlas X p ℓ} {w N : ℕ} (r : Core d S s w N)
    (ord : Ordinary d S s r.F B) (tog : Toggle d s C)
    (hram : ∀ L : Level, Cover r.F L (s.pow B * s.D^(2*X.g)) →
      (∀ q ∈ S, logDiff L q ≤ s.P) ∧ logDiff L ℓ ≤ s.P ^ 120) :
    Nonempty (Raw X S C (B+1) s p ℓ) := by
  choose x often height hx using (fun i : Fin s.m => ord (2^i.val))
  let j (i) := (hx i).some
  have hk := r.KE.trans r.EF
  have hfd (i) : FiniteDimensional ℚ (j i).J := (j i).finite
  obtain ⟨L,hL,hover,hc,hp⟩ := point_closure x (fun i => (j i).J) s.D_pos.ne'
    (fun i => (j i).over) hk (fun i => (j i).FJ) (fun i => (j i).degree)
  have hur : L.Unram p := by
    apply Powers.one
    apply hp p (h.good h.out_p) (good_d h h.out_p)
    intro i u σ hσ
    simpa using (j i).unram _ hσ
  have two (v : FPlace L) (hv : v.p ∉ S) (hv' : v.p ≠ ℓ) :
      v.ramificationIdx ℚ ≤ 2 := by
    apply Powers.two v (h.odd hv)
    exact hp v.p (h.good hv) (good_d h hv) 2 (fun i => (j i).square hv hv')
  exact ⟨{
    L := L
    KL := hk.trans hc.le
    d := d
    x := x
    tors hy := (r.tors (by rw [mul_smul,hy,smul_zero])).mono (r.EF.trans hc.le)
    c_over σ := (r.over σ).mono hc.le
    c_trivial hs := r.trivial (Gal.antitone hc.le hs)
    x_over := hover
    height i := (height i).trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ s.one_lt_P.le (Nat.le_succ B)) (by positivity))
    often := often
    toggle := tog
    unram := hur
    c_unram hq hq' u _ hs := r.trivial (r.unram hq hq' u hs)
    ram_two := two
    ram_S hq := (hram L hc).1 _ hq
    ram_ℓ := (hram L hc).2
    cost i := cost h (j i) (hL i) two }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Tower
