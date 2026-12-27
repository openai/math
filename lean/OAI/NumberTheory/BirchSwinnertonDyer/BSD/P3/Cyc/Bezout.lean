module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Weight

/-!
# Clearing a clopen denominator

Elementary Bézout argument as in P3. Recurse directly with a
pole budget: pay for one root difference in order to advance
one of the two lists of factors. For the error in charge p,
recurse instead with lower precision, both lists unchanged.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge TopologicalSpace

variable {p : Nat.Primes}

private lemma clear {α R : Type*} [CommRing R]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (F : α → R) (φ : TiltInt p →* R)
    {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) (s t : Multiset α)
    (spread : ∀ x ∈ s, ∀ y ∈ t, ∃ a d, v a = ↑(d:ℝ) ∧ d ≤ w x ∧ d ≤ w y ∧ d ≤ B ∧
      (p:R) ∣ φ a - (F x - F y))
    (n : ℕ) (hk : n + s.card + t.card ≤ k)
    (z : R) (hs : z * mp s F = 0) (ht : z * mp t F = 0) (hn : z * (p:R)^n = 0)
    (b : TiltInt p) (hb : ↑(ms s w + ms t w + n*B) ≤ v b) :
    z * φ b = 0 := by
  induction k using Nat.strong_induction_on generalizing s t n z b with
  | h k ih =>
    obtain _|n := n
    · simp at hn; rw [hn,zero_mul]
    obtain rfl|⟨x,mx⟩ := s.empty_or_exists_mem
    · simp at hs; rw [hs,zero_mul]
    obtain rfl|⟨y,my⟩ := t.empty_or_exists_mem
    · simp at ht; rw [ht,zero_mul]
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem mx
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem my
    rw [Multiset.card_cons,Multiset.card_cons] at hk
    specialize ih (k-1) (by omega)
    obtain ⟨a,d,ha,hx,hy,hd,c,eq⟩ :=
      spread x (Multiset.mem_cons_self ..) y (Multiset.mem_cons_self ..)
    obtain ⟨b,rfl⟩ : a ∣ b := by
      rw [← v_le_iff_dvd,ha]
      refine le_trans (WithTop.coe_le_coe.mpr ?_) hb
      rw [ms_cons]
      exact hx.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (ms_nonneg (fun _ _ => hw _))) (ms_nonneg (fun _ _ => hw _))) (by positivity))
    have pay {r : ℝ} (e : d+r ≤ ms (x ::ₘ s) w + ms (y ::ₘ t) w + (n+1:ℕ)*B) :
        ↑r ≤ v b := le_v_of_mul ((WithTop.coe_le_coe.mpr e).trans hb) ha.le
    have van {x} (h : z*x=0) (y : R) : z*y*x=0 := by rw [mul_right_comm,h,zero_mul]
    have u := ih s _ (fun i m => spread i (Multiset.mem_cons_of_mem m)) (n+1)
      (by rw [Multiset.card_cons]; omega) (z*F x) (by rwa [mul_assoc,← mp_cons])
      (van ht _) (van hn _) b (pay (by rw [ms_cons (s := s)]; linarith only [hx]))
    have v' := ih _ t (fun i m j l => spread i m j (Multiset.mem_cons_of_mem l)) (n+1)
      (by rw [Multiset.card_cons]; omega) (z*F y) (van hs _)
      (by rwa [mul_assoc,← mp_cons]) (van hn _) b (pay (by rw [ms_cons (s := t)]; linarith only [hy]))
    have r := ih _ _ spread n (by rw [Multiset.card_cons,Multiset.card_cons]; omega)
      (z*p) (van hs _) (van ht _) (by rwa [mul_assoc,← pow_succ']) b
      (pay (by push_cast; linarith only [hd]))
    rw [map_mul,sub_eq_iff_eq_add.mp eq]
    linear_combination c*r+u-v'


variable (h : EdgeProfile p) (U : Clopens (WeilGroup p))

/-- Each pair of piece stages permits clearing with z. -/
@[expose] def Separates (z : Bi p) :=
  ∀ ⦃I J⦄, Open (h.restrict U) I → Open (h.restrict Uᶜ) J → z ∈ I ⊔ J

variable {h U}

lemma Separates.down {k : EdgeProfile p} (le : k ≤ h)
    {z : Bi p} (hz : Separates h U z) : Separates k U z :=
  fun _ _ hi hj => hz (hi.profile (EdgeProfile.restrict_mono le le_rfl))
    (hj.profile (EdgeProfile.restrict_mono le le_rfl))

section
variable (h U)

private structure Spread (A : Chart p) (C : ℝ) : Prop where
  pos : 0 < C
  left : A.Stable (h.restrict U)
  right : A.Stable (h.restrict Uᶜ)
  val : ∀ x ∈ (h.restrict U).support, ∀ y ∈ (h.restrict Uᶜ).support,
    v (y.hatTilt A.t - x.hatTilt A.t) ≤ ↑(A.wt * min (scale p x.deg) (scale p y.deg) * C)

end

variable {A : Chart p} {C : ℝ}

open Filter Topology WeilGroup

lemma tendsto_mass :
    Tendsto (fun s => A.emp s (fun x => scale p x.deg)) (A.sampling h) (𝓝 h.mass) := by
  have e : moment h (fun x => scale p x.deg) = h.mass :=
    MeasureTheory.integral_congr_ae (.of_forall fun _ => div_mul_cancel₀ _ (scale_pos _).ne')
  rw [← e]
  exact A.test h (A.degree_test _)

private lemma Spread.sep (hs : Spread h U A C) {a : TiltInt p} {r : ℝ}
    (ha : ↑r ≤ v a) (hr : h.mass * C < r) :
    Separates h U ((amb p).x (AInf.teich a)) := by
  intro I J hi hj
  obtain ⟨n,_,cuts⟩ := hi.cuts
  obtain ⟨c,hf⟩ := exists_fits h
  let f (x : WeilGroup p) := scale p x.deg
  have he : ∀ᶠ s in A.sampling h,
      A.emp s f * C + n * (c * (A.beta s.n * C)) ≤ r :=
    ((tendsto_mass.mul_const C).add
      ((((A.tendsto_beta.comp (A.mesh h)).mul_const C).const_mul c).const_mul (n:ℝ))).eventually
        (ge_mem_nhds (by simpa))
  obtain ⟨s,hb,ho,hl,hr'⟩ := (he.and ((A.eventually_on h).and
    (((tendsto_restrict hs.left).eventually (hi.falls_self A hs.left)).and
      ((tendsto_restrict hs.right).eventually (hj.falls_self A hs.right))))).exists
  let q := Ideal.Quotient.mk (I ⊔ J)
  let D := (amb p).map q
  let w x := f x * (A.beta s.n * C)
  have hp := mul_pos (A.beta_pos s.n) hs.pos
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← one_mul (q _)]
  refine clear w (fun x => (mul_pos (scale_pos _) hp).le) (A.factor D false s.n) (tm D.x)
    (mul_nonneg (zero_le_one.trans hf.one) hp.le) _ (s.restrict U).labels
    (s.restrict Uᶜ).labels ?spread n le_rfl 1 ?_ ?_ ?_ a ?_
  rotate_left
  · rw [one_mul]
    change A.product D false (s.restrict U) = 0
    rw [← A.map_product,Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_sup_left (hl false)
  · rw [one_mul]
    change A.product D false (s.restrict Uᶜ) = 0
    rw [← A.map_product,Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_sup_right (hr' false)
  · rw [one_mul]
    exact (cuts.mono le_sup_left).zeroP
  · rw [← ms_add,s.restrict_add_compl]
    unfold w
    rw [ms_mul_const, ← mul_assoc,mul_comm _ (A.beta _)]
    exact (WithTop.coe_le_coe.mpr hb).trans ha
  classical
  intro x hx y hy
  obtain ⟨hx,mx⟩ := Multiset.mem_filter.mp hx
  obtain ⟨hy,my⟩ := Multiset.mem_filter.mp hy
  have bound := hs.val x (by rw [h.support_restrict]; exact ⟨mx,ho _ hx⟩)
    y (by rw [h.support_restrict]; exact ⟨my,ho _ hy⟩)
  obtain ⟨d,hd⟩ := v_real (v_lt_top.mp (bound.trans_lt (WithTop.coe_lt_top _)))
  rw [hd,WithTop.coe_le_coe] at bound
  have le : d * scale p s.n ≤ min (w x) (w y) := by
    unfold w f
    rw [← min_mul_of_nonneg _ _ hp.le]
    refine (mul_le_mul_of_nonneg_right bound (scale_pos _).le).trans_eq ?_
    unfold Chart.beta
    ring
  let R (x : WeilGroup p) := x.hatTilt (root s.n A.t)
  refine ⟨R y - R x,d * scale p s.n,?_,le.trans (min_le_left ..),
    le.trans (min_le_right ..), (le.trans (min_le_left ..)).trans
    (mul_le_mul_of_nonneg_right (hf.bound x (ho _ hx)).2 hp.le),?_⟩
  · unfold R
    rw [hat_root,hat_root,← map_sub]
    rw [v_eq] at hd
    exact v_phi hd _
  · rw [Chart.factor,Chart.factor,sub_sub_sub_cancel_left]
    change (p:Bi p ⧸ (I ⊔ J)) ∣ D.x (AInf.teich (R y - R x)) -
      (D.x (AInf.teich (R y)) - D.x (AInf.teich (R x)))
    rw [← map_natCast D.x,← map_sub,← map_sub]
    apply map_dvd
    rw [← AInf.red_eq_zero]
    simp

variable (h U)

private lemma pick_chart : ∃ A : Chart p, A.Stable (h.restrict U) ∧ A.Stable (h.restrict Uᶜ) :=
  ((Chart.stable_profile _).and (Chart.stable_profile _)).exists

private lemma spread_exists : ∃ A C, Spread h U A C := by
  obtain ⟨A,h1,h2⟩ := pick_chart h U
  obtain ⟨c,hc⟩ := exists_fits h
  obtain ⟨b,hb⟩ := A.separation (h.restrict Uᶜ).compact (h.restrict U).compact (by
    intro y hy x hx m
    have e := (h2.support _ m y).mpr hy
    rw [mul_inv_cancel_left,h.support_restrict] at e
    rw [h.support_restrict] at hx
    exact e.1 hx.1)
  let d := A.wt * (1/c)
  have hd := mul_pos A.pos (one_div_pos.mpr (zero_lt_one.trans_le hc.one))
  have hp : 0 < max 1 (b/d) := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨A,_,hp,h1,h2,fun x hx y hy => ?_⟩
  refine (hb y hy x hx).trans (WithTop.coe_le_coe.mpr ?_)
  rw [h.support_restrict] at hx hy
  refine ((div_le_iff₀' hd).mp (le_max_right 1 (b/d))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_min (hc.bound _ hx.2).1 (hc.bound _ hy.2).1) A.pos.le) hp.le

lemma sep_pow : ∃ n : ℕ, Separates h U ((amb p).X ^ n) := by
  obtain ⟨A,C,hs⟩ := spread_exists h U
  obtain ⟨n,hn⟩ := exists_nat_gt (h.mass*C)
  exact ⟨n, by simpa [Axes.X,AInf.z] using hs.sep (v_pFlat_pow p n).ge hn⟩

lemma sep_degree (d : ℤ) (s : ℚ≥0) (hs : h.mass < (s:ℝ)) :
    Separates h (EdgeProfile.fiber p d) ((amb p).x (AInf.zPow p s)) := by
  obtain ⟨A,h1,h2⟩ := pick_chart h (EdgeProfile.fiber p d)
  suffices w : Spread h (EdgeProfile.fiber p d) A 1 from
    w.sep (v_pFlatPow s).ge (by simpa)
  refine ⟨one_pos,h1,h2,fun x hx y hy => ?_⟩
  rw [h.support_restrict] at hx hy
  have ne : scale p y.deg ≠ scale p x.deg := fun e =>
    hy.1 ((neg_inj.mp ((zpow_right_strictMono₀ (p_gt p)).injective e)).trans hx.1)
  have hv (g : WeilGroup p) : v (g.hatTilt A.t) = ↑(A.wt * scale p g.deg) :=
    g.v_hatTilt A.v_t
  rw [mul_one]
  rcases ne.lt_or_gt with e | e
  · rw [v.map_sub_eq_of_lt_left, hv, min_eq_right e.le]
    rw [hv,hv,WithTop.coe_lt_coe]
    exact mul_lt_mul_of_pos_left e A.pos
  · rw [v.map_sub_eq_of_lt_right, hv, min_eq_left e.le]
    rw [hv,hv,WithTop.coe_lt_coe]
    exact mul_lt_mul_of_pos_left e A.pos

lemma restrict_scale (r : ℝ) :
    (h.scale r).restrict U = (h.restrict U).scale r := by
  ext x
  have e (k : EdgeProfile p) : k.scale r x = max r 0 * k x := rfl
  by_cases hx : x ∈ U <;> simp [hx,e]

variable {h U}

private lemma Spread.scale' (hs : Spread h U A C) (r : ℝ) :
    Spread (h.scale r) U A C := by
  refine ⟨hs.pos, ?_, ?_, ?_⟩
  · rw [restrict_scale]; exact hs.left.scale _
  · rw [restrict_scale]; exact hs.right.scale _
  rw [restrict_scale,restrict_scale]
  have sub (k : EdgeProfile p) : (k.scale r).support ⊆ k.support :=
    fun _ hx => (mul_ne_zero_iff.mp (show max r 0 * _ ≠ 0 from hx)).2
  exact fun x hx y hy => hs.val x (sub _ hx) y (sub _ hy)

variable (U)

lemma sep_inertia : ∃ C : ℝ, 0 < C ∧ ∀ h : EdgeProfile p, h.OnDegree 0 →
    ∀ s : ℚ≥0, C * h.height 0 < (s:ℝ) → Separates h U ((amb p).x (AInf.zPow p s)) := by
  obtain ⟨A,C,hs⟩ := spread_exists (EdgeProfile.constant p 0 1) U
  refine ⟨C,hs.pos,fun h hd s he => Separates.down hd.le_constant ?_⟩
  have w := hs.scale' (h.height 0)
  have eq : (EdgeProfile.constant p 0 1).scale (h.height 0) =
      EdgeProfile.constant p 0 (h.height 0) := by
    ext x
    rw [EdgeProfile.scale_apply _ (h.height_nonneg _)]
    simp [EdgeProfile.constant_apply]
  rw [eq] at w
  exact w.sep (v_pFlatPow s).ge (by simpa [mul_comm] using he)


/-! ### Passage to the limit -/

variable (h)

private abbrev Piece := (basis (h.restrict U)).Stage

private lemma two_stages (i : (basis h).Stage) :
    ∃ (j : Piece h U) (k : Piece h Uᶜ),
      ∀ a ∈ j.ideal, ∀ b ∈ k.ideal, a*b ∈ i.ideal := by
  obtain ⟨a,b,c⟩ := i.openIdeal.cuts
  obtain ⟨l,e,f⟩ := i.openIdeal.falls
  obtain ⟨A,hl,h1,h2⟩ := ((Chart.stable_profile l).and
    ((Chart.stable_profile (l.restrict U)).and (Chart.stable_profile (l.restrict Uᶜ)))).exists
  have ev (V : Clopens (WeilGroup p)) (hv : A.Stable (l.restrict V)) :
      ∀ᶠ s in A.sampling l, Open (h.restrict V) (box a b (A.P false (s.restrict V))) := by
    have e' : Strict (l.restrict V) (h.restrict V) := by
      intro x hx
      rw [l.support_restrict] at hx
      simpa [show x ∈ V from hx.1] using e x hx.2
    exact (tendsto_restrict hv).eventually ((box_open e' hv a b).mono fun _ m => m false)
  obtain ⟨s,hs,m,n⟩ := ((f A hl).and ((ev _ h1).and (ev _ h2))).exists
  refine ⟨⟨_,m⟩,⟨_,n⟩,fun x hx y hy => ?_⟩
  have dvd (z x) (hx : x ∈ box a b z) : i.q z ∣ i.q x := by
    let I := (Ideal.span {i.q z}).comap i.q
    have le : i.ideal ≤ I := fun r hr =>
      Ideal.mem_comap.mpr (by rw [i.zero_iff.mpr hr]; exact Ideal.zero_mem _)
    have le' : box a b z ≤ I := box_le.mpr
      ⟨Ideal.mem_comap.mpr (Ideal.mem_span_singleton.mpr dvd_rfl),c.mono le⟩
    exact Ideal.mem_span_singleton.mp (le' hx)
  have H := mul_dvd_mul (dvd _ _ hx) (dvd _ _ hy)
  rw [← map_mul,← map_mul] at H
  unfold Chart.P at H
  rwa [A.product_restrict,i.zero_iff.mpr (hs false),zero_dvd_iff,i.zero_iff] at H

private lemma inf_stages (i : (basis h).Stage) :
    ∃ (j : Piece h U) (k : Piece h Uᶜ), j.ideal ⊓ k.ideal ≤ i.ideal := by
  obtain ⟨n,hn⟩ := sep_pow h U
  obtain ⟨i',hi⟩ := (emb_X h).pow n i
  obtain ⟨j,k,w⟩ := two_stages h U i'
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (hn j.openIdeal k.openIdeal)
  refine ⟨j,k,fun a ha => ?_⟩
  rw [← i.zero_iff, ← (L h).pi_incl]
  apply hi
  rw [← incl_X, ← map_pow, ← map_mul, (L h).pi_incl,i'.zero_iff, ← e,add_mul,mul_comm y]
  exact i'.ideal.add_mem (w x hx _ ha.2) (w _ ha.1 y hy)

lemma split_ker (a : h.R) (hl : h.res _ (h.restrict_le U) a = 0)
    (hr : h.res _ (h.restrict_le Uᶜ) a = 0) : a = 0 := by
  apply (L h).ext; intro i
  obtain ⟨j,k,w⟩ := inf_stages h U i
  let t : (basis h).Stage := ⟨_, (j.openIdeal.profile (h.restrict_le U)).inf
    (k.openIdeal.profile (h.restrict_le Uᶜ))⟩
  obtain ⟨z,hz⟩ := (L h).approx t a
  have e := pi_res h _ (h.restrict_le U) t j inf_le_left hz
  have e' := pi_res h _ (h.restrict_le Uᶜ) t k inf_le_right hz
  rw [hl,map_zero] at e
  rw [hr,map_zero] at e'
  rw [(L h).lower_q (show t ≤ i from w) hz,map_zero,i.zero_iff]
  exact w ⟨j.zero_iff.mp e.symm,k.zero_iff.mp e'.symm⟩

@[expose] def ExtBy (u : h.R) : Prop :=
  ∀ a : (h.restrict U).R, ∃ b : h.R,
    h.res _ (h.restrict_le U) b = h.res _ (h.restrict_le U) u * a ∧
    h.res _ (h.restrict_le Uᶜ) b = 0

variable {h U}

lemma Separates.extend {u : Bi p} (hs : Separates h U u) :
    ExtBy h U ((L h).incl u) := by
  intro a
  let D := Piece h U × Piece h Uᶜ
  let c := h.res _ (h.restrict_le U) ((L h).incl u) * a
  have ex (d : D) : ∃ z, (L _).π d.1 c = d.1.q z ∧ z ∈ d.2.ideal := by
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (hs d.1.openIdeal d.2.openIdeal)
    obtain ⟨w,hw⟩ := (L _).approx d.1 a
    refine ⟨y*w,?_,d.2.ideal.mul_mem_right _ hy⟩
    unfold c
    rw [map_mul,res_incl,(L _).pi_incl,← e,map_add,d.1.zero_iff.mpr hx,zero_add,hw,map_mul]
  choose z h₁ h₂ using ex
  have : IsCodirectedOrder D := by
    refine ⟨fun i j => ?_⟩
    obtain ⟨x,hx,hx'⟩ := exists_le_le i.1 j.1
    obtain ⟨y,hy,hy'⟩ := exists_le_le i.2 j.2
    exact ⟨(x,y),⟨hx,hy⟩,hx',hy'⟩
  obtain ⟨b,hb⟩ := (L h).limit (l := atBot) (fun d => (L h).incl (z d)) (by
    intro i
    obtain ⟨j,k,w⟩ := inf_stages h U i
    use i.q (z (j,k))
    filter_upwards [eventually_le_atBot (show D from (j,k))] with d hd
    rw [(L h).pi_incl,Ideal.Quotient.eq]
    exact w ⟨Ideal.Quotient.eq.mp (((L _).lower_q hd.1 (h₁ d)).symm.trans (h₁ (j,k))),
      k.ideal.sub_mem (hd.2 (h₂ d)) (h₂ (j,k))⟩)
  refine ⟨b,(L _).ext fun j => ?_, (L _).ext fun k => ?_⟩
  · obtain ⟨i,hi⟩ := cont h _ (h.restrict_le U) j
    obtain ⟨d,hd,e⟩ := ((eventually_le_atBot (show D from (j, default))).and (hb i)).exists
    rw [← hi e,res_incl, (L _).pi_incl]
    exact ((L _).lower_q hd.1 (h₁ d)).symm
  · obtain ⟨i,hi⟩ := cont h _ (h.restrict_le Uᶜ) k
    obtain ⟨d,hd,e⟩ := ((eventually_le_atBot (show D from (default, k))).and (hb i)).exists
    rw [← hi e,res_incl, (L _).pi_incl,map_zero,k.zero_iff]
    exact hd.2 (h₂ d)

variable (h U)

lemma extend_pow : ∃ n : ℕ, ExtBy h U (h.X ^ n) := by
  obtain ⟨n,hn⟩ := sep_pow h U
  exact ⟨n, by simpa [incl_X] using hn.extend⟩

lemma extend_degree (d : ℤ) (s : ℚ≥0) (hs : h.mass < (s:ℝ)) :
    ExtBy h (EdgeProfile.fiber p d) (h.x (AInf.zPow p s)) := by
  simpa [incl_x] using (sep_degree h d s hs).extend

lemma extend_inertia :
    ∃ C : ℝ, 0 < C ∧ ∀ h : EdgeProfile p, h.OnDegree 0 →
      ∀ s : ℚ≥0, C * h.height 0 < (s : ℝ) →
        ExtBy h U (h.x (AInf.zPow p s)) := by
  obtain ⟨C,hc,k⟩ := sep_inertia U
  exact ⟨C,hc,fun h hd s hs => by simpa [incl_x] using (k h hd s hs).extend⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
