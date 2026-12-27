module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Modular

/-!
# Extending coefficients

Supply descends on rational tensors by applying trace to witnesses.
Thus any rational modular functional extends, by localization and
spectral completeness. We need this for Euclidean flats.
We do not need ascent of supply or uniqueness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Lift

open _root_.Filter Filter

open NumberField Set Topology

variable {P Q K : Type} [Field K] [NumberField K]
variable {b c : Box P} {x y : Ten P ℚ}

lemma digital_rat {k : Ker b c K} (h : k.Digital) :
    ∃ l : Ker b c ℚ, l.Digital ∧ k = l.map (algebraMap ℚ K) := by
  have this (i j) : ∃ a ∈ Gate.digital ℚ, algebraMap ℚ K a = k.val i j := by
    rcases h i j with e|e|e
    · exact ⟨0, by simp, by simp [e]⟩
    · exact ⟨1, by simp, by simp [e]⟩
    · exact ⟨-1, Or.inr (Or.inr rfl), by simp [e]⟩
  choose a ha ea using this
  refine ⟨⟨a,?_⟩,ha, Ker.ext (funext fun i ↦ funext fun j ↦ (ea i j).symm)⟩
  intro s i j
  apply (algebraMap ℚ K).injective
  rw [map_mul, map_mul, ea, ea, ea, ea]
  exact k.sep s i j

lemma trace_smul (a : K) (b : ℚ) :
    Algebra.trace ℚ K (a * algebraMap ℚ K b) = Algebra.trace ℚ K a * b := by
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma term_trace {v : b.I → K} (h : Term (x.mapCoeff (algebraMap ℚ K)) b v) :
    Term x b (Algebra.trace ℚ K ∘ v) := by
  obtain ⟨k,s,hk,rfl⟩ := h
  obtain ⟨l,hl,rfl⟩ := digital_rat hk
  refine ⟨l, Algebra.trace ℚ K s, hl, funext fun i ↦ ?_⟩
  change Algebra.trace ℚ K (s * (l.map _).act (fun j ↦ algebraMap ℚ K (x.val j)) i) = _
  rw [Ker.map_act, trace_smul]
  rfl

lemma approx_trace {d r} (h : Approx (x.mapCoeff (algebraMap ℚ K))
    (y.mapCoeff (algebraMap ℚ K)) d r) :
    Approx x y d (Fintype.card (K →ₐ[ℚ] ℂ) * r) := by
  intro t
  obtain ⟨s,rfl⟩ := Algebra.trace_surjective ℚ K t
  rw [show Algebra.trace ℚ K s • y.val =
    Algebra.trace ℚ K ∘ (s • (y.mapCoeff (algebraMap ℚ K)).val)
    from funext fun i ↦ (trace_smul _ _).symm]
  refine (h s).map _ (fun _ _ ↦ funext fun _ ↦ map_add ..)
    (fun _ g i ↦ Algebra.isIntegral_trace (g i)) ?_ (fun _ ↦ term_trace)
  intro v g i σ
  rw [Function.comp_apply, Subsingleton.elim σ (algebraMap ℚ ℂ), trace_eq_sum_embeddings]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun j _ ↦ g i j.toRingHom)).trans (by simp))

omit [NumberField K] in
lemma mapCoeff_pow (x : Ten P ℚ) (f : ℚ →+* K) (n : ℕ) :
    (x.mapCoeff f)^n = (x^n).mapCoeff f :=
  congrArg (x^n).tensor (show (x.mapCoeff f ^ n).val = ((x^n).mapCoeff f).val from
    funext fun i ↦ by simp)

lemma supply_trace (h : (x.mapCoeff (algebraMap ℚ K)).Supplies (y.mapCoeff (algebraMap ℚ K))) :
    x.Supplies y := by
  refine ⟨by simpa using h.1, fun c hc e he ↦ ?_⟩
  obtain ⟨d,hd,de⟩ := exists_between he
  filter_upwards [h.2 c hc d hd, rate_gap (Fintype.card (K →ₐ[ℚ] ℂ)) hd de] with N hN g n hn
  specialize hN n hn
  rw [mapCoeff_pow, mapCoeff_pow] at hN
  exact (approx_trace hN).mono le_rfl g

/-! ### Spectral extension -/

variable (K)

lemma extend_normalized [Finite P] [Nonempty P] {F : TF P ℚ}
    (h : F.Modular) (n : F.Normalized) :
    ∃ G : TF P K, G.Modular ∧ G.pullCoeff (algebraMap ℚ K) = F := by
  let f := algebraMap ℚ K
  let S := (fun G : TF P K ↦ G.pullCoeff f) '' {G | G.Normalized ∧ G.Modular}
  suffices F ∈ S from let ⟨_,⟨_,h⟩,e⟩ := this; ⟨_,h,e⟩
  have hc : IsClosed S := ((TF.isCompact_normalized.inter_right
    TF.isClosed_setOf_modular).image (TF.continuous_pullCoeff f)).isClosed
  by_contra hf
  obtain ⟨k,_,c,d,cn,dn,p,sw⟩ := F.switch n _ (hc.isOpen_compl.mem_nhds hf) 1 0 1 zero_lt_one
  rw [sub_self, mul_zero, sub_pos] at p
  apply p.not_ge
  refine F.real_le dn (h.mono (supply_trace (K := K)
    (complete ((c.mapCoeff_nz f).mpr cn) ?_)))
  intro G hg ng
  have gt : (G.pullCoeff f).Triv := by
    rw [TF.Triv, TF.pullCoeff_logVal, ng.1]
    ext x
    rw [LogVal.pull_apply]
    by_cases e : x = 0
    · simp [e]
    rw [LogVal.trivial_of_ne e, LogVal.trivial_of_ne (by simpa)]
  have := (sw _ ⟨gt, by simpa using ng.2⟩).2 (fun h ↦ h ⟨G,⟨ng,hg⟩,rfl⟩)
  rw [mul_zero, sub_nonpos] at this
  rw [← WithBot.coe_le_coe, TF.coe_real _ dn, TF.coe_real _ cn] at this
  exact this

lemma extend_pos [Finite P] [Nonempty P] {F : TF P ℚ}
    (h : F.Modular) (w : 0 < F.width (full P)) :
    ∃ G : TF P K, G.Modular ∧ G.pullCoeff (algebraMap ℚ K) = F := by
  obtain ⟨G,hg,e⟩ := extend_normalized K (h.normalize w) (F.normalized_normalize h.triv _)
  refine ⟨_,hg.scale _ w,TF.ext (fun x ↦ ?_)⟩
  change (((G.pullCoeff _).scale _ w) x) = _
  rw [e, F.scale_normalize]

variable {K}
omit [NumberField K] in
lemma modular_limit {α : Type*} (u : Ultrafilter α) (g : α → TF P K)
    (m : ∀ᶠ i in (u : Filter α), (g i).Modular)
    (d : ∀ x y, ∃ r, ∀ᶠ i in (u : Filter α), (g i).dist x y ≤ r) :
    ∃ G, G.Modular ∧ Tendsto g ↑u (𝓝 G) := by
  obtain ⟨G,hG⟩ := TF.ultralimit u g
    (fun x ↦ ⟨LogVal.trivial K x, m.mono (fun i h ↦ by rw [h.triv])⟩) d
  exact ⟨G,TF.isClosed_setOf_modular.mem_of_tendsto hG m,hG⟩

omit [NumberField K] in
lemma tendsto_pull {α : Type*} {l : Filter α} (F : TF P K) (f : α → Q → P) (g : Q → P)
    (h : ∀ x, ∀ᶠ i in l, f i x = g x) :
    Tendsto (fun i ↦ F.pull (f i)) l (𝓝 (F.pull g)) := by
  refine TF.tendsto_pull tendsto_const_nhds (fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [h x] with i hi
  rw [hi,F.dist_self]

variable (K)
lemma extend {F : TF P ℚ} (h : F.Modular) {a b} (e : 0 < F.dist a b) :
    ∃ G : TF P K, G.Modular ∧ G.pullCoeff (algebraMap ℚ K) = F := by
  classical
  let f := algebraMap ℚ K
  have finite (s : Finset P) :
      ∃ (g : TF P K) (p : P → P), g.Modular ∧ g.pullCoeff f = F.pull p ∧
        ∀ x ∈ s, p x = x := by
    let t := insert a (insert b s)
    let i : t := ⟨a, by simp [t]⟩
    let j : t := ⟨b, by simp [t]⟩
    let p (x : P) : t := if h : x ∈ t then ⟨x,h⟩ else i
    let : Nonempty (↥t) := ⟨i⟩
    have ep : 0 < (F.pull ((↑) : t → P)).dist i j := by simpa
    obtain ⟨g,m,q⟩ := extend_pos K (h.pull _) (ep.trans_le (TF.dist_le_full ..))
    refine ⟨_,(fun x ↦ p x),m.pull p,TF.ext (fun x ↦ ?_),?_⟩
    · change ((g.pullCoeff _).pull p) x = _
      rw [q, F.pull_pull]
    intro x hx
    simp [p,t,hx]
  choose g p m q hp using finite
  let u : Ultrafilter (Finset P) := Ultrafilter.of atTop
  have lim : Tendsto (fun s ↦ (g s).pullCoeff f) ↑u (𝓝 F) := by
    have e x : ∀ᶠ s in atTop, p s x = id x := by
      filter_upwards [eventually_ge_atTop {x}] with s hs using hp s x (hs (by simp))
    simpa [q] using (tendsto_pull F _ _ e).mono_left (Ultrafilter.of_le _)
  obtain ⟨G,hG,lG⟩ := modular_limit u g (Eventually.of_forall m) (fun x y ↦ by
    obtain ⟨r,hr⟩ := exists_gt (F.dist x y)
    refine ⟨r,?_⟩
    simpa only [Function.comp_def, TF.pullCoeff_dist] using
      (((TF.continuous_dist x y).tendsto _).comp lim).eventually (ge_mem_nhds hr))
  exact ⟨_,hG,tendsto_nhds_unique (((TF.continuous_pullCoeff f).tendsto G).comp lG) lim⟩

lemma flat_extend [MetricSpace P] [Nontrivial P] (h : HasFlat P ℚ) : HasFlat P K := by
  obtain ⟨_,m,d⟩ := h
  obtain ⟨x,y,e⟩ := exists_pair_ne P
  obtain ⟨G,hG,q⟩ := extend K m (a := x) (b := y) (by rw [d]; exact dist_pos.mpr e)
  exact ⟨G,hG,funext fun _ ↦ funext fun _ ↦ by rw [← d, ← q, TF.pullCoeff_dist]⟩

end BSD.Flat.Lift

/-! ## Minimal flats -/

namespace BSD.Flat.Lift

open Set _root_.Filter Filter Topology

variable {P Q E K : Type} [Field K]

section
variable [Dist P]

structure MinFlat (F : TF P K) : Prop where
  mod : F.Modular
  dist : F.Realizes
  min : ∀ G : TF P K, G.Modular → G.Realizes → G.real ≤ F.real → G.real = F.real

lemma flat_limit {α : Type*} (u : Ultrafilter α) (g : α → TF P K)
    (m : ∀ i, (g i).Modular)
    (d : ∀ x y, Tendsto (fun i ↦ (g i).dist x y) ↑u (𝓝 (dist x y))) :
    ∃ G : TF P K, G.Modular ∧ G.Realizes ∧ ∀ t, Tendsto (fun i ↦ (g i).real t) ↑u (𝓝 (G.real t)) := by
  obtain ⟨G,h,l⟩ := modular_limit u g (Eventually.of_forall m)
    (fun x y ↦ let ⟨r,hr⟩ := exists_gt (dist x y); ⟨r,(d x y).eventually (ge_mem_nhds hr)⟩)
  exact ⟨G,h,fun x y ↦ tendsto_nhds_unique (((TF.continuous_dist ..).tendsto _).comp l) (d x y),
    fun t ↦ ((TF.continuous_real t).tendsto _).comp l⟩

lemma exists_minFlat (h : HasFlat P K) : ∃ F : TF P K, MinFlat F := by
  let : Preorder (TF P K) := Preorder.lift (fun G ↦ OrderDual.toDual G.real)
  obtain ⟨F,m,d⟩ := h
  refine (zorn_le_nonempty₀ {G : TF P K | G.Modular ∧ G.Realizes}
    ?_ F ⟨m,fun x y ↦ by rw [d]⟩).elim
      (fun G ⟨_,⟨mg,dg⟩,mi⟩ ↦ ⟨G,mg,dg,fun _ h g e ↦ le_antisymm e (mi ⟨h,g⟩ e)⟩)
  intro c hc ch z hz
  let : Nonempty c := ⟨⟨z,hz⟩⟩
  let : IsDirectedOrder c := ⟨fun i j ↦
    let ⟨k,hk,h⟩ := ch.directedOn i i.2 j j.2; ⟨⟨k,hk⟩,h⟩⟩
  obtain ⟨G,mg,dg,l⟩ := flat_limit (Ultrafilter.of (atTop (α := c))) Subtype.val (fun i ↦ (hc i.2).1)
    (fun x y ↦ tendsto_const_nhds.congr (fun i ↦ ((hc i.2).2 x y).symm))
  exact ⟨G,⟨mg,dg⟩,fun i hi t ↦ le_of_tendsto (l t) (Eventually.filter_mono (Ultrafilter.of_le _)
    ((eventually_ge_atTop (⟨i,hi⟩ : c)).mono (fun _ h ↦ h t)))⟩

lemma MinFlat.tests {F : TF P K} (h : MinFlat F) (t : Ten P K) {r} (hr : r < F.real t) :
    ∃ (A : Finset (Ten P K)) (B : Finset P) (δ : ℝ), 0 < δ ∧
      ∀ G : TF P K, G.Modular →
        (∀ a ∈ A, G.real a ≤ F.real a + δ) →
        (∀ x ∈ B, ∀ y ∈ B, |G.dist x y - Dist.dist x y| ≤ δ) →
        r < G.real t := by
  classical
  by_contra! bad
  let I := Finset (Ten P K) × Finset P × ℕ
  let u : Ultrafilter I := Ultrafilter.of atTop
  let e (i : I) := 1 / ((i.2.2 : ℝ)+1)
  have pr : Tendsto (fun i : I ↦ i.2.2) atTop atTop := tendsto_atTop.mpr
    (fun k ↦ (eventually_ge_atTop ((∅,∅,k) : I)).mono (fun _ h ↦ h.2.2))
  have lim : Tendsto e ↑u (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      pr).mono_left (Ultrafilter.of_le _)
  choose g m p d lt using fun i : I ↦ bad i.1 i.2.1 (e i) (by unfold e; positivity)
  obtain ⟨G,hg,dg,l⟩ := flat_limit u g m (fun x y ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ lim)
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((∅,{x,y},0) : I)] with i hi
    exact d i x (hi.2.1 (by simp)) y (hi.2.1 (by simp)))
  have hp : G.real ≤ F.real := by
    intro a
    rw [← add_zero (F.real a)]
    refine le_of_tendsto_of_tendsto (l a) (tendsto_const_nhds.add lim)
      (Eventually.filter_mono (Ultrafilter.of_le _) ?_)
    filter_upwards [eventually_ge_atTop (({a},∅,0) : I)] with i hi using p i a (hi.1 (by simp))
  rw [← h.min G hg dg hp] at hr
  exact hr.not_ge (le_of_tendsto' (l t) lt)

end

lemma price_const {F : TF P K} (h : F.Triv) (t : Ten Q K) (p : P) :
    F.real (t.push (fun _ ↦ p)) = 0 := by
  refine le_antisymm ((h.real_bound _ (s := {p}) ?_).trans ?_) (h.real_nonneg _)
  · exact H.Format.On.map t.on_support (fun _ _ ↦ by simp)
  · rw [F.width_singleton, zero_mul]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : TF E K}

lemma MinFlat.mix (h : MinFlat F) {r : ℝ} (hr : 0 < r) (e : r ≤ 1) (z : E)
    (t : Ten E K) :
    F.real (t.push (fun x ↦ r • x + (1-r) • z)) = r * F.real t := by
  let f (x : E) := r • x + (1-r) • z
  let G := (F.pull f).scale r⁻¹ (by positivity)
  have d : G.Realizes := by
    intro x y
    simp [G, f, h.dist _ _, dist_smul₀, abs_of_pos hr, hr.ne']
  have p : G.real ≤ F.real := by
    intro t
    dsimp only [G]
    rw [TF.scale_real, TF.pull_real, inv_mul_le_iff₀ hr]
    have hv := h.dist.convex t (x := fun _ ↦ z) (y := id) (z := f) ⟨hr.le,e⟩
    rw [price_const h.mod.triv, Ten.push_id, mul_zero, zero_add] at hv
    refine hv (fun x ↦ ?_)
    constructor
    · simp only [id_eq, dist_eq_norm]
      rw [show z - f x = r • (z-x) by dsimp [f]; module, norm_smul, Real.norm_of_nonneg hr.le]
    · simp only [id_eq, dist_eq_norm]
      rw [show f x - x = (1-r) • (z-x) by dsimp [f]; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr e)]
  have m := h.min G ((h.mod.pull f).scale _ _) d p
  rw [← congrFun m t]
  simp [G, f, hr.ne']

lemma MinFlat.dilate (h : MinFlat F) {r : ℝ} (hr : 0 < r) (t : Ten E K) :
    F.real (t.push (fun x ↦ r • x)) = r * F.real t := by
  rcases le_total r 1 with e|e
  · simpa using h.mix hr e 0 t
  · have m := h.mix (inv_pos.mpr hr) (inv_le_one_of_one_le₀ e) 0
      (t.push (fun x ↦ r • x))
    simp only [Ten.push_push, smul_zero, add_zero, inv_smul_smul₀ hr.ne'] at m
    rw [show (fun x : E ↦ x) = id from rfl, Ten.push_id] at m
    rw [m, mul_inv_cancel_left₀ hr.ne']

lemma MinFlat.translate (h : MinFlat F) (t : Ten E K) (v : E) :
    F.real (t.push (fun x ↦ x + v)) = F.real t := by
  have m := h.mix (by norm_num : (0:ℝ)<1/2) (by norm_num) v t
  apply mul_left_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0)
  rw [← h.dilate (by norm_num : (0:ℝ)<1/2), Ten.push_push]
  simpa only [smul_add, show (1:ℝ)-1/2=1/2 by norm_num] using m

end BSD.Flat.Lift

end OAI.NumberTheory.BirchSwinnertonDyer
