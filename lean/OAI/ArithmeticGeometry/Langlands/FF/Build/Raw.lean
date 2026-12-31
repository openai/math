module

public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Raw bounded-vector algebra and metric

We retain the subalgebra `base` as a separate type `Raw`. We equip it
with a translation-invariant ultrametric, the maximum of endpoint norms
in the bounded case and a supremum of truncated norms in general. This
will let us use ordinary metric completion for the annulus rings.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

variable (p R I) in
def Raw := ↥(base p R I)

namespace Raw

instance : CommRing (Raw p R I) := inferInstanceAs (CommRing (base p R I))
instance : Algebra ℚ_[p] (Raw p R I) := inferInstanceAs (Algebra ℚ_[p] (base p R I))

def equiv : base p R I ≃ₐ[ℚ_[p]] Raw p R I := AlgEquiv.refl

def val : Raw p R I →ₐ[ℚ_[p]] Bounded p R := (base p R I).val

lemma mem_base (x : Raw p R I) : val x ∈ base p R I := (equiv.symm x).2

lemma val_injective : Function.Injective (val (I := I) (p := p) (R := R)) :=
  Subtype.val_injective

def g (s : ℝ) (x : Raw p R I) : ℝ := (val x).gauss s

variable {a b s : ℝ}

lemma g_zero (hs : s ∈ I) : g s (0 : Raw p R I) = 0 := by
  rw [g, map_zero, Bounded.gauss_zero (I.pos hs)]

lemma g_nonneg (hs : s ∈ I) (x : Raw p R I) : 0 ≤ g s x :=
  Bounded.gauss_nonneg (I.pos hs) _

lemma g_pos (hs : s ∈ I) {x : Raw p R I} (hx : x ≠ 0) : 0 < g s x :=
  Bounded.gauss_pos (I.pos hs) _ ((map_ne_zero_iff _ val_injective).mpr hx)

lemma g_add (hs : s ∈ I) (x y : Raw p R I) : g s (x + y) ≤ max (g s x) (g s y) := by
  rw [g, map_add]
  exact Bounded.gauss_add (I.pos hs) _ _

lemma g_neg (hs : s ∈ I) (x : Raw p R I) : g s (-x) = g s x := by
  rw [g, map_neg, Bounded.gauss_neg (I.pos hs)]
  rfl

lemma g_le_max (ha : a ∈ I) (hb : b ∈ I) (h : a ≤ s) (h' : ¬ I.plus → s ≤ b)
    (x : Raw p R I) :
    g s x ≤ max (g a x) (g b x) := by
  refine Bounded.gauss_le fun i => ?_
  have hp : 0 ≤ (p : ℝ)^(-i) := (zpow_pos (p_pos p) _).le
  by_cases hc : ‖(val x).digit i‖ ≤ 1
  · refine (le_trans ?_ (Bounded.weight_le_gauss (I.pos ha) (val x) i)).trans (le_max_left ..)
    unfold Bounded.weight
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hc (I.pos ha).le h) hp
  have hs : s ≤ b := h' (fun hi => hc (FF.mem_base.mp (mem_base x) hi i))
  refine (le_trans ?_ (Bounded.weight_le_gauss (I.pos hb) (val x) i)).trans (le_max_right ..)
  unfold Bounded.weight
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hc) hs) hp

/-- Conditions on a metrizing gauge. -/
structure Good (d : Raw p R I → ℝ) : Prop where
  zero : d 0 = 0
  add (x y) : d (x+y) ≤ max (d x) (d y)
  neg (x) : d (-x) = d x
  lower {s : ℝ} (hs : s ∈ I) : ∃ ε > 0, ∀ x, min ε (g s x) ≤ d x
  upper {ε : ℝ} (he : 0 < ε) : ∃ a ∈ I, ∃ b ∈ I, ∀ x, d x ≤ max ε (max (g a x) (g b x))
  bounded (h : I.IsBounded) :
    (∀ s ∈ I, ∀ x, g s x ≤ d x) ∧ ∃ a ∈ I, ∃ b ∈ I, ∀ x, d x ≤ max (g a x) (g b x)

private lemma add_max (ha : a ∈ I) (hb : b ∈ I) (x y : Raw p R I) :
    max (g a (x+y)) (g b (x+y)) ≤ max (max (g a x) (g b x)) (max (g a y) (g b y)) := by
  rw [max_max_max_comm]
  exact max_le_max (g_add ha x y) (g_add hb x y)

private lemma endpoints (I : Region) :
    ∃ a b : ℕ → I.carrier, Antitone a ∧ Monotone b ∧ (∀ n, a n ≤ b n) ∧
      ∀ s : I.carrier, ∃ n, a n ≤ s ∧ s ≤ b n := by
  have := I.ordConnected
  have := I.nonempty.coe_sort
  obtain ⟨a, ha, ha'⟩ := exists_seq_antitone_tendsto_atTop_atBot I.carrier
  obtain ⟨b, hb, hb'⟩ := exists_seq_monotone_tendsto_atTop_atTop I.carrier
  obtain ⟨s₀⟩ := I.nonempty.coe_sort
  refine ⟨fun n => min s₀ (a n), fun n => max s₀ (b n),
    antitone_const.min ha, monotone_const.max hb,
    fun _ => (min_le_left ..).trans (le_max_left ..), fun s => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((ha'.eventually (eventually_le_atBot s)).and
    (hb'.eventually (eventually_ge_atTop s))).exists
  exact ⟨n, (min_le_right ..).trans hn, hn'.trans (le_max_right ..)⟩

lemma exists_good : ∃ d : Raw p R I → ℝ, Good d := by
  by_cases hi : I.IsBounded
  · obtain ⟨a, ha, b, hb, _, hab⟩ := hi.bounds
    have hall (s) (hs : s ∈ I) (x : Raw p R I) :=
      g_le_max ha hb (hab s hs).1 (hab s hs).2 x
    refine ⟨fun x => max (g a x) (g b x), ?_, add_max ha hb, ?_, ?_, ?_, ?_⟩
    · rw [g_zero ha, g_zero hb, max_self]
    · intro x; rw [g_neg ha, g_neg hb]
    · exact fun {s} hs => ⟨1, one_pos, fun x => (min_le_right ..).trans (hall s hs x)⟩
    · exact fun _ => ⟨_, ha, _, hb, fun _ => le_max_right ..⟩
    · exact fun _ => ⟨hall, _, ha, _, hb, fun _ => le_rfl⟩
  obtain ⟨a, b, ha, hb, hab, hall⟩ := endpoints I
  obtain ⟨r, anti, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let f (x : Raw p R I) (n : ℕ) := min (r n) (max (g (a n) x) (g (b n) x))
  have le (x n) : f x n ≤ ⨆ k, f x k := by
    refine le_ciSup (f := f x) ⟨r 0, ?_⟩ n
    rintro _ ⟨k, rfl⟩
    exact (min_le_left ..).trans (anti.antitone (Nat.zero_le k))
  refine ⟨fun x => ⨆ n, f x n, ?_, ?_, ?_, ?_, ?_, fun h => (hi h).elim⟩
  · have e (n) : f 0 n = 0 := by
      unfold f
      rw [g_zero (a n).property, g_zero (b n).property, max_self, min_eq_right (hr n).le]
    simp [e]
  · intro x y
    refine ciSup_le fun n => le_trans ?_ (max_le_max (le x n) (le y n))
    unfold f
    rw [← inf_sup_left]
    exact min_le_min le_rfl (add_max (a n).property (b n).property x y)
  · intro x
    exact iSup_congr fun n => by
      unfold f
      rw [g_neg (a n).property, g_neg (b n).property]
  · intro s hs
    obtain ⟨n, hs₁, hs₂⟩ := hall ⟨s, hs⟩
    exact ⟨r n, hr n, fun x =>
      (min_le_min le_rfl (g_le_max (a n).property (b n).property hs₁
        (fun _ => hs₂) x)).trans (le x n)⟩
  · intro ε he
    obtain ⟨n, hn⟩ := (hr'.eventually (gt_mem_nhds he)).exists
    refine ⟨_, (a n).property, _, (b n).property, fun x => ciSup_le fun k => ?_⟩
    rcases le_total k n with h | h
    · refine (min_le_right ..).trans (le_trans ?_ (le_max_right ..))
      exact max_le
        (g_le_max (a n).property (b n).property (ha h) (fun _ => (hab k).trans (hb h)) _)
        (g_le_max (a n).property (b n).property ((ha h).trans (hab k)) (fun _ => hb h) _)
    exact (min_le_left ..).trans ((anti.antitone h).trans
      ((le_of_lt hn).trans (le_max_left ..)))

def d : Raw p R I → ℝ := exists_good.choose
lemma good : Good (d (p := p) (R := R) (I := I)) := exists_good.choose_spec

lemma d_pos {x : Raw p R I} (hx : x ≠ 0) : 0 < d x := by
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨ε, he, hb⟩ := (good (p := p) (R := R)).lower hs
  exact (lt_min he (g_pos hs hx)).trans_le (hb x)

lemma d_nonneg (x : Raw p R I) : 0 ≤ d x := by
  by_cases hx : x = 0
  · rw [hx, good.zero]
  exact (d_pos hx).le

def addNorm : AddGroupNorm (Raw p R I) where
  toFun := d
  map_zero' := good.zero
  add_le' x y := (good.add x y).trans (max_le
    (le_add_of_nonneg_right (d_nonneg y)) (le_add_of_nonneg_left (d_nonneg x)))
  neg' := good.neg
  eq_zero_of_map_eq_zero' _ h := by_contradiction fun hx => (d_pos hx).ne' h

instance : NormedAddCommGroup (Raw p R I) :=
  AddGroupNorm.toNormedAddCommGroup addNorm

lemma norm_add (x y : Raw p R I) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := good.add x y


instance : IsUltrametricDist (Raw p R I) where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm]
    simpa using norm_add (x-y) (y-z)

lemma norm_lower (hs : s ∈ I) : ∃ ε > 0, ∀ x : Raw p R I, min ε (g s x) ≤ ‖x‖ :=
  good.lower hs

lemma norm_upper {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ I, ∃ b ∈ I, ∀ x : Raw p R I, ‖x‖ ≤ max ε (max (g a x) (g b x)) :=
  good.upper he

lemma g_sub (hs : s ∈ I) (x y : Raw p R I) :
    g s (x-y) ≤ max (g s x) (g s y) := by
  simpa [sub_eq_add_neg, g_neg hs] using g_add hs x (-y)

lemma dist_g_le (hs : s ∈ I) (x y : Raw p R I) :
    dist (g s x) (g s y) ≤ g s (x-y) := by
  have aux (x y : Raw p R I) : g s x - g s y ≤ g s (x-y) := by
    rw [sub_le_iff_le_add]
    exact (by simpa using g_add hs (x-y) y :
      g s x ≤ max (g s (x-y)) (g s y)).trans (max_le
        (le_add_of_nonneg_right (g_nonneg hs _)) (le_add_of_nonneg_left (g_nonneg hs _)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux x y, by rw [← g_neg hs (x-y), neg_sub]; exact aux y x⟩

lemma uniformContinuous_g (hs : s ∈ I) :
    UniformContinuous (g s : Raw p R I → ℝ) := by
  obtain ⟨ε, he, hb⟩ := norm_lower (p := p) (R := R) hs
  refine Metric.uniformContinuous_iff.mpr fun δ hd => ⟨min ε δ, lt_min he hd, ?_⟩
  intro x y h
  rw [dist_eq_norm] at h
  rcases min_lt_iff.mp ((hb _).trans_lt h) with h' | h'
  · exact (h'.not_ge (min_le_left ..)).elim
  exact (dist_g_le hs x y).trans_lt (lt_min_iff.mp h').2

lemma tendsto_zero {α : Type*} {l : Filter α} {f : α → Raw p R I} :
    Tendsto f l (𝓝 0) ↔ ∀ s ∈ I, Tendsto (fun x => g s (f x)) l (𝓝 0) := by
  refine ⟨fun h s hs => ?_, fun h => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  · simpa only [g_zero hs, Function.comp_def] using
      ((uniformContinuous_g hs).continuous.tendsto 0).comp h
  · obtain ⟨δ, hd, hd'⟩ := exists_between he
    obtain ⟨a, ha, b, hb, bound⟩ := norm_upper (p := p) (R := R) (I := I) hd
    filter_upwards [(h a ha).eventually (gt_mem_nhds he), (h b hb).eventually (gt_mem_nhds he)]
      with x h₁ h₂
    rw [dist_zero_right]
    exact (bound _).trans_lt (max_lt hd' (max_lt h₁ h₂))

lemma g_mul_le (hs : s ∈ I) (x y : Raw p R I) : g s (x*y) ≤ g s x * g s y := by
  rw [g, map_mul]
  exact Bounded.gauss_mul_le (I.pos hs) _ _

private lemma tendsto_mul_zero {α : Type*} {l : Filter α} {f h : α → Raw p R I} {x}
    (hf : Tendsto f l (𝓝 x)) (hh : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => f i * h i) l (𝓝 0) := by
  refine tendsto_zero.mpr fun s hs =>
    squeeze_zero (fun _ => g_nonneg hs _) (fun _ => g_mul_le hs _ _) ?_
  have h₁ := ((uniformContinuous_g hs).continuous.tendsto _).comp hf
  simpa only [Function.comp_def, mul_zero] using h₁.mul (tendsto_zero.mp hh s hs)

instance : IsTopologicalRing (Raw p R I) where
  continuous_mul := continuous_iff_continuousAt.mpr fun z => by
    have h₁ := continuous_fst.tendsto z
    have h₂ := continuous_snd.tendsto z
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    have ha := tendsto_mul_zero h₁ (tendsto_sub_nhds_zero_iff.mpr h₂)
    have hb := tendsto_mul_zero (tendsto_const_nhds (x := z.2)) (tendsto_sub_nhds_zero_iff.mpr h₁)
    rw [← add_zero (0 : Raw p R I)]
    refine (ha.add hb).congr (fun i => ?_)
    change i.1 * (i.2 - z.2) + z.2 * (i.1-z.1) = i.1*i.2 - z.1*z.2
    rw [mul_comm z.2, mul_sub, sub_mul]
    abel

lemma g_smul (hs : s ∈ I) (a : ℚ_[p]) (x : Raw p R I) :
    g s (a • x) = ‖a‖ * g s x := by
  rw [g, map_smul]
  exact Bounded.gauss_smul (I.pos hs) _ _

lemma continuous_padic :
    Continuous (algebraMap ℚ_[p] (Raw p R I)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero]
  intro s hs
  simpa only [Algebra.algebraMap_eq_smul_one, g_smul hs, norm_zero, zero_mul] using
    (continuous_norm (E := ℚ_[p])).tendsto 0 |>.mul_const (g s (1 : Raw p R I))

instance : ContinuousSMul ℚ_[p] (Raw p R I) where
  continuous_smul := by
    simp only [Algebra.smul_def]
    exact (continuous_padic.comp continuous_fst).mul continuous_snd

open Classical in
def teich (x : R) : Raw p R I :=
  if hx : I.plus → ‖x‖ ≤ 1 then equiv (base.teich p I x hx) else 0

lemma val_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    val (teich x : Raw p R I) = Bounded.teich p x := by
  rw [teich, dite_eq_left hx]
  rfl

lemma continuous_teich : Continuous (teich : R → Raw p R I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : I.plus → ‖x‖ ≤ 1
  · rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero]
    intro s hs
    refine (Bounded.tendsto_teich (p := p) (I.pos hs) x).congr' ?_
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    have hy' (hp : I.plus) : ‖y‖ ≤ 1 := by
      rw [← sub_add_cancel y x]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy.le (hx hp))
    rw [g, map_sub, val_teich _ hy', val_teich _ hx]
  · refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
    push Not at hx
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx.2)] with y hy
    have hn : ¬ (I.plus → ‖y‖ ≤ 1) := fun e => not_le_of_gt hy (e hx.1)
    rw [teich, dite_eq_right hn]

variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]

variable {J : Region} {c : ℝ} (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)
  (h : Region.Fits c I J)

def transport : Raw p R I →ₐ[ℚ_[p]] Raw p S J :=
  equiv.toAlgHom.comp (((Bounded.transport p h.pos f hf).comp val).codRestrict _
    (fun x => FF.mem_base.mpr (fun hp i => by
      rw [AlgHom.comp_apply, Bounded.digit_transport]
      exact (hf _).trans (Real.rpow_le_one (norm_nonneg _)
        (FF.mem_base.mp (mem_base x) (h.2 hp) _) h.pos.le))))

lemma val_transport (x : Raw p R I) :
    val (transport f hf h x) = Bounded.transport p h.pos f hf (val x) := rfl

lemma g_transport_le (hs : s ∈ J) (x : Raw p R I) :
    g s (transport f hf h x) ≤ g (s*c) x :=
  Bounded.gauss_transport_le (J.pos hs) h.pos f hf _

lemma continuous_transport :
    Continuous (transport (p := p) f hf h) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero]
  intro s hs
  exact squeeze_zero (fun _ => g_nonneg hs _) (fun _ => g_transport_le _ _ _ hs _)
    (tendsto_zero.mp tendsto_id _ (h.1 _ hs))

end Raw
end OAI.ArithmeticGeometry.Langlands.FF.Build
