module

public import OAI.ArithmeticGeometry.Langlands.FF.Build.Raw
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Analysis.Normed.Group.Completion

/-!
# Construction of the annulus rings

Complete the raw model. Verify the core API and the Witt interface.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open UniformSpace UniformSpace.Completion
open NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

variable (p R I) in
abbrev C := Completion (Raw p R I)

instance : UniformContinuousConstSMul ℚ_[p] (Raw p R I) :=
  uniformContinuousConstSMul_of_continuousConstSMul ..

def inclusion : Raw p R I →ₐ[ℚ_[p]] C p R I where
  __ := coeRingHom
  commutes' _ := rfl

instance : ContinuousSMul ℚ_[p] (C p R I) where
  continuous_smul := by
    have h : Continuous (algebraMap ℚ_[p] (C p R I)) :=
      (continuous_coe _).comp Raw.continuous_padic
    simp only [Algebra.smul_def]
    exact (h.comp continuous_fst).mul continuous_snd

instance : IsUltrametricDist (C p R I) where
  dist_triangle_max x y z := induction_on₃ x y z
    (by exact isClosed_le (by fun_prop) (by fun_prop)) fun x y z => by
      simpa using IsUltrametricDist.dist_triangle_max x y z

open Classical in
def radius (I : Region) (s : ℝ) := if s ∈ I then s else I.nonempty.choose

variable {s t : ℝ}

lemma radius_mem : radius I s ∈ I := by
  unfold radius
  split
  · assumption
  · exact I.nonempty.choose_spec

def g (s : ℝ) : C p R I → ℝ :=
  Completion.extension (Raw.g (radius I s))

@[fun_prop]
lemma continuous_g (s : ℝ) : Continuous (g s : C p R I → ℝ) := continuous_extension

lemma g_coe' (s) (x : Raw p R I) : g s (x : C p R I) = Raw.g (radius I s) x :=
  extension_coe (Raw.uniformContinuous_g radius_mem) _

lemma g_coe (hs : s ∈ I) (x : Raw p R I) : g s (x : C p R I) = Raw.g s x := by
  rw [g_coe', radius, ite_eq_left hs]

lemma dist_g_le (s : ℝ) (x y : C p R I) : dist (g s x) (g s y) ≤ g s (x-y) :=
  induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
    rw [← coe_sub, g_coe', g_coe', g_coe']
    exact Raw.dist_g_le radius_mem x y

lemma g_zero (s) : g s (0 : C p R I) = 0 := by
  rw [← coe_zero, g_coe', Raw.g_zero radius_mem]

lemma g_one (s) : g s (1 : C p R I) = 1 := by
  rw [← coe_one, g_coe', Raw.g, map_one, Bounded.gauss_one (I.pos radius_mem)]

instance : Nontrivial (C p R I) where
  exists_pair_ne := ⟨0, 1, fun e => zero_ne_one' ℝ (by rw [← g_zero (p := p) (R := R) (I := I) 1,
    e, g_one])⟩

lemma g_le_max {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ I)
    (h : a ≤ s) (h' : ¬ I.plus → s ≤ b)
    (x : C p R I) : g s x ≤ max (g a x) (g b x) :=
  induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun x => by
    rw [g_coe hs, g_coe ha, g_coe hb]
    exact Raw.g_le_max ha hb h h' _

lemma continuousOn_g (x : C p R I) :
    ContinuousOn (fun s => g s x) I.carrier := by
  intro s hs
  have lower : ∃ a ∈ I, a ≤ s ∧ ∀ᶠ t in 𝓝[I.carrier] s, a ≤ t := by
    by_cases h : ∃ a ∈ I, a < s
    · obtain ⟨a, ha, h⟩ := h
      exact ⟨a, ha, h.le, mem_nhdsWithin_of_mem_nhds (le_mem_nhds h)⟩
    push Not at h
    exact ⟨s, hs, le_rfl, eventually_mem_nhdsWithin.mono h⟩
  have upper : ∃ b ∈ I, s ≤ b ∧ ∀ᶠ t in 𝓝[I.carrier] s, t ≤ b := by
    by_cases h : ∃ b ∈ I, s < b
    · obtain ⟨b, hb, h⟩ := h
      exact ⟨b, hb, h.le, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)⟩
    push Not at h
    exact ⟨s, hs, le_rfl, eventually_mem_nhdsWithin.mono h⟩
  obtain ⟨a, ha, has, ha'⟩ := lower
  obtain ⟨b, hb, hsb, hb'⟩ := upper
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/3 := by positivity
  have ho : IsOpen {y | max (g a (x-y)) (g b (x-y)) < ε/3} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨y, hy⟩ := denseRange_coe.exists_mem_open ho
    ⟨x, by simpa only [Set.mem_ofPred, sub_self, g_zero, max_self] using he'⟩
  have e (t) (ht : t ∈ I) (hat : a ≤ t) (htb : t ≤ b) :
      dist (g t x) (g t (y : C p R I)) < ε/3 :=
    (dist_g_le ..).trans_lt ((g_le_max ha hb ht hat (fun _ => htb) _).trans_lt hy)
  have ct : ContinuousOn (fun s => g s (y : C p R I)) I.carrier :=
    ((Bounded.continuousOn_gauss (Raw.val y)).mono (fun _ h => I.pos h)).congr
      (fun _ h => g_coe h _)
  filter_upwards [ha', hb', eventually_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (ct s hs) _ he'] with t hat htb ht hd
  rw [← add_thirds ε]
  refine (dist_triangle4 _ (g t (y : C p R I)) (g s (y : C p R I)) _).trans_lt ?_
  exact add_lt_add (add_lt_add (e t ht hat htb) hd) (by rw [dist_comm]; exact e s hs has hsb)

lemma g_convex (x : C p R I) {a b : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    g (a * s + b * t) x ≤ (g s x) ^ a * (g t x) ^ b :=
  induction_on x (isClosed_le (continuous_g _) <|
    ((continuous_g _).rpow_const (fun _ => .inr ha)).mul
    ((continuous_g _).rpow_const (fun _ => .inr hb))) fun x => by
      have h : a * s + b * t ∈ I := I.ordConnected.convex hs ht ha hb hab
      rw [g_coe h, g_coe hs, g_coe ht]
      exact Bounded.gauss_logConvex (I.pos hs) (I.pos ht) ha hb hab _

lemma norm_upper {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ I, ∃ b ∈ I, ∀ x : C p R I, ‖x‖ ≤ max ε (max (g a x) (g b x)) := by
  obtain ⟨a, ha, b, hb, h⟩ := Raw.norm_upper (p := p) (R := R) (I := I) he
  exact ⟨a, ha, b, hb, fun x => induction_on x (isClosed_le (by fun_prop) (by fun_prop))
    fun x => by rw [norm_coe, g_coe ha, g_coe hb]; exact h x⟩

lemma tends_zero {l : Filter (C p R I)}
    (h : ∀ s ∈ I, Tendsto (g s) l (𝓝 0)) : l ≤ 𝓝 0 := by
  refine tendsto_id'.mp (Metric.tendsto_nhds.mpr fun ε he => ?_)
  obtain ⟨a, ha, b, hb, bound⟩ := norm_upper (p := p) (R := R) (I := I) (half_pos he)
  filter_upwards [(h a ha).eventually (gt_mem_nhds he), (h b hb).eventually (gt_mem_nhds he)]
    with x h₁ h₂
  rw [id_eq, dist_zero_right]
  exact (bound _).trans_lt (max_lt (half_lt_self he) (max_lt h₁ h₂))

lemma g_nonneg (s) (x : C p R I) : 0 ≤ g s x :=
  induction_on x (isClosed_le continuous_const (continuous_g _)) fun _ => by
    rw [g_coe']; exact Raw.g_nonneg radius_mem _

lemma g_radius (s) (x : C p R I) : g (radius I s) x = g s x :=
  induction_on x (isClosed_eq (continuous_g _) (continuous_g _)) fun _ => by
    rw [g_coe radius_mem, g_coe' s]

lemma g_zero_propagates {x : C p R I} (hs : s ∈ I) (h : g s x = 0) (ht : t ∈ I) :
    g t x ≤ 0 := by
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ 0 ≤ 1-a :=
    (eventually_mem_nhdsWithin.and
      ((ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).mono
        (fun _ ha => ⟨ha.1, sub_nonneg.mpr ha.2⟩)
  have hab (a : ℝ) : a+(1-a) = 1 := by abel
  have ct : Tendsto (fun a => a*s+(1-a)*t) (𝓝[>] (0 : ℝ)) (𝓝[I.carrier] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ev.mono fun a ha =>
      I.ordConnected.convex hs ht ha.1.le ha.2 (hab a)⟩
    have hi : Tendsto (fun a => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const s).add ((tendsto_const_nhds (x := 1)).sub hi |>.mul_const t)
  refine le_of_tendsto ((continuousOn_g x t ht).tendsto.comp ct) (ev.mono fun a ha => ?_)
  exact (g_convex x hs ht ha.1.le ha.2 (hab a)).trans_eq
    (by rw [h, Real.zero_rpow ha.1.ne', zero_mul])

lemma g_pos (s) (x : C p R I) (hx : x ≠ 0) : 0 < g s x := by
  by_contra! he
  obtain ⟨ε, hε, hε'⟩ := exists_between (norm_pos_iff.mpr hx)
  obtain ⟨a, ha, b, hb, bound⟩ := norm_upper (p := p) (R := R) (I := I) hε
  have h (t) (ht : t ∈ I) : g t x ≤ ε :=
    (g_zero_propagates radius_mem ((g_radius s x).trans (he.antisymm (g_nonneg ..))) ht).trans hε.le
  exact hε'.not_ge ((bound x).trans (max_le le_rfl (max_le (h a ha) (h b hb))))

lemma dist_le_iff [hi : I.IsBounded] (x y : C p R I) (r : ℝ) :
    dist x y ≤ r ↔ ∀ s ∈ I, g s (x - y) ≤ r := by
  obtain ⟨lo, a, ha, b, hb, up⟩ := (Raw.good (p := p) (R := R) (I := I)).bounded hi
  rw [dist_eq_norm]
  generalize x - y = z
  constructor
  · intro h s hs
    exact le_trans (induction_on (p := fun z => g s z ≤ ‖z‖) z
      (isClosed_le (continuous_g _) continuous_norm)
      (fun z => by rw [g_coe hs, norm_coe]; exact lo s hs z)) h
  · intro h
    have : ‖z‖ ≤ max (g a z) (g b z) :=
      induction_on z (isClosed_le continuous_norm (by fun_prop)) fun z => by
        rw [norm_coe, g_coe ha, g_coe hb]; exact up z
    exact this.trans (max_le (h a ha) (h b hb))

def teich (x : R) : C p R I := inclusion (Raw.teich x)

lemma dense_teich : Dense (Submodule.span ℚ_[p]
    (teich (I := I) '' {x : R | I.plus → ‖x‖ ≤ 1}) : Set (C p R I)) := by
  intro x
  induction x using induction_on with
  | hp => exact isClosed_closure
  | ih x =>
    let d := (Raw.val x).digit
    have hd (i) : I.plus → ‖d i‖ ≤ 1 := fun hi => mem_base.mp (Raw.mem_base x) hi i
    let f (K : Finset ℤ) : Raw p R I := ∑ i ∈ K, (p : ℚ_[p])^i • Raw.teich (d i)
    have h : Tendsto f atTop (𝓝 x) := by
      refine tendsto_sub_nhds_zero_iff.mp <| Raw.tendsto_zero.mpr fun s hs =>
        (Bounded.tendsto_sum_digit (I.pos hs) (Raw.val x)).congr fun K => ?_
      rw [← Raw.g_neg hs, neg_sub, Raw.g]
      simp only [f, map_sub, map_sum, map_smul, Raw.val_teich _ (hd _), d]
    have hc : Continuous (inclusion : Raw p R I →ₐ[ℚ_[p]] C p R I) := continuous_coe _
    refine mem_closure_of_tendsto ((hc.tendsto _).comp h) (Eventually.of_forall fun K => ?_)
    rw [SetLike.mem_coe, Function.comp_apply]
    unfold f
    rw [map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hd i, rfl⟩))

lemma g_neg (s) (x : C p R I) : g s (-x) = g s x :=
  induction_on x (isClosed_eq (by fun_prop) (continuous_g _)) fun x => by
    rw [← coe_neg, g_coe', g_coe']
    exact Raw.g_neg radius_mem _

lemma g_add (s) (x y : C p R I) : g s (x+y) ≤ max (g s x) (g s y) :=
  induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
    rw [← coe_add, g_coe', g_coe', g_coe']
    exact Raw.g_add radius_mem x y

lemma g_mul_le (s) (x y : C p R I) : g s (x*y) ≤ g s x * g s y :=
  induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
    rw [← coe_mul, g_coe', g_coe', g_coe']
    exact Raw.g_mul_le radius_mem x y

lemma g_smul (s) (a : ℚ_[p]) (x : C p R I) : g s (a • x) = ‖a‖ * g s x :=
  induction_on x (isClosed_eq ((continuous_g _).comp (continuous_const_smul a))
    (by fun_prop)) fun x => by
      rw [← coe_smul, g_coe', g_coe']
      exact Raw.g_smul radius_mem a x

lemma g_pow (s) (x : C p R I) (n : ℕ) : g s (x^n) = g s x ^ n :=
  induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by
    rw [show (x : C p R I)^n = ↑(x^n) from (map_pow inclusion x n).symm,
      g_coe', g_coe', Raw.g, map_pow]
    exact Bounded.gauss_pow (I.pos radius_mem) _ _

lemma g_mul [NormMulClass R] (s) (x y : C p R I) : g s (x*y) = g s x * g s y :=
  induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by
    rw [← coe_mul, g_coe', g_coe', g_coe', Raw.g, map_mul]
    exact Bounded.gauss_mul (I.pos radius_mem) _ _

variable (p R I) in
def obj : Annulus p R I where
  Carrier := C p R I
  gauss := g
  gauss_nonneg := g_nonneg
  gauss_zero := g_zero
  gauss_neg := g_neg
  gauss_one := g_one
  gauss_add := g_add
  gauss_mul_le := g_mul_le
  gauss_smul := g_smul
  gauss_pow := g_pow
  gauss_mul := g_mul
  gauss_pos := g_pos
  continuous_gauss := continuous_g
  continuousOn_gauss := continuousOn_g
  gauss_logConvex x := g_convex x
  gauss_antitone h x _ _ hs ht hst :=
    (g_le_max hs hs ht hst (fun hn => (hn h).elim) x).trans_eq (max_self _)
  tends_zero := tends_zero
  dist_le_iff := dist_le_iff
  teich := teich
  teich_zero := by
    rw [teich, ← map_zero inclusion]
    apply congrArg inclusion
    apply Raw.val_injective
    rw [Raw.val_teich _ (by simp), map_zero, map_zero]
  teich_one := by
    rw [teich, ← map_one inclusion]
    apply congrArg inclusion
    apply Raw.val_injective
    rw [Raw.val_teich _ (by simp), map_one, map_one]
  teich_mul x y hx hy := by
    have hxy (hi) : ‖x * y‖ ≤ 1 :=
      (norm_mul_le x y).trans ((mul_le_of_le_one_left (norm_nonneg _) (hx hi)).trans (hy hi))
    unfold teich
    rw [← map_mul]
    apply congrArg inclusion
    apply Raw.val_injective
    rw [map_mul, Raw.val_teich _ hx, Raw.val_teich _ hy, Raw.val_teich _ hxy, map_mul]
  gauss_teich hs x hx := (g_coe hs _).trans (by
    rw [Raw.g, Raw.val_teich _ hx, Bounded.gauss_teich (I.pos hs)])
  continuous_teich := (continuous_coe _).comp Raw.continuous_teich
  dense_teich := dense_teich

section Functorial

variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
variable {J : Region} {c : ℝ} (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)
  (h : Region.Fits c I J)

def transport : C p R I →ₐ[ℚ_[p]] C p S J where
  __ := mapRingHom (Raw.transport f hf h).toRingHom (Raw.continuous_transport f hf h)
  commutes' r := by
    change mapRingHom _ _ (algebraMap _ (Raw p R I) r : C p R I) = _
    rw [mapRingHom_coe]
    exact congrArg inclusion ((Raw.transport f hf h).commutes r)

lemma transport_coe (x : Raw p R I) :
    transport f hf h (x : C p R I) = ↑(Raw.transport f hf h x) :=
  mapRingHom_coe (f := (Raw.transport f hf h).toRingHom) (Raw.continuous_transport f hf h) x

lemma continuous_transport : Continuous (transport (p := p) f hf h) := continuous_map

lemma transport_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    transport (p := p) f hf h (teich x) = teich (f x) := by
  refine (transport_coe f hf h _).trans (congrArg inclusion (Raw.val_injective ?_))
  have hx' (hj) : ‖f x‖ ≤ 1 :=
    (hf x).trans (Real.rpow_le_one (norm_nonneg _) (hx (h.2 hj)) h.pos.le)
  rw [Raw.val_transport, Raw.val_teich _ hx, Raw.val_teich _ hx', Bounded.transport_teich]

lemma g_transport_le (hs : s ∈ J) (x : C p R I) :
    g s (transport f hf h x) ≤ g (s*c) x :=
  induction_on x (isClosed_le ((continuous_g _).comp (continuous_transport ..))
    (continuous_g _)) fun x => by
      rw [transport_coe, g_coe hs, g_coe (h.1 _ hs)]
      exact Raw.g_transport_le f hf h hs x

lemma g_transport_eq (he : ∀ x, ‖f x‖ = ‖x‖ ^ c) (hs : s ∈ J) (x : C p R I) :
    g s (transport f hf h x) = g (s*c) x :=
  induction_on x (isClosed_eq ((continuous_g _).comp (continuous_transport ..))
    (continuous_g _)) fun x => by
      rw [transport_coe, g_coe hs, g_coe (h.1 _ hs)]
      exact Bounded.gauss_transport_eq (J.pos hs) h.pos f hf he _

def functorial : Functorial (obj p R I) (obj p S J) c f where
  map := transport f hf h
  continuous_map := continuous_transport ..
  map_teich := transport_teich f hf h
  gauss_map_le := g_transport_le f hf h
  gauss_map_eq he := g_transport_eq f hf h he

end Functorial

local instance theory : Theory where
  obj := obj
  functorial _ _ := fun _ => functorial

variable (p R I) in
def wittMap : WittMap p R I where
  embed := inclusion.comp Raw.equiv.toAlgHom
  gauss_embed hs x := g_coe hs (Raw.equiv x)
  embed_teich x hx := congrArg inclusion (by
    change Raw.equiv (base.teich p I x hx) = Raw.teich x
    rw [Raw.teich, dite_eq_left hx])

theorem exists_core : ∃ T : Theory, Nonempty (@WittData T) := ⟨theory, ⟨⟨wittMap⟩⟩⟩

end OAI.ArithmeticGeometry.Langlands.FF.Build
