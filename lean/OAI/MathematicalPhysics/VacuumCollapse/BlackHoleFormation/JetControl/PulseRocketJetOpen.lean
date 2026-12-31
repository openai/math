module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJetOpenAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Stability across the diagonal

Proves JetOpenAPI. The broad idea:

* Degree-7 polynomials suffice (elementary Hermite interpolation).
* For moving clusters of evaluation points, use Kergin-type
  interpolation to represent each control column at the cluster
  exactly by a polynomial. When a pair coalesces, use both points
  with multiplicity four; the polynomials then converge to the
  Taylor polynomial of degree seven.
* This reduces the task to a nonsingular linear algebra problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.Taylor _root_.Filter Topology
open scoped _root_.ContDiff

/-! ## Polynomial control -/

section

variable {d k : ℕ} {u v : V d} {f : V d → ℝ}

public theorem poly_single (hf : ContDiffAt ℝ k f u) :
    ∃ g, IsPoly k g ∧ EqJet k g f u := by
  have h := EqJet.cut (EqJet.refl hf).center.left
  refine ⟨fun z => cut k (fun y => f (u + y)) (-u + z),
    isPoly_cut.translate _, EqJet.of_center ?_⟩
  simpa only [neg_add_cancel_left] using h.symm

theorem separate (hne : u ≠ v) (hf : ContDiffAt ℝ k f u) :
    ∃ p, IsPoly (k + (k + 1)) p ∧ EqJet k p f u ∧ EqJet k p (fun _ => 0) v := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! he
    exact hne (funext he)
  let g (x : V d) := (x i - v i) ^ (k + 1)
  have hg : IsPoly (k + 1) g := by
    simpa using ((IsPoly.proj i).sub (.const (v i))).pow (k + 1)
  have hn : g u ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hi)
  obtain ⟨p, hp, hj⟩ := poly_single (hf.div hg.contDiffAt hn)
  refine ⟨_, hp.mul hg, (hj.mul (.refl hg.contDiffAt)).congr_right ?_, ?_⟩
  · filter_upwards [(hg.contDiff (k := 0)).continuous.continuousAt.eventually_ne hn]
      with x hx using (div_mul_cancel₀ _ hx).symm
  have hz : EqJet k g (fun _ => 0) v := by
    refine EqJet.of_tendsto_scale hg.contDiffAt contDiffAt_const fun z => ?_
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := ht.mul_const (z i ^ (k + 1))
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul, sub_zero]
    dsimp [g]
    rw [add_sub_cancel_left, mul_pow, pow_succ t, mul_assoc (t ^ k),
      inv_mul_cancel_left₀ (pow_ne_zero _ (show 0 < t from ht).ne')]
  simpa only [mul_zero] using (EqJet.refl hp.contDiffAt).mul hz

public theorem poly_pair {g : V d → ℝ} (hne : u ≠ v)
    (hf : ContDiffAt ℝ k f u) (hg : ContDiffAt ℝ k g v) :
    ∃ p, IsPoly (k + (k + 1)) p ∧ EqJet k p f u ∧ EqJet k p g v := by
  obtain ⟨p, hp, h₁, h₂⟩ := separate hne hf
  obtain ⟨q, hq, h₃, h₄⟩ := separate hne.symm hg
  exact ⟨_, hp.add hq, by simpa using h₁.add h₄, by simpa using h₂.add h₃⟩

open SmoothBranching.sph

public theorem sphere_reduction {P : Type*} (a : P → V 3 → ℝ) (i : Bool) (x : V 2) :
    Reduction k id a (param i x) (view a i) x :=
  transform contDiffAt_const one_ne_zero (contDiff_param i k).contDiffAt rfl
    (contDiffAt_proj i _ (by rw [denom_param]; exact (factor_pos x).ne'))
    (.of_forall (proj_param _)) (fun _ => .of_forall fun _ => (one_mul _).symm)

/-- Ambient degree-seven polynomials suffice to control spherical
seventh-order jets and pairs of third-order jets. -/
public theorem poly_sphere :
    OnSphere 7 3 (fun p : {f : V 3 → ℝ // IsPoly 7 f} => p.val) where
  single i x := by
    refine Single.transfer ?_ (sphere_reduction _ i x)
    intro f hf
    obtain ⟨p, hp, hj⟩ := poly_single hf
    exact ⟨⟨p, hp⟩, hj⟩
  paired i x j y hne := by
    refine Paired.transfer ?_ (sphere_reduction _ i x) (sphere_reduction _ j y)
    intro f hf g hg
    obtain ⟨p, hp, h⟩ := poly_pair hne hf hg
    exact ⟨⟨p, hp⟩, h⟩

end

/-!
## Interpolation at coalescing clusters

A Kergin-type construction at `n + 1` possibly repeated nodes. Given
convergence in Cⁿ as the cluster collapses, we get degree `n` polynomials
interpolating to orders specified by multiplicity and converging to the
Taylor polynomial of the limit function.

This is used to get jet persistence across the two-point collision
diagonal without quantitative singular-value bounds or the need for an
explicit compactification.
-/

section

open scoped SmoothBranching.FastInstances

variable {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι}

noncomputable def push (f : V d → E) (x : V d) (p : V d → V d →L[ℝ] E)
    (z : V d) : E :=
  f x + p z (z - x)

section

variable {p : V d → V d →L[ℝ] E} {f : V d → E} {x : V d}

lemma poly_push (hp : IsPoly n p) : IsPoly (n + 1) (push f x p) :=
  (IsPoly.const _).add (hp.bilinear (ContinuousLinearMap.id ℝ _)
    (IsPoly.id.sub (.const _)))

-- Adding x to the node list raises the matching order there by one
-- (even though the secant used here may have one less derivative).

lemma jet_push (hp : IsPoly n p) [CompleteSpace E]
    {k : ℕ} (hf : ContDiffAt ℝ k f x)
    (h : 0 < k → EqJet (k - 1) (segDeriv f x) p x) :
    EqJet k f (push f x p) x := by
  cases k with
  | zero => exact EqJet.of_zero hf (poly_push hp).contDiffAt (by simp [push])
  | succ k =>
    have hc : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually (by simp))
    refine EqJet.of_tendsto_scale hf (poly_push hp).contDiffAt fun v => ?_
    have hk : EqJet k _ _ _ := h (Nat.succ_pos k)
    have ht := (hk.tendsto_scale v).eval_const v
    rw [zero_apply] at ht
    have hs : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds (x := x) |>.add
        (hi.smul (tendsto_const_nhds (x := v)))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs.eventually (Metric.ball_mem_nhds x hr)] with t ht hb
    have he := segDeriv_apply_sub fun _ hz => hball
      ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hb hz)
    unfold push
    rw [← sub_sub, ← he, add_sub_cancel_left, ← sub_apply,
      map_smul, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀
        (show 0 < t from ht).ne', mul_one, smul_apply]

end

variable {f : ι → V d → E} {f₀ : V d → E} {x₀ : V d}

lemma at_node {y : ι → V d} (hf : TendsCAt n l f f₀ x₀)
    (hy : Tendsto y l (𝓝 x₀)) :
    ∀ᶠ i in l, ContDiffAt ℝ n (f i) (y i) :=
  (tendsto_id.prodMk hy).eventually (hf.eventually_contDiffAt le_rfl (by simp))

/-- Interpolate at a cluster. `s` lists labels of nodes with multiplicity;
`x a i` gives their locations. -/
public theorem kergin {α : Type*} [DecidableEq α]
    {x : α → ι → V d} [CompleteSpace E]
    (hf : TendsCAt n l f f₀ x₀)
    (hx : ∀ a, Tendsto (x a) l (𝓝 x₀))
    (s : List α) (hs : s.length = n + 1) :
    ∃ p : ι → V d → E, ∃ p₀ : V d → E,
      (∀ i, IsPoly n (p i)) ∧ IsPoly n p₀ ∧
      (∀ z, Tendsto (fun i => p i z) l (𝓝 (p₀ z))) ∧
      EqJet n f₀ p₀ x₀ ∧
      ∀ a k, k < s.count a → ∀ᶠ i in l, EqJet k (f i) (p i) (x a i) := by
  induction n generalizing E s with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hs
    refine ⟨fun i _ => f i (x a i), fun _ => f₀ x₀,
      fun _ => .const _, .const _, fun _ => hf.tendsto_apply (hx a),
      .of_zero hf.contDiffAt contDiffAt_const rfl, fun b k hk => ?_⟩
    obtain rfl : b = a := by by_contra h; simp [Ne.symm h] at hk
    obtain rfl : k = 0 := by simpa using hk
    filter_upwards [at_node hf (hx b)] with i hi using
      EqJet.of_zero hi contDiffAt_const rfl
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons a s =>
      have hs' : s.length = n + 1 := Nat.succ.inj hs
      have h : TendsCAt n l (fun i => segDeriv (f i) (x a i))
          (segDeriv f₀ x₀) x₀ := by
        refine (tendsCAt_const (hx a)).segDeriv (n := (n + 1 : ℕ)) tendsCAt_id
          ?_ (by simp) (by simp)
        rw [segment_same]; rintro _ rfl; exact hf
      obtain ⟨p, p₀, hp, hp₀, ht, hj₀, hj⟩ := ih h s hs'
      refine ⟨fun i => push (f i) (x a i) (p i), push f₀ x₀ p₀,
        fun i => poly_push (hp i), poly_push hp₀,
        fun z => (hf.tendsto_apply (hx a)).add
          (((continuous_fst.clm_apply continuous_snd).tendsto (p₀ z, z - x₀)).comp
            ((ht z).prodMk_nhds (tendsto_const_nhds.sub (hx a)))),
        jet_push hp₀ hf.contDiffAt (fun _ => hj₀),
        fun b k hk => ?_⟩
      by_cases hab : b = a
      · subst b
        rw [List.count_cons_self] at hk
        have hk' : k ≤ n + 1 := (Nat.le_of_lt_succ hk).trans
          (s.count_le_length.trans hs'.le)
        have hev : ∀ᶠ i in l, 0 < k → EqJet (k - 1) (segDeriv (f i) (x a i))
            (p i) (x a i) :=
          eventually_all.mpr fun hk0 => hj a (k - 1) (by omega)
        filter_upwards [at_node hf (hx a), hev] with i hi he using
          jet_push (hp i) (hi.of_le (Nat.cast_le.mpr hk')) he
      · rw [List.count_cons_of_ne (Ne.symm hab)] at hk
        have he : ∀ᶠ z in l ×ˢ 𝓝 x₀, segDeriv (f z.1) (x a z.1) z.2
            (z.2 - x a z.1) = f z.1 z.2 - f z.1 (x a z.1) :=
          (tendsto_fst.prodMk (((hx a).comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually
            (hf.of_le (by simp)).eventually_segDeriv
        filter_upwards [hj b k hk,
          (tendsto_id.prodMk (hx b)).eventually he.eventually_snd] with i hji hei
        refine ((EqJet.const (f i (x a i))).add
          (hji.clm_apply (EqJet.id.sub (.const (x a i))))).congr_left ?_
        filter_upwards [hei] with z hz
        dsimp only [id] at hz
        rw [hz, add_sub_cancel]

end

/-! ## Local persistence of jet control -/

section

variable {d k n : ℕ} {ι : Type*} {l : Filter ι}

-- A family of linear images fills the whole space eventually if
-- every vector is attainable as the limit of outputs.

lemma full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ι → E → Prop}
    (h : ∀ᶠ i in l, ∀ (m : ℕ) (x : Fin m → E), (∀ j, p i (x j)) →
      ∀ c : Fin m → ℝ, p i (∑ j, c j • x j))
    (ha : ∀ v, ∃ y, Tendsto y l (𝓝 v) ∧ ∀ᶠ i in l, p i (y i)) :
    ∀ᶠ i in l, ∀ v, p i v := by
  let b := Module.finBasis ℝ E
  choose y ht hp using fun j => ha (b j)
  have he : ∀ᶠ i in l, LinearIndependent ℝ (fun j => y j i) :=
    (tendsto_pi_nhds.mpr ht).eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)
  filter_upwards [h, eventually_all.mpr hp, he] with i hi hpi hei v
  have hv : v ∈ Submodule.span ℝ (Set.range (fun j => y j i)) := by
    rw [Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hei).trans (Fintype.card_fin _))]
    trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  exact hi _ _ hpi c

section

abbrev Coeff (d n : ℕ) := through (Fin d) n → ℝ

variable {α : Type*} [DecidableEq α] [Finite α]
  {s : List α} {x₀ : V d}

lemma column {x : α → ι → V d}
    (hs : s.length = n + 1) (hk : ∀ a, k < s.count a)
    (hx : ∀ a, Tendsto (x a) l (𝓝 x₀))
    {f : ι → V d → ℝ} {f₀ : V d → ℝ}
    (hf : TendsCAt n l f f₀ x₀)
    {c : Coeff d n} (hc : EqJet n f₀ (unpack c) x₀) :
    ∃ y, Tendsto y l (𝓝 c) ∧
      ∀ᶠ i in l, ∀ a, EqJet k (f i) (unpack (y i)) (x a i) := by
  obtain ⟨p, p₀, hp, hp₀, ht, he, hj⟩ := kergin hf hx s hs
  have he' : p₀ = unpack c := by
    have hcen := (he.symm.trans hc).center.cut_eq
    have hpol : IsPoly n (unpack c) := isPolyOn_unpack
    rw [(hp₀.translate x₀).cut_eq, (hpol.translate x₀).cut_eq] at hcen
    funext z
    simpa using congrFun hcen (-x₀ + z)
  refine ⟨fun i => pack _ (p i), ?_, eventually_all.mpr fun a => ?_⟩
  · rw [← pack_unpack c, ← he']
    refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [pack, (hp _).coeff_eq_sum, hp₀.coeff_eq_sum]
    exact tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.smul (ht _)
  · filter_upwards [hj a k (hk a)] with i hi
    rwa [(hp i).unpack_pack]

variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q] {B : Type*} [Fintype B]

-- Several clusters of nodes (one per b : B), converging to centers
-- where we have joint control to sufficiently high order in the limit.

theorem clusters (s : List α) (hs : s.length = n + 1) (hk : ∀ a, k < s.count a)
    {x₀ : B → V d} (x : B → α → ι → V d)
    (hx : ∀ b a, Tendsto (x b a) l (𝓝 (x₀ b)))
    (f : B → ι → Q → V d → ℝ)
    (hl : ∀ b, ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => f b i q z))
    (ha : ∀ c : B → Coeff d n, ∃ q : ι → Q, ∀ b, ∃ g,
      TendsCAt n l (fun i => f b i (q i)) g (x₀ b) ∧
      EqJet n g (unpack (c b)) (x₀ b)) :
    ∀ᶠ i in l, ∀ p : B → V d → ℝ, (∀ b, IsPoly n (p b)) →
      ∃ q, ∀ b a, EqJet k (f b i q) (p b) (x b a i) := by
  suffices h : ∀ᶠ i in l, ∀ c : B → Coeff d n,
      ∃ q, ∀ b a, EqJet k (f b i q) (unpack (c b)) (x b a i) by
    filter_upwards [h] with i hi p hp
    obtain ⟨q, hq⟩ := hi (fun b => pack _ (p b))
    exact ⟨q, fun b a => by simpa only [(hp b).unpack_pack] using hq b a⟩
  apply full
  · filter_upwards [eventually_all.mpr hl] with i hi m c hc w
    choose q hq using hc
    refine ⟨∑ j, w j • q j, fun b a => (EqJet.sum (s := Finset.univ)
      (fun j _ => (EqJet.const (w j)).smul (hq j b a))).congr
        (.of_forall fun z => ?_) (.of_forall fun z => ?_)⟩
    · let L := (hi b z).mk' _
      change L _ = ∑ j, w j • L (q j)
      simp only [map_sum, map_smul]
    · simp only [Finset.sum_apply, Pi.smul_apply, ← unpackL_apply, map_sum, map_smul]
  · intro c
    obtain ⟨q, h⟩ := ha c
    choose g ht he using h
    choose y hy hj using fun b => column hs hk (hx b) (ht b) (he b)
    refine ⟨fun i b => y b i, tendsto_pi_nhds.mpr hy, ?_⟩
    exact (eventually_all.mpr hj).mono fun i hi => ⟨q i, hi⟩

end

variable {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
  {f : ι → Q → V d → ℝ} {f₀ : P → V d → ℝ} {x₀ : V d}

theorem cluster {α : Type*} [DecidableEq α] [Finite α]
    (s : List α) (hs : s.length = n + 1) (hk : ∀ a, k < s.count a)
    (x : α → ι → V d) (hx : ∀ a, Tendsto (x a) l (𝓝 x₀))
    (h : Single n f₀ x₀)
    (hl : ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => f i q z))
    (ha : ∀ p, ∃ q : ι → Q, TendsCAt n l (fun i => f i (q i)) (f₀ p) x₀) :
    ∀ᶠ i in l, ∀ g, IsPoly n g →
      ∃ q, ∀ a, EqJet k (f i q) g (x a i) := by
  refine (clusters s hs hk (fun _ : Unit => x) (fun _ => hx)
    (fun _ => f) (fun _ => hl) ?_).mono fun i hi g hg => ?_
  · intro c
    obtain ⟨p, hp⟩ := h (unpack (c ())) isPolyOn_unpack.contDiffAt
    obtain ⟨q, hq⟩ := ha p
    exact ⟨q, fun _ => ⟨_, hq, hp⟩⟩
  · obtain ⟨q, hq⟩ := hi (fun _ => g) (fun _ => hg)
    exact ⟨q, hq ()⟩

variable {x y : ι → V d}

public theorem Single.persist
    (h : Single n f₀ x₀)
    (hl : ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => f i q z))
    (ha : ∀ p, ∃ q : ι → Q, TendsCAt n l (fun i => f i (q i)) (f₀ p) x₀)
    (hx : Tendsto x l (𝓝 x₀)) :
    ∀ᶠ i in l, Single n (f i) (x i) := by
  have he := cluster (k := n) (List.replicate (n + 1) ()) (by simp)
    (by rintro ⟨⟩; simp) (fun _ => x) (fun _ => hx) h hl ha
  filter_upwards [he] with i hi g hg
  obtain ⟨p, hp, hj⟩ := poly_single hg
  obtain ⟨q, hq⟩ := hi p hp
  exact ⟨q, (hq ()).trans hj⟩

public theorem Single.collision
    (h : Single (k + (k + 1)) f₀ x₀)
    (hl : ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => f i q z))
    (ha : ∀ p, ∃ q : ι → Q,
      TendsCAt (k + (k + 1) : ℕ) l (fun i => f i (q i)) (f₀ p) x₀)
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 x₀)) :
    ∀ᶠ i in l, x i ≠ y i → Paired k (f i) (x i) (f i) (y i) := by
  have he := cluster (k := k)
    (List.replicate (k + 1) false ++ List.replicate (k + 1) true)
    (by simp; omega) (by rintro (_|_) <;> simp <;> omega)
    (fun b => bif b then y else x) (by rintro (_|_); exact hx; exact hy)
    h hl ha
  filter_upwards [he] with i hi hne g hg g' hg'
  obtain ⟨p, hp, h₁, h₂⟩ := poly_pair hne hg hg'
  obtain ⟨q, hq⟩ := hi p hp
  exact ⟨q, (hq false).trans h₁, (hq true).trans h₂⟩

public theorem Paired.persist
    {g : ι → Q → V d → ℝ} {g₀ : P → V d → ℝ} {y₀ : V d}
    (h : Paired n f₀ x₀ g₀ y₀)
    (hf : ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => f i q z))
    (hg : ∀ᶠ i in l, ∀ z, IsLinearMap ℝ (fun q => g i q z))
    (ha : ∀ p, ∃ q : ι → Q, TendsCAt n l (fun i => f i (q i)) (f₀ p) x₀ ∧
      TendsCAt n l (fun i => g i (q i)) (g₀ p) y₀)
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    ∀ᶠ i in l, Paired n (f i) (x i) (g i) (y i) := by
  refine (clusters (n := n) (k := n) (x₀ := fun b => bif b then y₀ else x₀)
    (List.replicate (n + 1) ()) (by simp) (by rintro ⟨⟩; simp)
    (fun b _ => bif b then y else x)
    (by rintro (_|_) _; exact hx; exact hy)
    (fun b => bif b then g else f)
    (by rintro (_|_); exact hf; exact hg)
    ?_).mono fun i hi a ha' b hb => ?_
  · intro c
    obtain ⟨p, h₁, h₂⟩ := h (unpack (c false)) isPolyOn_unpack.contDiffAt
      (unpack (c true)) isPolyOn_unpack.contDiffAt
    obtain ⟨q, hq, hq'⟩ := ha p
    refine ⟨q, ?_⟩
    rintro (_|_)
    · exact ⟨_, hq, h₁⟩
    · exact ⟨_, hq', h₂⟩
  · obtain ⟨p, hp, h₁⟩ := poly_single ha'
    obtain ⟨p', hp', h₂⟩ := poly_single hb
    obtain ⟨q, hq⟩ := hi (fun j => bif j then p' else p) (by
      rintro (_|_); exact hp; exact hp')
    exact ⟨q, (hq false ()).trans h₁, (hq true ()).trans h₂⟩

end

/-! ## Global persistence on the sphere -/

section

open SmoothBranching.sph

variable {ι P Q : Type} {l : Filter ι} {f : P → V 3 → ℝ}

def Duo (f : P → V 3 → ℝ) (a b : Points 2) : Prop :=
  ∃ i x j y, param i x = a.val ∧ param j y = b.val ∧
    Single 7 (view f i) x ∧
    (a.val ≠ b.val → Paired 3 (view f i) x (view f j) y)

lemma switch {i j : Bool} {x y : V 2} {k : ℕ}
    (he : param i x = param j y) :
    Reduction k id (view f i) x (view f j) y := by
  have hd : denom i (param j y) ≠ 0 := by
    rw [← he, denom_param]; exact (factor_pos _).ne'
  have hd' : denom j (param i x) ≠ 0 := by
    rw [he, denom_param]; exact (factor_pos _).ne'
  have ev : ∀ᶠ z in 𝓝 y, param i (proj i (param j z)) = param j z := by
    filter_upwards [((contDiff_denom i 0).continuous.comp
      (contDiff_param j 0).continuous).continuousAt.eventually_ne hd]
      with z hz using param_proj _ (param_unit j z) hz
  refine transform contDiffAt_const one_ne_zero
    ((contDiffAt_proj _ _ hd).comp _ (contDiff_param _ _).contDiffAt)
    ?_
    ((contDiffAt_proj _ _ hd').comp _ (contDiff_param _ _).contDiffAt)
    ?_ ?_
  · rw [Function.comp_apply, ← he, proj_param]
  · filter_upwards [ev] with z hz
    rw [Function.comp_apply, Function.comp_apply, hz, proj_param]
  · intro p
    filter_upwards [ev] with z hz
    simp only [view, Function.comp_apply, hz, id, one_mul]

lemma of_duo (h : ∀ a b, Duo f a b) : OnSphere 7 3 f where
  single i x := by
    let a : Points 2 := ⟨_, param_unit i x⟩
    obtain ⟨_, _, _, _, he, _, hs, _⟩ := h a a
    exact hs.transfer (switch he)
  paired i x j y hne := by
    obtain ⟨_, _, _, _, he, he', _, hp⟩ :=
      h ⟨_, param_unit i x⟩ ⟨_, param_unit j y⟩
    exact (hp hne).transfer (switch he) (switch he')

lemma project {a : ι → Points 2} {a₀ : Points 2}
    (ha : Tendsto a l (𝓝 a₀)) :
    let i := side a₀
    let x := fun a : Points 2 => proj i a.val
    Tendsto (x ∘ a) l (𝓝 (x a₀)) ∧
    param i (x a₀) = a₀.val ∧
    ∀ᶠ t in l, param i (x (a t)) = (a t).val := by
  intro i x
  have hd : denom i a₀.val ≠ 0 := (zero_lt_one.trans_le (denom_side _)).ne'
  have ht := (continuous_subtype_val.tendsto _).comp ha
  exact ⟨(contDiffAt_proj _ 0 hd).continuousAt.tendsto.comp ht,
    param_proj _ a₀.property hd,
    (ht.eventually ((contDiff_denom _ 0).continuous.continuousAt.eventually_ne hd)).mono
      fun t => param_proj _ (a t).property⟩

lemma moving [AddCommGroup Q] [Module ℝ Q] {g : ι → Q → V 3 → ℝ}
    (h : OnSphere 7 3 f)
    (lin : ∀ᶠ t in l, ∀ z, rad z = 1 → IsLinearMap ℝ (fun q => g t q z))
    (ht : ∀ p, ∃ q : ι → Q, TendsCOn 7 l (fun t => g t (q t)) (f p) {z | rad z = 1})
    {a b : ι → Points 2} {a₀ b₀ : Points 2}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    ∀ᶠ t in l, Duo (g t) (a t) (b t) := by
  have hl i : ∀ᶠ t in l, ∀ z, IsLinearMap ℝ (fun q => view (g t) i q z) :=
    lin.mono fun t ht z => ht _ (rad_eq_one.mpr (param_unit i z))
  choose q hq using ht
  have hc p i x : TendsCAt (7 : ℕ) l (fun t => view (g t) i (q p t))
      (view f i p) x := by
    norm_num
    exact (contDiff_param i _).contDiffAt.tendsCAt.andThen
      (hq p _ (rad_eq_one.mpr (param_unit i x)))
  obtain ⟨hx, hxa, hxa'⟩ := project ha
  obtain ⟨hy, hyb, hyb'⟩ := project hb
  have hs := (h.single (side a₀) _).persist (hl _) (fun p => ⟨_, hc p _ _⟩) hx
  by_cases he : a₀ = b₀
  · subst b₀
    have hp := Single.collision (k := 3) (h.single (side a₀) _) (hl _)
      (fun p => ⟨_, hc p _ _⟩) hx hy
    filter_upwards [hxa', hyb', hs, hp] with t ha hb hs hp
    exact ⟨_, _, _, _, ha, hb, hs, fun hn => hp fun hxy =>
      hn (ha.symm.trans ((congrArg (param _) hxy).trans hb))⟩
  · have hk : ((3 : ℕ) : ℕ∞ω) ≤ (7 : ℕ) := by norm_num
    have hp₀ := h.paired (side a₀) (proj (side a₀) a₀.val) (side b₀) (proj (side b₀) b₀.val)
      (by rw [hxa, hyb]; exact fun e => he (Subtype.ext e))
    have hp := hp₀.persist (hl _) (hl _)
      (fun p => ⟨_, (hc p _ _).of_le hk, (hc p _ _).of_le hk⟩) hx hy
    filter_upwards [hxa', hyb', hs, hp] with t ha hb hs hp
    exact ⟨_, _, _, _, ha, hb, hs, fun _ => hp⟩

public theorem jetProvider : JetOpenAPI where
  attainable {ι P Q l} _ _ {f g} h lin ht := by
    suffices hduo : ∀ᶠ t in l, ∀ z ∈ (Set.univ : Set (Points 2 × Points 2)),
        Duo (g t) z.1 z.2 from
      hduo.mono fun _ hd => of_duo fun a b => hd (a, b) trivial
    refine isCompact_univ.eventually_all fun z _ =>
      moving h (tendsto_fst.eventually lin) ?_
        ((continuous_fst.tendsto z).comp tendsto_snd)
        ((continuous_snd.tendsto z).comp tendsto_snd)
    intro p
    obtain ⟨q, hq⟩ := ht p
    exact ⟨fun t => q t.1, fun x hx => (hq x hx).reindex tendsto_fst⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl
