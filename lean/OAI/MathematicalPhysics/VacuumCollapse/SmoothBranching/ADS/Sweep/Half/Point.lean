module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Box jets

The jet norm versus the partials; Seeley and Ascoli on the box.
For Ascoli we need the limiting representative itself smooth through
the faces, so we enlarge across each face by a continuous linear
extension procedure first. Also, a tame composition lemma for the
nonlinearities, bounds associated to coercivity, and pointwise
estimates for the network, including a criterion for passing steps to
the limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra.Extensions
open Filter Set Ultra CEFE
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed FastCLM

variable {E F I : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {σ τ β : Hy ℝ} {T : ℝ} {m : ℕ}

/-! ## Short bound rules -/
section
variable {x y : Hy E}

lemma mulL (h : σ ≲ 1) (g : τ ≲ β) : σ * τ ≲ β := by
  simpa using h.mul g

lemma mulR (h : σ ≲ β) (g : τ ≲ 1) : σ * τ ≲ β := by
  simpa using h.mul g

lemma nle (h : Ev (‖x‖ ≤ σ)) : ‖x‖ ≲ σ :=
  .of_le (.of_forall (norm_nonneg _)) h

lemma nvia (h : σ ≲ τ) (h' : Ev (‖x‖ ≤ σ)) : ‖x‖ ≲ τ :=
  (nle h').trans h

lemma ncongr (h : ‖x‖ ≲ σ) (he : Ev (y = x)) : ‖y‖ ≲ σ :=
  nvia h (he.mono fun e => (congrArg norm e).le)

lemma nzero (h : Ev (x = 0)) : ‖x‖ ≲ σ :=
  nvia .zero (h.mono fun e => norm_le_zero_iff.mpr e)

lemma nadd (h : ‖x‖ ≲ σ) (g : ‖y‖ ≲ σ) : ‖x + y‖ ≲ σ :=
  nvia (h.add g) (.of_forall (norm_add_le ..))

lemma nsub (h : ‖x‖ ≲ σ) (g : ‖y‖ ≲ σ) : ‖x - y‖ ≲ σ :=
  nvia (h.add g) (.of_forall (norm_sub_le ..))

lemma nsum {s : Finset I} {u : Hy (I → E)}
    (h : ∀ i ∈ s, ‖u i‖ ≲ σ) : ‖∑ i ∈ s, u i‖ ≲ σ :=
  nvia (Bound.sum h) (.of_forall (norm_sum_le ..))

lemma neval [Fintype I] {u : Hy (I → E)} (h : ‖u‖ ≲ σ) (i : I) : ‖u i‖ ≲ σ :=
  nvia h (.of_forall (norm_le_pi_norm ..))

lemma pi_norm_le_sum_norm [Fintype I] (u : I → E) : ‖u‖ ≤ ∑ i, ‖u i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma nnear {x₀ : E} (h : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 :=
  let ⟨C, _, g⟩ := h.bounded
  nvia (.const C) (g.mono le_of_lt)

lemma npi [Fintype I] {u : Hy (I → E)}
    (h : ∀ i : I, ‖u i‖ ≲ σ) : ‖u‖ ≲ σ :=
  nvia (Bound.sum (s := Finset.univ) (fun i _ => h i))
    (.of_forall (pi_norm_le_sum_norm _))

lemma of_real (h : ‖σ‖ ≲ τ) : σ ≲ τ := (abs_same _).2.trans h

lemma to_real (h : σ ≲ τ) : ‖σ‖ ≲ τ := h.abs

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}

lemma napp (h : ‖L‖ * ‖x‖ ≲ σ) : ‖L x‖ ≲ σ :=
  nvia h (.of_forall (ContinuousLinearMap.le_opNorm ..))

lemma napply (h : ‖L‖ ≲ 1) (g : ‖x‖ ≲ σ) : ‖L x‖ ≲ σ :=
  napp (mulL h g)

end

/-! ## Words and jet bounds -/

/-- All words up to a given length. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | m+1 => insert [] (Finset.univ.biUnion fun i => (words m).image (i :: ·))

lemma mem_words (w : Word) : w ∈ words m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ m ih =>
    cases w <;> simp [words, ih]

variable [NormedSpace ℝ E] {u : Hy (V 4 → E)} {p : Hy (V 4)}

lemma jet_iff (h : Ev (ContDiffAt ℝ m u p)) :
    jnorm m u p ≲ σ ↔ ∀ l : Word, l.length ≤ m → ‖pds l u p‖ ≲ σ := by
  refine ⟨fun g l hl => nvia g (h.mono fun hu => norm_pds_le_jnorm hu hl), fun g => ?_⟩
  have hs : ∑ l ∈ words m, ‖pds l u p‖ ≲ σ :=
    Bound.sum fun l hl => g l ((mem_words l).mp hl)
  refine Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    (hs.const_mul ((max 1 (Fintype.card (Fin 4) : ℝ)) ^ m))
  filter_upwards [h] with i hi
  exact jnorm_le_of_pds hi fun l hl =>
    Finset.single_le_sum (fun l _ => norm_nonneg (pds l u p)) ((mem_words l).mpr hl)

lemma at_box (h : Ev (Nice T u)) (hp : Ev (p ∈ box T)) :
    Ev (ContDiffAt ℝ m u p) :=
  (h.and hp).mono fun g => g.1.finite g.2

def Uniform (T : ℝ) (m : ℕ) (u : Hy (V 4 → E)) (σ : Hy ℝ) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ box T) → jnorm m u p ≲ σ

lemma Uniform.val (h : Uniform T m u σ) (hp : Ev (p ∈ box T)) :
    ‖u p‖ ≲ σ :=
  nvia (h p hp) (.of_forall (norm_le_jnorm ..))

lemma Uniform.mono (h : Uniform T m u σ) (g : σ ≲ τ) : Uniform T m u τ :=
  fun p hp => (h p hp).trans g

lemma Uniform.jet (h : Uniform T m u σ)
    (hu : Ev (Nice T u)) (hp : Ev (p ∈ box T)) : JetAt .base m σ u p :=
  ⟨at_box hu hp, Budget.bound_base.mpr (h p hp)⟩

/-! ## Extension for Ascoli -/

namespace Enlarge

open Function

abbrev Face := Fin 4 × Bool

def ok (T : ℝ) (p : V 4) : Face → Prop
  | (i, false) => low T i ≤ p i
  | (i, true) => p i ≤ high T i

lemma faces {q : V 4} : q ∈ box T ↔ ∀ d : Face, ok T q d := by
  rw [mem_box_iff]
  exact ⟨fun h => by rintro ⟨i, _|_⟩; exact (h i).1; exact (h i).2,
    fun h i => ⟨h (i, false), h (i, true)⟩⟩

lemma chart (d : Face) (hT : 0 < T) :
    ∃ a b : ℝ, b ≠ 0 ∧ (∀ q, ok T q d ↔ 0 ≤ (q d.1 - a)/b) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a + t*b ∈ Icc (low T d.1) (high T d.1) := by
  rcases d with ⟨i, c⟩
  have h := low_lt_high hT i
  have lo := left_mem_Icc.mpr h.le
  have hi := right_mem_Icc.mpr h.le
  cases c
  · refine ⟨low T i, _, (sub_pos.mpr h).ne', fun q => ?_,
      fun _ ht => (convex_Icc ..).add_smul_sub_mem lo hi ht⟩
    rw [le_div_iff₀ (sub_pos.mpr h), zero_mul, sub_nonneg]; rfl
  · refine ⟨high T i, _, (sub_neg.mpr h).ne, fun q => ?_,
      fun _ ht => (convex_Icc ..).add_smul_sub_mem hi lo ht⟩
    rw [le_div_iff_of_neg (sub_neg.mpr h), zero_mul, sub_nonpos]; rfl

def Region (T : ℝ) (s : Finset Face) (u : Hy (V 4 → E)) : Prop :=
  ∀ (p : Hy (V 4)) (p₀ : V 4), Near (𝓝 p₀) p → Ev (∀ d ∈ s, ok T p d) →
    AllJetAt .base 1 u p

open Seeley
variable [Theory]

lemma enlarged {f : Hy (V 4 × ℝ → E)} {z : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ touch z) → AllJetAt .base 1 f (p, t)) :
    AllJetAt .base 1 (Seeley.extend f) (p, z) := by
  have us : UniqueDiffOn ℝ ((univ : Set (V 4)) ×ˢ Ici (0 : ℝ)) := by
    apply uniqueDiffOn_convex (convex_univ.prod (convex_Ici _))
    rw [interior_prod_eq, interior_univ, interior_Ici]
    exact ⟨(0, 1), mem_univ _, (one_pos : (0 : ℝ) < 1)⟩
  intro k
  obtain ⟨C, hC, hp, he⟩ := jetAt_uniform .base (· ∈ touch z) (fun _ => k)
    (fun _ => 1) (fun _ => f) (fun t => (p, t)) (fun _ g => h _ g k)
  simp only [abs_one, mul_one] at he
  refine JetAt.of_bound (Budget.Bound.mul_left (.const (cost k)) hC) ?_
  filter_upwards [hp, he] with i hp hi
  have cd (t) (ht : t ∈ touch z) :=
    (hi _ ht).1.contDiffWithinAt (s := univ ×ˢ Ici (0 : ℝ))
  refine ⟨contDiffAt_extend (cast_le_infty _) cd, jnorm_extend_le cd hp.le ?_⟩
  intro t ht
  rw [jnormWithin_eq_jnorm us ⟨mem_univ _, nonneg_of_mem ht⟩ (hi _ ht).1]
  exact (hi _ ht).2

lemma step {d : Face} {s : Finset Face} (hT : 0 < T)
    (h : Region T (insert d s) u) :
    ∃ v : Hy (V 4 → E), Region T s v ∧ Ev (EqOn u v (box T)) := by
  obtain ⟨a, b, hb, hd, hab⟩ := chart d hT
  let z (p : V 4) := (p d.1 - a)/b
  let g (x : V 4 × ℝ) := update x.1 d.1 (a + x.2*b)
  have gz p : g (p, z p) = p := by simp [g, z, hb]
  have cg : ContDiff ℝ ∞ g :=
    (cd_update d.1).comp (contDiff_fst.prodMk (contDiff_const.add
      (contDiff_snd.mul contDiff_const)))
  have cz : ContDiff ℝ ∞ z :=
    ((contDiff_apply ..).sub contDiff_const).div_const _
  let f : Hy (V 4 × ℝ → E) := fun x => u (g x)
  refine ⟨fun p => Seeley.extend f (p, z p), ?_, ?_⟩
  swap
  · refine Ev.of_forall ?_
    intro i p hp
    have hz : 0 ≤ (p, z p).2 := (hd p).mp (faces.mp hp d)
    beta_reduce
    rw [Seeley.extend_nonneg hz]
    exact congrArg u (gz p).symm
  intro p p₀ hn hp
  have jp : AllJetAt .base 1 (fun q => (q, z q)) p :=
    .of_near ((contDiff_id.prodMk cz).contDiffAt) hn
  refine jp.comp_left (enlarged ?_)
  intro t ht
  suffices hs : (∃ t₀, Near (𝓝 t₀) t) ∧ Ev (∀ e ∈ insert d s, ok T (g (p, t)) e) by
    obtain ⟨⟨_, hn'⟩, hs⟩ := hs
    have ha := hn.prodMk hn'
    exact (AllJetAt.of_near cg.contDiffAt ha).comp_left
      (h _ _ (ha.map_nhds cg.continuous.continuousAt) hs)
  by_cases hpos : Ev (0 ≤ z p)
  · have eq : Ev (t = z p) := by
      filter_upwards [ht, hpos] with i ht hi
      rwa [touch_nonneg hi] at ht
    refine ⟨⟨_, (hn.map_nhds cz.continuous.continuousAt).congr
      (eq.mono Eq.symm)⟩, ?_⟩
    filter_upwards [hp, eq, hpos] with i hp he hz
    rw [he, gz, Finset.forall_mem_insert]
    exact ⟨(hd p).mpr hz, hp⟩
  have ht1 : Ev (t ∈ Icc 0 1) := by
    filter_upwards [ht, ev_not.mpr hpos] with i ht hi
    exact ⟨nonneg_of_mem ht, (touch_bounds (not_le.mp hi) ht).2.1.trans (by norm_num)⟩
  obtain ⟨_, _, he⟩ := isCompact_Icc.exists_near ht1
  refine ⟨⟨_, he⟩, ?_⟩
  filter_upwards [hp, ht1] with i hp ht
  rintro ⟨j, b'⟩ hj
  rcases eq_or_ne j d.1 with rfl | hne
  · cases b' <;> simp [ok, g]
    · exact (hab _ ht).1
    · exact (hab _ ht).2
  · have ho := hp _ ((Finset.mem_insert.mp hj).resolve_left
      (fun e => hne (congrArg Prod.fst e)))
    cases b' <;> simpa [ok, g, hne] using ho

lemma extend_all {s : Finset Face} (hT : 0 < T) (h : Region T s u) :
    ∃ v : Hy (V 4 → E),
      (∀ (p : Hy (V 4)) p₀, Near (𝓝 p₀) p → AllJetAt .base 1 v p) ∧
      Ev (EqOn u v (box T)) := by
  induction s using Finset.induction generalizing u with
  | empty =>
    exact ⟨u, fun _ _ hn => h _ _ hn (by simp [ev_const]), .of_forall fun _ => rfl⟩
  | insert _ _ _ ih =>
    obtain ⟨v, hv, he⟩ := step hT h
    obtain ⟨w, hw, hf⟩ := ih hv
    exact ⟨w, hw, (he.and hf).mono fun g => g.1.trans g.2⟩

end Enlarge

/-! ## Ascoli -/

/-- An ambient-smooth limit representative with convergence on the box. -/
structure Limit (T : ℝ) (u : Hy (V 4 → E)) (v : V 4 → E) : Prop where
  approx : Ev (Nice T u)
  smooth : ContDiff ℝ ∞ v
  diff : ∀ k : ℕ, ∀ p : Hy (V 4), Ev (p ∈ box T) → jnorm k (u - v) p ≺ 1

lemma ascoli [FiniteDimensional ℝ E] [Seeley.Theory]
    (hT : 0 < T) (hu : Ev (Nice T u)) (h : ∀ k, Uniform T k u 1) :
    ∃ v, Limit T u v := by
  have region : Enlarge.Region T Finset.univ u := by
    intro p _ _ hp k
    exact (h k).jet hu (hp.mono fun g => Enlarge.faces.mpr (fun d => g d (Finset.mem_univ d)))
  obtain ⟨f, hf, he⟩ := Enlarge.extend_all hT region
  let v (x) := uf.limUnder (fun i => @f i x)
  have ha (k : ℕ) (x) : TendsCAt k uf @f v x := by
    let ok : Hy (ℕ → V 4 → Prop) := fun n q =>
      ContDiffAt ℝ (k+1) f q ∧ jnorm (k+1) f q ≤ n
    obtain ⟨n, s, hs, ho⟩ := uniformize_near (l := 𝓝 x) ok
      (.of_forall fun _ _ _ g h => ⟨h.1, h.2.trans (Nat.cast_le.mpr g)⟩) (by
        intro q hq
        have j := hf q x hq (k+1)
        obtain ⟨C, hb⟩ := bound_one_iff.mp (Budget.bound_base.mp j.bound)
        obtain ⟨n, hn⟩ := exists_nat_gt C
        exact ⟨n, (j.cd.and hb).mono fun g =>
          ⟨by simpa using g.1, (le_abs_self _).trans (g.2.trans hn.le)⟩⟩)
    exact TendsCAt.ascoli (B := n)
      (eventually_prod_iff.mpr ⟨_, ho, (· ∈ s), hs, fun g _ hq => g _ hq⟩)
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_infty.mpr fun k => (ha k x).contDiffAt
  refine ⟨v, hu, hv, fun k p hp => ?_⟩
  obtain ⟨x, _, hn⟩ := isCompact_box.exists_near hp
  have hs0 := ((ha k x).tendsto_jnorm_sub (k := k) le_rfl).comp
    (tendsto_id.prodMk hn.tendsto)
  have hs : Near (𝓝 0) (jnorm k (f-v) p) := hs0
  have eq : Ev (jnorm k (u-v) p = jnorm k (f-v) p) := by
    filter_upwards [(hf p x hn k).cd, hu, he, hp] with i hf hu he hp
    have cv := (hv.of_le (cast_le_infty k)).contDiffAt (x := p)
    exact jnorm_congr_rel (unique_box hT) hp ((hu.finite hp).sub cv) (hf.sub cv)
      (EqOn.eventuallyEq_nhdsWithin (fun _ hq => congrArg (· - _) (he hq)))
  exact (Bound.of_ev_eq eq).trans_strict
    ((abs_same _).2.trans_strict (near_zero.mp hs))

namespace Limit
variable {v : V 4 → E}

lemma nice (h : Limit T u v) : Nice T v :=
  fun _ _ => h.smooth.contDiffAt

lemma word (h : Limit T u v) (q : V 4) (hq : q ∈ box T) (l : Word) :
    Near (𝓝 (pds l v q)) (pds l u q) := by
  rw [near_nhds_iff]
  refine Bound.trans_strict (.of_le (.of_forall dist_nonneg) ?_) (h.diff l.length q (.of_forall hq))
  filter_upwards [h.approx] with i hi
  rw [dist_eq_norm, ← pds_fun_sub (hi.finite hq) (h.nice.finite hq)]
  exact norm_pds_le_jnorm ((hi.sub h.nice).finite hq) le_rfl

lemma val (h : Limit T u v) (q : V 4) (hq : q ∈ box T) :
    Near (𝓝 (v q)) (u q) :=
  h.word q hq []

protected lemma pd (h : Limit T u v) (q : V 4) (hq : q ∈ box T) (i) :
    Near (𝓝 (pd i v q)) (pd i u q) :=
  h.word q hq [i]

lemma vanishes (h : Limit T u v) (g : Ev (Vanishes T u)) : Vanishes T v :=
  Vanishes.of_word h.nice fun q hq ht l =>
    tendsto_nhds_unique_of_eventuallyEq (h.word q hq l).tendsto tendsto_const_nhds
      (g.mono fun hg => hg.word hq ht l)

end Limit

/-! ## Tame composition

Suppose two inputs `u` and `v` have bounded jets through order ⌊m/2⌋,
`v` has bounded jets all the way to m, and they differ at cost σ
through m. Then this remains true after composition with a function
whose jets are bounded through order m+1 along the segment of input
values.

Proof by the chain rule. Also used is a Leibniz estimate, likewise
proved by differentiating just once; for the two factors we keep track
of two thresholds for "low derivatives" ensuring the Leibniz rule
never multiplies two high derivatives.
-/

namespace Tame
open SmoothBranching.Extensions

structure Pair (m i : ℕ) (σ : Hy ℝ) (u v : Hy (V 4 → E)) (p : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ m u p)
  low : ∀ k : ℕ, k ≤ m → k < i → JetAt .base k 1 u p
  base : JetAt .base m 1 v p
  diff : ∀ l : Word, l.length ≤ m → ‖pds l u p - pds l v p‖ ≲ σ

variable {i j : ℕ} {v : Hy (V 4 → E)}

lemma Pair.le (h : Pair m i σ u v p) {k : ℕ} (hk : k ≤ m) :
    Pair k i σ u v p :=
  ⟨h.cd.mono (fun g => g.of_le (Nat.cast_le.mpr hk)),
    fun _ ha => h.low _ (ha.trans hk), h.base.of_le (.of_forall hk),
    fun _ hl => h.diff _ (hl.trans hk)⟩

protected lemma Pair.pd (h : Pair (m+1) i σ u v p) (a) :
    Pair m (i-1) σ (pd a u) (pd a v) p := by
  refine ⟨h.cd.mono (fun g => g.pd a (by simp)),
    fun k hk hki => ?_, h.base.pd a, ?_⟩
  · exact (h.low (k+1) (Nat.succ_le_succ hk) (by omega)).pd a
  · intro l hl
    have g := h.diff (l ++ [a]) (by simpa)
    simp only [pds_append] at g
    exact g

lemma Pair.val (h : Pair m i σ u v p) :
    ‖u p - v p‖ ≲ σ := h.diff [] (Nat.zero_le _)

lemma Pair.first (h : Pair m i σ u v p) (hi : i > 0) :
    ‖u p‖ ≲ 1 := Budget.bound_base.mp (h.low 0 (Nat.zero_le _) hi).val

lemma Pair.second (h : Pair m i σ u v p) :
    ‖v p‖ ≲ 1 := Budget.bound_base.mp h.base.val

lemma often_diff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {q : X} (h : ContDiffAt ℝ (m+1) f q) :
    ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ f x :=
  (h.eventually (by simp)).mono fun _ g => g.differentiableAt (by simp)

variable [NormedSpace ℝ F]

lemma leibniz {A : V 4 → E →L[ℝ] F} {w : V 4 → E} {q}
    (a) (l : Word) (ha : ContDiffAt ℝ (l.length+1) A q)
    (hw : ContDiffAt ℝ (l.length+1) w q) :
    pds (l ++ [a]) (fun x => A x (w x)) q =
      pds l (fun x => pd a A x (w x)) q + pds l (fun x => A x (pd a w x)) q := by
  rw [pds_append, ← pds_fun_add
    ((ha.pd a le_rfl).clm_apply (hw.of_le (by simp)))
    ((ha.of_le (by simp)).clm_apply (hw.pd a le_rfl))]
  exact Filter.EventuallyEq.pds_eq ((often_diff ha).mp ((often_diff hw).mono fun _ h g =>
    pd_clm_apply g h))

lemma product {A B : Hy (V 4 → E →L[ℝ] F)} (l : Word) (hs : l.length < i+j)
    (ha : Pair l.length i σ A B p) (hw : Pair l.length j σ u v p) :
    ‖pds l (fun x => A x (u x)) p - pds l (fun x => B x (v x)) p‖ ≲ σ := by
  induction l using List.reverseRecOn generalizing A B u v i j with
  | nil =>
    change ‖A p (u p) - B p (v p)‖ ≲ σ
    simp only [List.length_nil] at hs
    by_cases hi : 0 < i
    · refine ncongr (nadd (napply (ha.first hi) hw.val)
        (napp (mulR ha.val hw.second))) ?_
      exact .of_forall (by simp)
    · refine ncongr (nadd (napp (mulR ha.val (hw.first (by omega))))
        (napply ha.second hw.val)) ?_
      exact .of_forall (by simp)
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at ha hw hs
    refine ncongr (nadd (ih (by omega) (ha.pd a) (hw.le (Nat.le_succ _)))
      (ih (by omega) (ha.le (Nat.le_succ _)) (hw.pd a))) ?_
    filter_upwards [ha.cd, ha.base.cd, hw.cd, hw.base.cd] with k hA hB hu hv
    simp only [Nat.cast_add, Nat.cast_one] at hA hB hu hv
    rw [leibniz a l hA hu, leibniz a l hB hv, add_sub_add_comm]

/-- MVT in hyperpoint form. -/
lemma lip {x y : Hy E} {H : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ y x) → JetAt .base 1 1 H z) :
    ‖H x - H y‖ ≲ ‖x - y‖ := by
  have d : Ev (∀ z ∈ segment ℝ y x, DifferentiableAt ℝ H z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      (h _ hz).cd.mono fun g => g.differentiableAt (by simp)
  obtain ⟨C, _, g⟩ := uniformizeBound (· ∈ segment ℝ y x) (fun z => ‖fderiv ℝ H z‖)
    (fun _ => 1) (fun _ hz => Budget.bound_base.mp ((h _ hz).fderiv (k := 0)).val)
  simp only [abs_norm, abs_one, mul_one] at g
  refine nvia ((Bound.refl _).const_mul C) ?_
  filter_upwards [d, g] with k d g
  exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le d g
    (left_mem_segment ..) (right_mem_segment ..)

lemma chain (a) (l : Word) {w : V 4 → E} {H : E → F} {q}
    (hw : ContDiffAt ℝ m w q)
    (hg : ContDiffAt ℝ (↑(m+1 : ℕ)) H (w q)) (hm : 0 < m) :
    pds (l ++ [a]) (fun x => H (w x)) q =
      pds l (fun x => fderiv ℝ H (w x) (pd a w x)) q := by
  rw [pds_append]
  refine Filter.EventuallyEq.pds_eq ?_
  filter_upwards [hw.eventually (by simp),
    hw.continuousAt.eventually (hg.eventually (by simp))] with x h h'
  exact pd_fun_comp (h'.differentiableAt (by simp))
    (h.differentiableAt (by exact_mod_cast hm.ne'))

lemma Pair.post (hw : Pair m i σ u v p) (hi : m < 2*i) {H : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ (v p) (u p)) → JetAt .base (m+1) 1 H z) :
    Pair m i σ (fun x => H (u x)) (fun x => H (v x)) p := by
  induction m using Nat.strong_induction_on generalizing F with
  | h m ih =>
    have hu := h _ (.of_forall (right_mem_segment ..))
    have hv := h _ (.of_forall (left_mem_segment ..))
    refine
      { cd := (((hu.of_le (.of_forall (Nat.le_succ _))).cd).and hw.cd).mono fun g =>
          g.1.comp _ g.2
        low := fun k hk hki => (hw.low k hk hki).comp_left
          (hu.of_le (.of_forall (hk.trans (Nat.le_succ _)))) (.const _)
        base := hw.base.comp_left (hv.of_le (.of_forall (Nat.le_succ _))) (.const _)
        diff := ?_ }
    intro l hl
    cases l using List.reverseRecOn with
    | nil =>
      exact (lip (fun _ hz => (h _ hz).of_le (.of_forall (by omega)))).trans hw.val
    | append_singleton l a =>
      simp only [List.length_append, List.length_singleton] at hl
      have hd := ih l.length hl (hw.le (by omega)) (by omega)
        (H := fderiv ℝ H)
        (fun _ hz => (h _ hz).fderiv.of_le (.of_forall hl))
      refine ncongr (product l (by omega) hd ((hw.le hl).pd a)) ?_
      filter_upwards [hw.cd, hw.base.cd, hu.cd, hv.cd] with k hx hy hu hv
      rw [chain a l hx hu (by omega), chain a l hy hv (by omega)]

lemma Pair.cost (h : Pair m i σ u v p) :
    jnorm m (u - v) p ≲ σ := by
  refine (jet_iff ((h.cd.and h.base.cd).mono fun g => g.1.sub g.2)).mpr fun l hl =>
    ncongr (h.diff l hl) ?_
  filter_upwards [h.cd, h.base.cd] with k hx hy
  exact pds_fun_sub (hx.of_le (Nat.cast_le.mpr hl)) (hy.of_le (Nat.cast_le.mpr hl))

lemma graph (hp : ‖p‖ ≲ 1) (hu : Ev (ContDiffAt ℝ m u p))
    (hlow : JetAt .base (m/2) 1 u p) :
    Pair m (m/2+1) (jnorm m u p) (fun x => (x, u x)) (fun x => (x, (0:E))) p := by
  refine ⟨hu.mono (fun h => contDiffAt_id.prodMk h),
    fun k _ hki => (JetAt.id (Budget.bound_base.mpr hp)).prodMk
      (hlow.of_le (.of_forall (by omega))),
    (JetAt.id (Budget.bound_base.mpr hp)).prodMk .zero, ?_⟩
  intro l hl
  refine nle ?_
  filter_upwards [hu] with k hk
  have idq : ContDiffAt ℝ l.length (fun x : V 4 => x) p := contDiffAt_id
  rw [pds_prodMk idq (hk.of_le (Nat.cast_le.mpr hl)), pds_prodMk idq contDiffAt_const]
  rw [show pds l (fun _ => (0:E)) p = 0 from pds_zero]
  simpa using norm_pds_le_jnorm hk hl

lemma graph_post (hp : ‖p‖ ≲ 1) (hu : Ev (ContDiffAt ℝ m u p))
    (hlow : JetAt .base (m/2) 1 u p)
    {H : Hy (V 4 × E → F)}
    (h : ∀ z : Hy (V 4 × E), Ev (z ∈ segment ℝ (p, 0) (p, u p)) →
      JetAt .base (m+1) 1 H z) :
    Pair m (m/2+1) (jnorm m u p) (fun x => H (x, u x)) (fun x => H (x, 0)) p :=
  (graph hp hu hlow).post (by omega) h

end Tame

/-! ## Safe coefficients -/

section Coercive
variable [FiniteDimensional ℝ E]

lemma coercion (F : Hy (E → ℝ)) (n : ℕ)
    (h : Ev (∀ (r : ℝ), 0 ≤ r → ∀ x, F (r • x) = r^n * F x))
    (hpos : ∀ x : Hy E, ∀ x₀ : E, x₀ ≠ 0 → Near (𝓝 x₀) x →
      ∃ r, 0 < r ∧ Near (𝓝 r) (F x))
    (x : Hy E) (hn : 0 < n) :
    ‖x‖^n ≲ F x := by
  by_cases hx : Ev (x = 0)
  · refine Bound.trans (bound_zero_iff.mpr ?_) .zero
    filter_upwards [hx] with i hx
    simp [hx, hn.ne']
  have hnz := ev_not.mpr hx
  let y : Hy E := ‖x‖⁻¹ • x
  obtain ⟨y₀, hy₀, hy⟩ := (isCompact_sphere (0 : E) 1).exists_near
    (show Ev (y ∈ Metric.sphere 0 1) from hnz.mono (fun g => by simp [y, norm_smul, g]))
  obtain ⟨r, hr, hf⟩ := hpos _ _ (by rintro rfl; simp at hy₀) hy
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  filter_upwards [hf (lt_mem_nhds hsr), hnz, h] with i hi hnz h
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg x) _), le_inv_mul_iff₀ hs, mul_comm]
  change s < F y at hi
  refine (mul_le_mul_of_nonneg_left hi.le (by positivity)).trans ?_
  rw [← h _ (norm_nonneg x), show ‖x‖ • y = x from
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hnz) _]
  exact le_abs_self _

abbrev Pairing (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] ℝ

lemma quad_low (L : Pairing E) {A : Hy (E →L[ℝ] E)} {a : E →L[ℝ] E}
    (hp : ∀ x : E, x ≠ 0 → 0 < L x (a x))
    (ha : Near (𝓝 a) A) (x : Hy E) :
    ‖x‖^2 ≲ L x (A x) := by
  refine coercion (fun y => L y (A y)) 2 ?_ ?_ x (by decide)
  · exact .of_forall (fun r _ y => by simp [pow_two, mul_assoc])
  · intro y y₀ hy₀ hy
    exact ⟨_, hp y₀ hy₀, ((Near.const _).clm_apply hy).clm_apply (ha.clm_apply hy)⟩

end Coercive

open Symbol

namespace Safe
variable {a : Hy Coeff}

lemma bd (h : Safe a) (i : Fin 4) : ‖a i‖ ≲ 1 :=
  let ⟨_, _, hn⟩ := h
  neval (nnear hn) i

lemma time (h : Safe a) (x : Hy Spin) :
    ‖x‖^2 ≲ pairSpin x (a 0 x) :=
  let ⟨_, hg, hn⟩ := h
  quad_low pairSpin (fun _ hx => hg.pos hx) (near_pi.mp hn 0) x

lemma normal (h : Safe a) (x : Hy Spin) :
    ‖x‖ ≲ ‖a 1 x‖ := by
  obtain ⟨_, hg, hn⟩ := h
  suffices ‖x‖^1 ≲ ‖a 1 x‖ by simpa
  refine coercion (fun y => ‖a 1 y‖) 1
    (.of_forall (fun r hr y => by simp [norm_smul, abs_of_nonneg hr])) ?_ x (by decide)
  intro y y₀ hy₀ hy
  refine ⟨_, ?_, ((near_pi.mp hn 1).clm_apply hy).norm⟩
  exact norm_pos_iff.mpr (fun e => hy₀ (hg.inj (e.trans (map_zero _).symm)))

end Safe

lemma Pos.nonneg {A : EndS} (h : Pos A) (x : Spin) :
    0 ≤ pairSpin x (A x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h hx).le

/-! ## Network estimates -/

abbrev Many (I : Type) := I → V 4 → State

lemma p_bound (hp : Ev (p ∈ box T)) : ‖p‖ ≲ 1 :=
  let ⟨_, _, hn⟩ := isCompact_box.exists_near hp; nnear hn

namespace Link
variable {l : Link} {z : Hy (V 4 → State)}

lemma Valid.linked (hl : l.Valid T) (hp : Ev (p ∈ l.live T))
    (hj : JetAt .base m σ z (l.map p)) :
    JetAt .base m σ (l.transmit z) p := by
  have jw : JetAt .base m 1 l.weight p :=
    .of_compact isCompact_box (fun _ h => hl.nice.finite h) (hp.mono (fun h => h.1))
  have jm : JetAt .base m 1 l.map p :=
    .of_compact compact_live (fun _ h => (hl.cd _ h).of_le (cast_le_infty _)) hp
  unfold transmit
  simpa using jw.smul (jm.comp_left hj (.const _)) (.const _)

lemma linked_zero (hp : Ev (p ∈ box T)) (hn : ¬ Ev (p ∈ l.live T)) :
    JetAt .base m σ (l.transmit z) p := by
  refine JetAt.zero.congr ?_
  filter_upwards [hp, ev_not.mpr hn] with k hp hn
  exact off hp hn

end Link

lemma near_eq {X : Type} [TopologicalSpace X] [T2Space X] {x y : Hy X} {a b : X}
    (h : Near (𝓝 a) x) (g : Near (𝓝 b) y) (e : Ev (x = y)) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq h.tendsto g.tendsto e

lemma near_action {A : Hy (V 4 → Coeff)} {A₀ : V 4 → Coeff}
    {v : Hy (V 4 → Spin)} {v₀ : V 4 → Spin} {x : V 4}
    (h : Near (𝓝 (A₀ x)) (A x))
    (g : ∀ i, Near (𝓝 (pd i v₀ x)) (pd i v x)) :
    Near (𝓝 (action A₀ v₀ x)) (action A v x) :=
  tendsto_finsetSum _ (fun i _ => ((near_pi.mp h i).clm_apply (g i)).tendsto)

lemma Limit.map_pd [NormedSpace ℝ F] {v : V 4 → E} (h : Limit T u v)
    (x : V 4) (hx : x ∈ box T) (L : E →L[ℝ] F) (i : Fin 4) :
    Near (𝓝 (pd i (fun p => L (v p)) x)) (pd i (fun p => L (u p)) x) := by
  rw [pd_clm_comp L (h.nice.diff hx)]
  refine ((Near.const _).clm_apply (h.pd x hx i)).congr ?_
  filter_upwards [h.approx] with k hu
  exact (pd_clm_comp L (hu.diff hx)).symm

variable [Fintype I] {l : I → I → Link} {z w : Hy (Many I)}

lemma view_low (hl : ∀ i j, (l i j).Valid T)
    (hz : ∀ i, Ev (Nice T (z i))) (h : ∀ i, Uniform T m (z i) σ)
    (hp : Ev (p ∈ box T)) (i : I) :
    JetAt .base m σ (view l i z) p := by
  refine JetAt.pi (fun j => ?_)
  by_cases hj : Ev (p ∈ (l i j).live T)
  · exact (hl i j).linked hj ((h j).jet (hz j) (hj.mono fun g => (hl i j).maps g))
  · exact Link.linked_zero hp hj

omit [Fintype I] in
lemma near_view {v : Many I} (hl : ∀ i j, (l i j).Valid T)
    (hz : ∀ j, ∀ x ∈ box T, Near (𝓝 (v j x)) (z j x))
    (i : I) (x) (hx : x ∈ box T) :
    Near (𝓝 (view l i v x)) (view l i z x) := by
  refine near_pi.mpr fun j => ?_
  by_cases h : x ∈ (l i j).live T
  · exact (Near.const _).smul (hz j _ ((hl i j).maps h))
  · have off u := (Link.off (z := u) hx h).eq_of_nhds
    simp only [view, off]
    exact .const _

namespace Network

def Within (T : ℝ) (l : I → I → Link) (r : ℝ) (v : Many I) : Prop :=
  ∀ i, ∀ p ∈ box T, view l i v p ∈ Metric.closedBall 0 r

lemma within_of_tiny {r : ℝ} (hr : 0 < r)
    (hl : ∀ i j, (l i j).Valid T) (hz : ∀ i, Tiny T (z i)) :
    Ev (Within T l r z) :=
  ev_finite.mpr fun i => ev_forall.mpr fun p => ev_imp.mpr fun hp =>
    near_zero.mpr (tiny_view hl hz i p hp) (Metric.closedBall_mem_nhds _ hr)

/-- Closing the iteration, for ordinary networks. -/
lemma Room.limit {n : Network I} {r : ℝ} {v : Many I} (h : Room T n r)
    (hl : ∀ i j, (l i j).Valid T)
    (hs : Ev (n.Step T l z w)) (hz : Ev (Within T l r z))
    (hn : ∀ i, ∀ x ∈ box T, Near (𝓝 (v i x)) (z i x))
    (hv : ∀ i, Limit T (w i) (v i)) :
    n.Step T l v v := by
  have reac (i) (x) (hx : x ∈ box T) :
      Near (𝓝 (n.A l v i x)) (n.A l z i x) ∧ Near (𝓝 (n.F l v i x)) (n.F l z i x) := by
    have g := near_view hl hn i x hx
    have here := h i x hx _ (Metric.isClosed_closedBall.mem_of_tendsto
      g.tendsto (hz.mono fun hh => hh i x hx))
    have hxy := (Near.const x).prodMk g
    exact ⟨hxy.map_nhds here.a.continuousAt, hxy.map_nhds here.f.continuousAt⟩
  exact {
    vanishes := fun i => (hv i).vanishes (hs.mono fun g => g.vanishes i)
    reflects := fun i x hx hw =>
      let g := ((hv i).val x hx).snd
      near_eq ((Near.const _).clm_apply g) g (hs.mono fun a => a.reflects i x hx hw)
    constraint := fun i x hx hw =>
      near_eq ((Near.const _).clm_apply ((hv i).val x hx).fst) (.const _)
        (hs.mono fun g => g.constraint i x hx hw)
    tr := fun i x hx =>
      near_eq ((hv i).map_pd x hx projTr _) (reac i x hx).2.fst
        (hs.mono fun g => g.tr i x hx)
    spin := fun i x hx =>
      near_eq (near_action (reac i x hx).1 ((hv i).map_pd x hx projSpin))
        (reac i x hx).2.snd (hs.mono fun g => g.spin i x hx)
  }

def static (n : Network I) (i : I) (p : V 4) := n.a i (p, 0)

/-- Coefficient regularity needed in the gain for one step. -/
structure Regular (T : ℝ) (l : I → I → Link) (m : ℕ)
    (n : Hy (Network I)) (z : Hy (Many I)) : Prop where
  feed : Ev (n.Feed T l z)
  safe (i) (p : Hy (V 4)) : Ev (p ∈ box T) → Safe (n.A l z i p)
  ray (i) (p : Hy (V 4)) : Ev (p ∈ box T) → ∀ y : Hy (V 4 × (I → State)),
    Ev (y ∈ segment ℝ (p, 0) (p, view l i z p)) →
    JetAt .base (m+1) 1 (n.a i) y ∧ JetAt .base (m+1) 1 (n.f i) y

variable {n : Hy (Network I)}

lemma Regular.tame (h : Regular T l m n z)
    (hp : Ev (p ∈ box T)) (i : I)
    (hlow : JetAt .base (m/2) 1 (view l i z) p) :
    Tame.Pair m (m/2+1) (jnorm m (view l i z) p) (n.A l z i) (n.static i) p ∧
    Tame.Pair m (m/2+1) (jnorm m (view l i z) p) (n.F l z i) (n.source i) p :=
  let cd := at_box (m := m) (h.feed.mono fun g => (g.inputs i).nice) hp
  ⟨Tame.graph_post (p_bound hp) cd hlow fun y hy => (h.ray i p hp y hy).1,
    Tame.graph_post (p_bound hp) cd hlow fun y hy => (h.ray i p hp y hy).2⟩

lemma Bounds.reg (h : Bounds T l n m σ)
    (hf : Ev (n.Field T z)) (hz : ∀ i, Tiny T (z i)) : Regular T l m n z := by
  have ht := tiny_view h.link hz
  refine ⟨h.feed hf hz, fun i p hp => (h.regular i p _ hp (ht i p hp)).2.2.2,
    fun i p hp y hy => ?_⟩
  have e : Ev (y.1 ∈ box T ∧ ‖y.2‖ ≤ ‖view l i z p‖) := by
    filter_upwards [hp, hy] with k hp hy
    have mem := (convex_box.prod (convex_closedBall 0
      ‖view l i z p‖)).segment_subset (x := (p, 0)) (y := (p, view l i z p))
      ⟨hp, by simp⟩ ⟨hp, by simp⟩ hy
    exact ⟨mem.1, by simpa using mem.2⟩
  have here := h.regular i y.1 y.2 e.left ((nle e.right).trans_strict (ht i p hp))
  exact ⟨here.2.1, here.2.2.1⟩

namespace Room
variable {n₀ : Network I} {r : ℝ} (h : Room T n₀ r)
include h

lemma jets (i : I) {y : Hy (V 4 × (I → State))}
    (hy : Ev (y ∈ box T ×ˢ Metric.closedBall 0 r)) :
    JetAt .base m 1 (n₀.a i) y ∧ JetAt .base m 1 (n₀.f i) y ∧ Safe (n₀.a i y) := by
  obtain ⟨x, hx, hn⟩ := (isCompact_box.prod (isCompact_closedBall ..)).exists_near hy
  have hk := h i _ hx.1 _ hx.2
  exact ⟨.of_near (hk.a.of_le (cast_le_infty _)) hn,
    .of_near (hk.f.of_le (cast_le_infty _)) hn,
    _, hk.good, hn.map_nhds hk.a.continuousAt⟩

lemma regular (hr : 0 < r) (hw : Ev (Within T l r z)) (hf : Ev (n₀.Feed T l z)) :
    Regular T l m n₀ z := by
  refine ⟨hf, fun i p hp => ?_, fun i p hp y hy => ?_⟩
  · exact (h.jets (m := 0) (y := (p, view l i z p)) i
      ((hp.and hw).mono fun g => ⟨g.1, g.2 i p g.1⟩)).2.2
  · have hy' : Ev (y ∈ box T ×ˢ Metric.closedBall 0 r) := by
      filter_upwards [hp, hw, hy] with k hp hw hy
      exact (convex_box.prod (convex_closedBall ..)).segment_subset
        (x := (p, 0)) (y := (p, view l i z p))
        ⟨hp, Metric.mem_closedBall_self hr.le⟩ ⟨hp, hw i p hp⟩ hy
    exact ⟨(h.jets i hy').1, (h.jets i hy').2.1⟩

lemma lip (hz : Ev (Within T l r z)) (hw : Ev (Within T l r w))
    (hp : Ev (p ∈ box T)) (i : I) :
    ‖n₀.A l z i p - n₀.A l w i p‖ ≲ ‖view l i (z-w) p‖ ∧
    ‖n₀.F l z i p - n₀.F l w i p‖ ≲ ‖view l i (z-w) p‖ := by
  let x : Hy (V 4 × (I → State)) := (p, view l i z p)
  let y : Hy (V 4 × (I → State)) := (p, view l i w p)
  have eq : ‖x-y‖ ≲ ‖view l i (z-w) p‖ := by
    refine .of_ev_eq (.of_forall ?_)
    intro k
    have e : view l i (z-w) p = view l i z p - view l i w p :=
      funext fun j => smul_sub ..
    rw [e]
    simp [x, y]
  have ray (t : Hy (V 4 × (I → State))) (ht : Ev (t ∈ segment ℝ y x)) :
      Ev (t ∈ box T ×ˢ Metric.closedBall 0 r) := by
    filter_upwards [hp, hz, hw, ht] with k hp hz hw ht
    exact (convex_box.prod (convex_closedBall ..)).segment_subset
      ⟨hp, hw i p hp⟩ ⟨hp, hz i p hp⟩ ht
  exact ⟨(Tame.lip (fun t ht => (h.jets i (ray t ht)).1)).trans eq,
    (Tame.lip (fun t ht => (h.jets i (ray t ht)).2.1)).trans eq⟩

end Room
end Network

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half
