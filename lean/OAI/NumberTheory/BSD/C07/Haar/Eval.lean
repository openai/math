module

public import OAI.NumberTheory.BSD.C07.Haar.RotLaw
public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Tests of recentered prime-rotation distributions

In particular, when testing with a function of time only we get
convergence as the center tends to infinity, by interval subdivision
à la C16.Window and `WindowPNT`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set MeasureTheory

namespace OAI.NumberTheory.BSD.RotLaw

variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)

structure Test {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

namespace Test
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → ℝ}

theorem comp (hf : Test f) (e : Y ≃ₜ X) : Test (fun x => f (e x)) :=
  ⟨hf.cont.comp e.continuous, hf.compact.comp_homeomorph e⟩

theorem zero : Test (fun _ : X => (0 : ℝ)) :=
  ⟨continuous_const, HasCompactSupport.zero⟩

theorem add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont, hf.compact.add hg.compact⟩

theorem sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) :=
  ⟨hf.cont.sub hg.cont, hf.compact.sub hg.compact⟩

theorem neg (hf : Test f) : Test (fun x => -(f x)) :=
  ⟨hf.cont.neg, hf.compact.neg⟩

theorem abs (hf : Test f) : Test (fun x => |f x|) :=
  ⟨hf.cont.abs, hf.compact.abs⟩

theorem const_mul (hf : Test f) (c : ℝ) : Test (fun x => c * f x) :=
  ⟨continuous_const.mul hf.cont, hf.compact.mul_left⟩

theorem bounded (hf : Test f) : ∃ b, ∀ x, |f x| ≤ b :=
  hf.compact.exists_bound_of_continuous hf.cont

theorem time {q : ℝ → ℝ} (hq : Test q) : Test (fun z : Z G => q z.t) :=
  ⟨hq.cont.comp Z.continuous_t, .of_support_subset_isCompact
    (Z.isCompact_preimage_t hq.compact) (fun _ hz => subset_tsupport q hz)⟩

theorem uc {X : Type*} [UniformSpace X] {f : X → ℝ} (hf : Test f) : UniformContinuous f :=
  hf.cont.uniformContinuous_of_tendsto_cocompact hf.compact.is_zero_at_infty

end Test

theorem support_interval {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : HasCompactSupport f) {t : X → ℝ} (ht : Continuous t) :
    ∃ a b : ℝ, a < b ∧ ∀ x, f x ≠ 0 → t x ∈ Ioc a b := by
  obtain ⟨a,ha⟩ := (hf.image ht).bddBelow
  obtain ⟨b,hb⟩ := (hf.image ht).bddAbove
  refine ⟨a-1,max a b, by cash, fun x hx => ?_⟩
  have h := mem_image_of_mem t (subset_tsupport _ hx)
  exact ⟨(sub_one_lt a).trans_le (ha h), (hb h).trans (le_max_right ..)⟩

open Classical in
def near (S : Set Nat.Primes) (t a b : ℝ) : Finset S :=
  (primesOC (t+a) (t+b)).subtype (· ∈ S)

theorem mem_near {t a b : ℝ} {p : S} :
    p ∈ near S t a b ↔ logp p - t ∈ Ioc a b := by
  simp [near, mem_Ioc]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> cash

theorem eventually_sum_near (hS : S ∈ cofinite) (a b : ℝ) :
    ∀ᶠ t in atTop, ∀ g : Nat.Primes → ℝ, (∑ p ∈ near S t a b, g p) =
      ∑ p ∈ primesOC (t+a) (t+b), g p := by
  classical
  obtain ⟨u,hu⟩ := ((mem_cofinite.mp hS).image logp).bddAbove
  filter_upwards [eventually_ge_atTop (u-a)] with t ht g
  refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [near, Finset.mem_subtype]
    exact fun _ h => h
  · exact fun _ _ _ _ => Subtype.ext
  · intro p hp
    have hpS : p ∈ S := by
      by_contra h
      cash [hu (mem_image_of_mem logp (show p ∈ Sᶜ from h)), (mem_primesOC.mp hp).1] over ℝ
    exact ⟨⟨p, hpS⟩, Finset.mem_subtype.mpr hp, rfl⟩

theorem bound_near [WindowPNT] (S : Set Nat.Primes) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, (∑ p ∈ near S t a b, primeMass p) ≤ C := by
  classical
  let C := max (b-a) 0 + 1
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((WindowPNT.mass a b).eventually
    (gt_mem_nhds (show max (b-a) 0 < C by cash)))
  refine ⟨max C (∑ p ∈ primesLE (u+b), primeMass p), by cash, fun t => ?_⟩
  calc
    _ ≤ ∑ p ∈ primesOC (t+a) (t+b), primeMass p := by
      let i : S ↪ Nat.Primes := Function.Embedding.subtype _
      change (∑ p ∈ near S t a b, primeMass (i p)) ≤ _
      rw [← Finset.sum_map]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => (primeMass_pos p).le)
      intro p hp
      obtain ⟨p,hq,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_subtype.mp hq
    _ ≤ _ := by
      rcases le_total u t with ht | ht
      · exact le_max_of_le_left (hu t ht).le
      · apply le_max_of_le_right
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => (primeMass_pos p).le)
        exact fun p hp => mem_primesLE.mpr ((mem_primesOC.mp hp).2.trans (by cash))

def term (t : ℝ) (f : Z G → ℝ) (p : S) : ℝ :=
  primeMass p * ∫ h, f (Z.mk (logp p - t) h) ∂(R.μ p)

def eval (t : ℝ) (f : Z G → ℝ) : ℝ :=
  ∑' p, R.term t f p

variable {f g : Z G → ℝ}

theorem term_of_not_near (t : ℝ) {a b : ℝ}
    (h : ∀ y, f y ≠ 0 → y.t ∈ Ioc a b) (p : S) (hp : p ∉ near S t a b) :
    R.term t f p = 0 := by
  have hz (x : G) : f (Z.mk (logp p - t) x) = 0 := by
    by_contra he
    exact hp (mem_near.mpr (h _ he))
  simp [term, hz]

theorem finite_term (t : ℝ) (hf : HasCompactSupport f) :
    (Function.support (R.term t f)).Finite := by
  obtain ⟨a,b,_,h⟩ := support_interval hf Z.continuous_t
  refine (near S t a b).finite_toSet.subset (fun p hp => ?_)
  by_contra he
  exact hp (R.term_of_not_near t h p he)

theorem summable (hf : Test f) (t : ℝ) :
    Summable (R.term t f) :=
  summable_of_hasFiniteSupport (R.finite_term t hf.compact)

theorem eval_near (t : ℝ) {a b : ℝ} (h : ∀ y, f y ≠ 0 → y.t ∈ Ioc a b) :
    R.eval t f = ∑ p ∈ near S t a b, R.term t f p :=
  tsum_eq_sum (R.term_of_not_near t h)

theorem term_integrable (hf : Test f) (u : ℝ) (p : S) :
    Integrable (fun h => f (Z.mk u h)) (R.μ p) :=
  (hf.cont.comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem term_nonneg (hf : ∀ y, 0 ≤ f y) (t : ℝ) (p : S) :
    0 ≤ R.term t f p :=
  mul_nonneg (primeMass_pos _).le (integral_nonneg fun _ => hf _)

theorem eval_nonneg (t : ℝ) (hf : ∀ y, 0 ≤ f y) :
    0 ≤ R.eval t f := tsum_nonneg (R.term_nonneg hf t)

theorem eval_mono (t : ℝ) (hf : Test f) (hg : Test g) (h : ∀ y, f y ≤ g y) :
    R.eval t f ≤ R.eval t g :=
  (R.summable hf t).tsum_le_tsum (fun _ =>
    mul_le_mul_of_nonneg_left (integral_mono (R.term_integrable hf _ _)
      (R.term_integrable hg _ _) (fun _ => h _)) (primeMass_pos _).le)
    (R.summable hg t)

theorem eval_zero (t : ℝ) :
    R.eval t (fun _ => 0) = 0 := by simp [eval, term]

theorem eval_add (t : ℝ) (hf : Test f) (hg : Test g) :
    R.eval t (fun y => f y + g y) = R.eval t f + R.eval t g := by
  rw [eval, eval, eval, ← (R.summable hf t).tsum_add (R.summable hg t)]
  refine tsum_congr fun p => ?_
  unfold term
  rw [integral_add (R.term_integrable hf _ _) (R.term_integrable hg _ _), mul_add]

theorem eval_sub (t : ℝ) (hf : Test f) (hg : Test g) :
    R.eval t (fun y => f y - g y) = R.eval t f - R.eval t g := by
  rw [eq_sub_iff_add_eq, ← R.eval_add t (hf.sub hg) hg]
  simp

theorem eval_const_mul (t c : ℝ) (f : Z G → ℝ) :
    R.eval t (fun y => c * f y) = c * R.eval t f := by
  rw [eval, eval, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  unfold term
  rw [integral_const_mul, mul_left_comm]

/-- A bound by the sup in a fixed strip of support, uniform over all real centers. -/
theorem uniform_bound [WindowPNT] (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f : Z G → ℝ), Test f →
      (∀ y, f y ≠ 0 → y.t ∈ Ioc a b) →
        ∀ c : ℝ, 0 ≤ c → (∀ y, f y ≤ c) → R.eval t f ≤ C * c := by
  obtain ⟨C,hC,h⟩ := bound_near S a b
  refine ⟨C,hC,fun t f hf hy c hc hfc => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h t) hc)
  rw [R.eval_near t hy, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left ?_ (primeMass_pos p).le
  simpa using integral_mono (R.term_integrable hf (logp p - t) p)
    (integrable_const c) (fun _ => hfc _)

theorem Test.integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} (hf : Test f) {μ : Measure X} [IsFiniteMeasureOnCompacts μ] :
    Integrable f μ := hf.cont.integrable_of_hasCompactSupport hf.compact

theorem Test.integral_time {q : ℝ → ℝ} (hq : Test q) :
    (∫ z : Z G, q z.t ∂κ G) = ∫ x, q x := by
  rw [Z.integral_κ hq.time.integrable]
  simp

-- Induction lemma and split from C16.Window (private there)
private theorem split {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) (f : Nat.Primes → ℝ) :
    ∑ p ∈ primesOC a c, f p =
    ∑ p ∈ primesOC a b, f p + ∑ p ∈ primesOC b c, f p := by
  rw [show primesOC a c = primesOC a b ∪ primesOC b c by ext; simp; grind, Finset.sum_union]
  rw [Finset.disjoint_left]
  simp only [mem_primesOC]; grind

private theorem induction (P : ℝ → ℝ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (small : ∀ a b, a < b → b-a ≤ δ → P a b)
    (join : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (a b : ℝ) (h : a < b) : P a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a with
  | zero => norm_num at hn; cash
  | succ n ih =>
    by_cases e : b-a ≤ δ
    · exact small a b h e
    apply join a (a+δ) b (by cash) (by cash)
    · exact small _ _ (by cash) (by cash)
    · push_cast at hn
      apply ih _ (by cash) (by cash)


variable [WindowPNT]

private theorem upper_Ioc {q : ℝ → ℝ} (hq : Test q) (ε : ℝ) (hε : 0 < ε)
    (a b : ℝ) (hab : a < b) :
    ∀ᶠ t : ℝ in atTop,
      (∑ p ∈ primesOC (t+a) (t+b), primeMass p * q (logp p - t)) <
        (∫ x in Ioc a b, q x) + ε * (b - a) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hq.uc (ε/4) (by cash)
  have hi : Integrable q := hq.integrable
  refine induction (fun a b => ∀ᶠ t : ℝ in atTop,
      (∑ p ∈ primesOC (t+a) (t+b), primeMass p * q (logp p - t)) <
        (∫ x in Ioc a b, q x) + ε * (b - a)) (δ/2) (by cash) ?_ ?_ a b hab
  · intro a b hab hab'
    have lo : (∫ _x in Ioc a b, q a - ε/4) ≤ ∫ x in Ioc a b, q x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
        measurableSet_Ioc (fun x hx => ?_)
      cash [h (show dist a x < δ by cash [hx.1,hx.2])]
    rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul] at lo
    have margin : max (b-a) 0 * (q a + ε/4) < (∫ x in Ioc a b, q x) + ε * (b-a) := by cash
    filter_upwards [((WindowPNT.mass a b).mul_const (q a + ε/4)).eventually
      (gt_mem_nhds margin)] with t ht
    refine lt_of_le_of_lt ?_ ht
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (primeMass_pos _).le
    rw [mem_primesOC] at hp
    cash [h (show dist a (logp p - t) < δ by cash [hp.1,hp.2])]
  · intro a b c hab hbc h₁ h₂
    filter_upwards [h₁,h₂] with t ht ht'
    have hd : Disjoint (Ioc a b) (Ioc b c) :=
      disjoint_left.mpr (fun _ hx hx' => hx'.1.not_ge hx.2)
    rw [split (add_le_add_right hab.le t) (add_le_add_right hbc.le t),
      ← Ioc_union_Ioc_eq_Ioc hab.le hbc.le,
      setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn]
    cash

theorem tendsto_time (hS : S ∈ cofinite) {q : ℝ → ℝ} (hq : Test q) :
    Tendsto (fun t => R.eval t (fun y => q y.t)) atTop (𝓝 (∫ x, q x)) := by
  obtain ⟨a,b,hab,h⟩ := support_interval hq.compact continuous_id'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc a b) (f := q) (fun x hx => by_contra fun hx' => hx (h x hx'))]
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have he : 0 < ε/(b-a) := by cash
  filter_upwards [upper_Ioc hq _ he a b hab, upper_Ioc hq.neg _ he a b hab,
    eventually_sum_near hS a b] with t hu hl ht
  rw [R.eval_near t (fun y => h y.t)]
  simp only [term, Z.t_mk, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [ht (fun p => primeMass p * q (logp p - t))]
  simp only [mul_neg, Finset.sum_neg_distrib, integral_neg] at hl
  cash

theorem fillBot : EqDistBot := by
  constructor
  intro S hS R f hc hk
  let q (x : ℝ) := f (Z.e x)
  have hq : Test q := by
    refine ⟨hc.comp Z.continuous_e, .of_support_subset_isCompact
      (hk.image Z.continuous_t) (fun x hx => ⟨Z.e x, ?_, rfl⟩)⟩
    exact subset_tsupport f hx
  have eq : f = fun y => q y.t := by
    funext y
    rw [show y = Z.e y.t by exact Z.ext rfl (Subsingleton.elim _ _)]
    rfl
  rw [eq, hq.integral_time]
  exact R.tendsto_time hS hq

end OAI.NumberTheory.BSD.RotLaw
