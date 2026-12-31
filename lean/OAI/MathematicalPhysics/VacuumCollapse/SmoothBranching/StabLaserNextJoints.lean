module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Some asymptotic calculus for exterior continuation

This file collects common tools around `JB` and scale-sensitive estimates.

* Unscaled jets: `JB`, and passing from little-o (or negligibility) to
  a *specific bound* for use in propagation.
* Nonlinear estimates: for jets near a standard tuple, controlled
  differences, mixed differences and linearization.
* Scaled jets (`SharpAt`) and relations with unscaled jets.
* Estimates on composition with the fast angle, also for differences,
  and the two-speed bound paying one derivative.
* Invariance operations, including for representative shape.
* Representative cost, slow/fast estimates for evaluation and its
  differences. Leading-order cost (`Leads.pay`).

These estimates will let us follow the oscillations all the way
through continuation (Hn), including for first variations of our
waves. One issue for the latter is the variation of the angle, which
can be very large. We work even with *differences* of representatives
and still get the expected cost (e.g. `Rep.diff_fast`).

Unless specified otherwise the order is standard and the budget ordinary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

namespace Stab.Laser.Next
open scoped Ultra.Grow

open WJ Ultra Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {D E F G : Type}
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {A A' : Set D} {x : Hy D} {m n : ℕ} {a b : Hy ℝ}
variable {f g : Hy (D → E)}

namespace JB

theorem lower (h : JB A n a f) (hle : m ≤ n) : JB A m a f :=
  fun _ hx => (h _ hx).of_le (.of_forall hle)

theorem mono (h : JB A n a f) (hab : a ≲ b) : JB A n b f :=
  fun _ hx => (h _ hx).mono (Budget.bound_base.mpr hab)

theorem restrict (h : JB A n a f) (hA : A' ⊆ A) : JB A' n a f :=
  fun _ hx => h _ (hx.mono fun h => hA h)

theorem cd (h : JB A n a f) : Ev (∀ x ∈ A, ContDiffAt ℝ n f x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h _ hx).cd

theorem uniform (h : JB A n a f) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x ∈ A,
      ContDiffAt ℝ n f x ∧ jnorm n f x ≤ C * |a|) := by
  obtain ⟨k, hk, _, hf⟩ := jetAt_uniform .base (· ∈ A) (fun _ => n) (fun _ => a)
    (fun _ => f) (fun y => y) h
  obtain ⟨C, hC, hk⟩ := Budget.bound_base.mp hk
  simp only [abs_one, mul_one] at hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hk, hf] with _ hk hf
  exact fun _ hx => ⟨(hf _ hx).1, (hf _ hx).2.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) (abs_nonneg _))⟩

theorem congr (h : JB A n a f) (he : Ev (f = g)) : JB A n a g :=
  fun _ hx => (h _ hx).congr (he.mono fun he => Eventually.of_forall (congrFun he.symm))

theorem eqOn (h : JB A n a f) (ho : IsOpen A) (he : Ev (EqOn f g A)) : JB A n a g :=
  fun _ hx => (h _ hx).congr
    ((he.and hx).mono fun h => h.1.symm.eventuallyEq_of_mem (ho.mem_nhds h.2))

theorem val (h : JB A n a f) (hx : Ev (x ∈ A)) : ‖f x‖ ≲ a :=
  Budget.bound_base.mp (h x hx).val

theorem zero : JB A n a (0 : Hy (D → E)) :=
  fun _ _ => JetAt.zero

theorem eqOn_zero (h : JB A n 0 f) : Ev (EqOn f 0 A) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    (bound_zero_iff.mp (h.val hx)).mono fun h => norm_eq_zero.mp h

theorem eqOn_of_sub (h : JB A n 0 (f - g)) : Ev (EqOn f g A) :=
  h.eqOn_zero.mono fun h _ hx => sub_eq_zero.mp (h hx)

theorem const {c : Hy E} (h : ‖c‖ ≲ a) : JB A n a (fun _ => c) :=
  fun _ _ => JetAt.const (Budget.bound_base.mpr h)

theorem add (hf : JB A n a f) (hg : JB A n a g) : JB A n a (f + g) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

theorem sub (hf : JB A n a f) (hg : JB A n a g) : JB A n a (f - g) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

theorem neg (hf : JB A n a f) : JB A n a (-f) :=
  fun _ hx => (hf _ hx).neg

theorem const_smul {c : Hy ℝ} (hf : JB A n a f) (hc : c ≲ b) :
    JB A n (b * a) (c • f) :=
  fun _ hx => (hf _ hx).const_smul (Budget.bound_base.mpr hc)

theorem mul {f g : Hy (D → ℝ)} (hf : JB A n a f) (hg : JB A n b g) :
    JB A n (a * b) (f * g) :=
  fun _ hx => (hf _ hx).mul (hg _ hx) (.const _)

theorem smul {c : Hy (D → ℝ)} (hc : JB A n a c) (hf : JB A n b f) :
    JB A n (a * b) (c • f) :=
  fun _ hx => (hc _ hx).smul (hf _ hx) (.const _)

theorem map (L : E →L[ℝ] F) (hf : JB A n a f) :
    JB A n a (fun x => L (f x)) :=
  fun _ hx => (hf _ hx).map L

theorem prod {g : Hy (D → F)} (hf : JB A n a f) (hg : JB A n a g) :
    JB A n a (fun x => (f x, g x)) :=
  fun _ hx => (hf _ hx).prodMk (hg _ hx)

theorem fst {f : Hy (D → E × F)} (hf : JB A n a f) :
    JB A n a (fun x => (f x).1) :=
  fun _ hx => (hf _ hx).fst

theorem snd {f : Hy (D → E × F)} (hf : JB A n a f) :
    JB A n a (fun x => (f x).2) :=
  fun _ hx => (hf _ hx).snd

theorem clm_apply {g : Hy (D → E →L[ℝ] F)} (hg : JB A n a g) (hf : JB A n b f) :
    JB A n (a * b) (fun x => g x (f x)) :=
  fun _ hx => (hg _ hx).clm_apply (hf _ hx) (.const _)

protected theorem fderiv (hf : JB A (n+1) a f) : JB A n a (fderiv ℝ f) :=
  fun _ hx => (hf _ hx).fderiv

theorem read {op : (D → E) → D → F} (hf : JB A (n+2) a f) (ho : ReadsJet op) :
    JB A n a (op f) :=
  fun _ hx => ho.jetAt (hf _ hx)

theorem prod_fst (hf : JB A n a f) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    JB (Prod.fst ⁻¹' A) n a (fun x : D × F => f x.1) := by
  intro x hx
  refine JetAt.comp_centered (x := x) (f := Prod.fst) (hf _ hx) ?_ (.const _)
  let L := ContinuousLinearMap.fst ℝ D F
  refine (JetAt.of_hasFDerivAt (k := n) (JetAt.const (c := L) (.const _)) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; exact .zero
  · exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _)

theorem pad {A : Set Sp} {f : Hy (Sp → E)} (hf : JB A n a f) :
    JB (padded A) n a (fun x => f x.1) :=
  hf.prod_fst _

end JB

/-! ## Little-o -/

theorem JB.little (h : JB A n a f) (hab : a ≺₀ b) : Little A n b f := by
  intro x hx
  refine ⟨(h x hx).cd, ?_⟩
  exact (Budget.bound_base.mp (h x hx).bound).trans_little hab

theorem Little.bound (h : Little A n a f) : JB A n a f :=
  fun x hx => ⟨(h x hx).1, Budget.bound_base.mpr (h x hx).2.bound⟩

theorem JB.negl {ω : Scale} (h : JB A n a f) (ha : a ≺[ω.poly] 1) : Negl ω A n f := by
  intro x hx
  refine ⟨(h x hx).cd, ?_⟩
  exact fun h' => ha (h'.trans ((h x hx).bound.mono (Budget.base_le _)))

/-- Within `b`-negligible scalars, go towards the larger ones. E.g. to pay a
finite number of ordinary little-o errors with a common factor. -/
def allowance (b : Budget) : Filter (Hy ℝ) where
  sets := {s | ∃ c : Hy ℝ, c ≺[b] 1 ∧ ∀ y : Hy ℝ, y ≺[b] 1 → c ≲ y → @y ∈ s}
  univ_sets := by
    obtain ⟨c, hc, _⟩ := b.exists_eps
    exact ⟨c, hc, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨c, hc, h⟩ le => ⟨c, hc, fun y hy hy' => le (h y hy hy')⟩
  inter_sets := by
    rintro s t ⟨c, hc, hs⟩ ⟨d, hd, ht⟩
    rcases bound_total c d with h | h
    · exact ⟨d, hd, fun y hy hy' => ⟨hs y hy (h.trans hy'), ht y hy hy'⟩⟩
    · exact ⟨c, hc, fun y hy hy' => ⟨hs y hy hy', ht y hy (h.trans hy')⟩⟩

instance allowance_neBot (b : Budget) : (allowance b).NeBot :=
  .mk fun h =>
    let he : ∅ ∈ allowance b := by rw [h]; exact mem_bot
    let ⟨c, hc, h⟩ := he
    h c hc .rfl

theorem allowance_small (b : Budget) : ∀ᶠ c : Hy ℝ in allowance b, c ≺[b] 1 :=
  let ⟨c, hc, _⟩ := b.exists_eps
  ⟨c, hc, fun _ h _ => h⟩

theorem allowance_ge {B : Budget} (ha : a ≺[B] 1) :
    ∀ᶠ c : Hy ℝ in allowance B, a ≲ c :=
  ⟨a, ha, fun _ _ h => h⟩

theorem allowance_small_base : ∀ᶠ c : Hy ℝ in allowance .base, c ≺ 1 :=
  (allowance_small _).mono fun _ => Budget.strict_base.mp

theorem allowance_ge_base (ha : a ≺ 1) : ∀ᶠ c : Hy ℝ in allowance .base, a ≲ c :=
  allowance_ge (Budget.strict_base.mpr ha)

theorem allowance_jb {B : Budget}
    (h : ∀ x : Hy D, Ev (x ∈ A) → Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺₀[B] a) :
    ∀ᶠ c : Hy ℝ in allowance B, JB A n (c * a) f := by
  obtain ⟨c, hc, _, he⟩ := B.uniform_little (· ∈ A) (jnorm n f) (fun _ => a)
    (fun x hx => (h x hx).2)
  refine (allowance_ge hc).mono fun d hd x hx => ⟨(h x hx).1, Budget.bound_base.mpr ?_⟩
  exact .trans (.of_abs_le ((he.and hx).mono fun h =>
      (h.1 _ h.2).trans (le_abs_self _)))
    (hd.mul (.of_abs_le (.of_forall (abs_abs _).le)))

theorem Little.allow (h : Little A n a f) :
    ∀ᶠ c : Hy ℝ in allowance .base, JB A n (c * a) f :=
  allowance_jb fun x hx => ⟨(h x hx).1, Budget.little_base.mpr (h x hx).2⟩

theorem Negl.allow {ω : Scale} (h : Negl ω A n f) :
    ∀ᶠ c : Hy ℝ in allowance ω.poly, JB A n c f := by
  simpa only [mul_one] using allowance_jb (a := 1) (B := ω.poly) (f := f)
    fun x hx => ⟨(h x hx).1, (h x hx).2.little⟩

theorem Little.choose_bound (h : Little A n a f) : ∃ c : Hy ℝ, c ≺₀ a ∧ JB A n c f := by
  obtain ⟨c, hc, h⟩ := (allowance_small_base.and h.allow).exists
  exact ⟨_, by ugrow [hc], h⟩

theorem Negl.choose_bound {ω : Scale} (h : Negl ω A n f) :
    ∃ c : Hy ℝ, c ≺[ω.poly] 1 ∧ JB A n c f :=
  ((allowance_small ω.poly).and h.allow).exists

theorem Little.lower (h : Little A n a f) (hle : m ≤ n) : Little A m a f :=
  let ⟨_, hc, h⟩ := h.choose_bound
  (h.lower hle).little hc

theorem Negl.lower {ω : Scale} (h : Negl ω A n f) (hle : m ≤ n) : Negl ω A m f :=
  let ⟨_, hc, h⟩ := h.choose_bound
  (h.lower hle).negl hc

/-! ## Nonlinear estimates at a point -/

abbrev AtCost (n : ℕ) (a : Hy ℝ) (f : Hy (D → E)) (x : Hy D) :=
  JetAt Budget.base n a f x

/-- Jet bounded, with specified standard part of the value.
This value can be used to check smoothness for chain estimates. -/
structure Appears (n : ℕ) (f : Hy (D → E)) (x : Hy D) (p : E) : Prop where
  jet : AtCost n 1 f x
  near : Near (𝓝 p) (f x)

namespace Appears

variable {p : E} {q : F}

theorem of_bound [ProperSpace E] (h : AtCost n 1 f x) : ∃ p, Appears n f x p := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp h.val)
  obtain ⟨p, hp⟩ := exists_near_of_norm_le
    (hC.mono fun h => (le_abs_self _).trans h)
  exact ⟨p, h, hp⟩

theorem shift (hg : Appears n g x p) (h : AtCost n a (f - g) x) (ha : a ≺ 1) :
    Appears n f x p := by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using
      (h.mono (Budget.bound_base.mpr ha.bound)).add hg.jet
  · have h' : Near (𝓝 0) (f x - g x) := by
      rw [near_nhds_iff]
      simpa only [dist_zero_right, Pi.sub_apply] using (Budget.bound_base.mp h.val).trans_strict ha
    simpa only [zero_add, sub_add_cancel] using h'.add hg.near

theorem prod {g : Hy (D → F)} (hf : Appears n f x p) (hg : Appears n g x q) :
    Appears n (fun z => (f z, g z)) x (p, q) :=
  ⟨hf.jet.prodMk hg.jet, hf.near.prodMk hg.near⟩

theorem germ {P : E → Prop} (hf : Appears n f x p) (hp : ∀ᶠ y in 𝓝 p, P y) :
    Ev (∀ᶠ z in 𝓝 x, P (f z)) := by
  filter_upwards [hf.jet.cd, hf.near.ev (eventually_eventually_nhds.mpr hp)] with _ hf hp
  exact hf.continuousAt.eventually hp

theorem comp {H : E → F} (hf : Appears n f x p) (hs : ContDiffAt ℝ n H p) :
    Appears n (H ∘ f) x (H p) :=
  ⟨hf.jet.comp_left (.of_near hs hf.near) (.const _), hf.near.map_nhds hs.continuousAt⟩

variable [CompleteSpace F] {H : E → F}

theorem lip (hf : Appears n f x p) (hg : Appears n g x p)
    (hfg : AtCost n a (f - g) x) (hs : ContDiffAt ℝ (n + 1 : ℕ) H p) :
    AtCost n a (H ∘ f - H ∘ g) x :=
  JetAt.comp_sub_of_near hfg hf.jet hg.jet hs hf.near hg.near

theorem secant (hf : Appears n f x p) (hg : Appears n g x p)
    (hs : ContDiffAt ℝ 1 H p) :
    Ev (∀ᶠ z in 𝓝 x, chord H (f z, g z) (f z - g z) = H (f z) - H (g z)) :=
  (hf.prod hg).germ (eventually_chord_apply_sub (by simpa using hs))

theorem linear {r : Hy (D → E)} (hf : Appears n f x p) (hg : Appears n g x p)
    (hr : Appears n r x p)
    (hfg : AtCost n b (f - g) x)
    (hfr : AtCost n a (f - r) x) (hgr : AtCost n a (g - r) x)
    (hs : ContDiffAt ℝ (n + 2 : ℕ) H p) :
    AtCost n (a * b) (fun z => H (f z) - H (g z) - fderiv ℝ H (r z) (f z - g z)) x := by
  have hd : ContDiffAt ℝ (n+1 : ℕ) (chord H) (p,p) :=
    contDiffAt_chord (by rw [← Nat.cast_succ, segment_same]; rintro _ rfl; exact hs) (by simp)
  have hi := (hf.prod hg).lip (hr.prod hr) (hfr.prodMk hgr) hd
  refine (hi.clm_apply hfg (.const _)).congr ?_
  filter_upwards [hf.secant hg (hs.of_le (by exact_mod_cast Nat.le_add_left 1 (n+1)))]
    with _ he
  exact he.mono fun z he => by
    simp only [Pi.sub_apply, sub_apply, Function.comp_apply, chord_diag, he]

theorem mixed {f' g' : Hy (D → E)}
    (hf : Appears n f x p) (hg : Appears n g x p)
    (hf' : Appears n f' x p) (hg' : Appears n g' x p)
    (hfg : AtCost n b (f - g) x)
    (hff : AtCost n a (f' - f) x) (hgg : AtCost n a (g' - g) x)
    (hm : AtCost n (a * b) (f' - g' - (f - g)) x)
    (hs : ContDiffAt ℝ (n + 2 : ℕ) H p) :
    AtCost n (a * b) (H ∘ f' - H ∘ g' - (H ∘ f - H ∘ g)) x := by
  have hd : ContDiffAt ℝ (n+1 : ℕ) (chord H) (p,p) :=
    contDiffAt_chord (by rw [← Nat.cast_succ, segment_same]; rintro _ rfl; exact hs) (by simp)
  have hi := (hf'.prod hg').lip (hf.prod hg) (hff.prodMk hgg) hd
  have hj := (hf'.prod hg').comp (hd.of_le (by exact_mod_cast n.le_succ))
  have hj' := hj.jet.clm_apply hm (.const _)
  simp only [one_mul] at hj'
  refine (hj'.add (hi.clm_apply hfg (.const _))).congr ?_
  have hs₁ := hs.of_le (m := 1) (by exact_mod_cast Nat.le_add_left 1 (n+1))
  filter_upwards [hf.secant hg hs₁, hf'.secant hg' hs₁] with _ h h'
  exact (h.and h').mono fun z ⟨e, e'⟩ => by
    simp only [Pi.sub_apply, sub_apply, Function.comp_apply]
    rw [← e, ← e', map_sub _ (f' z - g' z), sub_add_sub_cancel]

end Appears

/-! ## Scaled jets -/

private theorem rescale {c r : Hy ℝ} (h : AtCost n a f (c • x))
    (hr : Ev (1 ≤ r)) (hc : Ev (|c| ≤ r)) :
    AtCost n (r ^ n * a) (fun y => f (c • y)) x := by
  refine JetAt.of_bound ((Budget.Bound.refl (r ^ n)).mul h.bound) ?_
  filter_upwards [h.cd, hr, hc] with _ h hr hc
  let L := c • ContinuousLinearMap.id ℝ D
  refine ⟨h.comp _ L.contDiff.contDiffAt, (jnorm_comp_clm L h).trans ?_⟩
  have hn : ‖L‖ ≤ |c| :=
    L.opNorm_le_bound (abs_nonneg _) (fun _ => (norm_smul c _).le)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le hr (hn.trans hc)) n)
    (jnorm_nonneg ..)

variable {K : Hy ℝ}

abbrev SharpAt (K : Hy ℝ) (n : ℕ) (a : Hy ℝ) (f : Hy (D → E)) (x : Hy D) :=
  AtCost n a (fun y => f (x + K⁻¹ • y)) 0

namespace SharpAt

theorem of_jet (h : AtCost n a f x) (hK : Ev (1 ≤ K)) : SharpAt K n a f x := by
  have t := JetAt.comp_add_left x
    (x := K⁻¹ • (0 : D)) (h.congr_point (.of_forall (by simp)))
  simpa only [one_pow, one_mul] using
    rescale (c := K⁻¹) t (.of_forall le_rfl) (by ugrow [hK])

theorem to_jet (h : SharpAt K n a f x) (hK : Ev (1 ≤ K)) :
    AtCost n (K ^ n * a) f x := by
  refine (JetAt.comp_add_left (-x)
    (rescale (c := K) (h.congr_point (.of_forall (by simp))) hK (by ugrow [hK]))).congr ?_
  filter_upwards [hK] with _ hk
  refine Eventually.of_forall fun z => ?_
  simp only [inv_smul_smul₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)), add_neg_cancel_left]

theorem value (h : SharpAt K n a f x) : ‖f x‖ ≲ a := by
  simpa only [smul_zero, add_zero] using Budget.bound_base.mp h.val

theorem germ (h : SharpAt K n a f x) (he : Ev (f =ᶠ[𝓝 x] g)) : SharpAt K n a g x := by
  refine h.congr ?_
  filter_upwards [he] with _ he
  exact he.symm.comp_tendsto (by
    have h' : Continuous (fun y => x + K⁻¹ • y) :=
      continuous_const.add (continuous_const.smul continuous_id)
    simpa only [smul_zero, add_zero] using h'.tendsto 0)

theorem deriv_small (h : SharpAt K (n+1) a f x) :
    SharpAt K n a (K⁻¹ • fderiv ℝ f) x :=
  h.fderiv.congr (.of_forall (Eventually.of_forall fun z => by
    dsimp only
    rw [fderiv_comp_smul (f := fun y => f (x+y)), fderiv_comp_add_left]
    rfl))

theorem deriv (h : SharpAt K (n+1) a f x) (hK : Ev (1 ≤ K)) :
    SharpAt K n (K * a) (fderiv ℝ f) x := by
  refine (h.deriv_small.const_smul .rfl).congr ?_
  filter_upwards [hK] with _ hk
  exact Eventually.of_forall fun _ => (smul_inv_smul₀ (ne_of_gt (zero_lt_one.trans_le hk)) _).symm

theorem centered (h : AtCost n a f x) (hK : Ev (1 ≤ K)) :
    AtCost n a (fun y => K • f (x + K⁻¹ • y) - K • f (x + K⁻¹ • (0 : D))) 0 := by
  have hs := (of_jet h hK).cd
  cases n with
  | zero =>
    refine JetAt.of_order_zero
      ((by simpa only [Nat.cast_zero] using hs : Ev (ContDiffAt ℝ 0 _ _)).mono
        fun h => (contDiffAt_const.smul h).sub contDiffAt_const) ?_
    simp only [sub_self, norm_zero]
    exact .zero
  | succ n =>
    refine JetAt.of_hasFDerivAt (of_jet h.fderiv hK) ?_ ?_
    · simp only [sub_self, norm_zero]
      exact .zero
    · filter_upwards [hs, hK] with _ hs hk
      filter_upwards [hs.eventually (by simp)] with y hy
      have hy := hy.differentiableAt (by simp)
      refine HasFDerivAt.sub_const _ ?_
      have hd := hy.hasFDerivAt.const_smul K
      rw [fderiv_comp_smul (f := fun y => f (x+y)), fderiv_comp_add_left,
        smul_inv_smul₀ (ne_of_gt (zero_lt_one.trans_le hk))] at hd
      exact hd

end SharpAt

/-! ## Global composition -/

section global
variable [ProperSpace E] {H : E → F}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.standard_comp_base
    (hf : AtCost n 1 f x) (hs : ContDiff ℝ n H) :
    AtCost n 1 (H ∘ f) x :=
  let ⟨_, h⟩ := Appears.of_bound hf
  (h.comp hs.contDiffAt).jet

variable [CompleteSpace F]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.lip_base
    (hf : AtCost n 1 f x) (hg : AtCost n 1 g x)
    (hfg : AtCost n a (f - g) x)
    (hs : ContDiff ℝ (n + 1 : ℕ) H) :
    AtCost n a (H ∘ f - H ∘ g) x := by
  by_cases ha : 1 ≲ a
  · have hs' := hs.of_le (m := n) (by exact_mod_cast n.le_succ)
    exact ((hf.standard_comp_base hs').sub (hg.standard_comp_base hs')).mono
      (Budget.bound_base.mpr ha)
  · obtain ⟨_, h⟩ := Appears.of_bound hg
    exact (h.shift hfg ha).lip h hfg hs.contDiffAt

/-- Taylor linearization about a third input `r`. All inputs bounded in
jets; `f - g` of size `b`; both `f` and `g` within `a` of `r`.
Use `Appears.linear` for a local map and inputs approaching a common
value in its domain. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.taylor_base {r : Hy (D → E)}
    (hf : AtCost n 1 f x) (hg : AtCost n 1 g x) (hr : AtCost n 1 r x)
    (hfg : AtCost n b (f - g) x)
    (hfr : AtCost n a (f - r) x) (hgr : AtCost n a (g - r) x)
    (hs : ContDiff ℝ (n + 2 : ℕ) H) :
    AtCost n (a * b)
      (fun z => H (f z) - H (g z) - fderiv ℝ H (r z) (f z - g z)) x := by
  by_cases ha : 1 ≲ a
  · have hs' := hs.of_le (m := (n+1 : ℕ)) (by exact_mod_cast (n+1).le_succ)
    have hd := hr.standard_comp_base
      (hs'.fderiv_right (by rw [← Nat.cast_succ]))
    have hd := hd.clm_apply hfg (.const _)
    simp only [one_mul] at hd
    exact ((hf.lip_base hg hfg hs').sub hd).mono (Budget.bound_base.mpr (by ugrow [ha]))
  · obtain ⟨_, h⟩ := Appears.of_bound hr
    exact (h.shift hfr ha).linear (h.shift hgr ha) h hfg hfr hgr hs.contDiffAt

end global

/-! ## Evaluation at a fast angle, in scaled norm -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.relax
    (hf : AtCost n a f x) (h : a ≲ b) : AtCost n b f x :=
  hf.mono (Budget.bound_base.mpr h)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.less
    (hf : AtCost n a f x) (h : m ≤ n) : AtCost m a f x :=
  hf.of_le (.of_forall h)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.cost
    (hf : AtCost n a f x) : ‖f x‖ ≲ a :=
  Budget.bound_base.mp hf.val

namespace SharpAt

variable {x : Hy Sp} {v : Hy (Pad → E)} {φ ψ : Hy Scalar}

private theorem centered_angle (hK : Ev (1 ≤ K)) (hφ : AtCost n 1 φ x) :
    AtCost n 1
      (fun y => angle φ K⁻¹ (x + K⁻¹ • y) - angle φ K⁻¹ (x + K⁻¹ • (0 : Sp))) 0 := by
  have hid : AtCost n 1 (fun y : Sp => y) 0 := JetAt.id (.const _)
  have hb := (hid.const_smul (c := K⁻¹) .rfl).relax (b := 1) (by ugrow [hK])
  refine (hb.prodMk (centered hφ hK)).congr (.of_forall (Eventually.of_forall fun y => ?_))
  simp only [angle, Prod.mk_sub_mk, inv_inv, smul_zero, add_zero, add_sub_cancel_left]
  rfl

theorem at_angle (hK : Ev (1 ≤ K)) (hφ : AtCost n 1 φ x)
    (hv : ∀ t : Hy ℝ, AtCost n a v (x, t)) :
    SharpAt K n a (v ∘ angle φ K⁻¹) x := by
  refine JetAt.comp_centered
    (f := fun y => angle φ K⁻¹ (x + K⁻¹ • y)) ?_ (centered_angle hK hφ) (.const _)
  simp only [smul_zero, add_zero]
  exact hv _

private theorem fst_seg {x : Sp} {s t : ℝ} {z : Pad}
    (h : z ∈ segment ℝ (x, s) (x, t)) : x = z.1 := by
  obtain ⟨a, b, _, _, e, rfl⟩ := h
  change x = a • x + b • x
  rw [← add_smul, e, one_smul]

theorem sub_angle [CompleteSpace E] (hK : Ev (1 ≤ K))
    (hφ : AtCost n 1 φ x) (hψ : AtCost n 1 ψ x)
    (hd : AtCost n b (φ - ψ) x)
    (hv : ∀ t : Hy ℝ, AtCost (n+1) a v (x, t)) :
    SharpAt K n (a * (K * b)) (v ∘ angle φ K⁻¹ - v ∘ angle ψ K⁻¹) x := by
  refine JetAt.comp_sub_centered
    (f := fun y => angle φ K⁻¹ (x + K⁻¹ • y))
    (g := fun y => angle ψ K⁻¹ (x + K⁻¹ • y)) ?_
    (centered_angle hK hφ) (centered_angle hK hψ) ?_ (.const _)
  · simp only [angle, Prod.mk_sub_mk, sub_self, inv_inv, ← mul_sub]
    exact JetAt.zero.prodMk ((of_jet hd hK).const_smul .rfl)
  · simp only [smul_zero, add_zero]
    intro z hz
    exact (hv z.2).congr_point (hz.mono fun h => Prod.ext (fst_seg h) rfl)

/-- If both phase and amplitude change, pay both errors. -/
theorem diff_angle [CompleteSpace E] (hK : Ev (1 ≤ K))
    {u : Hy (Pad → E)} {c : Hy ℝ}
    (hφ : AtCost n 1 φ x) (hψ : AtCost n 1 ψ x)
    (hd : AtCost n b (φ - ψ) x)
    (huv : ∀ t : Hy ℝ, AtCost n c (u - v) (x, t))
    (hv : ∀ t : Hy ℝ, AtCost (n+1) a v (x, t))
    (rate : K * a * b ≲ c) :
    SharpAt K n c (u ∘ angle φ K⁻¹ - v ∘ angle ψ K⁻¹) x :=
  ((at_angle hK hφ huv).add
    ((sub_angle hK hφ hψ hd hv).relax (by ugrow [rate]))).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

end SharpAt

namespace SharpAt

theorem lower (h : SharpAt K n a f x) (hle : m ≤ n) : SharpAt K m a f x :=
  h.less hle

theorem enlarge (h : SharpAt K n a f x) (hab : a ≲ b) : SharpAt K n b f x :=
  h.relax hab

/-- A slow part at regular cost and a fast part saving a frequency. -/
theorem two_speed (hK : Ev (1 ≤ K)) {x : Hy Sp} {f g : Hy (Sp → E)}
    (hf : AtCost (n+1) a f x) (hg : SharpAt K (n+1) b (g - f) x)
    (rate : K * b ≲ a) :
    AtCost 1 a g x ∧ SharpAt K n a (j1 g) x := by
  have hu := ((hg.lower (Nat.succ_pos n)).to_jet hK).relax (b := a) (by simpa using rate)
  constructor
  · simpa only [Pi.sub_apply, sub_add_cancel] using hu.add (hf.less (Nat.succ_pos n))
  have hd : SharpAt K n a (fderiv ℝ (g - f) + fderiv ℝ f) x :=
    ((hg.deriv hK).relax rate).add (of_jet hf.fderiv hK)
  have hd' : SharpAt K n a (fderiv ℝ g) x := by
    apply hd.germ
    filter_upwards [hu.cd, (hf.less (Nat.succ_pos n)).cd] with _ h1 h2
    filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with z hz hz'
    rw [Pi.add_apply, ← fderiv_add (hz.differentiableAt (by simp))
      (hz'.differentiableAt (by simp)), sub_add_cancel]
  have ho : SharpAt K n a g x := by
    have hm := hg.enlarge (b := a) (by ugrow [hK, rate])
    simpa only [Pi.sub_apply, sub_add_cancel] using
      (hm.add (of_jet hf hK)).less n.le_succ
  exact ho.prodMk (JetAt.pi fun i =>
    hd'.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1)))

end SharpAt

namespace Rep

variable {r s : Hy Rep} {x : Hy Sp}

theorem fast (hK : Ev (1 ≤ K)) (hφ : AtCost n 1 r.φ x)
    (h : ∀ t : Hy ℝ, AtCost n a r.amp (x, t)) :
    SharpAt K n (K⁻¹ * a) (r.eval K - r.g) x := by
  simp only [eval, add_sub_cancel_left]
  exact (SharpAt.at_angle hK hφ h).const_smul .rfl

/-- Even in the variation of the phase, the cost `K` compensation
works, and if amplitude is small one keeps its smallness factor. -/
theorem diff_fast (hK : Ev (1 ≤ K))
    {c d : Hy ℝ}
    (hφ : AtCost n 1 r.φ x) (hψ : AtCost n 1 s.φ x)
    (hd : AtCost n d (r.φ - s.φ) x)
    (h : ∀ t : Hy ℝ, AtCost n b (r.amp - s.amp) (x, t))
    (hs : ∀ t : Hy ℝ, AtCost (n+1) a s.amp (x, t))
    (rate₁ : K⁻¹ * b ≲ c) (rate₂ : a * d ≲ c) :
    SharpAt K n c (r.eval K - s.eval K - (r.g - s.g)) x := by
  have h' := SharpAt.diff_angle hK hφ hψ hd
    (fun t => (h t).relax (b := K * c) (by ugrow [rate₁, hK]))
    hs (by ugrow [rate₂])
  simp only [eval, add_sub_add_comm, add_sub_cancel_left, ← smul_sub]
  exact (h'.const_smul (c := K⁻¹) .rfl).relax (by ugrow [hK])

end Rep

/-! ## The size threshold -/

abbrev β (ω : Scale) : Hy ℝ := Real.sqrt ω.σ

section

variable (ω : Scale)

theorem one_le_K : Ev (1 ≤ ω.K) :=
  ω.huge.one_lt.mono fun h => h.le

theorem β_pos : Ev (0 < β ω) :=
  ω.σ_pos.mono fun h => Real.sqrt_pos_of_pos h

theorem β_sq : Ev (β ω ^ 2 = ω.σ) :=
  ω.σ_pos.mono fun h => Real.sq_sqrt h.le

theorem β_sub : β ω ≺[ω.sub] 1 := by
  ugrow [ω.a_sub, ω.σ_sub, β_sq ω]

theorem β_poly : β ω ≐[ω.poly] 1 := by
  ugrow [ω.σ_poly, β_sq ω]

theorem β_tiny : β ω ≺ 1 := by ugrow [β_sub ω]

theorem β_low : ω.K⁻¹ ≺ β ω ^ 4 := by
  ugrow [ω.σ_eq, ω.a_pow, ω.L_slim, ω.a_pos, β_sq ω]

theorem β_high : β ω ^ 5 ≺ ω.K⁻¹ := by
  ugrow [ω.a_sub, ω.σ_sub, ω.a_pow, ω.K_pos, β_sq ω]

theorem σ_tiny : ω.σ ≺ 1 := by ugrow [β_sq ω, β_tiny ω]

theorem Kinv_σ : ω.K⁻¹ ≺ ω.σ := by ugrow [β_sq ω, β_tiny ω, β_low ω]

theorem σ_β : ω.σ ≺ β ω := by ugrow [β_sq ω, β_pos ω, β_tiny ω]

theorem Kinv_β : ω.K⁻¹ ≺ β ω := by ugrow [Kinv_σ ω, σ_β ω]

theorem Kpow_le (h : m ≤ n) : ω.K ^ m ≲ ω.K ^ n :=
  .of_abs_le ((one_le_K ω).mono fun hx => by
    simp only [abs_pow]
    exact pow_le_pow_right₀ (hx.trans (le_abs_self _)) h)

theorem Kpow_inv_le (h : m ≤ n) : (ω.K ^ n)⁻¹ ≲ (ω.K ^ m)⁻¹ :=
  .of_abs_le ((one_le_K ω).mono fun hx => by
    simp only [abs_inv, abs_pow]
    have h' : 1 ≤ |ω.K| := hx.trans (le_abs_self _)
    simpa only [one_div] using one_div_le_one_div_of_le
      (pow_pos (zero_lt_one.trans_le h') _) (pow_le_pow_right₀ h' h))

end

/-! ## Invariance operations -/

namespace Shifts

variable {X Y Z : Type*} [Add X] {v : X} {A A' : Set X} {f g : X → Y}

theorem restrict (h : Shifts A v f) (hA : A' ⊆ A) : Shifts A' v f :=
  fun x hx => h x (hA hx)

theorem const (y : Y) : Shifts A v (fun _ => y) := fun _ _ => rfl

theorem zero [Zero Y] : Shifts A v (0 : X → Y) := const 0

theorem prod {g : X → Z} (hf : Shifts A v f) (hg : Shifts A v g) :
    Shifts A v (fun x => (f x, g x)) :=
  fun x hx => Prod.ext (hf x hx) (hg x hx)

theorem comp (hf : Shifts A v f) (H : Y → Z) : Shifts A v (H ∘ f) :=
  fun x hx => congrArg H (hf x hx)

theorem add [Add Y] (hf : Shifts A v f) (hg : Shifts A v g) : Shifts A v (f + g) :=
  (hf.prod hg).comp (fun z => z.1 + z.2)

theorem sub [Sub Y] (hf : Shifts A v f) (hg : Shifts A v g) : Shifts A v (f - g) :=
  (hf.prod hg).comp (fun z => z.1 - z.2)

theorem smul [SMul Y Z] {g : X → Z} (hf : Shifts A v f) (hg : Shifts A v g) :
    Shifts A v (f • g) :=
  (hf.prod hg).comp (fun z => z.1 • z.2)

theorem congr (hf : Shifts A v f) (he : EqOn f g A) (ha : MapsTo (· + v) A A) :
    Shifts A v g :=
  fun x hx => by rw [← he (ha hx), hf _ hx, he hx]

end Shifts

namespace Shifts

variable {v : D} {f : D → E}

protected theorem fderiv (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (fderiv ℝ f) := by
  intro x hx
  rw [← fderiv_comp_add_right]
  apply EventuallyEq.fderiv_eq
  filter_upwards [ho.mem_nhds hx] using hf

theorem deriv (hf : Shifts A v f) (ho : IsOpen A) (u : D) :
    Shifts A v (fun x => fderiv ℝ f x u) :=
  (hf.fderiv ho).comp (fun L => L u)

end Shifts

namespace Shifts
variable {A : Set Sp} {v : Sp} {f : Sp → E}

protected theorem pd (hf : Shifts A v f) (ho : IsOpen A) (i : Fin 4) :
    Shifts A v (pd i f) :=
  hf.deriv ho _

protected theorem grad (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (grad f) :=
  fun x hx => funext fun i => hf.pd ho i x hx

protected theorem hess (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (hess f) :=
  fun x hx => funext fun i => funext fun j => (hf.pd ho j).pd ho i x hx

protected theorem j1 (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (j1 f) :=
  hf.prod (hf.grad ho)

protected theorem j2 (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (j2 f) :=
  (hf.j1 ho).prod (hf.hess ho)

protected theorem jCov {f : Scalar} (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (jCov f) :=
  (hf.grad ho).prod (hf.hess ho)

end Shifts

namespace Shifts

variable {A : Set Pad} {v : Pad} {f : Pad → E}

protected theorem dTheta (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (dTheta f) :=
  hf.deriv ho _

protected theorem dSpace (hf : Shifts A v f) (ho : IsOpen A) (i : Fin 4) :
    Shifts A v (dSpace i f) :=
  hf.deriv ho _

protected theorem jFast (hf : Shifts A v f) (ho : IsOpen A) :
    Shifts A v (jFast f) :=
  fun x hx =>
    Prod.ext
      (Prod.ext
        (Prod.ext (hf x hx) (funext fun i => hf.dSpace ho i x hx))
        (funext fun i => funext fun j => (hf.dSpace ho j).dSpace ho i x hx))
      (Prod.ext
        (Prod.ext (hf.dTheta ho x hx)
          (funext fun i => (hf.dTheta ho).dSpace ho i x hx))
        ((hf.dTheta ho).dTheta ho x hx))

end Shifts

theorem padded_open {A : Set Sp} (ho : IsOpen A) : IsOpen (padded A) :=
  ho.preimage continuous_fst

theorem padded_mono {A A' : Set Sp} (hA : A ⊆ A') : padded A ⊆ padded A' :=
  preimage_mono hA

theorem Shifts.pad {E : Type*} {A : Set Sp} {v : Sp} {t : ℝ} {f : Sp → E} (h : Shifts A v f) :
    Shifts (padded A) (v, t) (fun z => f z.1) :=
  fun _ hz => h _ hz

namespace Shape

open scoped Real
variable {b : Beam} {A A' : Set Sp} {u v : Carrier}

theorem restrict (h : Shape b A u) (hA : A' ⊆ A) : Shape b A' u :=
  ⟨fun _ hx => h.periodic _ (hA hx), fun _ hx => h.support _ (hA hx)⟩

theorem congr (h : Shape b A u) (he : EqOn u v (padded A)) : Shape b A v where
  periodic x hx := by
    rw [← show (fun t => u (x,t)) = (fun t => v (x,t)) from funext fun _ => he hx]
    exact h.periodic x hx
  support x hx hr t := (he hx).symm.trans (h.support x hx hr t)

theorem zero : Shape b A 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem add (hu : Shape b A u) (hv : Shape b A v) : Shape b A (u + v) where
  periodic x hx := (hu.periodic x hx).add (hv.periodic x hx)
  support x hx hr t := by
    rw [Pi.add_apply, hu.support x hx hr t, hv.support x hx hr t, add_zero]

theorem sub (hu : Shape b A u) (hv : Shape b A v) : Shape b A (u - v) where
  periodic x hx := (hu.periodic x hx).sub (hv.periodic x hx)
  support x hx hr t := by
    rw [Pi.sub_apply, hu.support x hx hr t, hv.support x hx hr t, sub_zero]

theorem mul (hu : Shape b A u) (f : Scalar) :
    Shape b A (fun z => f z.1 • u z) where
  periodic x hx t := congrArg (f x • ·) (hu.periodic x hx t)
  support x hx hr t := by rw [hu.support x hx hr t, smul_zero]

theorem shifts (hu : Shape b A u) : Shifts (padded A) (0, 2 * π) u := by
  rintro ⟨x,t⟩ hx
  rw [Prod.mk_add_mk, add_zero]
  exact hu.periodic _ hx t

end Shape

namespace Rep.Periodic

variable {A A' : Set Sp} {P : ℝ} {r s : Rep}

theorem restrict (h : Periodic A P r) (hA : A' ⊆ A) : Periodic A' P r :=
  ⟨h.g.restrict hA, h.amp.restrict (padded_mono hA), h.φ.restrict hA⟩

theorem zero : Periodic A P 0 :=
  ⟨.zero, .zero, .zero⟩

theorem add (hr : Periodic A P r) (hs : Periodic A P s) : Periodic A P (r + s) :=
  ⟨hr.g.add hs.g, hr.amp.add hs.amp, hr.φ.add hs.φ⟩

theorem sub (hr : Periodic A P r) (hs : Periodic A P s) : Periodic A P (r - s) :=
  ⟨hr.g.sub hs.g, hr.amp.sub hs.amp, hr.φ.sub hs.φ⟩

theorem eval (hr : Periodic A P r) (K : ℝ) : Shifts A (tx P 0) (r.eval K) := by
  intro x hx
  have he : angle r.φ K⁻¹ (x + tx P 0) = angle r.φ K⁻¹ x + (tx P 0, 0) := by
    rw [angle, angle, Prod.mk_add_mk, add_zero, hr.φ _ hx]
  have hz : angle r.φ K⁻¹ x ∈ padded A := hx
  simp only [Rep.eval, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
  rw [hr.g x hx, he, hr.amp _ hz]

end Rep.Periodic

/-! ## Cost of a representative -/

structure RepCost (A : Set Sp) (n : ℕ) (a : Hy ℝ) (r : Hy Rep) : Prop where
  g : JB A n a r.g
  amp : JB (padded A) n a r.amp
  φ : JB A n a r.φ

namespace RepCost

variable {A A' : Set Sp} {r s : Hy Rep}

theorem lower (h : RepCost A n a r) (hle : m ≤ n) : RepCost A m a r :=
  ⟨h.g.lower hle, h.amp.lower hle, h.φ.lower hle⟩

theorem mono (h : RepCost A n a r) (hab : a ≲ b) : RepCost A n b r :=
  ⟨h.g.mono hab, h.amp.mono hab, h.φ.mono hab⟩

theorem restrict (h : RepCost A n a r) (hA : A' ⊆ A) : RepCost A' n a r :=
  ⟨h.g.restrict hA, h.amp.restrict (padded_mono hA), h.φ.restrict hA⟩

theorem zero : RepCost A n a 0 :=
  ⟨.zero, .zero, .zero⟩

theorem add (hr : RepCost A n a r) (hs : RepCost A n a s) : RepCost A n a (r + s) :=
  ⟨hr.g.add hs.g, hr.amp.add hs.amp, hr.φ.add hs.φ⟩

theorem sub (hr : RepCost A n a r) (hs : RepCost A n a s) : RepCost A n a (r - s) :=
  ⟨hr.g.sub hs.g, hr.amp.sub hs.amp, hr.φ.sub hs.φ⟩

variable {ω : Scale}

theorem negl (h : RepCost A n a r) (ha : a ≺[ω.poly] 1) : RepNegl ω A n r :=
  ⟨h.g.negl ha, h.amp.negl ha, h.φ.negl ha⟩

end RepCost

namespace RepNegl

variable {A : Set Sp} {ω : Scale} {r : Hy Rep}

theorem allow (h : RepNegl ω A n r) :
    ∀ᶠ c : Hy ℝ in allowance ω.poly, RepCost A n c r := by
  filter_upwards [h.g.allow, h.amp.allow, h.φ.allow] with _ g amp φ
  exact ⟨g, amp, φ⟩

theorem lower (h : RepNegl ω A n r) (hle : m ≤ n) : RepNegl ω A m r :=
  ⟨h.g.lower hle, h.amp.lower hle, h.φ.lower hle⟩

end RepNegl

namespace RepCost

variable {A : Set Sp} {r s : Hy Rep} {x : Hy Sp}

theorem fast (hK : Ev (1 ≤ K))
    (hr : RepCost A n 1 r) (ha : JB (padded A) n a r.amp)
    (hx : Ev (x ∈ A)) :
    SharpAt K n (K⁻¹ * a) (r.eval K - r.g) x :=
  Rep.fast hK (hr.φ x hx) (fun _ => ha _ hx)

theorem diff_fast (hK : Ev (1 ≤ K)) {c : Hy ℝ}
    (hr : RepCost A n 1 r) (hs : RepCost A n 1 s)
    (ha : JB (padded A) (n+1) a s.amp)
    (hd : RepCost A n b (r - s))
    (rate₁ : K⁻¹ * b ≲ c) (rate₂ : a * b ≲ c) (hx : Ev (x ∈ A)) :
    SharpAt K n c (r.eval K - s.eval K - (r.g - s.g)) x :=
  Rep.diff_fast hK (hr.φ _ hx) (hs.φ _ hx) (hd.φ _ hx)
    (fun _ => hd.amp _ hx) (fun _ => ha _ hx) rate₁ rate₂

theorem diff_wave (hK : Ev (1 ≤ K))
    (hr : RepCost A (n+1) 1 r) (hs : RepCost A (n+2) 1 s)
    (hd : RepCost A (n+1) b (r - s)) (hx : Ev (x ∈ A)) :
    SharpAt K n (K * b) (j1 (r.eval K - s.eval K)) x := by
  have hf := hr.diff_fast hK (hs.lower (n+1).le_succ) hs.amp hd
    (c := b) (by ugrow [hK]) (by ugrow []) hx
  exact (hf.two_speed hK ((hd.g x hx).relax (by ugrow [hK])) .rfl).2

theorem wave (hK : Ev (1 ≤ K)) (hr : RepCost A (n+1) 1 r) (hx : Ev (x ∈ A)) :
    SharpAt K n 1 (j1 (r.eval K)) x :=
  ((hr.fast hK hr.amp hx).two_speed hK (hr.g x hx) (by ugrow [hK])).2

theorem low (hK : Ev (1 ≤ K)) (hr : RepCost A 1 1 r) :
    JB A 1 1 (r.eval K) :=
  fun x hx => ((hr.fast hK hr.amp hx).two_speed hK (hr.g x hx) (by ugrow [hK])).1

theorem of_diff (hd : RepCost A n a (r - s)) (hs : RepCost A n b s) (hab : a ≲ b) :
    RepCost A n b r := by
  simpa only [sub_add_cancel] using (hd.mono hab).add hs

variable {beam : Beam} {u : Hy TenField}

theorem slow (h : RepCost A n a (r - rest beam u)) :
    JB A n a (r.g - u) := h.g

theorem amp_rest (h : RepCost A n a (r - rest beam u)) :
    JB (padded A) n a r.amp := by
  have h' : JB (padded A) n a (r.amp - 0) := h.amp
  simpa only [sub_zero] using h'

theorem diff_low (hK : Ev (1 ≤ K)) (hd : RepCost A 1 b (r - rest beam u))
    (hr : RepCost A 1 1 r) :
    JB A 1 b (r.eval K - u) := by
  intro x hx
  have hf := hr.fast hK hd.amp_rest hx
  have he : SharpAt K 1 (K⁻¹ * b) (r.eval K - u - (r.g - u)) x := by
    simpa only [sub_sub_sub_cancel_right] using hf
  exact (he.two_speed hK (hd.slow x hx) (by ugrow [hK])).1

end RepCost

namespace Leads

variable {A : Set Sp} {ω : Scale} {δ : Hy ℝ} {r : Hy Rep} {c : Hy TenField}

/-- Repackage all little errors with one payment `a`; include column
cost in the payment for moving the whole representative.
Equivalently the payment allows leading error `β*a` on the slow
scale. This form is convenient since each error-correction step in
propagation gains a factor `β`. -/
theorem pay (h : Leads ω A n δ c r) (hc : JB A n 1 c) :
    ∃ a : Hy ℝ,
      δ * ω.σ ≲ a ∧ a ≺₀ δ * β ω ∧ RepCost A n a r ∧
      JB A n (β ω * a) (r.g - (δ * ω.σ) • c) := by
  obtain ⟨d, hd, hd', hg, ha, hp⟩ := (allowance_small_base.and
    ((allowance_ge_base (β_tiny ω)).and
      (h.slow.allow.and (h.amp.allow.and h.phase.allow)))).exists
  let a : Hy ℝ := d * (δ * β ω)
  have hs : δ * ω.σ ≲ a := by unfold a; ugrow [β_sq ω, hd']
  have hg' := hg.mono (b := β ω * a) (by unfold a; ugrow [β_sq ω])
  refine ⟨a, hs, by unfold a; ugrow [hd], ⟨?_, ha, hp⟩, hg'⟩
  simpa only [sub_add_cancel] using (hg'.mono (by ugrow [β_tiny ω])).add
    ((hc.const_smul hs).mono (b := a) (by ugrow []))

theorem paid (ha : a ≺₀ δ * β ω) (hr : RepCost A n a r)
    (hg : JB A n (β ω * a) (r.g - (δ * ω.σ) • c)) :
    Leads ω A n δ c r :=
  ⟨hg.little (by ugrow [β_sq ω, ha]), hr.amp.little ha, hr.φ.little ha⟩

theorem lower (h : Leads ω A n δ c r) (hle : m ≤ n) : Leads ω A m δ c r :=
  ⟨h.slow.lower hle, h.amp.lower hle, h.phase.lower hle⟩

theorem cost (h : Leads ω A n δ c r) (hc : JB A n 1 c) :
    RepCost A n (δ * β ω) r :=
  let ⟨_, _, ha, hr, _⟩ := h.pay hc
  hr.mono ha.bound

end Leads

theorem Accurate.lower {A : Set Sp} {ω : Scale} {δ : Hy ℝ} {beam : Beam}
    {c : Hy TenField} {d : Hy Stamp}
    (h : Accurate ω beam A n δ c d) (hle : m ≤ n) :
    Accurate ω beam A m δ c d := by
  have hr : δ * (ω.K ^ n)⁻¹ ≲ δ * (ω.K ^ m)⁻¹ := Bound.mul .rfl (Kpow_inv_le ω hle)
  exact ⟨h.leads.lower hle, h.shape, (h.del.lower hle).mono hr,
    (h.eik.lower hle).mono hr, (h.eval.lower hle).mono hr⟩

end Stab.Laser.Next

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
