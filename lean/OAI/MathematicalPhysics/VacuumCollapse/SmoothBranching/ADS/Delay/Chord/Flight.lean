module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord.ChordAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision

/-!
# Develop the ray family; leading endpoint profile
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter
open scoped Real
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Taylor calculus

For the interior argument we use leading-order terms: `Head n f a` asserts
that `f` has leading coefficient `a` (possibly zero) in order `n`, lower
terms vanishing. It admits a simple calculus for sums, products and so
on. Combining it with joint smoothness, via smooth division, also gives
spatial evaluation and differentiation rules.
-/

section

variable {X Y E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {y : Y} {n m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Smooth on a neighborhood. -/
def Silk (f : X → E) (x : X) : Prop := Cal.SmoothNear f x

namespace Silk

variable {f g : X → E}

theorem cd (hf : Silk f x) : ContDiffAt ℝ ∞ f x := Cal.SmoothNear.contDiffAt hf
theorem ct (hf : Silk f x) : ContinuousAt f x := hf.cd.continuousAt
theorem diff (hf : Silk f x) : DifferentiableAt ℝ f x := hf.cd.differentiableAt (by simp)
theorem ev (hf : Silk f x) : ∀ᶠ y in 𝓝 x, Silk f y := Cal.SmoothNear.eventually hf

theorem congr (hf : Silk f x) (h : f =ᶠ[𝓝 x] g) : Silk g x := Cal.SmoothNear.congr hf h

theorem comp {f : Y → E} {g : X → Y} (hf : Silk f (g x)) (hg : Silk g x) :
    Silk (fun y => f (g y)) x := Cal.SmoothNear.comp hf hg

theorem after {f : Y → E} {g : X → Y} (hf : Silk f y) (hg : Silk g x) (h : g x = y := by rfl) :
    Silk (fun y => f (g y)) x := (h ▸ hf : Silk f (g x)).comp hg

theorem all (h : ContDiff ℝ ∞ f) : Silk f x := Cal.SmoothNear.of_contDiff h

theorem const {a : E} : Silk (fun _ => a) x := all contDiff_const
theorem id : Silk (fun z => z) x := all contDiff_id

theorem add (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => f z + g z) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.add h.2

theorem sub (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => f z - g z) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.sub h.2

theorem neg (hf : Silk f x) :
    Silk (fun z => -f z) x :=
  Eventually.mono hf fun _ h => h.neg

theorem prod {g : X → F} (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => (f z, g z)) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.prodMk h.2

theorem mul {f : X → ℝ} {g : X → ℝ} (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => f z * g z) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.mul h.2

theorem smul {f : X → ℝ} (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => f z • g z) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.smul h.2

theorem app {f : X → (E →L[ℝ] F)} (hf : Silk f x) (hg : Silk g x) :
    Silk (fun z => f z (g z)) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.clm_apply h.2

theorem fst {f : X → E × F} (hf : Silk f x) :
    Silk (fun z => (f z).1) x :=
  Eventually.mono hf fun _ h => h.fst

theorem snd {f : X → E × F} (hf : Silk f x) :
    Silk (fun z => (f z).2) x :=
  Eventually.mono hf fun _ h => h.snd

theorem inv {f : X → ℝ} (hf : Silk f x) (h : f x ≠ 0) :
    Silk (fun z => (f z)⁻¹) x :=
  (Eventually.and hf (hf.ct.eventually_ne h)).mono fun _ h => h.1.inv h.2

theorem lin (hf : Silk f x) (L : E →L[ℝ] F) :
    Silk (fun z => L (f z)) x := const.app hf

theorem D (hf : Silk f x) : Silk (fderiv ℝ f) x := Cal.SmoothNear.fderiv_right hf

theorem der {f : ℝ → E} {t} (hf : Silk f t) : Silk (deriv f) t := hf.D.app const

theorem pi {f : X → ι → E} : Silk f x ↔ ∀ i, Silk (fun y => f y i) x := Cal.SmoothNear.pi

theorem mat {f : X → Matrix ι κ E} :
    Silk f x ↔ ∀ i j, Silk (fun y => f y i j) x := Cal.SmoothNear.matrix

theorem quot [FiniteDimensional ℝ X] [CompleteSpace E]
    {d : X → ℝ} (hd : Silk d x) (hf : Silk f x) (hn : fderiv ℝ d x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, d y = 0 → f y = 0) :
    Silk (Division.quot d f) x := by
  unfold Silk Cal.SmoothNear
  filter_upwards [hd.ev, hf.ev, hd.D.ct.eventually_ne hn,
    eventually_eventually_nhds.mpr h] with y a b c e
  exact Division.contDiffAt_quot le_rfl (a.cd.of_le (by simp)) (b.cd.of_le (by simp)) c e

section

variable {f : X × Y → E}

theorem left (hf : Silk f (x, y)) : Silk (fun u => f (u, y)) x :=
  hf.after (id.prod const)

theorem right (hf : Silk f (x, y)) : Silk (fun u => f (x, u)) y :=
  hf.after (const.prod id)

theorem DL {x} (hf : Silk f x) :
    Silk (fun p => fderiv ℝ (fun u => f (u, p.2)) p.1) x := by
  refine hf.ev.mono fun p hp => ?_
  exact ContDiffAt.fderiv (hp.after (id.snd.prod id.fst.snd)).cd id.fst.cd (by simp)

theorem DR {x} (hf : Silk f x) :
    Silk (fun p => fderiv ℝ (fun u => f (p.1, u)) p.2) x := by
  refine hf.ev.mono fun p hp => ?_
  exact ContDiffAt.fderiv (hp.after (id.fst.fst.prod id.snd)).cd id.snd.cd (by simp)

theorem derL {f : ℝ × X → E} {x} (hf : Silk f x) :
    Silk (fun p => deriv (fun u => f (u, p.2)) p.1) x := hf.DL.app const

theorem derR {f : X × ℝ → E} {x} (hf : Silk f x) :
    Silk (fun p => deriv (fun u => f (p.1, u)) p.2) x := hf.DR.app const

end

end Silk

/-- Leading term in order n, lower terms vanishing. Needs no differentiability. -/
def Head (n : ℕ) (f : ℝ → E) (a : E) : Prop :=
  ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 a) ∧ ∀ᶠ t in 𝓝 0, f t = t ^ n • g t

namespace Head

variable {f g : ℝ → E} {a b : E}

theorem unique (hf : Head n f a) (hg : Head n f b) : a = b := by
  obtain ⟨_, h, u⟩ := hf
  obtain ⟨_, k, v⟩ := hg
  apply tendsto_nhds_unique (h.mono_left (show 𝓝[≠] 0 ≤ _ from nhdsWithin_le_nhds))
  refine (k.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(u.and v).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht (h0 : t ≠ 0)
  exact smul_right_injective _ (pow_ne_zero n h0) (ht.2.symm.trans ht.1)

theorem congr (hf : Head n f a) (h : f =ᶠ[𝓝 0] g) : Head n g a := by
  obtain ⟨_, hh, u⟩ := hf
  exact ⟨_, hh, (h.and u).mono fun _ hv => hv.1.symm.trans hv.2⟩

theorem eq (hf : Head n f a) (h : a = b) : Head n f b := h ▸ hf

theorem ct (hf : ContinuousAt f 0) : Head 0 f (f 0) := ⟨f, hf, by simp⟩

theorem zero : Head n (fun _ => (0 : E)) 0 := ⟨_, tendsto_const_nhds, by simp⟩

theorem vanish (hf : Head n f a) (hn : 0 < n) : f 0 = 0 := by
  obtain ⟨_, _, u⟩ := hf
  simpa only [zero_pow hn.ne', zero_smul] using u.self_of_nhds

theorem lower (hf : Head n f a) (h : m < n) : Head m f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨g, hh, u⟩ := hf
  refine ⟨fun t => t ^ (k + 1) • g t, ?_, ?_⟩
  · simpa using! ((continuous_id'.tendsto (0 : ℝ)).pow (k + 1)).smul hh
  · simpa only [Nat.add_assoc, pow_add, mul_smul] using u

theorem succ (hf : Head n f a) : Head (n + 1) (fun t => t • f t) a := by
  obtain ⟨g, hh, u⟩ := hf
  refine ⟨_, hh, u.mono fun t ht => ?_⟩
  simp only [ht, pow_succ', mul_smul]

theorem peel (hf : Head (n + 1) (fun t => t • f t) a) (hc : ContinuousAt f 0) :
    Head n f a := by
  obtain ⟨g, hh, u⟩ := hf
  have : g 0 = a := tendsto_nhds_unique (tendsto_pure_nhds _ _) (hh.mono_left (pure_le_nhds _))
  subst a
  have e : ∀ᶠ t in 𝓝 0, t ≠ 0 → f t = t ^ n • g t := by
    filter_upwards [u] with t ht ht0
    rw [pow_succ', mul_smul] at ht
    exact smul_right_injective _ ht0 ht
  have : f 0 = (0 : ℝ) ^ n • g 0 := by
    exact tendsto_nhds_unique (hc.continuousWithinAt (s := {0}ᶜ))
      ((((continuous_id'.tendsto _).pow n).smul hh).mono_left nhdsWithin_le_nhds
        |>.congr' (EventuallyEq.symm (eventually_nhdsWithin_iff.mpr e)))
  refine ⟨_, hh, e.mono fun t ht => ?_⟩
  obtain rfl | h := eq_or_ne t 0
  · exact this
  · exact ht h

theorem add (hf : Head n f a) (hg : Head n g b) :
    Head n (fun t => f t + g t) (a + b) := by
  obtain ⟨_, h, u⟩ := hf
  obtain ⟨_, k, v⟩ := hg
  exact ⟨_, h.add k, (u.and v).mono fun t ht => by simp [ht.1, ht.2, smul_add]⟩

theorem sub (hf : Head n f a) (hg : Head n g b) :
    Head n (fun t => f t - g t) (a - b) := by
  obtain ⟨_, h, u⟩ := hf
  obtain ⟨_, k, v⟩ := hg
  exact ⟨_, h.sub k, (u.and v).mono fun t ht => by simp [ht.1, ht.2, smul_sub]⟩

theorem neg (hf : Head n f a) : Head n (fun t => -f t) (-a) := by
  simpa only [zero_sub] using zero.sub hf

theorem lin (hf : Head n f a) (L : E →L[ℝ] F) :
    Head n (fun t => L (f t)) (L a) := by
  obtain ⟨g, h, u⟩ := hf
  refine ⟨fun t => L (g t), L.continuous.continuousAt.tendsto.comp h, u.mono fun t ht => ?_⟩
  simp [ht]

theorem bi {g : ℝ → F} {b} (hf : Head n f a) (hg : Head m g b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Head (n + m) (fun t => L (f t) (g t)) (L a b) := by
  obtain ⟨p, h, u⟩ := hf
  obtain ⟨q, k, v⟩ := hg
  refine ⟨fun t => L (p t) (q t), ?_, (u.and v).mono fun t ht => ?_⟩
  · have c : Continuous (fun x : E × F => L x.1 x.2) :=
      L.isBoundedBilinearMap.continuous
    exact (c.tendsto (a, b)).comp (h.prodMk_nhds k)
  · simp [ht.1, ht.2, pow_add, mul_smul]
    exact smul_comm _ _ _

theorem smul {c : ℝ → ℝ} {b} (hc : Head m c b) (hf : Head n f a) :
    Head (m + n) (fun t => c t • f t) (b • a) := hc.bi hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem mul {c d : ℝ → ℝ} {a b} (hc : Head m c a) (hd : Head n d b) :
    Head (m + n) (fun t => c t * d t) (a * b) := hc.smul hd

theorem pi {f : ℝ → ι → E} {a} :
    Head n f a ↔ ∀ i, Head n (fun t => f t i) (a i) := by
  constructor
  · exact fun h i => h.lin (ContinuousLinearMap.proj i)
  · intro h
    choose g t e using h
    exact ⟨fun z i => g i z, tendsto_pi_nhds.mpr t,
      (eventually_all.mpr e).mono fun _ hv => funext hv⟩

theorem mat {f : ℝ → Matrix ι κ E} {a} :
    Head n f a ↔ ∀ i j, Head n (fun t => f t i j) (a i j) :=
  (pi (f := fun t i j => f t i j) (a := fun i j => a i j)).trans
    (forall_congr' fun _ => pi)

theorem little (hf : Head n f a) :
    (fun t => f t - t ^ n • a) =o[𝓝 0] fun t => t ^ n := by
  obtain ⟨g, h, u⟩ := hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [u, Metric.tendsto_nhds.mp h _ hc] with t ht hg
  rw [ht, ← smul_sub, norm_smul, ← dist_eq_norm_sub, mul_comm c]
  gcongr

end Head

theorem Silk.h0 {f : ℝ → E} (hf : Silk f 0) : Head 0 f (f 0) := Head.ct hf.ct

/-- First two Taylor coefficients (used with n=1 or n=2). -/
def pick (n : ℕ) (f : ℝ → E) : E :=
  if n = 1 then deriv f 0 else (2 : ℝ)⁻¹ • deriv (deriv f) 0

theorem Silk.pickL {f : ℝ × X → E} (hf : Silk f (0, x)) (n : ℕ) :
    Silk (fun y => pick n fun t => f (t, y)) x := by
  by_cases h : n = 1
  · simpa only [pick, ite_eq_left h] using hf.derL.right
  · simp only [pick, ite_eq_right h]
    exact const.smul hf.derL.derL.right

section

variable [CompleteSpace E] {f : ℝ → E}

private theorem shift (hf : Silk f 0) (h0 : f 0 = 0) :
    ∃ g : ℝ → E, Silk g 0 ∧ f =ᶠ[𝓝 0] (fun t => t • g t) ∧
      deriv f 0 = g 0 ∧ pick 2 f = deriv g 0 := by
  let g := Division.quot (fun t => t) f
  have hg : Silk g 0 := Silk.id.quot hf (by
    rw [fderiv_fun_id]
    intro h
    simpa using DFunLike.congr_fun h (1 : ℝ)) (Eventually.of_forall (by rintro _ rfl; exact h0))
  have e : f = fun t => t • g t :=
    funext fun t => (Division.smul_quot (f := fun t => t) (by rintro rfl; exact h0)).symm
  have h : deriv f =ᶠ[𝓝 0] fun t => t • deriv g t + g t := by
    rw [e]
    refine hg.ev.mono fun t ht => ?_
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul ht.diff.hasDerivAt).deriv
  refine ⟨g, hg, Eventually.of_forall (congrFun e), by simp [h.eq_of_nhds], ?_⟩
  have hD := (((hasDerivAt_id' (0 : ℝ)).smul hg.der.diff.hasDerivAt).add hg.diff.hasDerivAt)
  have hh := (hD.congr_of_eventuallyEq h).deriv
  simp [pick, hh, ← two_smul ℝ]

theorem Silk.h1 (hf : Silk f 0) (h0 : f 0 = 0) :
    Head 1 f (pick 1 f) := by
  obtain ⟨g, hg, e, d, _⟩ := shift hf h0
  exact (hg.h0.succ.congr e.symm).eq d.symm

theorem Silk.h2 (hf : Silk f 0) (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    Head 2 f (pick 2 f) := by
  obtain ⟨g, hg, e, d, h⟩ := shift hf h0
  rw [h]
  exact (hg.h1 (d ▸ h1)).succ.congr e.symm

theorem Head.coeff {a} (h : Head n f a) (hf : Silk f 0) (hn : n = 1 ∨ n = 2) :
    pick n f = a := by
  have h0 := h.vanish (by omega)
  rcases hn with rfl | rfl
  · exact (hf.h1 h0).unique h
  · exact (hf.h2 h0 ((hf.h1 h0).unique (h.lower (by decide)))).unique h

end

/-- A smooth family with fixed order of onset. -/
structure Lead (n : ℕ) (f : ℝ × X → E) (a : X → E) (x : X) : Prop where
  silk : Silk f (0, x)
  head : ∀ᶠ y in 𝓝 x, Head n (fun t => f (t, y)) (a y)

namespace Lead

variable [FiniteDimensional ℝ X] [CompleteSpace E] {f : ℝ × X → E} {a : X → E}

private theorem factor (h : Lead n f a x) :
    ∃ g, Silk g (0, x) ∧ a =ᶠ[𝓝 x] (fun y => g (0, y)) ∧
      ∀ᶠ p in 𝓝 (0, x), f p = p.1 ^ n • g p := by
  induction n generalizing f with
  | zero =>
    refine ⟨f, h.silk, ?_, by simp⟩
    filter_upwards [h.head,
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.silk.ev] with y hy hc
    exact hy.unique hc.left.h0
  | succ n ih =>
    have e : ∀ᶠ p in 𝓝 ((0 : ℝ), x), p.1 = 0 → f p = 0 := by
      filter_upwards [continuousAt_snd.eventually h.head]
      rintro ⟨_, _⟩ hp (rfl : _ = (0 : ℝ))
      exact hp.vanish (Nat.succ_pos n)
    let w := Division.quot Prod.fst f
    have hw : Silk w (0, x) := Silk.id.fst.quot h.silk (by
      rw [fderiv_fst]
      intro hz
      exact one_ne_zero (α := ℝ) (DFunLike.congr_fun hz (1, x))) e
    have hl : Lead n w a x := by
      refine ⟨hw, ?_⟩
      filter_upwards [h.head,
        (continuousAt_const.prodMk_nhds continuousAt_id).eventually hw.ev] with y hy hc
      refine (hy.congr ?_).peel hc.left.ct
      apply Eventually.of_forall
      intro t
      exact (Division.smul_quot (f := Prod.fst) (x := (t, y)) (g := f)
        (by rintro (rfl : t = 0); exact hy.vanish (Nat.succ_pos n))).symm
    obtain ⟨g, hg, d, u⟩ := ih hl
    refine ⟨g, hg, d, ?_⟩
    filter_upwards [e, u] with p hp hw
    rw [pow_succ', mul_smul, ← hw]
    exact (Division.smul_quot (f := Prod.fst) hp).symm

theorem coeff (h : Lead n f a x) : Silk a x := by
  obtain ⟨g, hg, e, _⟩ := h.factor
  exact hg.right.congr e.symm

theorem path (h : Lead n f a x) {p : ℝ → X} (hp : Tendsto p (𝓝 0) (𝓝 x)) :
    Head n (fun t => f (t, p t)) (a x) := by
  obtain ⟨g, hg, e, u⟩ := h.factor
  rw [e.eq_of_nhds]
  exact ⟨_, hg.ct.tendsto.comp (tendsto_id.prodMk_nhds hp),
    (tendsto_id.prodMk_nhds hp).eventually u⟩

theorem D (h : Lead n f a x) (v : X) :
    Head n (fun t => fderiv ℝ (fun y => f (t, y)) x v) (fderiv ℝ a x v) := by
  obtain ⟨g, hg, e, u⟩ := h.factor
  rw [e.fderiv_eq]
  refine ⟨_, (hg.DR.left.app (Silk.const (a := v))).ct, ?_⟩
  rw [nhds_prod_eq] at u
  filter_upwards [u.curry] with t ht
  have ht : (fun y => f (t, y)) =ᶠ[𝓝 x] (t ^ n) • (fun y => g (t, y)) := ht
  simp only [ht.fderiv_eq, fderiv_const_smul_field]
  rfl

theorem der {f : ℝ × ℝ → E} {a : ℝ → E} {x} (h : Lead n f a x) :
    Head n (fun t => deriv (fun y => f (t, y)) x) (deriv a x) := h.D 1

end Lead

end

/-! ## Smooth flow setup -/

open WGeo

/-! ### Smooth development -/

lemma disk {g} (h : Normal g) : HalfDisk g := ⟨h.smooth, h.symm⟩

lemma even [DoubleTheory] {g} (h : Normal g) : EvenDisk g := (disk h).quiet h.quiet

lemma coeff [DoubleTheory] {g} (h : Normal g) : Ray.Coeff (doubled g) :=
  (even h).coeff h.per

/-- Fixed input and apex. -/
class Bench where
  a : GravOsc
  g₁ : Rep
  g₂ : Rep
  input : Input a g₁ g₂
  q : S3
  wall : S3.z q = 0
  t : ℝ
  double : DoubleTheory
  flows : Ray.FlowTheory
  gauge : Ray.GaugeTheory

namespace Bench

attribute [scoped instance] double flows gauge

variable [Bench]

def pencil (ε : ℝ) : Ray.Metric := Ray.pencil (develop g₁) (develop g₂) ε

lemma pencil_zero : pencil 0 = Ray.empty := Ray.pencil_zero _ _

/-- Small-parameter regime. -/
def Ok (ε : ℝ) : Prop := ∀ᶠ δ in 𝓝 ε, Ray.Good (pencil δ)

lemma Ok.good {ε} (h : Ok ε) : Ray.Good (pencil ε) := by
  unfold Ok at h
  exact h.self_of_nhds

lemma ok : Ok 0 := by
  have d {g} (h : Normal g) : Ray.Coeff (develop g) :=
    ⟨(disk h).develop.of_le (by norm_cast), develop_periodic h.per⟩
  exact (d input.fst).good_pencil (d input.snd)

lemma Ok.ev {ε} (h : Ok ε) : ∀ᶠ δ in 𝓝 ε, Ok δ := eventually_eventually_nhds.mpr h

/-- Ray and momentum at time t+s. -/
def ray (ε s : ℝ) (w : V 3) : Ray.Point := Ray.flow (pencil ε) .pos t (t + s) (q, w)

/-- The positions in ambient sphere coordinates. -/
def Q (ε s : ℝ) (w : V 3) : V 4 := (ray ε s w).1.1

/-- Angular derivative of position, in the spatial frame. -/
def Y (ε s : ℝ) (w e : V 3) : V 3 :=
  Ray.coframe (Q ε s w) (fderiv ℝ (Q ε s) w e)

/-- Metric in local frame here. -/
def P (ε s : ℝ) (w : V 3) : Mat 4 4 :=
  pencil ε (t + s, (ray ε s w).1)

/-- Ray velocity in the compact frame. -/
def K (ε s : ℝ) (w : V 3) : V 4 := rootRay (P ε s w) .pos (ray ε s w).2

variable {ε s : ℝ} {w : V 3}

lemma Q_dot : Q ε s w ⬝ᵥ Q ε s w = 1 := (ray ε s w).1.2

lemma Q_ne : Q ε s w ≠ 0 := by
  intro hz
  simpa [hz] using (Q_dot (ε := ε) (s := s) (w := w))

lemma silk_ray (h : Ok ε) (hw : w ≠ 0) :
    Silk (fun x => Ray.pack (ray x.1.1 x.1.2 x.2)) ((ε, s), w) := by
  let launch (x : (ℝ × ℝ) × V 3) :=
    (x.1.1, t, t + x.1.2, (q.1, x.2))
  have d : Silk launch ((ε, s), w) := Silk.id.fst.fst.prod
    (Silk.const.prod ((Silk.const.add Silk.id.fst.snd).prod (Silk.const.prod Silk.id.snd)))
  unfold Silk Cal.SmoothNear
  filter_upwards [continuousAt_snd.eventually_ne hw,
    continuousAt_fst.fst.eventually h.ev, d.ev] with x hx he hd
  have u := Ray.smooth_joint_pencil (disk input.fst).develop (disk input.snd).develop
    .pos he t (t + x.1.2) (Ray.pack_valid (p := (q, x.2)) hx)
  refine (u.comp (f := launch) _ hd.cd).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => (Ray.liftFlow_pack ..).symm

lemma silk_Q (h : Ok ε) (hw : w ≠ 0) :
    Silk (fun x => Q x.1.1 x.1.2 x.2) ((ε, s), w) := (silk_ray h hw).fst

lemma silk_Y (h : Ok ε) (hw : w ≠ 0) (e : V 3) :
    Silk (fun x => Y x.1.1 x.1.2 x.2 e) ((ε, s), w) :=
  (silk_Q h hw).ev.mono fun _ hx =>
    Ray.cd_coframe hx.cd (hx.DR.app Silk.const).cd Q_ne

lemma silk_P (h : Ok ε) (hw : w ≠ 0) :
    Silk (fun x => P x.1.1 x.1.2 x.2) ((ε, s), w) := by
  refine (silk_Q h hw).ev.mono fun x hx => ?_
  have d := Ray.Metric.Regular.cd_pencil (disk input.fst).develop (disk input.snd).develop
    x.1.1 (t + x.1.2, Q x.1.1 x.1.2 x.2) Q_ne
  have u := (Silk.id.fst.fst.prod
    (((Silk.const (a := t)).add Silk.id.fst.snd).prod hx)).cd
  refine (d.comp x u).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => (Ray.lift_incl ..).symm

/-! ### Exact null identities on the pencil -/

lemma ray_ne (h : Ok ε) (hw : w ≠ 0) : (ray ε s w).2 ≠ 0 :=
  h.good.flow_ne .pos _ _ (p := (q, w)) hw

lemma taut (h : Ok ε) (hw : w ≠ 0) (e : V 3) :
    (ray ε s w).2 ⬝ᵥ Y ε s w e = 0 := by
  have v := Ray.pack_valid (p := (q, w)) hw
  have he : Q ε s = fun w => (Ray.liftFlow (pencil ε) .pos t (t + s) (Ray.pack (q, w))).1 := by
    funext
    rw [Ray.liftFlow_pack]
    rfl
  have d := (h.good.diff_liftFlow .pos t (t + s) v).hasFDerivAt
  have dc := (d.comp (f := fun w => Ray.pack (q, w)) w
    ((hasFDerivAt_const q.1 w).prodMk (hasFDerivAt_id _))).fst
  have dq := (dc.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))).fderiv
  have u := h.good.taut_liftFlow .pos t (t + s) v (0, e)
  rw [Ray.liftFlow_pack] at u
  unfold Y
  rw [dq]
  exact u.trans (by simp [Ray.taut, Ray.coframe_zero])

lemma reg (h : Ok ε) : Ray.RootReg (P ε s w) := h.good.reg _

lemma K_time (h : Ok ε) (hw : w ≠ 0) : K ε s w 0 = 1 :=
  (reg h).base.time_rootRay _ (ray_ne h hw)

lemma null (h : Ok ε) : K ε s w ⬝ᵥ P ε s w *ᵥ K ε s w = 0 := (reg h).rootRay_null _ _

lemma null_Y (h : Ok ε) (hw : w ≠ 0) (e : V 3) :
    vecT 0 (Y ε s w e) ⬝ᵥ P ε s w *ᵥ K ε s w = 0 := by
  rw [K, Ray.rootRay_eq, Matrix.mulVec_smul, (reg h).base.lower_rootVec,
    dotProduct_smul, Ray.dot_vecT, Ray.space_rootCov, dotProduct_comm, taut h hw]
  simp

lemma speed (h : Ok ε) (hw : w ≠ 0) :
    HasDerivAt (fun r => Q ε r w) (Ray.frame (Q ε s w) (space (K ε s w))) s := by
  have d := h.good.flow_fst_deriv .pos t (t + s) (p := (q, w)) hw
  rw [← ray, h.good.field_velocity _ _ (Ray.pack_valid (p := ray ε s w) (ray_ne h hw))] at d
  rw [K, show P ε s w = Ray.lift (pencil ε) (t + s, Q ε s w) from (Ray.lift_incl ..).symm]
  simpa using! d.scomp s ((hasDerivAt_id' s).const_add t)

end Bench

/-! ### Tangency -/

def biCL {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

lemma Head.dot {ι : Type} [Fintype ι] {f g : ℝ → ι → ℝ} {n m a b}
    (hf : Head n f a) (hg : Head m g b) :
    Head (n + m) (fun t => f t ⬝ᵥ g t) (a ⬝ᵥ b) :=
  hf.bi hg (biCL (dotProductBilin ℝ ℝ))

lemma Head.tangent {f : ℝ → V 4} {n a}
    (h : Head n (fun ε => f ε - f 0) a) (hf : ContinuousAt f 0)
    (hd : ∀ ε, f ε ⬝ᵥ f ε = 1) : a ⬝ᵥ f 0 = 0 := by
  have e := h.dot (ct (hf.add (continuousAt_const (y := f 0))))
  have : a ⬝ᵥ (f 0 + f 0) = 0 := e.unique (zero.congr (Eventually.of_forall fun t => by
    simp only [Pi.add_apply, sub_dotProduct, dotProduct_add, hd, dotProduct_comm (f 0) (f t)]
    ring))
  rw [dotProduct_add] at this
  linarith

lemma line {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

lemma Silk.lineD {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {x} (h : Silk f x) (v : X) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  h.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x v) (by simp)

namespace Bench

lemma frame_Y [Bench] {ε s : ℝ} {w : V 3} (h : Ok ε) (hw : w ≠ 0) (e : V 3) :
    Ray.frame (Q ε s w) (Y ε s w e) = fderiv ℝ (Q ε s) w e := by
  apply Ray.frame_coframe Q_ne
  let f (t : ℝ) := Q ε s (w + t • e)
  have d := (silk_Q (s := s) h hw).right
  have hf : Silk f 0 := d.after (Silk.const.add (Silk.id.smul Silk.const)) (by simp)
  have u := (hf.sub (Silk.const (a := f 0))).h1 (sub_self _)
  have v := u.tangent (f := f) hf.ct (fun _ => Q_dot)
  simpa [pick, deriv_sub_const, f, (d.lineD e).deriv] using v

end Bench

/-! ### Empty geometry -/

variable {w : V 3}

lemma rad_unit (hw : w ⬝ᵥ w = 1) : rad w = 1 := by simp [rad, hw]
lemma dir_unit (hw : w ⬝ᵥ w = 1) : dir w = w := by simp [dir, rad_unit hw]
lemma unit_ne (hw : w ⬝ᵥ w = 1) : w ≠ 0 := by rintro rfl; simp at hw

lemma s_ne (q : S3) : q.1 ≠ 0 := by
  intro hz
  have : q.1 ⬝ᵥ q.1 = 1 := q.2
  simp [hz] at this

def frL (q : V 4) : V 3 →L[ℝ] V 4 := Ray.frame_bilin.toContinuousLinearMap q

def coL (q : V 4) : V 4 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap
  ⟨⟨Ray.coframe q, Ray.coframe_add q⟩, Ray.coframe_smul q⟩

def reL : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 3

lemma frame_dot (q : S3) (u v : V 3) :
    Ray.frame q.1 u ⬝ᵥ Ray.frame q.1 v = u ⬝ᵥ v := by
  rw [Ray.frame, Ray.frame, dot_mulQ_right, q.2, dot_packQ]
  simp

namespace Bench

variable [Bench] {ε s : ℝ}

lemma P_zero : P 0 s w = ESU.eta := by rw [P, pencil_zero]; rfl

lemma ray_snd_zero (hw : w ≠ 0) : (ray 0 s w).2 = w := by
  rw [ray, pencil_zero, Ray.flow_empty _ _ _ hw]

lemma Q_zero' (hw : w ≠ 0) :
    Q 0 s w = Real.cos s • q.1 + Real.sin s • Ray.frame q.1 (dir w) := by
  rw [Q, ray, pencil_zero]
  have h := congrArg Prod.fst (Ray.pack_flow_empty .pos t (t + s) (p := (q, w)) hw)
  simpa [Sense.val] using! h

lemma Q_zero (hw : w ⬝ᵥ w = 1) :
    Q 0 s w = Real.cos s • q.1 + Real.sin s • Ray.frame q.1 w := by
  rw [Q_zero' (unit_ne hw), dir_unit hw]

lemma ray_zero (hw : w ⬝ᵥ w = 1) : (ray 0 s w).1 = path q w s := by
  rw [ray, pencil_zero, Ray.flow_empty _ _ _ (unit_ne hw), path, ← Ray.exp_polar]
  simp [Sense.val, sph.toSph, unit_ne hw]

lemma K_zero (hw : w ⬝ᵥ w = 1) : K 0 s w = vecT 1 w := by
  rw [← vecT_space (K 0 s w), K_time ok (unit_ne hw), K, P_zero, ray_snd_zero (unit_ne hw),
    Ray.space_rootRay_eta, dir_unit hw]
  simp [Sense.val]

lemma z_zero (hw : w ⬝ᵥ w = 1) :
    reQ (Q 0 s w) = mu q w * Real.sin s := by
  have : reQ q.1 = 0 := wall
  simp [Q_zero hw, reQ_add, reQ_smul, this, mu, mul_comm]

lemma axes_eq (hw : w ⬝ᵥ w = 1) (e : V 3) :
    axes q w s e = Ray.coframe (Q 0 s w) (Ray.frame q.1 e) := by
  rw [axes, Q, ray_zero hw]

lemma Y_zero (hw : w ⬝ᵥ w = 1) {e} (he : w ⬝ᵥ e = 0) :
    Y 0 s w e = Real.sin s • axes q w s e := by
  have h := unit_ne hw
  have dd := (differentiableAt_dir h).hasFDerivAt
  have df := ((((frL q.1).hasFDerivAt.comp w dd).const_smul (Real.sin s)).const_add
    (Real.cos s • q.1))
  have d : fderiv ℝ (Q 0 s) w e = Real.sin s • Ray.frame q.1 e := by
    have dc := df.congr_of_eventuallyEq (f₁ := Q 0 s)
      ((continuousAt_id.eventually_ne h).mono fun _ hv => Q_zero' hv)
    rw [dc.fderiv]
    change Real.sin s • Ray.frame q.1 (fderiv ℝ dir w e) = _
    simp [fderiv_dir h, rad_unit hw, dir_unit hw, he]
  rw [Y, d, Ray.coframe_smul, axes_eq hw]

lemma frame_axes (hw : w ⬝ᵥ w = 1) {e} (he : w ⬝ᵥ e = 0) :
    Ray.frame (Q 0 s w) (axes q w s e) = Ray.frame q.1 e := by
  rw [axes_eq hw]
  apply Ray.frame_coframe Q_ne
  rw [Q_zero hw, dotProduct_add, dotProduct_smul, Ray.dot_frame, dotProduct_smul,
    frame_dot, dotProduct_comm, he]
  simp

lemma axes_dot (hw : w ⬝ᵥ w = 1) {e f} (he : w ⬝ᵥ e = 0) (hf : w ⬝ᵥ f = 0) :
    axes q w s e ⬝ᵥ axes q w s f = e ⬝ᵥ f := by
  rw [← frame_dot (ray 0 s w).1, ← Q, frame_axes hw he, frame_axes hw hf, frame_dot]

lemma silk_axes (hw : w ⬝ᵥ w = 1) (e : V 3) : Silk (fun r => axes q w r e) s := by
  simp only [axes_eq hw]
  exact (silk_Q ok (unit_ne hw)).left.right.ev.mono fun _ hr =>
    Ray.cd_coframe hr.cd contDiffAt_const Q_ne

/-! ### The two endpoints -/

lemma Q_init (h : Ok ε) (hw : w ≠ 0) : Q ε 0 w = q.1 := by
  rw [Q, ray, add_zero, h.good.flow_self _ _ hw]

lemma Q_end (hw : w ≠ 0) : Q 0 π w = -q.1 := by simp [Q_zero' hw]

lemma Y_init (h : Ok ε) (hw : w ≠ 0) (e : V 3) : Y ε 0 w e = 0 := by
  have : Q ε 0 =ᶠ[𝓝 w] fun _ => q.1 :=
    (continuousAt_id.eventually_ne hw).mono fun _ hv => Q_init h hv
  simp [Y, this.fderiv_eq, Ray.coframe_zero]

lemma co_neg (v : V 4) : Ray.coframe (-q.1) v = -Ray.coframe q.1 v := by
  have h := Ray.coframe_scale (s_ne q) (show (-1 : ℝ) ≠ 0 from by norm_num) v
  rw [Ray.coframe_smul] at h
  exact neg_eq_iff_eq_neg.mp (by simpa using h)

lemma axes_end (hw : w ⬝ᵥ w = 1) (e : V 3) : axes q w π e = -e := by
  rw [axes_eq hw, Q_end (unit_ne hw), co_neg, Ray.coframe_frame (s_ne q)]

def shift (ε : ℝ) (w : V 3) : V 4 := Q ε π w - (-q.1)
/-- Endpoint position coefficient, in ambient coordinates. -/
def tip (n : ℕ) (w : V 3) : V 4 := pick n (fun ε => shift ε w)
def u (n : ℕ) (w : V 3) : V 3 := Ray.coframe q.1 (tip n w)

variable {n : ℕ}

def FirstZero : Prop := ∀ w : V 3, w ⬝ᵥ w = 1 → 0 ≤ mu q w → u 1 w = 0
/-- Work either at first order, or at second order assuming
first-order zero. -/
def Leading (n : ℕ) : Prop := n = 1 ∨ (n = 2 ∧ FirstZero)
lemma Leading.cases (l : Leading n) : n = 1 ∨ n = 2 := Or.imp_right And.left l

lemma silk_shift (hw : w ≠ 0) : Silk (fun x => shift x.1 x.2) (0, w) :=
  ((silk_Q (s := π) ok hw).after
    ((Silk.id.fst.prod Silk.const).prod Silk.id.snd)).sub Silk.const

lemma silk_tip (hw : w ≠ 0) : Silk (tip n) w := (silk_shift hw).pickL n

lemma silk_u (hw : w ≠ 0) : Silk (u n) w := (silk_tip hw).lin (coL q.1)

lemma shift_zero (hw : w ≠ 0) : shift 0 w = 0 := sub_eq_zero.mpr (Q_end hw)

lemma head_shift_one (hw : w ≠ 0) : Head 1 (fun ε => shift ε w) (tip 1 w) :=
  (silk_shift hw).left.h1 (shift_zero hw)

private lemma frame_tip (hw : w ≠ 0) (h : Head n (fun ε => shift ε w) (tip n w)) :
    Ray.frame q.1 (u n w) = tip n w := by
  unfold shift at h
  rw [← Q_end hw] at h
  have g := h.tangent (f := fun ε => Q ε π w)
    ((silk_Q ok hw).left.left.ct) (fun _ => Q_dot)
  exact Ray.frame_coframe (s_ne q) (by simpa [Q_end hw] using g)

private lemma tip_one_zero (h : FirstZero) (hw : w ≠ 0) (hm : 0 ≤ mu q w) : tip 1 w = 0 := by
  have hu : dir w ⬝ᵥ dir w = 1 := by
    rw [← rad_sq, rad_dir hw]
    simp
  have hv := unit_ne hu
  have hp : 0 < (rad w)⁻¹ :=
    inv_pos.mpr ((rad_nonneg w).lt_of_ne' (rad_eq_zero.not.mpr hw))
  have md : 0 ≤ mu q (dir w) := by
    rw [mu, dir, Ray.frame_smul, reQ_smul]
    exact mul_nonneg hp.le hm
  have e : tip 1 w = tip 1 (dir w) := by
    refine (head_shift_one hw).unique ((head_shift_one hv).congr ?_)
    filter_upwards [ok.ev] with ε he
    have a := he.good.flow_smul .pos t (t + π) (p := (q, w)) hw hp
    change Ray.flow _ _ _ _ (q, dir w) = _ at a
    simp only [shift, Q, ray, a]
  rw [e, ← frame_tip hv (head_shift_one hv), h _ hu md, Ray.frame_zero]

lemma head_shift (l : Leading n) (hw : w ≠ 0) (hm : 0 ≤ mu q w) :
    Head n (fun ε => shift ε w) (tip n w) := by
  rcases l with rfl | ⟨rfl, h⟩
  · exact head_shift_one hw
  · exact (silk_shift hw).left.h2 (shift_zero hw) (tip_one_zero h hw hm)

lemma head_end_z (l : Leading n) (hw : w ≠ 0) (hm : 0 ≤ mu q w) :
    Head n (fun ε => reQ (Q ε π w)) (mu q (u n w)) := by
  have a := head_shift l hw hm
  rw [mu, frame_tip hw a]
  refine (a.lin reL).congr ?_
  refine Eventually.of_forall fun ε => ?_
  have : reL q.1 = 0 := wall
  change reL (_ - (-q.1)) = _
  rw [map_sub, map_neg, this, neg_zero, sub_zero]
  rfl

lemma head_end_Y (l : Leading n) (hw : w ≠ 0) (hm : 0 < mu q w) (e : V 3) :
    Head n (fun ε => Y ε π w e) (-fderiv ℝ (u n) w e) := by
  have cm : ContinuousAt (mu q) w := (reL.comp (frL q.1)).continuous.continuousAt
  have a : Lead n (fun x => shift x.1 x.2) (tip n) w :=
    ⟨silk_shift hw, by
      filter_upwards [continuousAt_id.eventually_ne hw, cm.eventually (lt_mem_nhds hm)]
        with v hv hmv
      exact head_shift l hv hmv.le⟩
  have hd : Head n (fun ε => fderiv ℝ (Q ε π) w e) (fderiv ℝ (tip n) w e) := by
    simpa only [shift, fderiv_sub_const] using a.D e
  have du : fderiv ℝ (u n) w e = Ray.coframe q.1 (fderiv ℝ (tip n) w e) := by
    have tmp : u n = (coL q.1) ∘ tip n := rfl
    rw [tmp, ((coL q.1).hasFDerivAt.comp w (silk_tip hw).diff.hasFDerivAt).fderiv]
    rfl
  rw [du, ← co_neg, ← Q_end hw]
  obtain ⟨g, hg, u⟩ := hd
  refine ⟨fun ε => Ray.coframe (Q ε π w) (g ε), ?_, ?_⟩
  · have c : ContinuousAt (fun x => Ray.coframe x.1 x.2) (Q 0 π w, fderiv ℝ (tip n) w e) :=
      (Ray.cd_coframe (k := ∞) contDiffAt_fst contDiffAt_snd Q_ne).continuousAt
    have b := c.tendsto.comp (((silk_Q (s := π) ok hw).left.left.ct).prodMk_nhds hg)
    exact b
  · filter_upwards [u] with ε he
    rw [Y, he, Ray.coframe_smul]

lemma contact (l : Leading n) (hw : w ≠ 0) (hm : 0 < mu q w) (e : V 3) :
    w ⬝ᵥ fderiv ℝ (u n) w e = 0 := by
  have p : Silk (fun ε => (ray ε π w).2) 0 := (silk_ray ok hw).snd.left.left
  have h := p.h0.dot (head_end_Y l hw hm e)
  rw [ray_snd_zero hw] at h
  simpa using h.unique (Head.zero.congr (ok.ev.mono fun _ hx => (taut hx hw e).symm))

/-! ### Grazing and through-chord control -/

lemma foot_z (hw : w ⬝ᵥ w = 1) (u : ℝ) :
    ESU.z (Ray.foot t (q, w) u) = mu q w * Real.sin (u - t) := by
  have h := z_zero (s := u - t) hw
  rw [Q, ray, pencil_zero, add_sub_cancel] at h
  exact h

private lemma wall_jet {x : ESU} (hx : ESU.z x = 0) :
    Ray.JetEq Ray.empty (pencil ε) x := by
  have u {g} (h : Normal g) : develop g x = 0 ∧
      HasFDerivAt (Ray.lift (develop g)) (0 : _ →L[ℝ] _) (Ray.incl x) := by
    have hh := (disk h).quiet_wall h.quiet hx
    have d := ((disk h).develop.cd _ (Ray.incl_ne x)).differentiableAt (by simp)
    obtain ⟨e, ed⟩ := (even h).develop_jet hx.ge
    constructor
    · rw [e, ← Ray.lift_incl (doubled g) x]
      exact norm_le_zero_iff.mp ((norm_le_jnorm ..).trans hh.le)
    · have h0 := norm_le_zero_iff.mp
        ((norm_le_jnorm 1 _ _).trans (jnorm_fderiv_le.trans hh.le))
      rw [← ed.trans h0]
      exact d.hasFDerivAt
  constructor
  · simp [pencil, Ray.pencil, Ray.empty, (u input.fst).1, (u input.snd).1]
  · have d := hasFDerivAt_const (𝕜 := ℝ) ESU.eta (Ray.incl x)
    have h := ((d.add ((u input.fst).2.const_smul ε)).add ((u input.snd).2.const_smul (ε ^ 2)))
    exact d.fderiv.trans (Eq.trans (by simp) h.fderiv.symm)

lemma profile (l : Leading n) : Profile q (u n) where
  cd w hw := (silk_u (unit_ne hw)).cd.of_le (by norm_cast)
  contact w hw hm e _ := contact l (unit_ne hw) hm e
  boundary w hw hm := by
    have hne := unit_ne hw
    have he := ok.good
    rw [pencil_zero] at he
    have h : Head n (fun ε => shift ε w) 0 := by
      refine Head.zero.congr (ok.ev.mono fun ε hx => ?_)
      have hc := he.flow_congr_jet hx.good .pos t (t + π) (p := (q, w)) hne fun v _ =>
        wall_jet (x := Ray.foot t (q, w) v) (by rw [foot_z hw, hm, zero_mul])
      change 0 = Q ε π w - (-q.1)
      rw [Q, ray, ← hc, ← pencil_zero, ← ray, ← Q, Q_end hne, sub_self]
    rw [u, (head_shift l hne hm.ge).unique h, Ray.coframe_zero]

private def mir : V 4 →L[ℝ] V 4 :=
  -LinearMap.toContinuousLinearMap
    ⟨⟨conjQ, conjQ_add⟩, fun _ _ => conjQ_smul ..⟩

private lemma mir_frame (v : V 3) :
    mir (Ray.frame q.1 v) =
    Ray.frame (S3.mirror q).1 ((-S3.rotate q⁻¹) *ᵥ v) := by
  change -conjQ _ = Ray.frame (-q⁻¹.1) _
  rw [Ray.conj_frame, neg_neg, Matrix.neg_mulVec, ← neg_one_smul ℝ, ← neg_one_smul ℝ (_ *ᵥ v),
    Ray.smul_frame, Ray.frame_smul, neg_one_smul, neg_one_smul, neg_neg]
  rw [Ray.frame, ← S3.adj_pure, S3.adj, mulQ_assoc, S3.mulQ_inv_left, mulQ_one]
  rfl

private def back (ε : ℝ) : Ray.Metric :=
  Ray.pencil (mirrorTensor (develop g₁)) (mirrorTensor (develop g₂)) ε

private lemma back_good : ∀ᶠ ε in 𝓝 0, Ray.Good (back ε) := by
  have c {g} (h : Normal g) : Ray.Coeff (mirrorTensor (develop g)) := by
    refine ⟨(disk h).develop_mirrorTensor.of_le (by norm_cast), fun u p => ?_⟩
    exact congrArg (fun A => pull A (ESU.mirrorRot (u, p)))
      (develop_periodic h.per u (S3.mirror p))
  exact (c input.fst).good_pencil (c input.snd)

private lemma mirror_empty : mirrorTensor Ray.empty = Ray.empty := by
  rw [← DoubleTheory.doubled_bg]
  exact funext (mirror_doubled (by rw [DoubleTheory.doubled_bg]; exact continuous_const))

private lemma back_pencil : mirrorTensor (back ε) = pencil ε := by
  suffices h : back ε = mirrorTensor (pencil ε) by rw [h, mirrorTensor_twice]
  funext x
  have h : (ESU.mirrorRot x)ᵀ * ESU.eta * ESU.mirrorRot x = ESU.eta := congrFun mirror_empty x
  simp only [back, pencil, mirrorTensor, Ray.pencil, pull, mul_add, add_mul, h,
    Matrix.smul_mul, Matrix.mul_smul]

omit [Bench] in
private lemma end_error {f : ℝ → V 4} {v y}
    (h : Head 2 (fun ε => f ε - v) y) :
    (fun ε => f ε - (v + ε ^ 2 • y)) =o[𝓝 0] fun ε => ε ^ 2 := by
  simp only [← sub_sub]
  exact h.little

lemma delivers (h : FirstZero) (hw : w ⬝ᵥ w = 1) (hm : 0 ≤ mu q w) :
    Delivers g₁ g₂ t (q, w) (w ⬝ᵥ u 2 w) ∧
    Delivers g₁ g₂ t (rMirror (q, w)) (w ⬝ᵥ u 2 w) := by
  have hw' := unit_ne hw
  have hu := head_shift (.inr ⟨rfl, h⟩) hw' hm
  have side (v : ℝ) (hv : v ∈ Icc t (t + π)) : 0 ≤ ESU.z (Ray.foot t (q, w) v) := by
    rw [foot_z hw]
    exact mul_nonneg hm (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.1])
      (by linarith [hv.2]))
  constructor
  · refine ⟨tip 2 w, ?_, rfl⟩
    refine ⟨_, _, (disk input.fst).develop, (disk input.snd).develop, ok, ?_,
      end_error (f := fun ε => Q ε π w) hu⟩
    intro v hv
    obtain ⟨a, b⟩ := (even input.fst).develop_jet (side v hv)
    exact ⟨a, b, ((even input.snd).develop_jet (side v hv)).1⟩
  · change Delivers _ _ _ (Ray.mirror (q, w)) _
    refine ⟨mir (tip 2 w),
      ⟨_, _, (disk input.fst).develop_mirrorTensor, (disk input.snd).develop_mirrorTensor,
        back_good, ?_, ?_⟩, ?_⟩
    · intro v hv
      have he := ok.good
      rw [pencil_zero] at he
      have hs : ESU.z (Ray.foot t (Ray.mirror (q, w)) v) ≤ 0 := by
        rw [Ray.foot, he.flow_mirror he (congrFun mirror_empty) _ _ _ hw']
        change ESU.z (ESU.mirror (Ray.foot t (q, w) v)) ≤ 0
        rw [ESU.z_mirror]
        exact neg_nonpos.mpr (side v hv)
      obtain ⟨a, b⟩ := (even input.fst).develop_jet_neg hs
      exact ⟨a, b, ((even input.snd).develop_jet_neg hs).1⟩
    · apply end_error
      apply (hu.lin mir).congr
      filter_upwards [ok.ev, back_good] with ε he hb
      rw [← back, he.good.flow_mirror hb (congrFun back_pencil) _ _ _ hw', shift, map_sub, map_neg]
      rfl
    · change ((-S3.rotate q⁻¹) *ᵥ w) ⬝ᵥ Ray.coframe (S3.mirror q).1 (mir (tip 2 w)) = _
      rw [← frame_tip hw' hu, mir_frame, Ray.coframe_frame (s_ne _), Matrix.neg_mulVec,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg, S3.rotate_dot]

end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord
