module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Hearing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Microlocal test algebra and extraction [V M2]

* `ear`: extend a listen test to an internal linear functional with a
  polynomial bound against finite-`C^n` norm.
* `nest`: finite propagation in time in the sense that for a
  spacetime-compact test we can listen on a smaller span containing the
  test support. We deduce a notion of ringing at a point (test in the
  monad, non-negligible listen), insensitive to which ordinary
  short interval is used.
* `extract_strong`: microlocal Fourier extraction in a short time window.
  If a polynomial test supported away (in the limit) from the window edges
  avoids annihilation, detect some spacetime frequency both heard in the
  test and in the wave front of the hypothetical dual. Steps:
  * Saturate fixed-scale partition-of-unity localization to microlocal
    precision (monad spacetime support, slow cutoffs).
  * Periodize the localized test and resolve by Fourier series against
    the finite-order functional. The phase-space dimension here is fixed.
    With a few spare derivatives one summand is already non-negligible,
    at polynomial frequency.
  * If frequency were subpower, slow carrier and cutoff would be
    annihilated by hypothesis; so this Fourier atom gives an admissible
    burst. Its coefficient detects the opposite frequency of the test.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic

set_option autoImplicit false

open scoped Dominance Price

open Set Filter Topology Focus Aug Wave ER Gauge
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)} {D : Shade j K p}

/-! ## Listening through short windows -/

-- Derivatives charged to define `Ear`; `bar` allows slack e.g. for Fourier synthesis.

def height (c : Source.Config) : ℕ := work c + 500
def bar (c : Source.Config) : ℕ := c.r + 600

theorem height_bar : height c + 90 ≤ bar c := by
  unfold height bar work
  omega

/-- Positive-length short window with bounded times (possibly infinitesimal length). -/
structure Span (j : Job c) (a b : ℋ ℝ) : Prop where
  ab : Ev (a < b ∧ b ≤ a+j.root.L)
  a : ordinary.Dom a 1

variable {a b s t : ℋ ℝ}

theorem between {m n r : ℋ ℝ} (hm : ordinary.Dom m 1) (hr : ordinary.Dom r 1)
    (hn : Ev (m ≤ n ∧ n ≤ r)) : ordinary.Dom n 1 := by
  have he : Ev (|n| ≤ |m| + |r|) := hn.mono fun hn => by price only [hn]
  dominance only [he, hm, hr]

theorem Span.right (h : Span j a b) : ordinary.Dom b 1 :=
  between (r := a+j.root.L) h.a (by dominance only [h.a])
    (h.ab.mono fun h => ⟨h.1.le, h.2⟩)

theorem Span.mono (h : Span j a b) (hs : Ev (a ≤ s ∧ s < t ∧ t ≤ b)) :
    Span j s t := by
  have he : Ev (s < t ∧ t ≤ s+j.root.L) := by
    evt [hs, h.ab] with hs hab
    exact ⟨hs.2.1, hs.2.2.trans (hab.2.trans (by gcongr; exact hs.1))⟩
  exact ⟨he, between h.a h.right (hs.mono fun h => ⟨h.1, h.2.1.le.trans h.2.2⟩)⟩

theorem Span.short (h : Span j a b) : Ev (a ≤ b ∧ b ≤ a+j.root.L) :=
  h.ab.mono fun h => ⟨h.1.le, h.2⟩

theorem cm_exists {f : ℋ Field} {n : ℕ} (h : Tail.CMod K n f) :
    Ev (∃ r, CBd n f r) :=
  let ⟨_, _, h⟩ := h
  h.mono fun h => ⟨_, h⟩

/-- Algebraic linear functional extending listen from bounded-force space. -/
structure Ear (D : Shade j K p) (a b : ℋ ℝ) where
  L : ℋ (Field →ₗ[ℂ] ℂ)
  M : ℋ ℝ
  cost : K.Modt M
  spec : Ev (∀ f r, CBd (height c) f r →
    L f = D.listen a b f ∧ ‖L f‖ ≤ M * r)

theorem Ear.eq (e : Ear D a b) {f : ℋ Field} (hf : Tail.CMod K (height c) f) :
    Ev (e.L f = D.listen a b f) := by
  obtain ⟨_, -, hf⟩ := hf
  evt [e.spec, hf] with he hf
  exact (he _ _ hf).1

def dom (n : ℕ) : Submodule ℂ Field where
  carrier := {f | ∃ r, CBd n f r}
  add_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, g⟩
    exact ⟨_, h.add g⟩
  zero_mem' := ⟨_, CBd.zero⟩
  smul_mem' := by
    rintro r _ ⟨_, h⟩
    exact ⟨_, h.const_smul r⟩

section
variable [c.Ready] (h : D.Valid v)
include h

theorem admits :
    Ev (∀ f ∈ dom (height c), p.AdmitsC (work c) (give p f)) := by
  evt [h.give_cb (height c)] with hg
  rintro f ⟨r, hf⟩
  exact force_admits p (k := work c) (hg _ _ hf)

theorem extListen (hab : Span j a b) :
    Ev (∃ L : Field →ₗ[ℂ] ℂ, ∀ f ∈ dom (height c), L f = D.listen a b f) := by
  evt [h.host, h.short hab.short, admits h] with hp hw had
  have hz := (Aug.level c).has_zero (work c)
  let P : dom (height c) →ₗ[ℂ] Aug.State c :=
    { toFun := fun f => p.prop true a b (give p f) 0
      map_add' := by
        rintro ⟨f, hf⟩ ⟨g, hg⟩
        have eq : give p (f+g) = give p f + give p g :=
          Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
        simpa only [← eq, add_zero] using!
          hp.prop_add work_working hw.2 hw.1 (had f hf) hz (had g hg) hz
      map_smul' := by
        rintro z ⟨f, hf⟩
        have eq : give p (z • f) = z • give p f :=
          Prod.ext (smul_zero z).symm (Prod.ext (smul_zero z).symm rfl)
        simpa only [← eq, smul_zero] using!
          hp.prop_smul work_working hw.2 hw.1 (had f hf) hz z }
  obtain ⟨L, hL⟩ := ((D.ℓ b).comp P).exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun hL ⟨f, hf⟩⟩

theorem ear (hab : Span j a b) : Nonempty (Ear D a b) := by
  obtain ⟨L, hL⟩ := Ev.exists_iff.mp (extListen h hab)
  obtain ⟨N, hN, hb⟩ := h.bound hab.right
  obtain ⟨M, hM, hc⟩ := h.charge_lab work_working
  refine ⟨⟨L, |N| * M * K.val, by dominance only [hN, hM], ?_⟩⟩
  evt [hL, hb, hc, h.short hab.short, h.give_cb (height c)] with hL hb hc hw hg
  intro f r hf
  rw [hL f ⟨_, hf⟩]
  have hf' := hg _ _ hf
  have hh := hc _ _ _ hw.2 hw.1 _ _ _ hf' (((Aug.level c).bd_zero _).mono hf'.nonneg)
  refine ⟨rfl, (hb _ hh.has).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (le_abs_self N) hh.norm_le ((Aug.level c).norm_nonneg _ _) (abs_nonneg _)

end

theorem snap_zero (t : ℝ) :
    Snap.fromPair (c := c) 0 (0 : Field) t = 0 := by
  exact Prod.ext rfl (funext fun _ => Prod.ext rfl (pd_const _ _))

section
variable [c.Ready] (h : D.Valid v)
include h

open Wedge in
theorem stage_wave {k : ℕ} (hk : Working c k)
    (hab : Span j a b)
    {u f : ℋ Field} (hf : Ev (∃ r, CBd (k+500) f r))
    (hu : Ev (COn c.W u univ))
    (he : Ev (EqOn (forward p.alignedEqn u) f (j.base.slab (Icc a b))))
    (hs : Ev (∀ t ∈ Icc a b, j.D.axis t ∉
      closure (j.base.slab (Icc a b) ∩ Function.support u)))
    (ha : Ev (Snap.Agree (j.base.slice a) (Snap.fromPair (c := c) 0 u a) 0)) :
    Ev (j.base.Holds k b (.fromPair 0 u b) (p.prop true a b (give p f) 0)) := by
  evt [h.holds hk, hab.ab, hf, hu, he, hs, ha] with hh hab hf hu he hs ha
  exact hh _ _ hab.1 hab.2 _ _ hf (fun y _ => hu y trivial) he hs 0
    ((Aug.level c).has_zero _) (by rw [State.decode_zero]; exact ha)

variable {f : ℋ Field}

theorem mute (hab : Span j a b) (hf : Tail.CMod K (height c) f)
    (hs : Ev (∀ x, x 0 ∈ Icc a b → f x = 0)) :
    Ev (p.prop true a b (give p f) 0 = 0) := by
  have he := stage_wave h work_working hab (cm_exists hf)
    (.all (fun _ _ => contDiffAt_const) : Ev (COn c.W (0 : Field) univ))
    (hs.mono fun hs x hx => (Operator.forward_local .rfl).trans (hs x hx.2).symm)
    (.all (by simp)) (.all (by intro; rw [snap_zero]; exact .refl ..))
  evt [he]
  rw [snap_zero] at he
  exact he.unique h.valid five_work (.zero h.valid)

theorem nest (hab : Span j a b) (hf : Tail.CMod K (height c) f)
    (hst : Ev (a < s ∧ s < t ∧ t < b))
    (hs : Ev (∀ x, f x ≠ 0 → x 0 ∈ Ioo s t)) :
    K.Negl (D.listen a b f - D.listen s t f) := by
  have h₁ : Span j a s := hab.mono (hst.mono fun ⟨i, k, l⟩ => ⟨le_rfl, i, (k.trans l).le⟩)
  have h₂ : Span j s t := hab.mono (hst.mono fun ⟨i, k, l⟩ => ⟨i.le, k, l.le⟩)
  have h₃ : Span j t b := hab.mono (hst.mono fun ⟨i, k, l⟩ => ⟨(i.trans k).le, l, le_rfl⟩)
  have h₄ : Span j s b := hab.mono (hst.mono fun ⟨i, k, l⟩ => ⟨i.le, k.trans l, le_rfl⟩)
  have z₁ := mute h h₁ hf
    (hs.mono fun hs x hx => by_contra fun hn => (hs x hn).1.not_ge hx.2)
  have z₃ := mute h h₃ hf
    (hs.mono fun hs x hx => by_contra fun hn => (hs x hn).2.not_ge hx.1)
  have ht := h.prop work_working hf Test.zero h₂.short
  refine (h.move h₃.a h₃.short ht).congr ?_
  evt [h.host, h.short hab.short, h.short h₃.short, h.short h₄.short, hst, cm_exists hf,
    admits h, z₁, z₃, ht.has] with hp w w₃ w₄ hst hf had z₁ z₃ ht
  have hf' := had _ hf
  have hz := (Aug.level c).has_zero (work c)
  rw [Shade.listen, ← hp.prop_comp work_working w.2 w.1 hf' hz rfl ⟨hst.1.le, w₄.1⟩, z₁,
    ← hp.prop_comp work_working w₄.2 w₄.1 hf' hz rfl ⟨hst.2.1.le, w₃.1⟩,
    hp.prop_split work_working w₃.2 w₃.1 hf' ht, z₃, zero_add]
  rfl

end

theorem negl_iff {x y : ℋ ℂ} (h : K.Negl (x-y)) : K.Negl x ↔ K.Negl y :=
  ⟨fun hx => (hx.sub h).congr (.all (by intro; abel)),
   fun hy => (h.add hy).congr (.all (by intro; abel))⟩

section
variable {E : Type} [TopologicalSpace E] {F : Type} [Zero F]

/-- Supported in a monad. -/
def Spot (x : E) (f : ℋ (E → F)) : Prop :=
  ∀ y : ℋ E, Ev (y ∈ tsupport f) → Cv y x

theorem Spot.subset {x : E} {f : ℋ (E → F)} (hf : Spot x f)
    {U : Set E} (hu : U ∈ 𝓝 x) : Ev (tsupport f ⊆ U) :=
  Ev.forall_imp.mpr fun y hy => (hf y hy).ev hu

theorem Spot.mono {x : E} {f : ℋ (E → F)} {G : Type} [Zero G] {g : ℋ (E → G)}
    (hf : Spot x f) (hg : Ev (tsupport g ⊆ tsupport f)) : Spot x g :=
  fun y hy => hf y ((hg.and hy).mono fun h => h.1 h.2)

end

variable {x ξ : X 4} {f : ℋ Field}

theorem Spot.times (hf : Spot x f) {l r : ℝ} (ht : x 0 ∈ Ioo l r) :
    Ev (∀ y, f y ≠ 0 → y 0 ∈ Ioo l r) := by
  evt [hf.subset ((continuous_apply (0 : Fin 4)).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds ht))] with hs
  exact fun y hy => hs (subset_closure hy)

/-- The test excites a non-negligible response in every short window around its site. -/
def Rings (D : Shade j K p) (x : X 4) (f : ℋ Field) : Prop :=
  ∀ l r : ℝ, x 0 ∈ Ioo l r → r < l+j.root.L → ¬ K.Negl (D.listen l r f)

theorem fixed {l r : ℝ} (hlr : l < r) (hr : r < l+j.root.L) : Span j l r :=
  ⟨.all ⟨hlr, hr.le⟩, by dominance⟩

theorem around {L : ℝ} (hL : 0 < L) (z : ℝ) :
    ∃ l r : ℝ, z ∈ Ioo l r ∧ r < l + L :=
  ⟨z-L/4, z+L/4, ⟨by linarith, by linarith⟩, by linarith⟩

section
variable [c.Ready] (h : D.Valid v)
include h

theorem rings (hf : Tail.CMod K (height c) f) (hx : Spot x f)
    {i k : ℝ} (ha : Cv a i) (hb : Cv b k) (hab : Span j a b)
    (ht : x 0 ∈ Ioo i k) (hn : ¬ K.Negl (D.listen a b f)) : Rings D x f := by
  intro l r hlr hr
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt ht.1 hlr.1)
  obtain ⟨t, ht', ht⟩ := exists_between (lt_min ht.2 hlr.2)
  obtain ⟨his, hls⟩ := max_lt_iff.mp hs
  obtain ⟨htk, htr⟩ := lt_min_iff.mp ht
  have hst := hs'.trans ht'
  have hx' := hx.times ⟨hs', ht'⟩
  have hb' : Ev (a < s ∧ s < t ∧ t < b) :=
    (ha.ev (gt_mem_nhds his)).and ((Ev.all hst).and (hb.ev (lt_mem_nhds htk)))
  rw [negl_iff (nest h hab hf hb' hx')] at hn
  rw [negl_iff (nest h (fixed (hlr.1.trans hlr.2) hr) hf
    (.all ⟨hls, hst, htr⟩) hx')]
  exact hn

end

/-! ## Carriers, launching and conicity -/

section Symbols
variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Axes E ι]

/-- Globally slow envelope. -/
def Slow (K : Scale) (f : ℋ (E → F)) : Prop :=
  ∀ x : ℋ E, K.g.Sym ⊤ f x 1 1

variable {g : ℋ (E → F)}

theorem Slow.pd (hg : Slow K g) (i : ι) : Slow K (pd i g) := by
  intro x
  simpa only [Pi.one_apply, mul_one] using (hg x).pd (l := ⊤) i le_top

theorem Slow.clm (hg : Slow K g) (L : F →L[ℝ] G) :
    Slow K (fun y => L (g y)) :=
  fun x => (hg x).clm L

theorem Slow.smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {r : ℋ (E → R)} (hr : Slow K r) (hg : Slow K g) : Slow K (fun y => r y • g y) := by
  intro x
  simpa only [mul_one] using (hr x).smul (hg x)

theorem Slow.cb [Finite ι] (hg : Slow K g) (n : ℕ) : Ev (CBd n g K.val) := by
  simpa only [mul_one] using cb_sym (fun x => (hg x).lower (k := ⊤) (l := n) le_top)
    (.all zero_le_one)

theorem Slow.cm [Finite ι] (hg : Slow K g) (n : ℕ) : Tail.CMod K n g :=
  ⟨_, by dominance, hg.cb n⟩

theorem slow_of_cb (hc : ∀ n : ℕ, ∃ r : ℋ ℝ, K.g.Dom r 1 ∧ Ev (CBd n g r)) :
    Slow K g := by
  intro x
  refine Sym.of_fin fun n _ => ?_
  obtain ⟨r, hr, he⟩ := hc n
  exact (Sym.of_cb he x).mono hr

theorem cm_lower {m n : ℕ} (h : Tail.CMod K n g) (hm : m ≤ n) : Tail.CMod K m g := by
  obtain ⟨r, hr, hg⟩ := h
  exact ⟨r, hr, hg.mono fun hg => hg.lower hm⟩

theorem cm_smul {n : ℕ} {R : Type} [NontriviallyNormedField R] [NormedAlgebra ℝ R]
    [NormedSpace R F] [IsScalarTower ℝ R F] {r : ℋ (E → R)}
    (hr : Tail.CMod K n r) (hg : Tail.CMod K n g) :
    Tail.CMod K n (fun y => r y • g y) := by
  obtain ⟨s, hs, hr⟩ := hr
  obtain ⟨t, ht, hg⟩ := hg
  exact ⟨_, by dominance only [hs, ht], (hr.and hg).mono fun h => h.1.smul h.2⟩

end Symbols

open Torus (wave)

open Torus in
theorem carrier_cb (q : X 4) (n : ℕ) : CBd n (wave q) ((1+‖q‖)^n) := by
  refine ⟨contDiff_wave_right _, fun w hw z => ?_⟩
  rw [pds_wave, norm_mul, norm_wave, one_mul]
  exact (norm_pdsSymbol ..).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) hw))

theorem carrier_slow {q : ℋ (X 4)} (hq : K.g.Dom q 1) : Slow K (wave q) :=
  slow_of_cb fun n => ⟨_, by dominance only [hq], .all (carrier_cb q n)⟩

def freq (r : Burst) [Cur] : X 4 := r.b⁻¹ • r.p

theorem force (r : Burst) [Cur] :
    r.force = fun y => wave (freq r) y • r.a y := by
  simp only [freq, wave, smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul]
  rfl

theorem force_cb {r : Burst} (hr : Slow K r.a) (n : ℕ) :
    Ev (CBd n r.force (2^n * (1+‖freq r‖)^n * K.val)) := by
  evt [hr.cb n] with ha
  rw [force]
  exact (carrier_cb _ n).smul ha

theorem force_cm {r : Burst} (hr : r.Fast K) (n : ℕ) : Tail.CMod K n r.force := by
  refine ⟨_, ?_, force_cb (r := r) hr.a n⟩
  unfold freq
  dominance only [hr.budget, hr.bounded]

theorem force_spot {r : Burst} (hr : r.Aimed K x ξ) : Spot x r.force :=
  Spot.mono hr.pos (.all (by intro; exact tsupport_smul_subset_right _ _))

theorem launch [c.Ready] (h : D.Valid v) (hw : D.WF x ξ) :
    ∃ r : Burst, r.Aimed K x ξ ∧ Rings D x r.force := by
  obtain ⟨-, -, a, b, r, ha, hb, hL, hr, hn⟩ := hw
  exact ⟨r, hr, rings h (force_cm hr.toFast _) (force_spot hr)
    tendsto_const_nhds tendsto_const_nhds (fixed (ha.trans hb) hL) ⟨ha, hb⟩ hn⟩

theorem wf_of_launch [c.Ready] (h : D.Valid v) (hx : x ∈ j.arena) (hne : ξ ≠ 0)
    {r : Burst} (hr : r.Aimed K x ξ) (hn : Rings D x r.force) : D.WF x ξ := by
  obtain ⟨l, r', ht, hL⟩ := around h.positive (x 0)
  exact ⟨hx, hne, l, r', r, ht.1, ht.2, hL, hr, hn _ _ ht hL⟩

theorem retune {r : Burst} (hr : r.Aimed K x ξ) {s : ℝ} (hs : 0 < s) :
    ∃ r' : Burst, r'.Aimed K x (s • ξ) ∧ (∀ [Cur], r'.force = r.force) := by
  refine ⟨⟨s*r.b, s • r.p, r.a⟩, ⟨⟨?_, ?_, ?_, ?_, hr.a⟩, hr.pos,
    hr.freq.post (continuousAt_id.const_smul s)⟩, ?_⟩
  · exact hr.b.mono fun hb => mul_pos hs hb
  · change ¬ K.Lo 0 (s*r.b)
    intro hh
    apply hr.wave
    dominance only [hh, hs]
  · change K.Modt ((s*r.b)⁻¹)
    dominance only [hr.budget, hs]
  · change ordinary.Dom (s • r.p) 1
    dominance only [hr.bounded]
  · intro
    funext y
    simp [Burst.force, smul_dotProduct, mul_div_mul_left _ _ hs.ne']

theorem wf_scale (hw : D.WF x ξ) {s : ℝ} (hs : 0 < s) : D.WF x (s • ξ) := by
  obtain ⟨hx, hξ, a, b, r, ha, hb, hL, hr, hn⟩ := hw
  obtain ⟨r', hr', he⟩ := retune hr hs
  exact ⟨hx, smul_ne_zero hs.ne' hξ, a, b, r', ha, hb, hL, hr', by simpa only [he]⟩

theorem heard_scale (hw : Heard K f x ξ) {s : ℝ} (hs : 0 < s) :
    Heard K f x (s • ξ) := by
  obtain ⟨r, hr, hn⟩ := hw
  obtain ⟨r', hr', he⟩ := retune hr hs
  rw [smul_neg] at hr'
  exact ⟨r', hr', by simpa only [he]⟩

/-! ## Localizing near an epicenter -/

theorem tight (h : ∀ y : ℋ (X 4), Ev (f y ≠ 0) → ∃ x, Cv y x) :
    ∃ S, IsCompact S ∧ Ev (Function.support f ⊆ S) := by
  obtain ⟨r, hr, hb⟩ := Dom.uniform (x := fun y => y) (a := fun _ => 1)
    (p := fun y => f y ≠ 0) (fun y hy => (h y hy).choose_spec.dom)
  obtain ⟨M, hr⟩ := hr
  refine ⟨_, isCompact_closedBall 0 M, ?_⟩
  evt [hr, hb]
  intro y hy
  have hh := hb.2 y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  price only [hh, hr]

abbrev Cut := X 4 → ℝ

theorem epicenter {S : Set (X 4)} (hs : IsCompact S) (hf : Ev (Function.support f ⊆ S))
    {L : ℋ (Field →ₗ[ℂ] ℂ)} (hn : Ev (L f ≠ 0)) (K : Scale) :
    ∃ x : X 4, ∀ U ∈ 𝓝 x, ∃ g : Cut, Weak.Test U g ∧
      Ev (‖L f‖ ≤ K.val * ‖L (g • f)‖) := by
  by_contra! h
  choose U hu h using h
  obtain ⟨s, g, hg, hS⟩ := Weak.exists_test_partition (U := U) hs fun x _ => ⟨x, hu x⟩
  have hbad : Ev (∀ x ∈ s, K.val * ‖L (g x • f)‖ < ‖L f‖) :=
    s.finite_toSet.eventually_all.mpr fun x _ =>
      (Ev.not_iff.mpr (h x _ (hg x))).mono fun h => lt_of_not_ge h
  suffices Ev False by exact Ev.const_iff.mp this
  have hk : Ev ((s.card : ℝ) < K.val) := K.tendsto.eventually (eventually_gt_atTop _)
  evt [hf, hn, hk, hbad]
  have he : ∑ x ∈ s, g x • f = f := by
    funext y
    rw [Finset.sum_apply]
    change ∑ c ∈ s, g c y • f y = _
    rw [← Finset.sum_smul]
    by_cases hy : f y = 0
    · rw [hy, smul_zero]
    rw [(hS y (hf hy)).self_of_nhds, one_smul]
  exact lt_irrefl _ <| calc
    (s.card : ℝ) * ‖L f‖ < K.val * ‖L f‖ :=
      mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr hn)
    _ = K.val * ‖∑ x ∈ s, L (g x • f)‖ := by rw [← map_sum, he]
    _ ≤ K.val * ∑ x ∈ s, ‖L (g x • f)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) ((Nat.cast_nonneg _).trans hk.le)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (fun x hx => (hbad x hx).le)

theorem audible {z : ℋ ℂ} (hn : ¬ K.Negl z) : Ev (z ≠ 0) :=
  Ev.not_iff.mpr fun hz => hn (by dominance only [hz])

open scoped ContDiff

/-- Smooth, slow cutoff localized at a point. -/
structure Stamp (K : Scale) (x : X 4) (g : ℋ Cut) : Prop where
  slow : Slow K g
  spot : Spot x g
  smooth : Ev (ContDiff ℝ ∞ g)

theorem stamp_of {U : ℕ → Set (X 4)} (hb : (𝓝 x).HasAntitoneBasis U)
    {g : ℋ Cut}
    (h : ∀ i, Ev (Weak.Test (U i) g ∧ CBd i g (Real.log K.val))) :
    Stamp K x g :=
  ⟨slow_of_cb (fun n => ⟨Real.log K.val, by dominance only [K.log_mag], (h n).mono And.right⟩),
    fun y hy => hb.tendsto_right_iff.mpr fun i _ => ((h i).and hy).mono fun h => h.1.1.supp h.2,
    (h 0).mono fun h => h.1.smooth⟩

theorem localize (h : ∀ y : ℋ (X 4), Ev (f y ≠ 0) → ∃ x, Cv y x)
    {L : ℋ (Field →ₗ[ℂ] ℂ)} (hn : ¬ K.Negl (L f)) :
    ∃ (y : ℋ (X 4)) (x : X 4) (g r : ℋ Cut), Cv y x ∧ Ev (f y ≠ 0) ∧
      Stamp K x g ∧ Stamp K x r ∧ Ev (∀ z ∈ tsupport g, r z = 1) ∧
      ¬ K.Negl (L (g • f)) := by
  obtain ⟨S, hs, hf⟩ := tight h
  obtain ⟨x, hx⟩ := epicenter hs hf (audible hn) K
  obtain ⟨U, ho, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  let T : ℕ → ℋ (Cut → Prop) := fun i => fun g =>
    Weak.Test (U i) g ∧ CBd i g (Real.log K.val)
  have ht {n g} (hg : Weak.Test (U n) g) (i : ℕ) (hi : i ≤ n) : Ev (T i g) := by
    obtain ⟨c, hc⟩ := hg.cBd i
    exact (show Ev (c ≤ Real.log K.val) from K.log_tendsto.eventually
      (eventually_ge_atTop c)).mono fun h => ⟨hg.mono (hb.antitone hi), hc.mono h⟩
  let W : ℕ → ℋ (Cut × Cut → Prop) := fun i => fun gr =>
    T i gr.1 ∧ T i gr.2 ∧ (∀ z ∈ tsupport gr.1, gr.2 z = 1) ∧
    ‖L f‖ ≤ K.val * ‖L (gr.1 • f)‖
  have hw (n : ℕ) : ∃ gr : ℋ (Cut × Cut), ∀ i ≤ n, Ev (W i gr) := by
    obtain ⟨g, hg, hn⟩ := hx _ ((ho n).2.mem_nhds (ho n).1)
    have hu : tsupport g ⊆ interior (U n) := by rw [(ho n).2.interior_eq]; exact hg.supp
    obtain ⟨r, hr, he⟩ := Weak.exists_test_one hg.compact hu
    refine ⟨(g, r), fun i hi => ?_⟩
    evt [ht hg i hi, ht hr i hi, hn] with hg' hr' hn
    exact ⟨hg', hr', fun z hz => (he z hz).self_of_nhds, hn⟩
  obtain ⟨gr, hs⟩ := Sat.compact_ev_nat W hw
  have hg : Stamp K x gr.1 := stamp_of hb fun i => (hs i).mono fun h => h.1
  have hr : Stamp K x gr.2 := stamp_of hb fun i => (hs i).mono fun h => h.2.1
  have hn' : ¬ K.Negl (L (gr.1 • f)) :=
    fun hh => hn (by dominance only [hh, (hs 0).mono fun h => h.2.2.2])
  have he : Ev (∃ y ∈ tsupport gr.1, f y ≠ 0) := by
    evt [audible hn'] with hh
    contrapose! hh
    suffices gr.1 • f = (0 : Field) by rw [this, map_zero]
    funext y
    change gr.1 y • f y = 0
    exact smul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hy => hh y (subset_closure hy))
  obtain ⟨y, hy, hy'⟩ := Ev.exists_and.mp he
  exact ⟨y, x, _, _, hg.spot y hy, hy', hg, hr,
    (hs 0).mono fun h => h.2.2.1, hn'⟩

/-! ## Resolving a scalar periodic profile -/

open Torus hiding D Test Slow
abbrev Freq := Torus.Z 4
abbrev Profile := X 4 → ℂ

def weight (k : Freq) := ((wt k)^6)⁻¹

theorem weight_pos (k : Freq) : 0 < weight k := inv_pos.mpr (pow_pos (wt_pos k) _)

theorem weight_sum : Summable weight := by
  have he : weight = fun k => wt k ^ (-(6:ℝ)) :=
    funext fun k => by rw [Real.rpow_neg (wt_pos k).le, Real.rpow_ofNat]; rfl
  rw [he]
  exact summable_wt (by norm_num)

theorem decay (n : ℕ) :
    ∃ C : ℝ, ∀ (g : Profile) (r : ℝ), Per g → CBd n g r → ∀ k,
      wt k ^ n * ‖fc g k‖ ≤ C*r := by
  obtain ⟨C, -, h⟩ := norm_fc_le_cBd 4 n
  refine ⟨C, fun g r hp hg k => ?_⟩
  have he := h hp hg k
  rw [Real.rpow_neg (wt_pos k).le, Real.rpow_natCast, ← div_eq_mul_inv] at he
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (wt_pos k) _)).mp he

theorem functional_series {n : ℕ} {g : Profile} {r : ℝ}
    (hp : Per g) (hg : CBd (n+6) g r)
    {L : Profile →ₗ[ℂ] ℂ} {M : ℝ}
    (hL : ∀ (g : Profile) (r : ℝ), CBd n g r → ‖L g‖ ≤ M*r) :
    HasSum (fun k => fc g k • L (wave (lat k))) (L g) := by
  let u := fc g
  let w (k : Freq) := wt k ^ n * ‖u k‖
  have hw (k) : 0 ≤ w k := mul_nonneg (pow_nonneg (wt_pos k).le _) (norm_nonneg _)
  obtain ⟨C, hC⟩ := decay (n+6)
  have hdec (k) : w k ≤ C*r * weight k := by
    rw [weight, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (wt_pos k) _)).mpr
    simpa only [pow_add, w, u, mul_assoc, mul_left_comm, mul_comm] using hC g r hp hg k
  have hs := (weight_sum.mul_left _).of_nonneg_of_le hw hdec
  have hu : Summable u := hs.of_norm_bounded fun k =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_wt k))
  have ht := (tendsto_tsum_compl_atTop_zero w).const_mul M
  rw [mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) ht)
  let T := (s : Set Freq)ᶜ
  have hr : g - ∑ k ∈ s, u k • wave (lat k) = syn (T.indicator u) := by
    funext x
    have he : syn u x = g x := congrFun (syn_fc hp hg.continuous hu) x
    rw [Pi.sub_apply, ← he, syn, ← (summable_syn hu x).sum_add_tsum_compl (s := s),
      tsum_subtype T (fun k => wave (lat k) x * u k), Finset.sum_apply]
    have hh (k) : (u k • wave (lat k)) x = wave (lat k) x * u k :=
      mul_comm (u k) _
    simp_rw [hh]
    rw [add_sub_cancel_left]
    exact tsum_congr fun k => by
      by_cases hk : k ∈ T
      · rw [indicator_of_mem hk, indicator_of_mem hk]
      · rw [indicator_of_notMem hk, indicator_of_notMem hk, mul_zero]
  have hn (k) : 0 ≤ T.indicator w k := indicator_nonneg (fun k _ => hw k) _
  have hb : SumBd (fun k => wt k ^ n * ‖T.indicator u k‖) (∑' k : T, w k) := by
    rw [tsum_subtype]
    intro s'
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      ((hs.indicator T).sum_le_tsum s' fun k _ => hn k)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (wt_pos k).le _) (norm_nonneg _))]
    by_cases hk : k ∈ T <;> simp [hk, w]
  have hh := hL _ _ (cBd_syn hb)
  rw [← hr, map_sub, map_sum] at hh
  simp_rw [map_smul] at hh
  rw [norm_sub_rev]
  exact hh

def budget := (∑' k, weight k) + 1

theorem atom {u : Freq → ℂ} {z : ℂ} (hs : HasSum u z) :
    ∃ k, ‖z‖ ≤ budget * wt k ^ 6 * ‖u k‖ := by
  have hb : 0 < budget := add_pos_of_nonneg_of_pos (tsum_nonneg fun k => (weight_pos k).le)
    zero_lt_one
  by_contra! h
  have h' (k) : budget * ‖u k‖ ≤ weight k * ‖z‖ := by
    rw [weight, inv_mul_eq_div]
    apply (le_div_iff₀ (pow_pos (wt_pos k) _)).mpr
    rw [mul_right_comm]
    exact (h k).le
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (by have := wt_pos (0 : Freq); positivity) (h 0)
  have he : budget * ‖z‖ ≤ (∑' k, weight k) * ‖z‖ := by
    apply le_of_tendsto_of_tendsto' (hs.norm.const_mul _) (weight_sum.hasSum.mul_const _)
    intro s
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hb.le).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => h' k
  unfold budget at he
  linarith only [he, hz]

/-- A non-negligible test against a periodic profile yields an
audible Fourier coefficient at polynomial lattice frequency. -/
theorem tone {n : ℕ} {g : ℋ Profile} (hp : Ev (Per g))
    (hg : Tail.CMod K (n+7) g)
    {L : ℋ (Profile →ₗ[ℂ] ℂ)} {M : ℋ ℝ} (hM : K.Modt M)
    (hL : Ev (∀ g r, CBd n g r → ‖L g‖ ≤ M * r))
    (hn : ¬ K.Negl (L g)) :
    ∃ k : ℋ Freq, K.Modt (lat k) ∧ ¬ K.Negl (fc g k) ∧
      ¬ K.Negl (L (wave (lat k))) := by
  obtain ⟨r, hr, hg⟩ := hg
  have he : Ev (∃ k, ‖L g‖ ≤ budget * wt k ^ 6 * (‖fc g k‖ * ‖L (wave (lat k))‖)) := by
    evt [hp, hg, hL]
    simpa only [norm_smul] using atom (functional_series hp (hg.lower (by omega)) hL)
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp he
  obtain ⟨C, hC⟩ := decay (n+7)
  have hd := (hp.and hg).mono fun h => hC _ _ h.1 h.2 k
  have hb := hL.mono fun h => h _ _ (carrier_cb (lat k) n)
  have hw : Ev (1 ≤ wt k) := .all (one_le_wt k)
  have hl : Ev (‖lat k‖ ≤ wt k) := .all (norm_le_br _)
  have hwt : K.Modt (wt k) := by
    dominance only [hn, hk, hd, hb, hw, hl, hM, hr]
  refine ⟨k, by dominance only [hwt, hl], ?_, ?_⟩
  · dominance only [hwt, hl, hM, hb, hk, hn]
  · dominance only [hwt, hw, hr, hd, hk, hn]

theorem low_key {g : ℋ Profile} (hp : Ev (Per g)) {C : ℝ}
    (hg : ∀ n, Ev (CBd n g (C*K.val)))
    {k : ℋ Freq} (hn : ¬ K.Negl (fc g k)) :
    K.g.Dom (lat k) 1 := by
  have hd (n : ℕ) : K.g.Dom (wt k ^ n * ‖fc g k‖) K.val := by
    obtain ⟨C, hC⟩ := decay n
    have he := (hp.and (hg n)).mono fun h => hC _ _ h.1 h.2 k
    dominance only [he, show Ev (1 ≤ wt k) from .all (one_le_wt k)]
  have hl : Ev (‖lat k‖ ≤ wt k) := .all (norm_le_br _)
  have hw : K.Bd 0 (wt k) := by
    obtain ⟨b, hb⟩ := not_forall.mp hn
    intro c hc
    obtain ⟨n, hn'⟩ := exists_nat_gt ((1-b)/c)
    replace hn' := (div_lt_iff₀ hc).mp hn'
    dominance only [hd n, hb, hn', hc]
  dominance only [hw, hl]

/-! ## The scan

Field localized by inner stamp g; pick a component and periodize.
When testing Fourier atoms against the listener, multiply by outer stamp r:
keeps us supported in the monad; on the localized profile this also
removes unwanted periodic copies (`reassemble`). -/

def spike (i : IdS) : Ten ℂ := Pi.single i 1

def sliceP (g : Cut) (f : Field) (i : IdS) : Profile :=
  fun y => g y • f y i

theorem track {L : ℋ (Field →ₗ[ℂ] ℂ)} {g : ℋ Cut}
    (hn : ¬ K.Negl (L (g • f))) :
    ∃ i : IdS, ¬ K.Negl (L (fun y => sliceP g f i y • spike i)) := by
  by_contra! h
  apply hn
  intro b
  refine (Scale.Bd.sum Finset.univ (f := fun i => L (fun y => sliceP g f i y • spike i))
    (fun i _ => h i b)).congr (.all ?_)
  intro
  rw [← map_sum]
  congr 1
  funext y i
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [sliceP, spike]
  · intro j _ hji
    simp [spike, hji.symm]
  · simp

def pulse (r : Cut) (i : IdS) : Field :=
  fun y => r y • spike i

def mix (v : Field) : Profile →ₗ[ℂ] Field where
  toFun := fun g y => g y • v y
  map_add' := fun _ _ => funext fun _ => add_smul ..
  map_smul' := fun _ _ => funext fun _ => mul_smul ..

theorem reassemble {g r : Cut} {f : Field} (he : ∀ y ∈ tsupport g, r y = 1)
    (hg : tsupport g ⊆ Metric.closedBall x 1) (hr : tsupport r ⊆ Metric.closedBall x 1)
    (i : IdS) : mix (pulse r i) (roll (sliceP g f i)) =
      fun y => sliceP g f i y • spike i := by
  have cube_one (z : X 4) (hz : z+x ∈ Metric.closedBall x 1) : z ∈ cube 4 := by
    have h : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    intro i
    have h' : |z i| < Real.pi :=
      ((norm_le_pi_norm z i).trans h).trans_lt (by linarith only [Real.two_le_pi])
    exact ⟨(abs_lt.mp h').1, (abs_lt.mp h').2.le⟩
  have hs : Function.support (sliceP g f i) ⊆ tsupport g :=
    subset_closure.trans (tsupport_smul_subset_left _ _)
  have hs' : Function.support (fun z => sliceP g f i (z+x)) ⊆ cube 4 :=
    fun z hz => cube_one z (hg (hs hz))
  funext y
  change roll (sliceP g f i) y • (r y • spike i) = _
  by_cases hy : y ∈ Metric.closedBall x 1
  · have hh := roll_eqOn_cube hs' (cube_one (y-x) (by simpa))
    simp only [roll_translate, sub_add_cancel] at hh
    rw [hh]
    by_cases hn : sliceP g f i y = 0
    · simp [hn]
    rw [he _ (hs hn), one_smul]
  · have h₁ : r y = 0 := by_contra fun h => hy (hr (subset_closure h))
    have h₂ : sliceP g f i y = 0 := by_contra fun h => hy (hg (hs h))
    simp [h₁, h₂]

theorem Stamp.pulse_slow {r : ℋ Cut} (hr : Stamp K x r) (i : IdS) :
    Slow K (pulse r i) :=
  hr.slow.smul (fun _ => Sym.fixed _)

theorem Stamp.pulse_spot {r : ℋ Cut} (hr : Stamp K x r) (i : IdS) :
    Spot x (pulse r i) :=
  hr.spot.mono (.all (by intro; exact tsupport_smul_subset_left _ _))

theorem Stamp.bound {r : ℋ Cut} (hr : Stamp K x r) :
    Ev (tsupport r ⊆ Metric.closedBall x 1) :=
  hr.spot.subset (Metric.closedBall_mem_nhds _ zero_lt_one)

def ray (q : X 4) (r : Cut) (i : IdS) : Field :=
  mix (pulse r i) (wave q)

open MeasureTheory

theorem pairing (q : X 4) (r : Cut) (i : IdS) (f : Field) :
    (∫ y, ray (-q) r i y ⬝ᵥ f y) = ft (sliceP r f i) q := by
  unfold ft
  apply integral_congr_ae
  filter_upwards with y
  change ((wave (-q) y • (r y • spike i)) ⬝ᵥ f y) = _
  simp [smul_dotProduct, spike, sliceP]

theorem scan {g r : ℋ Cut} (hg : Stamp K x g) (hr : Stamp K x r)
    (he : Ev (∀ y ∈ tsupport g, r y = 1)) (e : Ear D a b)
    (hf : Tail.CMod K (bar c) f) (hn : ¬ K.Negl (e.L (g • f))) :
    ∃ (i : IdS) (q : ℋ (X 4)), K.Modt q ∧ ¬ K.Negl (e.L (ray q r i)) ∧
      ¬ K.Negl (∫ y, ray (-q) g i y ⬝ᵥ f y) ∧
      (Slow K f → K.g.Dom q 1) := by
  obtain ⟨i, hi⟩ := track hn
  let n := height c
  let p : ℋ Profile := sliceP g f i
  let L : ℋ (Profile →ₗ[ℂ] ℂ) := e.L.comp (mix (pulse r i))
  let S := Metric.closedBall x 1
  have hs : IsCompact S := isCompact_closedBall ..
  have hp : Ev (Function.support p ⊆ S) := by
    evt [hg.bound] with hb
    exact subset_closure.trans ((tsupport_smul_subset_left ..).trans hb)
  obtain ⟨C, -, hC⟩ := cBd_roll (E := ℂ) _ hs.isBounded
  have hproj : Tail.CMod K (n+7) (fun y => f y i) := by
    obtain ⟨M, hM, hf⟩ := cm_lower hf
      (show n+7 ≤ _ from (Nat.add_le_add_left (by decide : 7 ≤ 90) _).trans height_bar)
    exact ⟨_, by dominance only [hM], hf.mono fun h => h.clm (.proj i)⟩
  obtain ⟨M, hM, hm⟩ : Tail.CMod K (n+7) p := cm_smul (hg.slow.cm _) hproj
  have hint : Ev (Integrable p) :=
    (hp.and hm).mono fun h => h.2.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hs h.1)
  have hp' : Tail.CMod K (n+7) (roll p) :=
    ⟨_, by dominance only [hM], (hp.and hm).mono fun h => hC h.1 h.2⟩
  have hper : Ev (Per (roll p)) := .all (per_roll _)
  have hL : Ev (∀ u s, CBd n u s → ‖L u‖ ≤ (e.M * 2^n * K.val) * s) := by
    evt [e.spec, (hr.pulse_slow i).cb n] with hl hb
    intro u s hu
    rw [show (e.M * 2^n * K.val) * s = e.M * (2^n * s * K.val) by ring]
    exact (hl _ _ (hu.smul hb)).2
  have hn' : ¬ K.Negl (L (roll p)) := by
    intro hh
    apply hi
    refine hh.congr ?_
    evt [he, hg.bound, hr.bound] with he hg hr
    exact congrArg e.L (reassemble he hg hr i)
  obtain ⟨k, hk, hfc, hq⟩ := tone hper hp' (by dominance only [e.cost]) hL hn'
  refine ⟨i, lat k, hk, hq, ?_, ?_⟩
  · simp only [pairing]
    intro hh
    have hf := hint.mono fun h => fc_roll h k
    change K.Negl (ft p (lat k)) at hh
    have hh' : K.Negl (cvol 4 • ft p (lat k)) := by dominance only [hh]
    exact hfc (hh'.congr (hf.mono fun h => h.symm))
  · intro hf'
    have hs : Slow K p := hg.slow.smul (hf'.clm (.proj i))
    exact low_key hper (fun l => (hp.and (hs.cb l)).mono fun h => hC h.1 h.2) hfc

section
variable [c.Ready] (h : D.Valid v)
include h

/-- The extraction theorem. The `hu` hypothesis confines the test
strictly within the span (and limits it spatially). We get simultaneous
wave front and heard witnesses; also, the test cannot have been slow. -/
theorem extract_strong {l r : ℝ} (ha : Cv a l) (hb : Cv b r) (hab : Span j a b)
    (hf : Tail.CMod K (bar c) f)
    (hu : ∀ y : ℋ (X 4), Ev (f y ≠ 0) → ∃ x ∈ j.arena, Cv y x ∧ x 0 ∈ Ioo l r)
    (hn : ¬ K.Negl (D.listen a b f)) :
    ¬ Slow K f ∧
      ∃ (y : ℋ (X 4)) (x ξ : X 4), Ev (f y ≠ 0) ∧ Cv y x ∧ D.WF x ξ ∧ Heard K f x ξ := by
  obtain ⟨e⟩ := ear h hab
  have hl := cm_lower hf ((Nat.le_add_right ..).trans height_bar)
  obtain ⟨y, x, g, s, hy, hy', hg, hs, he, hn'⟩ := localize
    (fun y hy => (hu y hy).imp fun _ h => h.2.1)
    (fun hh => hn (hh.congr (e.eq hl)))
  obtain ⟨_, hx, hx', ht⟩ := hu y hy'
  cases tendsto_nhds_unique hy hx'
  obtain ⟨i, q, hq, hL, hP, hslow⟩ := scan hg hs he e hf hn'
  have hcar : Tail.CMod K (height c) (wave q) :=
    ⟨_, by dominance only [hq], .all (carrier_cb q _)⟩
  have hf' : Tail.CMod K (height c) (ray q s i) :=
    cm_smul hcar ((hs.pulse_slow i).cm _)
  have hspot : Spot x (ray q s i) :=
    (hs.pulse_spot i).mono (.all (by intro; exact tsupport_smul_subset_right _ _))
  have hr := rings h hf' hspot ha hb hab ht
    (fun hh => hL (hh.congr ((e.eq hf').mono fun h => h.symm)))
  have hfast : ¬ K.g.Dom q 1 := by
    intro hq'
    obtain ⟨u, v, ht, hL⟩ := around h.positive (x 0)
    refine hr _ _ ht hL (h.smooth hx ht.1 ht.2 hL ?_
      ((carrier_slow hq').smul (hs.pulse_slow i)) hspot)
    evt [hs.smooth] with hd
    exact fun _ _ =>
      ((contDiff_wave_right q).smul (hd.smul contDiff_const)).contDiffAt
  refine ⟨mt hslow hfast, y, x, ?_⟩
  let w : ℋ ℝ := (1+‖q‖)⁻¹
  have hw : ∀ [Cur], 0 < w := by intro; unfold w; positivity
  have ww : ¬ K.Lo 0 w := by unfold w; dominance only [hfast]
  have wm : K.Modt (w⁻¹) := by unfold w; dominance only [hq]
  have hwd : ordinary.Dom (w • q) 1 := by unfold w; dominance only
  obtain ⟨ξ, hξ⟩ := hwd.exists_cv
  have hne : ξ ≠ 0 := by
    rintro rfl
    have hh := cv_zero_iff.mp hξ
    unfold w at hh
    dominance only [hh, hfast]
  have hr₁ : (Burst.mk w (w • q) (pulse s i)).Aimed K x ξ :=
    ⟨⟨.all hw, ww, wm, hwd, hs.pulse_slow i⟩, hs.pulse_spot i, hξ⟩
  have hξ' : Cv (w • (-q)) (-ξ) := by
    simp only [smul_neg]; exact hξ.post continuousAt_id.neg
  have hr₂ : (Burst.mk w (w • (-q)) (pulse g i)).Aimed K x (-ξ) :=
    ⟨⟨.all hw, ww, wm, hξ'.dom, hg.pulse_slow i⟩, hg.pulse_spot i, hξ'⟩
  have heq (q : ℋ (X 4)) (s : ℋ Cut) [Cur] :
      (Burst.mk w (w • q) (pulse s i)).force = ray q s i := by
    simp only [force, freq, inv_smul_smul₀ hw.ne']
    rfl
  exact ⟨ξ, hy', hy, wf_of_launch h hx hne hr₁ (by simpa only [heq]),
    _, hr₂, by simpa only [heq]⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic
