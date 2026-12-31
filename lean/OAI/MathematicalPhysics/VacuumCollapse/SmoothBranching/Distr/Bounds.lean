module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounds for smooth coefficients and tests

Hyperfamilies bounded smoothly on standard neighborhoods;
uniform bounds for compactly supported test families.

* `CB` methods: interface to Ultra jet notions; differential algebra.
* For scale 1 and the base budget, `CB.cnear` and `CNear.cb` relate this
  to smooth convergence; `cshadow` for pointwise limit.
* `BTest`, `HaloTest` methods.
* `testBound_of_near`, in particular `ContinuousTest.of_halo`.
* Uniform boundedness (`uniform_testBound`), by nested balls and Ascoli.
  In particular `testBound_reps`, `continuousTest_pair`.
* `near_eval`: convergence with varying tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open Ultra.Extensions
open scoped Ultra.Grow

open Ultra

section

variable {α : Type*} [TopologicalSpace α] {p : Hy (α → Prop)}
  {x : α} {y : Hy α}

theorem local_eventually (h : ∃ s ∈ 𝓝 x, Ev (∀ z ∈ s, p z)) :
    ∀ᶠ a in 𝓝 x, ∃ s ∈ 𝓝 a, Ev (∀ z ∈ s, p z) := by
  obtain ⟨s, hs, hp⟩ := h
  exact (eventually_mem_nhds_iff.mpr hs).mono fun _ hs' => ⟨s, hs', hp⟩

theorem local_ev (h : ∃ s ∈ 𝓝 x, Ev (∀ z ∈ s, p z)) (hy : Near (𝓝 x) y) :
    Ev (p y) := by
  obtain ⟨_, hs, hp⟩ := h
  filter_upwards [hp, hy.mem hs] with _ h y using h _ y

theorem ev_nhds_of_near [(𝓝 x).IsCountablyGenerated] (p : Hy (α → Prop))
    (hp : ∀ y : Hy α, Near (𝓝 x) y → Ev (p y)) (hy : Near (𝓝 x) y) :
    Ev (∀ᶠ z in 𝓝 y, p z) := by
  obtain ⟨s, hs, h⟩ := exists_set_of_near p hp
  filter_upwards [hy.ev (eventually_mem_nhds_iff.mpr hs), h] with _ h h'
  exact (eventually_mem_set.mpr h).mono h'

theorem eventually_near_of_near [(𝓝 x).IsCountablyGenerated] (p : Hy (α → Prop))
    (hp : ∀ y : Hy α, Near (𝓝 x) y → Ev (p y)) :
    ∀ᶠ z in 𝓝 x, ∀ y : Hy α, Near (𝓝 z) y → Ev (p y) :=
  (local_eventually (exists_set_of_near p hp)).mono fun _ h _ => local_ev h

end

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {x : E} {y : Hy E} {b : Budget} {r R : Hy ℝ}

section

variable {f g : Hy (E → F)}

theorem HSm.eventually (h : HSm f x) : ∀ᶠ x' in 𝓝 x, HSm f x' :=
  local_eventually h

theorem HSm.ev (h : HSm f x) (hy : Near (𝓝 x) y) : Ev (Sm f y) :=
  local_ev h hy

theorem HSm.of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (Sm f y)) : HSm f x :=
  exists_set_of_near _ h

theorem HSm.cd (h : HSm f x) (hy : Near (𝓝 x) y) : Ev (ContDiffAt ℝ ∞ f y) :=
  (h.ev hy).mono fun p => p.cd

theorem HSm.of_cd (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (ContDiffAt ℝ ∞ f y)) :
    HSm f x := by
  obtain ⟨s, hs, p⟩ := exists_set_of_near _ h
  refine ⟨interior s, interior_mem_nhds.mpr hs, p.mono fun p y hy => ?_⟩
  exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hy)).mono p

theorem CB.eventually (h : CB b f x r) : ∀ᶠ x' in 𝓝 x, CB b f x' r := by
  obtain ⟨s, hs, hb⟩ := h.localBound
  filter_upwards [h.hsm.eventually, eventually_mem_nhds_iff.mpr hs] with z h hz
  exact ⟨h, s, hz, hb⟩

theorem smoothJet (h : Ev (ContDiffAt ℝ ∞ f y)) (g : ∀ k, jnorm k f y ≲[b] r) :
    SmoothJetAt b r f y :=
  ⟨fun k => ⟨h.mono fun cd => cd.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top), g k⟩, fun _ => h⟩

theorem CB.sjet (h : CB b f x r) (hy : Near (𝓝 x) y) : SmoothJetAt b r f y := by
  obtain ⟨s, hs, hb⟩ := h.localBound
  exact smoothJet (h.hsm.cd hy) (hb _ (hy.mem hs))

theorem CB.jet (h : CB b f x r) (hy : Near (𝓝 x) y) : AllJetAt b r f y :=
  (h.sjet hy).jet

theorem CB.val (h : CB b f x r) (hy : Near (𝓝 x) y) : ‖f y‖ ≲[b] r :=
  (h.jet hy).val

variable [FiniteDimensional ℝ E]

theorem CB.of_sjet (h : ∀ᶠ z in 𝓝 x, ∀ y : Hy E, Near (𝓝 z) y → SmoothJetAt b r f y) :
    CB b f x r := by
  refine ⟨HSm.of_cd fun y hy => (h.self_of_nhds y hy).sm, ?_⟩
  obtain ⟨K, ⟨hK, hc⟩, hg⟩ := (compact_basis_nhds x).mem_iff.mp h
  refine ⟨K, hK, fun y hy k => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hc.exists_near hy
  exact ((hg hz y hzy).jet k).bound

theorem cb_iff : CB b f x r ↔
    ∀ᶠ z in 𝓝 x, ∀ y : Hy E, Near (𝓝 z) y → SmoothJetAt b r f y :=
  ⟨fun h => h.eventually.mono fun _ p _ => p.sjet, CB.of_sjet⟩

namespace CB

theorem of_jet (hf : HSm f x)
    (h : ∀ᶠ z in 𝓝 x, ∀ y : Hy E, Near (𝓝 z) y → AllJetAt b r f y) :
    CB b f x r :=
  .of_sjet ((h.and hf.eventually).mono fun _ p y hy => ⟨p.1 y hy, fun _ => p.2.cd hy⟩)

theorem lift {c} {g : Hy (E → G)} (h : CB b f x r)
    (op : ∀ y : Hy E, SmoothJetAt b r f y → SmoothJetAt c R g y) :
    CB c g x R :=
  .of_sjet (h.eventually.mono fun _ p y hy => op y (p.sjet hy))

theorem lift₂ {g : Hy (E → G)} {t : Hy (E → H)} {s : Hy ℝ} (h : CB b f x r)
    (h' : CB b g x R)
    (op : ∀ y : Hy E, SmoothJetAt b r f y → SmoothJetAt b R g y → SmoothJetAt b s t y) :
    CB b t x s :=
  .of_sjet ((h.eventually.and h'.eventually).mono
    fun _ p y hy => op y (p.1.sjet hy) (p.2.sjet hy))

theorem mono (h : CB b f x r) (hr : r ≲[b] R) : CB b f x R :=
  h.lift fun _ p => p.mono hr

theorem mono_budget (h : CB b f x r) {c} (hb : b ≤ c) : CB c f x r :=
  h.lift fun _ p => p.mono_budget hb

theorem congr (h : CB b f x r) (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (g y = f y)) :
    CB b g x r := by
  refine .of_sjet ?_
  filter_upwards [h.eventually, eventually_near_of_near (fun y => g y = f y) e] with z h e y hy
  exact (h.sjet hy).congr (ev_nhds_of_near (fun y => g y = f y) e hy)

theorem const {c : Hy F} (hc : ‖c‖ ≲[b] r) :
    CB b (fun _ => c) x r :=
  .of_sjet (.of_forall fun _ _ _ => .const hc)

theorem zero : CB b (F := F) 0 x r :=
  .of_sjet (.of_forall fun _ _ _ => .zero)

theorem add (h : CB b f x r) (h' : CB b g x r) : CB b (f + g) x r :=
  h.lift₂ h' fun _ p => p.add

theorem sub (h : CB b f x r) (h' : CB b g x r) : CB b (f - g) x r :=
  h.lift₂ h' fun _ p => p.sub

theorem neg (h : CB b f x r) : CB b (-f) x r :=
  h.lift fun _ p => p.neg

theorem sum {ι : Type} {s : Finset ι} {f : Hy (ι → E → F)} (h : ∀ i ∈ s, CB b (f i) x r) :
    CB b (fun y => ∑ i ∈ s, f i y) x r :=
  .of_sjet ((s.eventually_all.mpr (fun i hi => (h i hi).eventually)).mono
    fun _ p _ hy => JAt.sum fun i hi => (p i hi).sjet hy)

theorem clm (h : CB b f x r) (L : F →L[ℝ] G) :
    CB b (fun y => L (f y)) x r :=
  h.lift fun _ p => p.map L

omit [FiniteDimensional ℝ E] in
theorem one_mul (h : CB b f x (1 * r)) : CB b f x r := by
  simpa only [_root_.one_mul] using h

omit [FiniteDimensional ℝ E] in
theorem mul_one (h : CB b f x (r * 1)) : CB b f x r := by
  simpa only [_root_.mul_one] using h

theorem clm_apply {L : Hy (E → F →L[ℝ] G)} (hL : CB b L x r) (hf : CB b f x R) :
    CB b (fun y => L y (f y)) x (r * R) :=
  hL.lift₂ hf fun _ p => p.clm_apply

theorem bilinear {g : Hy (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : CB b f x r) (hg : CB b g x R) :
    CB b (fun y => L (f y) (g y)) x (r * R) :=
  (hf.clm L).clm_apply hg

theorem smul {c : Hy (E → ℝ)} (hc : CB b c x r) (hf : CB b f x R) :
    CB b (fun y => c y • f y) x (r * R) :=
  hc.lift₂ hf fun _ p => p.smul

theorem fderiv (h : CB b f x r) :
    CB b (fderiv ℝ f) x r :=
  h.lift fun _ p => p.fderiv

theorem prodMk {g : Hy (E → G)} (hf : CB b f x r) (hg : CB b g x r) :
    CB b (fun y => (f y, g y)) x r :=
  hf.lift₂ hg fun _ p => p.prodMk

end CB

end

section
open SmoothBranching.Extensions

variable {f : Hy (E → F)} {f₀ : E → F}

theorem CNear.eventually (h : CNear f f₀ x) : ∀ᶠ z in 𝓝 x, CNear f f₀ z := by
  filter_upwards [h.hsm.eventually, h.localTends.eventually_nhds] with z p q using ⟨p, q⟩

theorem CNear.tends (h : CNear f f₀ x) : TendsCAt ∞ uf @f f₀ x :=
  h.localTends.self_of_nhds

theorem CNear.near (h : CNear f f₀ x) (hy : Near (𝓝 x) y) : Near (𝓝 (f₀ x)) (f y) :=
  h.tends.near hy

theorem CNear.sm (h : CNear f f₀ x) : Sm f₀ x :=
  h.localTends.mono fun _ p => p.contDiffAt

theorem Sm.hsm (h : Sm f₀ x) : HSm f₀ x :=
  .of_ev fun _ hy => hy.ev h.eventually

theorem Sm.cnear (h : Sm f₀ x) : CNear f₀ f₀ x :=
  ⟨h.hsm, h.mono fun _ p => p.tendsCAt⟩

theorem CNear.fderiv (h : CNear f f₀ x) :
    CNear (fderiv ℝ f) (fderiv ℝ f₀) x :=
  ⟨.of_ev (fun _ hy => (h.hsm.ev hy).mono fun p => p.fderiv),
    h.localTends.mono fun _ p => p.fderiv_right (by simp)⟩

theorem CNear.const {c : Hy F} {d : F} (h : Near (𝓝 d) c) :
    CNear (fun _ => c) (fun _ => d) x :=
  ⟨.of_cd (fun _ _ => .of_forall contDiffAt_const),
    .of_forall fun _ => tendsCAt_const h.tendsto⟩

theorem CNear.comp {g : Hy (F → G)} {g₀ : F → G}
    (hg : CNear g g₀ (f₀ x)) (hf : CNear f f₀ x) :
    CNear (g ∘ f) (g₀ ∘ f₀) x := by
  refine ⟨.of_ev fun _ hy => ?_, ?_⟩
  · filter_upwards [hf.hsm.ev hy, hg.hsm.ev (hf.near hy)] with _ h h' using h'.comp h
  · filter_upwards [hf.localTends, hf.sm.cd.continuousAt.eventually hg.localTends]
      with _ h h' using h.andThen h'

theorem CNear.prodMk {g : Hy (E → G)} {g₀ : E → G} (hf : CNear f f₀ x) (hg : CNear g g₀ x) :
    CNear (fun y => (f y, g y)) (fun y => (f₀ y, g₀ y)) x := by
  refine ⟨.of_cd fun _ hy => ?_, ?_⟩
  · filter_upwards [hf.hsm.cd hy, hg.hsm.cd hy] with _ p q using p.prodMk q
  · filter_upwards [hf.localTends, hg.localTends] with _ p q using p.prodMk q

theorem CNear.clm (hf : CNear f f₀ x) (L : F →L[ℝ] G) :
    CNear (fun y => L (f y)) (fun y => L (f₀ y)) x :=
  CNear.comp (Sm.cnear (f₀ := L) (.of_forall fun _ => L.contDiff.contDiffAt)) hf

theorem bound_near {z : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) z) : z ≲ 1 := by
  obtain ⟨C, hp, he⟩ := h.bounded
  exact ⟨C, hp, he.mono fun e => by rw [abs_one, mul_one]; exact e.le⟩

theorem CNear.jnorm (hf : CNear f f₀ x) (k : ℕ) (hy : Near (𝓝 x) y) :
    Near (𝓝 (jnorm k f₀ x)) (jnorm k f y) := by
  have g := hf.tends.tendsto_jnorm (k := k) (WithTop.coe_le_coe.mpr le_top)
  have p := hy.index_pair.map g
  exact p

theorem CNear.sjet (h : CNear f f₀ x) (hy : Near (𝓝 x) y) :
    SmoothJetAt .base 1 f y :=
  smoothJet (h.hsm.cd hy) (fun k => Budget.of_bound _ (bound_near (h.jnorm k hy)))

variable [FiniteDimensional ℝ E]

theorem CNear.cb (h : CNear f f₀ x) : CB .base f x 1 :=
  .of_sjet (h.eventually.mono fun _ p _ => p.sjet)

theorem Sm.cb (h : Sm f₀ x) : CB .base f₀ x 1 :=
  h.cnear.cb

theorem CB.comp {g : Hy (F → G)}
    (hg : CB b g (f₀ x) r) (hf : CNear f f₀ x) :
    CB b (g ∘ f) x r := by
  refine .of_sjet ?_
  filter_upwards [hf.eventually, hf.sm.cd.continuousAt.eventually hg.eventually]
    with x hf hg y hy
  exact ((hf.sjet hy).mono_budget (Budget.base_le b)).comp_left (hg.sjet (hf.near hy))

def cshadow {α β : Type*} [TopologicalSpace β] [Nonempty β] (u : Hy (α → β)) (x : α) : β :=
  limUnder uf (fun i => @u i x)

variable [FiniteDimensional ℝ F]

theorem tends_cshadow (h : ∀ y : Hy E, Near (𝓝 x) y → AllJetAt .base 1 f y) :
    TendsCAt ∞ uf @f (cshadow f) x := by
  refine TendsCAt.infty fun k => ?_
  obtain ⟨C, -, s, hs, hb⟩ := uniformizeBound_near (fun _ => True) (jnorm (k+1) f) (fun _ => 1)
    (fun y hy _ => Budget.bound_base.mp (h y hy (k+1)).bound)
  let P : Hy (E → Prop) :=
    fun y => ContDiffAt ℝ (k+1) f y ∧ jnorm (k+1) f y ≤ C
  refine TendsCAt.ascoli (p := ultra) (B := C) ((eventually_prod_near P).mpr fun y hy => ?_)
  filter_upwards [(h y hy (k+1)).cd, hy.mem hs, hb] with _ cd hy hb
  refine ⟨by simpa using cd, ?_⟩
  have a := (le_abs_self _).trans (hb _ hy trivial)
  rwa [abs_one, mul_one] at a

theorem CB.cnear (h : CB .base f x 1) :
    CNear f (cshadow f) x :=
  ⟨h.hsm, h.eventually.mono fun _ p => tends_cshadow fun _ => p.jet⟩

theorem CNear.of_pointwise (h : CB .base f x 1)
    (p : ∀ᶠ z in 𝓝 x, Near (𝓝 (f₀ z)) (f z)) : CNear f f₀ x := by
  have eq : cshadow f =ᶠ[𝓝 x] f₀ :=
    p.mono fun _ g => g.tendsto.limUnder_eq
  refine ⟨h.hsm, ?_⟩
  filter_upwards [eq.eventuallyEq_nhds, h.cnear.localTends] with z eq g
  exact g.congr (.of_forall fun _ => rfl) eq

end

/-! ## Compact supports -/

theorem ev_of_compact {α : Type*} [TopologicalSpace α] [Nonempty α]
    {K : Set α} (hc : IsCompact K) (p : Hy (α → Prop))
    (h : ∀ x ∈ K, ∀ y : Hy α, Near (𝓝 x) y → Ev (p y)) :
    Ev (∀ y ∈ K, p y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, hxy⟩ := hc.exists_near hy
  exact h x hx y hxy

theorem HSm.compact {f : Hy (E → F)} {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, HSm f x) : Ev (∀ x ∈ K, Sm f x) :=
  ev_of_compact hc _ fun x hx _ => (h x hx).ev

section

variable {a : Hy (E → F)} {K : Set E}

/-- Compact support and eventual smoothness. -/
theorem ev_test (hc : IsCompact K)
    (hs : Ev (Function.support a ⊆ K)) (h : ∀ x ∈ K, HSm a x) :
    Ev (Test a K) := by
  filter_upwards [hs, HSm.compact hc h] with _ hs h
  exact Test.of_compact hc hs fun _ hx => (h _ hx).cd

/-- For compactly supported tests, jets zero away from K. -/
theorem sjet_of_compact (hc : IsCompact K) (hs : Ev (Function.support a ⊆ K))
    (h : ∀ x ∈ K, CB b a x r) (z : Hy E) : SmoothJetAt b r a z := by
  by_cases hz : Ev (z ∈ K)
  · obtain ⟨x, hx, hxz⟩ := hc.exists_near hz
    exact (h x hx).sjet hxz
  · refine JAt.zero.congr ?_
    filter_upwards [hs, ev_not.mpr hz] with _ hs hz
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz] with y hy
    by_contra h
    exact hy (hs h)

theorem BTest.of_compact (hc : IsCompact K)
    (hs : Ev (Function.support a ⊆ K)) (h : ∀ x ∈ K, CB .base a x 1) :
    BTest a K :=
  ⟨⟨_, hc, rfl.subset, ev_test hc hs fun x hx => (h x hx).hsm⟩,
    fun z k => Budget.bound_base.mp ((sjet_of_compact hc hs h z).jet k).bound⟩

end

section

variable {a a' : Hy (E → F)} {s t : Set E}

namespace BTest

theorem ev (h : BTest a s) : Ev (Test a s) := by
  obtain ⟨_, -, g, he⟩ := h.support
  exact he.mono fun p => p.mono g

theorem mono (h : BTest a s) (g : s ⊆ t) : BTest a t := by
  obtain ⟨_, hc, p, he⟩ := h.support
  exact ⟨⟨_, hc, p.trans g, he⟩, h.bound⟩

theorem compact (h : BTest a s) : ∃ K : Set E, IsCompact K ∧ K ⊆ s ∧ BTest a K := by
  obtain ⟨_, hc, p, he⟩ := h.support
  exact ⟨_, hc, p, ⟨_, hc, .rfl, he⟩, h.bound⟩

theorem supp (h : BTest a s) : Ev (Function.support a ⊆ s) :=
  h.ev.mono fun p => (subset_tsupport _).trans p.support

theorem cb (h : BTest a s) (x : E) : CB .base a x 1 :=
  ⟨.of_ev (fun _ _ => h.ev.mono fun p => p.sm),
    univ, univ_mem, fun z _ k => Budget.bound_base.mpr (h.bound z k)⟩

theorem sjet (h : BTest a s) (z : Hy E) : SmoothJetAt .base 1 a z :=
  smoothJet (h.ev.mono fun p => p.cd.contDiffAt) fun k => Budget.bound_base.mpr (h.bound z k)

theorem of_map (h : BTest a s) {f : Hy (E → G)}
    (hs : Ev (Function.support f ⊆ tsupport a))
    (hf : ∀ x ∈ s, CB .base f x 1) :
    BTest f s := by
  obtain ⟨_, hc, sub, he⟩ := h.support
  refine (of_compact hc ?_ (fun x hx => hf x (sub hx))).mono sub
  filter_upwards [hs, he] with _ hs he using hs.trans he.support

theorem of_map' (h : BTest a s) {f : Hy (E → G)}
    (hs : Ev (∀ x, a x = 0 → f x = 0))
    (hf : ∀ x ∈ s, CB .base f x 1) :
    BTest f s :=
  h.of_map (hs.mono fun g x hx => subset_tsupport _ fun e => hx (g x e)) hf

variable [FiniteDimensional ℝ E]

theorem fderiv (h : BTest a s) : BTest (fderiv ℝ a) s :=
  h.of_map (h.ev.mono fun p => (subset_tsupport _).trans p.tsupp.fderiv.support) fun x _ =>
    (h.cb x).fderiv

theorem clm (h : BTest a s) (L : F →L[ℝ] G) :
    BTest (fun x => L (a x)) s :=
  h.of_map' (.of_forall fun _ e => by rw [e, map_zero]) fun x _ => (h.cb x).clm L

theorem bilinear (h : BTest a s) (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hg : ∀ x ∈ s, CB .base g x 1) :
    BTest (fun x => L (a x) (g x)) s :=
  h.of_map' (.of_forall fun _ e => by rw [e, map_zero]; rfl)
    fun x hx => ((h.cb x).bilinear L (hg x hx)).one_mul

theorem clm_comp {a : Hy (E → F →L[ℝ] G)} (h : BTest a s) {g : Hy (E → H →L[ℝ] F)}
    (hg : ∀ x ∈ s, CB .base g x 1) :
    BTest (fun x => (a x).comp (g x)) s :=
  h.bilinear (.compL ℝ H F G) hg

theorem smul_left (h : BTest a s) {g : Hy (E → ℝ)} (hg : ∀ x ∈ s, CB .base g x 1) :
    BTest (fun x => g x • a x) s :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ).flip hg

theorem add (h : BTest a s) (h' : BTest a' s) : BTest (a + a') s := by
  obtain ⟨_, hc, hs, g⟩ := h.support
  obtain ⟨_, hc', hs', g'⟩ := h'.support
  refine (of_compact (hc.union hc') ?_ (fun x _ => (h.cb x).add (h'.cb x))).mono
    (union_subset hs hs')
  filter_upwards [g, g'] with _ g g'
  exact (subset_tsupport _).trans ((g.mono subset_union_left).add
    (g'.mono subset_union_right)).support

end BTest

variable [FiniteDimensional ℝ E]

theorem Test.btest {a : E → F} (h : Test a s) : BTest a s :=
  (BTest.of_compact h.compact (.of_forall (fun [_] => subset_tsupport a))
    fun _ _ => h.sm.cb).mono h.support

theorem BTest.zero : BTest (F := F) 0 s := Test.zero.btest

theorem BTest.shadow_compact [FiniteDimensional ℝ F] (h : BTest a s) (hc : IsCompact s) :
    Test (cshadow a) s := by
  refine Test.of_compact hc ?_ fun x _ => (h.cb x).cnear.sm.cd
  intro x hx
  by_contra hz
  have eq : Ev (a x = 0) :=
    h.supp.mono fun g => by_contra fun ne => hz (g ne)
  exact hx (((h.cb x).cnear.near (.const x)).eq_of_const eq)

theorem BTest.shadow [FiniteDimensional ℝ F] (h : BTest a s) :
    Test (cshadow a) s := by
  obtain ⟨_, hc, hs, g⟩ := h.compact
  exact (g.shadow_compact hc).mono hs

namespace HaloTest

omit [FiniteDimensional ℝ E] in
theorem of_btest (h : ∀ s ∈ 𝓝 x, BTest a s) : HaloTest a x :=
  ⟨fun s hs => (h s hs).ev, (h _ univ_mem).bound⟩

theorem btest (h : HaloTest a x) (hs : s ∈ 𝓝 x) : BTest a s := by
  obtain ⟨K, ⟨hn, hc⟩, hk⟩ := (compact_basis_nhds x).mem_iff.mp hs
  exact ⟨⟨K, hc, hk, h.support K hn⟩, h.bound⟩

theorem cb (h : HaloTest a x) (z : E) : CB .base a z 1 :=
  (h.btest univ_mem).cb z

omit [FiniteDimensional ℝ E] in
theorem near_of_mem (h : HaloTest a x) (hy : Ev (y ∈ tsupport a)) : Near (𝓝 x) y := by
  intro s hs
  change Ev (y ∈ s)
  filter_upwards [h.support s hs, hy] with _ h hy using h.support hy

theorem of_supp (ha : CB .base a x 1)
    (hn : ∀ y : Hy E, Ev (a y ≠ 0) → Near (𝓝 x) y) :
    HaloTest a x := by
  refine .of_btest fun s hs => ?_
  obtain ⟨_, ⟨hk, hc⟩, sub⟩ :=
    (compact_basis_nhds x).mem_iff.mp (inter_mem hs ha.eventually)
  refine (BTest.of_compact hc ?_ (fun _ hx => (sub hx).2)).mono (sub.trans inter_subset_left)
  exact ev_forall.mpr fun y => ev_imp.mpr fun hy => (hn y hy).mem hk

theorem zero : HaloTest (F := F) 0 x := .of_btest fun _ _ => .zero

theorem add (h : HaloTest a x) (h' : HaloTest a' x) : HaloTest (a + a') x :=
  .of_btest fun _ hs => (h.btest hs).add (h'.btest hs)

theorem fderiv (h : HaloTest a x) : HaloTest (fderiv ℝ a) x :=
  .of_btest fun _ hs => (h.btest hs).fderiv

theorem clm (h : HaloTest a x) (L : F →L[ℝ] G) :
    HaloTest (fun y => L (a y)) x :=
  .of_btest fun _ hs => (h.btest hs).clm L

theorem bilinear (h : HaloTest a x) (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hg : CB .base g x 1) : HaloTest (fun y => L (a y) (g y)) x :=
  .of_btest fun _ hs =>
    ((h.btest (inter_mem hs hg.eventually)).bilinear L (fun _ hz => hz.2)).mono inter_subset_left

theorem smul_left (h : HaloTest a x) {g : Hy (E → ℝ)} (hg : CB .base g x 1) :
    HaloTest (fun y => g y • a y) x :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ).flip hg

theorem clm_comp {a : Hy (E → F →L[ℝ] G)} (h : HaloTest a x) {g : Hy (E → H →L[ℝ] F)}
    (hg : CB .base g x 1) :
    HaloTest (fun y => (a y).comp (g y)) x :=
  h.bilinear (.compL ℝ H F G) hg

end HaloTest

variable {I : Type} [Fintype I] {d : Hy (E → I → ℝ)} {D : Hy (E → (I → ℝ) →L[ℝ] ℝ)}

theorem BTest.dual (h : BTest d s) : BTest (fun y => dotDual (d y)) s :=
  h.clm dotDual.toContinuousLinearMap

theorem BTest.undual (h : BTest D s) : BTest (fun y => dotDual.symm (D y)) s :=
  h.clm dotDual.symm.toContinuousLinearMap

theorem HaloTest.dual (h : HaloTest d x) : HaloTest (fun y => dotDual (d y)) x :=
  HaloTest.of_btest fun _ hs => (h.btest hs).dual

theorem HaloTest.undual (h : HaloTest D x) : HaloTest (fun y => dotDual.symm (D y)) x :=
  HaloTest.of_btest fun _ hs => (h.btest hs).undual

end

/-! ## Bounds on test functionals -/

section

variable {s t : Set E} {k : ℕ} {L : (E → F) → G} {C : ℝ}

omit [NormedSpace ℝ G] in
theorem TestBound.mono (h : TestBound L t k C) (sub : s ⊆ t) : TestBound L s k C :=
  fun _ ha => h (ha.mono sub)

omit [NormedSpace ℝ G] in
theorem TestBound.nonneg (h : TestBound L s k C) : 0 ≤ C := by
  have p := h .zero (r := 1) (fun x => by
    change jnorm k (fun _ => (0 : F)) x ≤ 1
    rw [jnorm_const, norm_zero]
    exact zero_le_one)
  rw [mul_one] at p
  exact (norm_nonneg _).trans p

theorem exists_bad_test (smul : ∀ ⦃a⦄, Test a s → ∀ c : ℝ, L (c • a) = c • L a)
    (h : ¬ TestBound L s k C) {δ : ℝ} (hp : 0 < δ) :
    ∃ a, Test a s ∧ (∀ x, jnorm k a x ≤ δ) ∧ C * δ < ‖L a‖ := by
  unfold TestBound at h
  push Not at h
  obtain ⟨a, ha, r, hb, hh⟩ := h
  have hr : 0 < r := by
    have hn := (jnorm_nonneg ..).trans (hb 0)
    refine hn.lt_of_ne ?_
    rintro rfl
    have eq : a = 0 := funext fun x =>
      norm_le_zero_iff.mp ((norm_le_jnorm ..).trans (hb x))
    subst a
    have h0 : L 0 = 0 := by simpa using smul ha 0
    simp [h0] at hh
  let c := δ / r
  have hc : 0 < c := div_pos hp hr
  have eq : c * r = δ := div_mul_cancel₀ _ hr.ne'
  have ec : ‖c‖ = c := abs_of_pos hc
  refine ⟨_, ha.const_smul c, fun x => ?_, ?_⟩
  · rw [jnorm_const_smul _ (ha.sm.cd.of_le (WithTop.coe_le_coe.mpr le_top)), ec, ← eq]
    exact mul_le_mul_of_nonneg_left (hb x) hc.le
  · rw [smul ha, norm_smul, ec, ← eq, mul_left_comm C]
    exact mul_lt_mul_of_pos_left hh hc

end

private theorem cost_max (f : ℕ → Hy ℝ) (hf : ∀ n, f n ≲[b] 1) (n : ℕ) :
    ∃ d : Hy ℝ, d ≲[b] 1 ∧ (∀ [UIdx], ∀ k ≤ n, f k ≤ d) := by
  induction n with
  | zero =>
    exact ⟨f 0, hf 0, fun k hk => by rw [Nat.eq_zero_of_le_zero hk]⟩
  | succ n ih =>
    obtain ⟨d, g, p⟩ := ih
    refine ⟨max d (f (n+1)), b.bound_one.mpr (b.max_ok
      (b.bound_one.mp g) (b.bound_one.mp (hf _))), fun k hk => ?_⟩
    rcases hk.lt_or_eq with h|rfl
    · exact le_max_of_le_left (p k (Nat.le_of_lt_succ h))
    · exact le_max_right ..

/-- Test bounds criterion: for a countably cofinal budget, one can test an
ultrafunctional just against bounded-test families concentrating along any
countably generated filter (e.g. nhds of a point, or on a compact set).
This gives bounds in an actual finite order, on some filter set. -/
theorem testBound_of_near {l : Filter E} [l.IsCountablyGenerated]
    {L : Hy ((E → F) → G)} (hb : DCountable b) {s} (hs : s ∈ l)
    (smul : Ev (∀ ⦃a⦄, Test a s → ∀ c : ℝ, L (c • a) = c • L a))
    (h : ∀ a : Hy (E → F), (∀ t ∈ l, Ev (Test a t)) →
      (∀ y : Hy E, ∀ k, jnorm k a y ≲ 1) → ‖L a‖ ≲[b] r) :
    ∃ t ∈ l, ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound L t k C) := by
  obtain ⟨f, hf, hcof⟩ := hb
  obtain ⟨t, anti, basis⟩ := l.exists_antitone_seq
  by_contra! bad
  let p : Hy (ℕ → (E → F) → Prop) := fun k a =>
    Test a (t k) ∧ (∀ y, jnorm k a y ≤ 1) ∧ f k * |r| < ‖L a‖
  have fin (n : ℕ) : Ev (∃ a, ∀ k ≤ n, p k a) := by
    obtain ⟨d, hd, hle⟩ := cost_max f hf n
    have ht : t n ∈ l := basis.mpr ⟨n, .rfl⟩
    have hbad := ev_not.mpr (bad _ (inter_mem ht hs) n (d * |r|) (by ugrow [hd]))
    filter_upwards [smul, hbad] with _ smul hbad
    obtain ⟨a, ha, hb, hL⟩ := exists_bad_test
      (fun _ g => smul (g.mono inter_subset_right)) hbad zero_lt_one
    rw [mul_one] at hL
    exact ⟨a, fun k hk => ⟨ha.mono (inter_subset_left.trans (anti hk)),
      fun y => (jnorm_mono hk).trans (hb y),
      (mul_le_mul_of_nonneg_right (hle k hk) (abs_nonneg _)).trans_lt hL⟩⟩
  obtain ⟨a, ha⟩ := sat p fin
  have B : ‖L a‖ ≲[b] r := by
    apply h
    · intro u hu
      obtain ⟨k, hs⟩ := basis.mp hu
      exact (ha k).mono fun g => g.1.mono hs
    · exact fun _ k => Bound.of_le (.of_forall (jnorm_nonneg ..))
        ((ha k).mono fun g => g.2.1 _)
  obtain ⟨c, hc, -, hb⟩ := B
  obtain ⟨n, hn⟩ := hcof c (b.bound_one.mpr hc)
  have he : Ev False := by
    filter_upwards [ha n, hb, hn] with _ hp h hn
    exact not_le_of_gt hp.2.2 (((le_abs_self _).trans h).trans
      (mul_le_mul_of_nonneg_right hn (abs_nonneg _)))
  exact ev_const.mp he

theorem DCountable.base : DCountable .base := by
  refine ⟨fun n => Nat.cast n, fun n => Budget.of_bound _ (Bound.const _), fun c hc => ?_⟩
  obtain ⟨C, -, g⟩ := Budget.bound_base.mp hc
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, g.mono fun h => ?_⟩
  rw [abs_one, mul_one] at h
  exact (le_abs_self _).trans (h.trans hn.le)

theorem DCountable.poly {K : Hy ℝ} : DCountable (.poly 0 K) := by
  refine ⟨fun n => max 2 K ^ (n : ℝ), fun n => (Budget.bound_one _).mpr ?_, fun c hc => ?_⟩
  · exact ⟨Nat.cast n, Std.const _, .of_forall (le_of_eq
      (abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_left zero_lt_two.le) _)))⟩
  · obtain ⟨d, hd, hb⟩ := (Budget.bound_one _).mp hc
    obtain ⟨D, e⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt D
    refine ⟨n, ?_⟩
    filter_upwards [e, hb] with _ he hb
    rw [he] at hb
    exact (le_abs_self _).trans (hb.trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_of_le_left one_lt_two.le) hn.le))

/-- Establish continuity locally by testing only on the halo. -/
theorem ContinuousTest.of_halo {s : Set E} {L : (E → F) → G}
    (hs : IsOpen s)
    (hadd : ∀ ⦃a b⦄, Test a s → Test b s → L (a + b) = L a + L b)
    (hsmul : ∀ ⦃a⦄, Test a s → ∀ c : ℝ, L (c • a) = c • L a)
    (hb : ∀ x ∈ s, ∀ a : Hy (E → F), HaloTest a x → ‖L a‖ ≲ 1) :
    ContinuousTest L s := by
  refine ⟨hadd, hsmul, fun x hx => ?_⟩
  obtain ⟨t, ht, k, _, -, he⟩ := testBound_of_near (L := L) (r := 1)
    .base (hs.mem_nhds hx) (ev_const.mpr hsmul)
    (fun a p q => Budget.of_bound _ (hb x hx a ⟨p, q⟩))
  obtain ⟨i, hi⟩ := he.exists_point
  exact ⟨t, ht, k, _, hi⟩

section

variable [FiniteDimensional ℝ E]

/-- Localization of an additive property on bounded test families. -/
theorem BTest.induction {P : Hy (E → F) → Prop} {s : Set E} {a : Hy (E → F)}
    (ha : BTest a s)
    (congr : ∀ f : Hy (E → F), Ev (a = f) → P f → P a)
    (hz : P 0)
    (hp : ∀ ⦃f g : Hy (E → F)⦄, BTest f s → BTest g s → P f → P g → P (f + g))
    (hl : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ f : Hy (E → F), BTest f t → P f) :
    P a := by
  obtain ⟨K, hc, hs, hk⟩ := ha.compact
  let r (c : E → ℝ) : Hy (E → F) := fun x => c x • a x
  suffices ∃ c, Test c univ ∧ (∀ x ∈ K, c =ᶠ[𝓝 x] 1) ∧ P (r c) by
    obtain ⟨c, -, ec, pc⟩ := this
    refine congr _ ?_ pc
    filter_upwards [hk.supp] with _ hs
    funext x
    by_cases h : a x = 0
    · simp only [r, h, smul_zero]
    · have hc : c x = 1 := (ec x (hs h)).self_of_nhds
      simp only [r, hc, one_smul]
  refine cutoff_induction hc ?_ ?_ ?_
  · simpa only [r, Pi.zero_apply, zero_smul]
  · intro f g hf hg pf pg
    simp only [r, Pi.add_apply, add_smul]
    exact
      hp (ha.smul_left fun _ _ => hf.sm.cb) (ha.smul_left fun _ _ => hg.sm.cb) pf pg
  · intro x hx
    obtain ⟨t, ht, ht'⟩ := hl x (hs hx)
    exact ⟨t, ht, fun c hc => ht' _ (hc.btest.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ _ => ha.cb _))⟩

end

section

variable {L : Hy ((E → F) → G)}

theorem exists_uniform_cost {α : Type*} [Nonempty α] (p : Hy (α → Prop)) (f : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲[b] r) :
    ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (∀ x, p x → |f x| ≤ C) := by
  obtain ⟨C, hC, -, hg⟩ := b.uniform p f (fun _ => r) h
  exact ⟨_, by ugrow [b.bound_one.mpr hC], hg⟩

omit [NormedSpace ℝ G] in
theorem bound_of_testBound {s : Hy (Set E)} {k : Hy ℕ} {C : Hy ℝ}
    (h : Ev (TestBound L s k C))
    {a : Hy (E → F)} (ha : Ev (Test a s)) (hb : ∀ y : Hy E, jnorm k a y ≲[b] r) :
    ‖L a‖ ≲[b] C * r := by
  obtain ⟨d, hd, g⟩ := exists_uniform_cost (fun _ => True) _ (fun y _ => hb y)
  have hg : Ev (‖L a‖ ≤ C * d) := by
    filter_upwards [h, ha, g] with _ h ha g
    exact h ha fun y => (le_abs_self _).trans (g y trivial)
  ugrow [hd, Budget.Bound.of_le (b := b) (.of_forall (norm_nonneg _)) hg]

omit [NormedSpace ℝ G] in
theorem BTest.bound_of_testBound {a : Hy (E → F)} {s : Set E} {k : ℕ} {C : Hy ℝ}
    (ha : BTest a s) (h : Ev (TestBound L s k C)) :
    ‖L a‖ ≲ C := by
  simpa only [mul_one] using Budget.bound_base.mp
    (SmoothBranching.Distr.bound_of_testBound h ha.ev fun y => Budget.of_bound _ (ha.bound y k))

theorem testBound_of_btest {s : Set E} (hc : IsCompact s) (hb : DCountable b)
    (smul : Ev (∀ ⦃a⦄, Test a s → ∀ c : ℝ, L (c • a) = c • L a))
    (h : ∀ a : Hy (E → F), BTest a s → ‖L a‖ ≲[b] r) :
    ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound L s k C) := by
  obtain ⟨_, ht, k, C, hC, g⟩ := testBound_of_near hb (mem_principal_self s) smul
    (fun a ha hb => h a ⟨⟨s, hc, .rfl, ha s .rfl⟩, hb⟩)
  exact ⟨k, C, hC, g.mono fun p => p.mono ht⟩

omit [NormedSpace ℝ G] in
theorem bd_congr {u v : Hy G} (e : Ev (u = v)) (h : ‖v‖ ≲[b] r) :
    ‖u‖ ≲[b] r :=
  (Budget.Bound.of_abs_le (e.mono fun p => by rw [p])).trans h

omit [NormedSpace ℝ G] in
theorem bd_add {u v : Hy G} (h : ‖u‖ ≲[b] r) (g : ‖v‖ ≲[b] r) :
    ‖u + v‖ ≲[b] r :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans (h.add g)

variable [FiniteDimensional ℝ E]

theorem testBound_compact {K : Set E} (hc : IsCompact K) (hb : DCountable b)
    (add : Ev (∀ ⦃a c⦄, Test a K → Test c K → L (a + c) = L a + L c))
    (smul : Ev (∀ ⦃a⦄, Test a K → ∀ c : ℝ, L (c • a) = c • L a))
    (h : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound L s k C)) :
    ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound L K k C) := by
  refine testBound_of_btest hc hb smul fun a ha => ha.induction (P := fun a : Hy (E → F) => ‖L a‖ ≲[b] r) ?_ ?_ ?_ ?_
  · intro f he hf
    exact (Budget.Bound.of_abs_le (he.mono fun e => by dsimp only; rw [e])).trans hf
  · refine Budget.Bound.of_abs_le (smul.mono fun p => ?_)
    have e : L 0 = 0 := by simpa using p .zero 0
    rw [e, norm_zero, abs_zero]
    exact abs_nonneg _
  · intro f g hf hg bf bg
    have eq : Ev (L (f+g) = L f + L g) := by
      filter_upwards [add, hf.ev, hg.ev] with _ p hf hg using p hf hg
    exact bd_congr eq (bd_add bf bg)
  · intro x hx
    obtain ⟨_, hs, _, _, hC, he⟩ := h x hx
    exact ⟨_, hs, fun _ g => (b.of_bound (g.bound_of_testBound he)).trans hC⟩

end

section

variable {L : (E → F) → G} {s t : Set E}

theorem ContinuousTest.mono (h : ContinuousTest L s) (g : t ⊆ s) :
    ContinuousTest L t :=
  ⟨fun _ _ a b => h.add (a.mono g) (b.mono g),
    fun _ a => h.smul (a.mono g), fun x hx => h.bound x (g hx)⟩

theorem ContinuousTest.zero (h : ContinuousTest L s) : L 0 = 0 := by
  simpa using h.smul .zero 0

theorem ContinuousTest.neg (h : ContinuousTest L s) {a} (ha : Test a s) :
    L (-a) = -L a := by
  simpa using h.smul ha (-1)

theorem ContinuousTest.sub (h : ContinuousTest L s) {a b} (ha : Test a s) (hb : Test b s) :
    L (a - b) = L a - L b := by
  rw [sub_eq_add_neg, h.add ha hb.neg, h.neg hb, sub_eq_add_neg]

variable [FiniteDimensional ℝ E]

theorem ContinuousTest.bound_compact (h : ContinuousTest L s) (hc : IsCompact s) :
    ∃ k C, TestBound L s k C := by
  obtain ⟨k, C, -, he⟩ := testBound_compact (r := 1) (L := L) hc .base
    (ev_const.mpr h.add) (ev_const.mpr h.smul) (fun x hx => by
      obtain ⟨t, ht, k, C, g⟩ := h.bound x hx
      exact ⟨t, ht, k, C, Budget.of_bound _ (Bound.const _), ev_const.mpr g⟩)
  obtain ⟨i, hi⟩ := he.exists_point
  exact ⟨k, _, hi⟩

theorem BTest.bound_continuous {a : Hy (E → F)} (ha : BTest a s)
    (h : ContinuousTest L s) : ‖L a‖ ≲ 1 := by
  obtain ⟨_, hc, hs, g⟩ := ha.compact
  obtain ⟨_, _, hL⟩ := (h.mono hs).bound_compact hc
  exact (g.bound_of_testBound (ev_const.mpr hL)).trans (Bound.const _)

end

/-! ## Banach–Steinhaus on tests

Here the nested-balls lemma for the space of tests supported in a compact is
just Ascoli: take a point of the nonstandard intersection and pass to its shadow.
-/

theorem Test.cdAt {a : E → F} {x : E} {k : ℕ} {s} (h : Test a s) :
    ContDiffAt ℝ k a x :=
  h.sm.cd.of_le (WithTop.coe_le_coe.mpr le_top)

section

private structure Ball (s : Set E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  a : E → F
  test : Test a s
  k : ℕ
  r : ℝ
  pos : 0 < r

variable {s : Set E}

private def Ball.carrier (B : Ball s F) : Set (E → F) :=
  {f | Test f s ∧ ∀ x, jnorm B.k (f - B.a) x ≤ B.r}

private theorem Ball.center (B : Ball s F) : B.a ∈ B.carrier :=
  ⟨B.test, fun _ => by rw [sub_self, jnorm_zero_fun]; exact B.pos.le⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem ball_nested (hc : IsCompact s) (B : ℕ → Ball s F)
    (anti : Antitone (fun n => (B n).carrier)) (cof : ∀ k : ℕ, ∃ n, k ≤ (B n).k) :
    ∃ f, ∀ n, f ∈ (B n).carrier := by
  obtain ⟨f, hf⟩ := sat (fun n f => f ∈ (B n).carrier) (fun n =>
    ev_const.mpr ⟨_, fun k hk => anti hk (B n).center⟩)
  have hb : BTest f s := by
    refine ⟨⟨s, hc, .rfl, (hf 0).mono fun g => g.1⟩, fun y k => ?_⟩
    obtain ⟨n, h⟩ := cof k
    refine (Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_).trans
      ((Bound.const (B n).r).add ((B n).test.btest.bound y k))
    filter_upwards [hf n] with _ hf
    have g := jnorm_add (x := y) (k := k) (hf.1.sub (B n).test).cdAt (B n).test.cdAt
    rw [sub_add_cancel] at g
    exact g.trans (add_le_add_left ((jnorm_mono h).trans (hf.2 y)) _)
  refine ⟨cshadow f, fun n => ⟨hb.shadow, fun x => ?_⟩⟩
  have h := (hb.cb x).cnear.tends.sub (B n).test.sm.cnear.tends
  exact ((Near.const x).index_pair.map (h.tendsto_jnorm (WithTop.coe_le_coe.mpr le_top))).le
    (.const _) ((hf n).mono fun g => g.2 x)

/-- Uniform boundedness principle for tests supported in a compact set. -/
theorem uniform_testBound {ι : Type*} (hc : IsCompact s)
    {L : ι → (E → F) → G}
    (add : ∀ i, ∀ ⦃a b⦄, Test a s → Test b s → L i (a + b) = L i a + L i b)
    (smul : ∀ i, ∀ ⦃a⦄, Test a s → ∀ c : ℝ, L i (c • a) = c • L i a)
    (cont : ∀ i, ∃ k C, TestBound (L i) s k C)
    (point : ∀ a, Test a s → ∃ M : ℝ, ∀ i, ‖L i a‖ ≤ M) :
    ∃ k C, ∀ i, TestBound (L i) s k C := by
  by_contra! bad
  have step (n : ℕ) (B : Ball s F) :
      ∃ B' : Ball s F, B'.carrier ⊆ B.carrier ∧ n ≤ B'.k ∧
        (∀ f ∈ B'.carrier, ∃ i, n < ‖L i f‖) := by
    obtain ⟨M, hM⟩ := point _ B.test
    have hp := half_pos B.pos
    obtain ⟨i, hi⟩ := bad B.k ((M + n + 1) / (B.r / 2))
    obtain ⟨a, ha, hb, hh⟩ := exists_bad_test (smul i) hi hp
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    obtain ⟨k, C, hC⟩ := cont i
    let c := a + B.a
    have ht := ha.add B.test
    have hc' := hC.nonneg
    let B' : Ball s F := ⟨c, ht, max n (max B.k k), min (B.r / 2) (1 / (C+1)),
      lt_min hp (by positivity)⟩
    refine ⟨B', fun f hf => ⟨hf.1, fun x => ?_⟩, le_max_left .., fun f hf => ⟨i, ?_⟩⟩
    · have e : f - B.a = f - B'.a + a := by
        change _ = f - (a + B.a) + a
        rw [add_comm a, ← sub_sub, sub_add_cancel]
      have le : B.k ≤ B'.k := le_max_of_le_right (le_max_left ..)
      rw [e]
      exact (jnorm_add (hf.1.sub B'.test).cdAt ha.cdAt).trans ((add_le_add
        ((jnorm_mono le).trans ((hf.2 x).trans (min_le_left ..))) (hb x)).trans_eq
          (add_halves _))
    · have le : k ≤ B'.k := le_max_of_le_right (le_max_right ..)
      have hd := hC (hf.1.sub B'.test)
        (fun x => (jnorm_mono le).trans ((hf.2 x).trans (min_le_right ..)))
      rw [mul_one_div] at hd
      have hd' : ‖L i (f - B'.a)‖ ≤ 1 :=
        hd.trans ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))
      have hf' := add i (hf.1.sub B'.test) B'.test
      rw [sub_add_cancel] at hf'
      have hex : L i a = L i f - L i (f - B'.a) - L i B.a := by
        rw [hf', add_sub_cancel_left, show B'.a = a + B.a from rfl, add i ha B.test,
          add_sub_cancel_right]
      rw [hex] at hh
      by_contra! hf0
      apply not_le_of_gt hh
      rw [add_assoc M, add_comm M]
      exact (norm_sub_le ..).trans (add_le_add
        ((norm_sub_le ..).trans (add_le_add hf0 hd')) (hM i))
  choose g hsub hk hlarge using step
  let B : ℕ → Ball s F := Nat.rec ⟨0, .zero, 0, 1, zero_lt_one⟩ g
  obtain ⟨f, hf⟩ := ball_nested hc B (antitone_nat_of_succ_le fun n => hsub n (B n))
    (fun k => ⟨k+1, hk k (B k)⟩)
  obtain ⟨M, hM⟩ := point _ (hf 0).1
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨i, hi⟩ := hlarge n (B n) f (hf (n+1))
  exact (hn.trans hi).not_ge (hM i)

end

omit [NormedSpace ℝ G] in
theorem Conv.bounded {u : Sq G} {v} (h : Conv u v) : ∃ M : ℝ, ∀ [RIdx], ‖u‖ ≤ M := by
  obtain ⟨M, g⟩ := (tendsto_map'_iff.mp h.tendsto.norm).bddAbove_range
  exact ⟨M, fun [i : RIdx] => g ⟨i.index, rfl⟩⟩

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {s : Set E}
  {L : Sq ((E → F) → G)} {L₀ : (E → F) → G}

theorem uniform_testBound_conv (hc : IsCompact s)
    (h : ∀ [RIdx], ContinuousTest L s)
    (g : ∀ a, Test a s → Conv (L a) (L₀ a)) :
    ∃ k C, ∀ [RIdx], TestBound L s k C :=
  uniform_testBound (L := @L) hc (fun _ => h.add) (fun _ => h.smul)
    (fun _ => h.bound_compact hc) fun a ha => (g a ha).bounded

theorem ContinuousTest.of_conv (hs : IsOpen s)
    (h : ∀ [RIdx], ContinuousTest L s)
    (g : ∀ a, Test a s → Conv (L a) (L₀ a)) :
    ContinuousTest L₀ s := by
  refine ⟨fun _ _ ha hb => ?_, fun _ ha c => ?_, fun x hx => ?_⟩
  · exact ((g _ (ha.add hb)).congr (h.add ha hb)).unique ((g _ ha).add (g _ hb))
  · exact ((g _ (ha.const_smul c)).congr (h.smul ha c)).unique ((g _ ha).tendsto.const_smul c)
  · obtain ⟨K, ⟨hk, hc⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp (hs.mem_nhds hx)
    obtain ⟨k, C, hb⟩ := uniform_testBound_conv hc (h.mono sub) (fun _ ha => g _ (ha.mono sub))
    exact ⟨K, hk, k, C, fun _ ha _ hj =>
      le_of_tendsto' (g _ (ha.mono sub)).tendsto.norm (fun _ => hb ha hj)⟩

end

section

variable [MeasureSpace E] {s K : Set E}

theorem eval_set (f : E → F) {a : E → F →L[ℝ] G} (ha : Test a s) :
    eval f a = ∫ x in s, a x (f x) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have e : a x = 0 := by_contra fun ne => hx (ha.support (subset_tsupport _ ne))
  rw [e]; rfl

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [BorelSpace E] in
theorem testBound_eval {f : E → F} (hc : IsCompact K)
    {M : ℝ} (hp : 0 ≤ M) (h : ∀ x ∈ K, ‖f x‖ ≤ M) :
    TestBound (eval (G := G) f) K 0 (M * volume.real K) := by
  intro a ha r hr
  rw [eval_set _ ha, mul_right_comm, mul_comm M r]
  refine norm_setIntegral_le_of_norm_le_const hc.measure_lt_top fun x hx => ?_
  exact ((a x).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ((norm_le_jnorm ..).trans (hr x)) hp))

variable [FiniteDimensional ℝ E]

theorem continuousTest_eval {f : E → F} (h : ∀ x ∈ s, Sm f x) :
    ContinuousTest (eval (G := G) f) s := by
  refine ⟨fun _ _ => eval_add h, fun _ _ => eval_smul _ _, fun x hx => ?_⟩
  obtain ⟨_, ⟨hn, hc⟩, hk⟩ := (compact_basis_nhds x).mem_iff.mp
    ((h x hx).cd.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)))
  exact ⟨_, hn, _, _, testBound_eval hc (M := ‖f x‖+1) (by positivity)
    (fun _ hx => le_of_lt (hk hx))⟩

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {u : Sq (E → F)}

theorem testBound_reps (hc : IsCompact K) (h : ∀ x ∈ K, Weak u x) :
    ∃ k C, ∀ [RIdx], TestBound (eval (G := G) u) K k C :=
  uniform_testBound_conv hc (continuousTest_eval fun x hx => (h x hx).reps.sm)
    fun _ => conv_pair h

theorem continuousTest_pair (h : ∀ x ∈ s, Weak u x) :
    ContinuousTest (pair (G := G) u) s := by
  have hopen : IsOpen {x | Weak u x} := isOpen_iff_mem_nhds.mpr fun _ => Weak.eventually
  exact (ContinuousTest.of_conv hopen
    (continuousTest_eval fun _ hx => (Weak.reps hx).sm)
    (fun _ => conv_pair (fun _ hx => hx))).mono h

end

/-! ## Continuity for smoothly varying tests -/

section

variable {f g : Hy (E → F)} {f₀ g₀ : E → F}

theorem CNear.add (hf : CNear f f₀ x) (hg : CNear g g₀ x) :
    CNear (f + g) (f₀ + g₀) x := by
  refine ⟨.of_cd fun _ hy => ?_, ?_⟩
  · filter_upwards [hf.hsm.cd hy, hg.hsm.cd hy] with _ p q using p.add q
  · filter_upwards [hf.localTends, hg.localTends] with _ p q using p.add q

theorem CNear.sub (hf : CNear f f₀ x) (hg : CNear g g₀ x) :
    CNear (f - g) (f₀ - g₀) x := by
  refine ⟨.of_cd fun _ hy => ?_, ?_⟩
  · filter_upwards [hf.hsm.cd hy, hg.hsm.cd hy] with _ p q using p.sub q
  · filter_upwards [hf.localTends, hg.localTends] with _ p q using p.sub q

end

section

theorem Test.jnorm_zero {a : E → F} {s} (h : Test a s) (k : ℕ) {x} (hx : x ∉ s) :
    jnorm k a x = 0 := by
  have e : x ∉ tsupport a := fun p => hx (h.support p)
  rw [jnorm_congr (notMem_tsupport_iff_eventuallyEq.mp e), jnorm_zero_fun]

variable {K : Set E} {L : Hy ((E → F) → G)} {a : Hy (E → F)}

omit [NormedSpace ℝ G] in
theorem near_zero_of_testBound (hc : IsCompact K) {k : ℕ} {C : ℝ}
    (h : Ev (TestBound L K k C))
    (ha : Ev (Test a K)) (hg : ∀ x ∈ K, CNear a 0 x) :
    Near (𝓝 0) (L a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Ev (dist (L a) 0 < ε)
  have hp : 0 ≤ C := ev_const.mp (h.mono fun g => g.nonneg)
  let δ := ε / (C + 1)
  have pd : 0 < δ := by unfold δ; positivity
  have bd : Ev (∀ y ∈ K, jnorm k a y < δ) :=
    ev_of_compact hc _ fun x hx _ hy => ((hg x hx).jnorm k hy).ev_lt (.const δ)
      (by rwa [jnorm_zero_fun])
  filter_upwards [h, ha, bd] with _ h ha g
  rw [dist_zero_right]
  have de : C * δ < ε :=
    (mul_lt_mul_of_pos_right (lt_add_one C) pd).trans_eq
      (mul_div_cancel₀ _ (show C + 1 ≠ 0 by positivity))
  refine (h ha (r := δ) fun x => ?_).trans_lt de
  by_cases hx : x ∈ K
  · exact (g x hx).le
  · rw [ha.jnorm_zero _ hx]; exact pd.le

theorem near_of_testBound (hc : IsCompact K) {k : ℕ} {C : ℝ}
    (hb : Ev (TestBound L K k C)) (hl : Ev (ContinuousTest L K))
    (ha : Ev (Test a K)) {a₀} (ht : Test a₀ K) (hg : ∀ x ∈ K, CNear a a₀ x)
    {z} (g : Near (𝓝 z) (L a₀)) :
    Near (𝓝 z) (L a) := by
  have h := near_zero_of_testBound hc hb (ha.mono fun h => h.sub ht)
    (fun x hx => by simpa only [sub_self] using (hg x hx).sub ht.sm.cnear)
  have he : Ev (L (a - a₀) + L a₀ = L a) := by
    filter_upwards [hl, ha] with _ hl ha using by rw [hl.sub ha ht, sub_add_cancel]
  simpa only [zero_add] using (h.add g).congr he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {s : Set E}

theorem near_test_conv {L : Sq ((E → F) → G)} {L₀ : (E → F) → G}
    (h : ∀ [RIdx], ContinuousTest L s)
    (g : ∀ a, Test a s → Conv (L a) (L₀ a)) (ha : BTest a s)
    {i : Hy RIdx} (hi : Near tail i) :
    Near (𝓝 (L₀ (cshadow a))) (fun [_] => @L i a) := by
  obtain ⟨_, hc, hs, ht⟩ := ha.compact
  obtain ⟨_, _, hb⟩ := uniform_testBound_conv hc (h.mono hs) fun _ ht => g _ (ht.mono hs)
  exact near_of_testBound hc (.of_forall (fun [_] => @hb i)) (.of_forall ((@h i).mono hs)) ht.ev ht.shadow
    (fun x _ => (ha.cb x).cnear) (hi.map (g _ ha.shadow).tendsto)

theorem ContinuousTest.near {L : (E → F) → G} (h : ContinuousTest L s) (ha : BTest a s) :
    Near (𝓝 (L (cshadow a))) (L a) := by
  obtain ⟨_, hc, hs, ht⟩ := ha.compact
  obtain ⟨_, _, hb⟩ := (h.mono hs).bound_compact hc
  exact near_of_testBound hc (ev_const.mpr hb) (ev_const.mpr (h.mono hs)) ht.ev ht.shadow
    (fun x _ => (ha.cb x).cnear) (.const _)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ G]

theorem near_eval {u : Sq (E → F)} (h : ∀ x ∈ s, Weak u x) {a : Hy (E → F →L[ℝ] G)}
    (ha : BTest a s) {i : Hy RIdx} (hi : Near tail i) :
    Near (𝓝 (pair u (cshadow a))) (eval (@u i) a) :=
  near_test_conv (continuousTest_eval fun x hx => (h x hx).reps.sm)
    (fun _ => conv_pair h) ha hi

end

section

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

theorem TestBound.pair_vector {s : Set E} {k C} {u : Sq (E → F)}
    (h : TestBound (pair (G := ℝ) u) s k C)
    (hw : ∀ x ∈ s, Weak u x) :
    TestBound (pair (G := G) u) s k C := by
  intro a ha r hr
  obtain ⟨L, hL, e⟩ := exists_dual_vector'' ℝ (pair u a)
  change L _ = ‖pair u a‖ at e
  rw [← e, ← pair_post hw ha]
  refine (le_abs_self _).trans (h (ha.post L) fun x => ?_)
  refine (jnorm_clm_comp_of_le_one (ContinuousLinearMap.compL ℝ F G ℝ L) ha.cdAt ?_).trans (hr x)
  exact (ContinuousLinearMap.le_opNorm ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_compL_le ..)).trans hL)

end

/-! ## Consolidating scales -/

/-- Consolidate scales on a compact set. -/
theorem common_scale_compact {α : Type*} [TopologicalSpace α] {p : α → Hy ℝ → Prop}
    {adm : Hy ℝ → Prop} {K : Set α} (hc : IsCompact K)
    (init : ∃ d : Hy ℝ, adm d)
    (mono : ∀ ⦃x : α⦄ ⦃c d : Hy ℝ⦄, p x c → c ≲ d → p x d)
    (h : ∀ x ∈ K, ∃ d : Hy ℝ, adm d ∧ ∀ᶠ y in 𝓝 x, p y d) :
    ∃ d : Hy ℝ, adm d ∧ ∀ x ∈ K, p x d := by
  refine hc.induction_on (p := fun K => ∃ d : Hy ℝ, adm d ∧ ∀ x ∈ K, p x d) ?_ ?_ ?_ ?_
  · obtain ⟨_, hd⟩ := init
    exact ⟨_, hd, fun _ e => e.elim⟩
  · rintro _ _ sub ⟨_, hd, g⟩
    exact ⟨_, hd, fun x hx => g x (sub hx)⟩
  · rintro _ _ ⟨c, hc, f⟩ ⟨d, hd, g⟩
    rcases bound_total c d with e|e
    · exact ⟨d, hd, fun x hx => hx.elim (fun hx => mono (f x hx) e) (g x)⟩
    · exact ⟨c, hc, fun x hx => hx.elim (f x) (fun hx => mono (g x hx) e)⟩
  · intro x hx
    obtain ⟨_, hd, hy⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hy, _, hd, fun _ g => g⟩

theorem jet_scale {α : Type*} [Nonempty α] (p : Hy (α → Prop)) (k : Hy (α → ℕ))
    (f : Hy (α → E → F)) (z : Hy (α → E))
    (h : ∀ y : Hy α, Ev (p y) → JetAt b (k y) r (f y) (z y)) :
    ∃ d : Hy ℝ, d ≲[b] r ∧ ∀ y : Hy α, Ev (p y) → JetAt .base (k y) d (f y) (z y) := by
  obtain ⟨d, hd, g⟩ := exists_uniform_cost p (fun y => jnorm (k y) (f y) (z y)) fun y hy => (h y hy).bound
  refine ⟨d, hd, fun y hy => ⟨(h y hy).cd, .of_abs_le ?_⟩⟩
  filter_upwards [g, hy] with _ g hy using (g _ hy).trans (le_abs_self _)

theorem CB.sjet_compact {f : Hy (E → F)} {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, CB b f x r) (hy : Ev (y ∈ K)) :
    SmoothJetAt b r f y := by
  obtain ⟨x, hx, hxy⟩ := hc.exists_near hy
  exact (h x hx).sjet hxy

theorem CB.base_compact {f : Hy (E → F)} {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, CB b f x r) (k : ℕ) :
    ∃ d : Hy ℝ, d ≲[b] r ∧ ∀ y : Hy E, Ev (y ∈ K) → JetAt .base k d f y :=
  jet_scale _ (fun _ => k) (fun _ => f) id fun _ hy => (CB.sjet_compact hc h hy).jet k

omit [NormedSpace ℝ G] in
theorem bound_of_testBound_on {s : Hy (Set E)} {k : Hy ℕ} {C : Hy ℝ}
    {L : Hy ((E → F) → G)}
    (h : Ev (TestBound L s k C)) {a : Hy (E → F)} (ha : Ev (Test a s))
    (hb : ∀ y : Hy E, Ev (y ∈ s) → jnorm k a y ≲[b] r) :
    ‖L a‖ ≲[b] C * r := by
  refine bound_of_testBound h ha fun y => ?_
  by_cases hy : Ev (y ∈ s)
  · exact hb y hy
  · refine .of_abs_le ?_
    filter_upwards [ha, ev_not.mpr hy] with _ ha hy
    rw [ha.jnorm_zero _ hy, abs_zero]
    exact abs_nonneg _

omit [NormedSpace ℝ G] in
theorem TestBound.le {s : Set E} {k j : ℕ} {L : (E → F) → G} {C D : ℝ}
    (h : TestBound L s k C) (hk : k ≤ j) (hc : C ≤ D) :
    TestBound L s j D :=
  fun _ ha _ g =>
    (h ha fun y => (jnorm_mono hk).trans (g y)).trans
      (mul_le_mul_of_nonneg_right hc ((jnorm_nonneg ..).trans (g 0)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
