module

import Mathlib.Analysis.Normed.Module.Connected

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Supported column solver via moving balls

We prove a classical finite-orders theorem first; then transfer.

The primitive we need is an advance from each closed region of a
family (shell, or balls), moving source to a new source a positive
distance inside. We require estimates uniformly for the variable
lower-order coefficient in a bounded high norm. On kept orders,
the solver gains two and one derivatives; the new source has high
regularity even from a low order.

First, reduction to that primitive. The idea of the region
argument is:
1. advance from boundary of shell;
2. within shell interior, balls can send to nearby balls, by uniform
   advance;
3. use connectedness and localization to send to desired patch.

Then the primitive:
* Treat lower terms by Neumann series.
* Reduce what remains (solve principal part, with tiny lower-order
  jets) to two applications of a localized divergence solver.
* Patch this from short tube integrals. Depth of advance is uniform
  thanks to uniform cone geometry.

Extension for Beam: if the coefficient happens to be smooth at a
classical index, so is the solver on smooth inputs. More precisely it
gains regularity at **all** high integer orders (`Improves`), not just
the selected finite set used for estimates. No bounds are claimed at
these extra orders. The nonstandard claim is therefore internal.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter Constraint Function Ultra Micro
open scoped Topology _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev V₀ := V 3
abbrev Field (E : Type) := V₀ → E
abbrev Load := ℝ × V₀
abbrev Sq := Mat 3 3

/-! ## Linear extensions

To streamline combinations of local solves, replace the constraint
linearization by a linear extension acting on all fields. On
sufficiently regular fields these coincide. Use arbitrary linear
extensions of limit operators, here and for Neumann series. -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lim_exists {I : Type} (l : Filter I) [l.NeBot] :
    ∃ P : (I → E) →ₗ[ℝ] E, ∀ {f x}, Tendsto f l (𝓝 x) → P f = x := by
  let W : Submodule ℝ (I → E) := {
    carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
    zero_mem' := ⟨0, tendsto_const_nhds⟩
    add_mem' := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
    smul_mem' := by rintro r _ ⟨_, hf⟩; exact ⟨_, hf.const_smul r⟩
  }
  have : ∀ f : W, ∃ x, Tendsto f.1 l (𝓝 x) := fun f => f.2
  choose p hp using this
  let Q : W →ₗ[ℝ] E := {
    toFun := p
    map_add' := fun x y => tendsto_nhds_unique (hp _) ((hp x).add (hp y))
    map_smul' := fun c x => tendsto_nhds_unique (hp _) ((hp x).const_smul c)
  }
  obtain ⟨P, h⟩ := Q.exists_extend
  exact ⟨P, fun {f x} hx => (DFunLike.congr_fun h ⟨f, ⟨x, hx⟩⟩).trans
    (tendsto_nhds_unique (hp _) hx)⟩

def limOp {I : Type} (l : Filter I) [l.NeBot] : (I → E) →ₗ[ℝ] E :=
  (lim_exists l).choose

theorem limOp_eq {I : Type} (l : Filter I) [l.NeBot] {f : I → E} {x : E}
    (h : Tendsto f l (𝓝 x)) : limOp l f = x :=
  (lim_exists l).choose_spec h

def derivL (i : Fin 3) : Field E →ₗ[ℝ] Field E where
  toFun f x := limOp (atTop (α := ℝ)) fun t =>
    t • (f (x + t⁻¹ • Pi.single i 1) - f x)
  map_add' f g := by ext; simp only [Pi.add_apply, add_sub_add_comm, smul_add]; exact map_add _ _ _
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c]
    rw [RingHom.id_apply, ← map_smul]; rfl

theorem derivL_eq {f : Field E} (hf : Differentiable ℝ f) (i) :
    derivL i f = pd i f := by
  funext x
  exact limOp_eq _ ((hf x).hasFDerivAt.lim (Pi.single i 1) (c := id) tendsto_norm_atTop_atTop)

end

def divergence : Field Sq →ₗ[ℝ] Field V₀ where
  toFun f x i := ∑ j, derivL j f x i j
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

def divergence₁ : Field V₀ →ₗ[ℝ] Field ℝ where
  toFun f x := ∑ i, derivL i f x i
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

def readJet : Pair →ₗ[ℝ] Field Change.Jet where
  toFun z x := (z x, fun i => derivL i (fst z) x)
  map_add' _ _ := by funext x; simp only [fst_add, map_add]; rfl
  map_smul' _ _ := by funext x; simp only [fst_smul, map_smul]; rfl

def lowOp (T : Lower) : Pair →ₗ[ℝ] Source where
  toFun z x := T x (readJet z x)
  map_add' _ _ := by funext x; simp only [map_add, Pi.add_apply]
  map_smul' _ _ := by funext x; simp only [map_smul, Pi.smul_apply]; rfl

def takeCol (j : Fin 3) : Sq →L[ℝ] V₀ :=
  LinearMap.toContinuousLinearMap {
    toFun m i := m i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem divergence_eq {f : Field Sq} (h : Differentiable ℝ f) (x i) :
    divergence f x i = ∑ j, pd j f x i j  := by
  change ∑ j, derivL j f x i j = _
  exact Finset.sum_congr rfl fun j _ => congrArg (· x i j) (derivL_eq h j)

theorem divergence_pair {f : Field Sq} (h : ContDiff ℝ 2 f) (x) :
    divergence₁ (divergence f) x = ∑ i, ∑ j, pd i (pd j f) x i j := by
  have he : divergence f = ∑ j, fun x => takeCol j (pd j f x) := by
    funext z i
    rw [divergence_eq (h.differentiable (by decide)), Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [he]
  change ∑ i, derivL (E := V₀) i _ x i = _
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hd := (h.pd j (m := 1) (by decide)).differentiable (by decide)
  exact congrArg (· i)
    ((congrFun (derivL_eq ((takeCol j).differentiable.comp hd) i) x).trans
      (pd_clm_comp _ (hd x)))

def fullOp (T : Lower) : Pair →ₗ[ℝ] Source where
  toFun z := (fun x => (divergence₁ (divergence (fst z)) x, divergence (snd z) x)) + lowOp T z
  map_add' _ _ := by
    simp only [fst_add, snd_add, map_add]
    rw [add_add_add_comm]
    rfl
  map_smul' _ _ := by simp only [fst_smul, snd_smul, map_smul, smul_add]; rfl

theorem fullOp_apply (T : Lower) (z) :
    fullOp T z = (fun x => (divergence₁ (divergence (fst z)) x, divergence (snd z) x)) +
      lowOp T z := rfl

theorem fullOp_eq {z} (h : ContDiff ℝ 2 (fst z)) (h' : Differentiable ℝ (snd z)) (T) :
    fullOp T z = L z + lower T z := by
  rw [fullOp_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · funext x
    exact Prod.ext (divergence_pair h x) (funext (divergence_eq h' x))
  · funext x
    exact congrArg (T x) (Prod.ext rfl (funext fun i =>
      congrFun (derivL_eq (h.differentiable (by decide)) i) x))

/-! ## Uniform estimate helpers -/

abbrev Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Field E) :=
  (torGauge (sob 6)).mem f

structure Range where
  orders : Finset ℝ
  six : 6 ∈ orders

namespace Range

def top (r : Range) : ℝ := r.orders.max' ⟨_, r.six⟩

theorem le_top {r : Range} {s} (h : s ∈ r.orders) : s ≤ r.top :=
  Finset.le_max' _ _ h

def k (r : Range) : ℕ :=
  (r.orders.sup fun s => ⌈|s|⌉₊) + 2

theorem prod {r : Range} {s} (h : s ∈ r.orders) :
    SobProd 3 r.k s s := by
  have hk : |s| + 2 ≤ (r.k : ℝ) := by
    rw [k, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun s => ⌈|s|⌉₊) h))) _
  left
  rcases abs_le.mp (show |s| ≤ (r.k : ℝ) - 2 by linarith only [hk]) with ⟨a, b⟩
  constructor
  · linarith only [a]
  exact ⟨by linarith only [b], le_rfl, by linarith only [a, b]⟩

end Range

theorem finite_bound (I : Finset ℝ) (P : ℝ → ℝ → Prop)
    (mono : ∀ {s c d}, c ≤ d → P s c → P s d)
    (h : ∀ s ∈ I, ∃ c, P s c) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ I, P s c := by
  choose c hc using (fun s : ↥I => h s s.2)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 d, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun s hs =>
    mono ((hd (mem_range_self _)).trans (le_max_right ..)) (hc ⟨s, hs⟩)⟩

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem product_bound [TorBoxAPI] (r : Range) (B : ℝ)
    (L : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ r.orders, ∀ {g : Field E} {f : Field F} {a},
      TorBall (sob r.k) g B → TorBall (sob s) f a →
      TorBall (sob s) (fun x : V₀ => L (g x) (f x)) (C * a) := by
  refine finite_bound _ _ (fun {_ _ _} le h {_ _ _} hg hf =>
    (h hg hf).mono (mul_le_mul_of_nonneg_right le hf.nonneg)) ?_
  intro s hs
  obtain ⟨C, _, _, h⟩ := (torGauge_evValid (sob s)).uniform (R := Budget.base.Bound)
    (fun z : Field E × Field F × ℝ =>
      TorBall (sob r.k) z.1 B ∧ TorBall (sob s) z.2.1 z.2.2)
    (fun z x => L (z.1 x) (z.2.1 x))
    (fun z => B * z.2.2)
    (fun z hz => GBound.tor_bilin
      (.of_ball (hz.mono fun h => h.1))
      (.of_ball (hz.mono fun h => h.2)) L (Range.prod hs))
  obtain ⟨_, h⟩ := h.exists
  exact ⟨C * B, fun {g f a} hg hf => by
    rw [mul_assoc, ← abs_of_nonneg (mul_nonneg hg.nonneg hf.nonneg)]
    exact h (g, f, a) ⟨hg, hf⟩⟩

end

abbrev Mask := Field ℝ

def mult (φ : Mask) {E : Type} [AddCommGroup E] [Module ℝ E] :
    Field E →ₗ[ℝ] Field E where
  toFun f x := φ x • f x
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

def Clear (φ : Mask) := TPer φ ∧ ContDiff ℝ ∞ φ

theorem Clear.comp {φ : Mask} (h : Clear φ) : Clear (1 - φ) :=
  ⟨(TPer.const _).sub h.1, contDiff_const.sub h.2⟩

theorem mult_add (φ : Mask) {E : Type} [AddCommGroup E] [Module ℝ E] (f : Field E) :
    mult φ f + mult (1 - φ) f = f := by
  funext x
  change φ x • f x + (1 - φ x) • f x = _
  rw [← add_smul, add_sub_cancel, one_smul]

structure CutFee (r : Range) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Mask) (C : ℝ) : Prop where
  pos : 0 < C
  bound {s} : s ∈ r.orders → ∀ {f : Field E} {a}, TorBall (sob s) f a →
    TorBall (sob s) (mult φ f) (C * a)

theorem CutFee.reg {r E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ C} (h : CutFee r E φ C) {f} (hf : Regular (E := E) f) : Regular (mult φ f) :=
  let ⟨_, hf⟩ := hf
  ⟨_, h.bound r.six hf⟩

theorem Clear.fee [TorBoxAPI] {φ} (h : Clear φ) (r : Range) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C, CutFee r E φ C :=
  let ⟨B, hB⟩ := tor_smooth_iff.mp h r.k
  let ⟨_, hC, h⟩ := product_bound r B (ContinuousLinearMap.lsmul ℝ ℝ (E := E))
  ⟨_, hC, fun hs _ _ hf => h _ hs hB hf⟩

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s t : ℝ}

public theorem Mem.add {f g : V 3 → E} (hf : Mem s f) (hg : Mem s g) :
    Mem s (f+g) :=
  (torGauge_valid _).add_mem hf hg

public theorem Mem.lower {f : V 3 → E} (hf : Mem t f) (h : s ≤ t) :
    Mem s f :=
  let ⟨_, hf⟩ := hf
  ⟨_, TorBall.wmono hf (sob_mono h)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

public theorem Mem.mul_smooth [TorBoxAPI] {g : V 3 → E} {f : V 3 → F}
    (hf : Mem s f) (hg : ∀ t, Mem t g) (L : E →L[ℝ] F →L[ℝ] G) :
    Mem s (fun x => L (g x) (f x)) := by
  let r : Range := ⟨{s, 6}, by simp⟩
  obtain ⟨B, hb⟩ := hg r.k
  obtain ⟨_, ha⟩ := hf
  obtain ⟨_, _, h⟩ := product_bound r B L
  exact ⟨_, h _ (by simp [r]) hb ha⟩

theorem Clear.mem [TorBoxAPI] {φ} (hc : Clear φ) {f : Field E} (hf : Mem s f) :
    Mem s (mult φ f) :=
  hf.mul_smooth (tor_smooth_iff.mp hc) (ContinuousLinearMap.lsmul ℝ ℝ)

end

abbrev cyl := PDE.copies

theorem cyl_mono : Monotone cyl :=
  fun _ _ h _ ⟨j, hj⟩ => ⟨j, h hj⟩

theorem cyl_open {s} (hs : IsOpen s) : IsOpen (cyl s) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨j, hj⟩ =>
    ((continuous_id.add continuous_const).continuousAt.eventually (hs.mem_nhds hj)).mono
      fun _ h => ⟨j, h⟩

theorem supp_mult {E : Type} [AddCommGroup E] [Module ℝ E] (φ : Mask) (f : Field E) :
    support (mult φ f) ⊆ support f ∩ support φ := by
  intro x h
  change φ x • f x ≠ 0 at h
  exact ⟨fun he => h (by rw [he, smul_zero]), fun he => h (by rw [he, zero_smul])⟩

/-- Binary induction for patching solutions on sources supported on
periodic sets. It suffices to handle the empty region of sources and
a decomposition by two smooth periodic functions summing to one. -/
theorem patching {K : Set V₀} (hc : IsCompact K) (P : Set V₀ → Prop)
    (emp : P ∅)
    (split : ∀ {A B S φ}, P A → P B → Clear φ →
      S ∩ support φ ⊆ A → S ∩ support (1-φ) ⊆ B → P S)
    (near : ∀ x ∈ K, ∃ r>0, P (cyl (Metric.ball x r))) :
    P (cyl K) := by
  have hm {A B} (le : B ⊆ A) (h : P A) : P B :=
    split (φ := 1) h h ⟨.const _, contDiff_const⟩
      (inter_subset_left.trans le) (inter_subset_left.trans le)
  have : ∀ x ∈ K, ∃ φ : Mask, Clear φ ∧ P (support φ) ∧ ∀ᶠ y in 𝓝 x, φ y = 1 := by
    intro x hx
    obtain ⟨r, hr, h⟩ := near x hx
    obtain ⟨φ, hp, hd, _, he, hz⟩ := PDE.exists_contDiff_cutoff_at
      (PDE.isPeriodicSet_copies _) (cyl_open Metric.isOpen_ball)
      (PDE.subset_copies _ (Metric.mem_ball_self (x := x) hr))
    exact ⟨φ, ⟨hp, hd⟩, hm (fun y hn => by
      by_contra ny
      exact hn ((hz.filter_mono (nhds_le_nhdsSet ny)).self_of_nhds)) h, he⟩
  choose! φ hd hp he using this
  let U (x) := {y | φ x y = 1}
  have hi (t : Finset V₀) (ht : ∀ x ∈ t, x ∈ K) : P (⋃ x ∈ t, U x) := by
    classical
    induction t using Finset.induction with
    | empty => simpa using emp
    | @insert x t _ ih =>
      rw [Finset.set_biUnion_insert]
      have hx := ht x (Finset.mem_insert_self ..)
      apply split (hp x hx) (ih (fun _ h => ht _ (Finset.mem_insert_of_mem h)))
        (hd x hx) inter_subset_right
      exact fun y h => h.1.resolve_left fun he => h.2 (sub_eq_zero.mpr he.symm)
  obtain ⟨t, ht, h⟩ := hc.elim_nhds_subcover U he
  refine hm ?_ (hi t ht)
  rintro y ⟨j, hj⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (h hj)
  exact mem_iUnion₂.mpr ⟨x, hx, ((hd x (ht x hx)).1 y j).symm.trans hy⟩

/-! ## Move relation: region of solution, of input, of residual

Localizable in the input; uniform in the lower-order term. -/

structure Demand where
  r : Range
  B : ℝ

/-- `Improves` with jet replaced by its linear extension. -/
def Boost (P : Source →ₗ[ℝ] Pair) (Q : Source →ₗ[ℝ] Source) : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ f, Mem k f →
    Mem (k+1) (readJet (P f)) ∧ ∀ s, Mem s (Q f)

def Moves (d : Demand) (D A B : Set V₀) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T, TorBall (sob d.r.k) T d.B →
    ∃ (P : Source →ₗ[ℝ] Pair) (Q : Source →ₗ[ℝ] Source),
      (∀ s ∈ d.r.orders, Estimate s d.r.top C P Q) ∧
      (ContDiff ℝ ∞ T → Boost P Q) ∧
      ∀ f, Regular f → support f ⊆ A →
        fullOp T (P f) + Q f = f ∧
        IsSymm (P f) ∧ support (P f) ⊆ D ∧ support (Q f) ⊆ B

namespace Moves

variable {d : Demand} {D A B : Set V₀}

theorem mono {D' A' B'} (h : Moves d D A B) (hd : D ⊆ D') (ha : A' ⊆ A) (hb : B ⊆ B') :
    Moves d D' A' B' := by
  obtain ⟨_, c, h⟩ := h
  refine ⟨_, c, fun _ ht => ?_⟩
  obtain ⟨_, _, e, boost, h⟩ := h _ ht
  refine ⟨_, _, e, boost, fun _ hf hs => ?_⟩
  obtain ⟨a, b, h, k⟩ := h _ hf (hs.trans ha)
  exact ⟨a, b, h.trans hd, k.trans hb⟩

theorem trans {B'} (h : Moves d D A B) (h' : Moves d D B B') :
    Moves d D A B' := by
  obtain ⟨c₁, hc₁, h⟩ := h
  obtain ⟨c₂, hc₂, h'⟩ := h'
  refine ⟨c₁+c₂*c₁, by positivity, fun T ht => ?_⟩
  obtain ⟨P, Q, e, boost, h⟩ := h T ht
  obtain ⟨P', Q', e', boost', h'⟩ := h' T ht
  have reg {f} (hf : Regular f) : Regular (Q f) := by
    obtain ⟨a, ha⟩ := hf
    exact ⟨_, (e _ d.r.six _ _ ⟨_, ha⟩ ha).2.2.wmono (sob_mono (Range.le_top d.r.six))⟩
  refine ⟨P + P'.comp Q, Q'.comp Q, ?_, ?_, fun f hf hs => ?_⟩
  · intro s hmem f a hf ha
    obtain ⟨a₁, b₁, r₁⟩ := e _ hmem _ _ hf ha
    obtain ⟨a₂, b₂, r₂⟩ := e' _ hmem _ _ (reg hf)
      (r₁.wmono (sob_mono (Range.le_top hmem)))
    rw [add_mul, mul_assoc]
    exact ⟨a₁.add a₂, b₁.add b₂, r₂.mono
      (le_add_of_nonneg_left (mul_nonneg hc₁.le ha.nonneg))⟩
  · intro hcd k hk f hf
    obtain ⟨a, b⟩ := boost hcd k hk f hf
    obtain ⟨a', b'⟩ := boost' hcd k hk _ (b k)
    rw [LinearMap.add_apply, map_add]
    exact ⟨a.add a', b'⟩
  · obtain ⟨a, b, c, s⟩ := h f hf hs
    obtain ⟨a', b', c', s'⟩ := h' _ (reg hf) s
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, add_assoc]
    exact ⟨by rwa [a'], b.add b', (support_add ..).trans (union_subset c c'), s'⟩

theorem empty : Moves d D ∅ B := by
  refine ⟨1, zero_lt_one, fun _ _ => ⟨0, 0, ?_, ?_, fun f _ hs => ?_⟩⟩
  · intro s _ f a _ ha
    rw [one_mul]
    exact ⟨TorBall.zero_of_nonneg ha.nonneg, TorBall.zero_of_nonneg ha.nonneg,
      TorBall.zero_of_nonneg ha.nonneg⟩
  · intro _ _ _ _ _
    rw [LinearMap.zero_apply, map_zero]
    exact ⟨(torGauge_valid _).zero_mem, fun _ => (torGauge_valid _).zero_mem⟩
  · have : f = 0 := support_eq_empty_iff.mp (subset_empty_iff.mp hs)
    simp [this, IsSymm.zero]

theorem split [TorBoxAPI] {A' S φ}
    (h : Moves d D A B) (h' : Moves d D A' B)
    (hc : Clear φ)
    (s₁ : S ∩ support φ ⊆ A) (s₂ : S ∩ support (1-φ) ⊆ A') :
    Moves d D S B := by
  obtain ⟨c₁, hc₁, h⟩ := h
  obtain ⟨c₂, hc₂, h'⟩ := h'
  obtain ⟨d₁, b₁⟩ := hc.fee d.r Load
  obtain ⟨d₂, b₂⟩ := hc.comp.fee d.r Load
  refine ⟨_, add_pos (mul_pos hc₁ b₁.pos) (mul_pos hc₂ b₂.pos), fun T ht => ?_⟩
  obtain ⟨P, Q, e, boost, h⟩ := h T ht
  obtain ⟨P', Q', e', boost', h'⟩ := h' T ht
  refine ⟨P.comp (mult φ) + P'.comp (mult (1-φ)),
    Q.comp (mult φ) + Q'.comp (mult (1-φ)), ?_, ?_, fun f hf hs => ?_⟩
  · intro s hmem f a hf ha
    obtain ⟨p, q, r⟩ := e _ hmem _ _ (b₁.reg hf) (b₁.bound hmem ha)
    obtain ⟨p', q', r'⟩ := e' _ hmem _ _ (b₂.reg hf) (b₂.bound hmem ha)
    rw [add_mul, mul_assoc, mul_assoc]
    exact ⟨p.add p', q.add q', r.add r'⟩
  · intro hcd k hk f hf
    obtain ⟨a, b⟩ := boost hcd k hk _ (hc.mem hf)
    obtain ⟨a', b'⟩ := boost' hcd k hk _ (hc.comp.mem hf)
    rw [LinearMap.add_apply, map_add]
    exact ⟨a.add a', fun s => (b s).add (b' s)⟩
  · obtain ⟨a, b, c, e⟩ := h _ (b₁.reg hf)
      ((supp_mult ..).trans ((inter_subset_inter_left _ hs).trans s₁))
    obtain ⟨a', b', c', e'⟩ := h' _ (b₂.reg hf)
      ((supp_mult ..).trans ((inter_subset_inter_left _ hs).trans s₂))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    exact ⟨by rw [add_add_add_comm, a, a', mult_add], b.add b',
      (support_add ..).trans (union_subset c c'),
      (support_add ..).trans (union_subset e e')⟩

end Moves

/-! ## Reduction to an advance within cone families -/

open Metric

def slice (z : V₀) (r : ℝ) := closedBall z r

def core (S : Set V₀) (a : ℝ) := {x : V₀ | slice x a ⊆ S}

theorem core_subset {S} {a} (ha : 0 ≤ a) : core S a ⊆ S :=
  fun _ h => h (mem_closedBall_self ha)

theorem core_anti {S} {a b} (h : a ≤ b) : core S b ⊆ core S a :=
  fun _ hx => (closedBall_subset_closedBall h).trans hx

theorem core_closed {S} (hc : IsClosed S) (a) : IsClosed (core S a) := by
  have : core S a = ⋂ v : V₀, ⋂ (_ : ‖v‖ ≤ a), (· + v) ⁻¹' S := by
    ext x; simp only [mem_iInter, mem_preimage]
    exact ⟨fun h v hv => h (by simpa [slice, dist_eq_norm]), fun h y hy => by
      simpa using h (y-x) (by simpa [slice, dist_eq_norm] using hy)⟩
  rw [this]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => hc.preimage (by fun_prop)

structure Geometry (F : Set (Set V₀)) : Prop where
  closed : ∀ S ∈ F, IsClosed S
  small : ∀ S ∈ F, ∀ x ∈ S, ‖x‖ ≤ 1/3
  cones (z : V₀) : ∃ v : V₀, ∃ r > (0 : ℝ),
    ∀ S ∈ F, ∀ y ∈ S, dist y z < r →
      ∀ w ∈ ball v r, ∀ t ∈ Icc (0:ℝ) 1, y + t • w ∈ S

def Advance (d : Demand) : Prop :=
  ∀ F, Geometry F → ∃ δ > 0,
    ∀ S ∈ F, Moves d (cyl S) (cyl S) (cyl (core S δ))

private theorem ball_family {K : Set V₀} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ K, ∀ y ∈ slice x r, ‖y‖ ≤ 1/3)
    (p : V₀) : Geometry ((slice · r) '' (K ∩ ball p (r/3))) where
  closed := by rintro _ ⟨_, _, rfl⟩; exact isClosed_closedBall
  small := by rintro _ ⟨x, hx, rfl⟩; exact h x hx.1
  cones z := by
    refine ⟨p-z, r/3, by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ y hy dy w hw t ht
    have h₁ : dist p x < r/3 := by rw [dist_comm]; exact hx.2
    have h₂ : dist w (p-z) < r/3 := hw
    have hz : y+w ∈ slice x r := by
      have he : dist (y+w) p = dist (y+w) (z+(p-z)) := by rw [add_sub_cancel]
      rw [slice, mem_closedBall]
      exact (dist_triangle _ p _).trans (by
        rw [he]
        linarith only [dist_add_add_le y w z (p-z), dy, h₁, h₂])
    have := (convex_closedBall x r) hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rwa [sub_smul, smul_add, one_smul, ← add_assoc, sub_add_cancel] at this

/-- On a connected core, success for balls propagates by clopen. -/
private theorem chain {K D U : Set V₀} (hc : IsPreconnected K)
    {d : Demand} (ha : Advance d)
    (hsmall : ∀ x ∈ D, ‖x‖ ≤ 1/3)
    {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ K, slice x r ⊆ D)
    (seed : ∃ x ∈ K, cyl (slice x r) ⊆ U) :
    ∀ x ∈ K, Moves d (cyl D) (cyl (slice x r)) U := by
  have near (x : K) : ∀ᶠ y : K in 𝓝 x,
      Moves d (cyl D) (cyl (slice x r)) (cyl (slice y r)) ∧
      Moves d (cyl D) (cyl (slice y r)) (cyl (slice x r)) := by
    obtain ⟨δ, hδ, h⟩ := ha _ (ball_family hr
      (fun x hx y hy => hsmall y (hin x hx hy)) x)
    have step (p q : K) (hp : p.1 ∈ ball x.1 (r/3)) (hpq : dist p q ≤ δ) :
        Moves d (cyl D) (cyl (slice p r)) (cyl (slice q r)) := by
      apply (h _ ⟨p, ⟨p.2, hp⟩, rfl⟩).mono (cyl_mono (hin p p.2)) le_rfl
      exact cyl_mono fun z hz => by
        have hw : (z-q.1)+p.1 ∈ slice p.1 r :=
          hz (by rw [slice, mem_closedBall, dist_eq_norm,
            show z-q.1+p.1-z=p.1-q.1 by abel, ← dist_eq_norm]; exact hpq)
        simpa [slice, dist_eq_norm] using hw
    filter_upwards [ball_mem_nhds x (show 0 < r/3 by positivity),
      closedBall_mem_nhds x hδ] with y hy hy'
    exact ⟨step _ _ (mem_ball_self (by positivity)) (by rw [dist_comm]; exact hy'), step _ _ hy hy'⟩
  let : PreconnectedSpace K := Subtype.preconnectedSpace hc
  let Z : Set K := {x | Moves d (cyl D) (cyl (slice x r)) U}
  have hz : IsClopen Z := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (near x).mono fun _ hy h => hx (hy.1.trans h)
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (near x).mono fun _ hy => hy.2.trans hx
  obtain ⟨x, hx, h⟩ := seed
  have he := hz.eq_univ ⟨⟨x, hx⟩, ((near ⟨x, hx⟩).self_of_nhds.1).mono le_rfl le_rfl h⟩
  exact fun x hx => show (⟨x, hx⟩ : K) ∈ Z by rw [he]; trivial

private def band (a b : ℝ) := (rad : V₀ → ℝ) ⁻¹' Icc a b

private theorem compact_band (a b) : IsCompact (band a b) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)

private theorem connected_band {a b} (ha : 0 < a) : IsPreconnected (band a b) := by
  let f (p : ℝ × V₀) := p.1 • dir p.2
  have hr : 1 < Module.rank ℝ V₀ := by
    rw [← Module.finrank_eq_rank]
    norm_num [V₀, V, Module.finrank_pi]
  have he : band a b = f '' (Icc a b ×ˢ {0}ᶜ) := by
    ext x
    constructor
    · intro hx
      have hr := ha.trans_le hx.1
      exact ⟨(rad x, x), ⟨hx, rad_pos_iff.mp hr⟩,
        smul_inv_smul₀ hr.ne' _⟩
    · rintro ⟨⟨r, y⟩, ⟨h, hy⟩, rfl⟩
      change rad (r • dir y) ∈ Icc a b
      rwa [rad_smul, rad_dir hy, mul_one, abs_of_pos (ha.trans_le h.1)]
  rw [he]
  exact (isPreconnected_Icc.prod
    (isConnected_compl_singleton_of_one_lt_rank hr _).isPreconnected).image f
    (fun _ hx => (continuous_fst.continuousAt.smul
      ((contDiffAt_dir (k := 0) hx.2).continuousAt.comp
        continuous_snd.continuousAt)).continuousWithinAt)

-- For shell cone condition, at z choose velocity v such that z+v
-- lies on the middle sphere along z. For y near z, velocities w
-- near v stay close to the analogous choice at y. Thus the segment
-- with that ideal choice (radial) and its perturbation stay inside.

private theorem band_geometry {a b} (ha : 0 < a) (hab : a < b) (hb : b < 1/4) :
    Geometry {band a b} where
  closed := by rintro _ rfl; exact (compact_band ..).isClosed
  small := by rintro _ rfl x h; exact ((norm_le_rad x).trans h.2).trans (by linarith only [hb])
  cones z := by
    by_cases hz : z ∈ band a b
    · let c := (a+b)/2
      let f (x : V₀) := c • dir x - x
      have hf := (contDiffAt_dir (k := 0) (rad_pos_iff.mp (ha.trans_le hz.1))).continuousAt
      have hm : rad (f z - f z) < (b-a)/2 := by simp; linarith only [hab]
      have hc : ContinuousAt f z := (hf.const_smul c).sub continuousAt_id
      have hc' : ContinuousAt (fun p => rad (p.2-f p.1)) (z, f z) :=
        continuous_rad.continuousAt.comp (continuous_snd.continuousAt.sub
          (ContinuousAt.comp (x := (z, f z)) (g := f) hc continuous_fst.continuousAt))
      obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hc'.eventually (gt_mem_nhds hm))
      refine ⟨f z, _, hr, ?_⟩
      rintro _ rfl y ⟨hy, hy'⟩ dy w hw t ⟨ht, ht'⟩
      have hn : rad (w-f y) < (b-a)/2 := h (show (y, w) ∈ ball (z, f z) r from
        max_lt dy hw)
      have he : y + t • f y = ((1-t) * rad y + t*c) • dir y := by
        rw [add_smul, mul_smul, show rad y • dir y = y from
          smul_inv_smul₀ (ha.trans_le hy).ne' _, mul_smul]
        rw [sub_smul, one_smul]; unfold f; rw [smul_sub]; abel
      have hp := abs_le.mp (abs_rad_sub_rad_le (y+t • w) (y+t • f y))
      rw [add_sub_add_left_eq_sub, ← smul_sub, rad_smul, abs_of_nonneg ht,
        he, rad_smul, rad_dir (rad_pos_iff.mp (ha.trans_le hy)),
        mul_one, abs_of_nonneg] at hp
      · have h₁ := mul_le_mul_of_nonneg_left hn.le ht
        unfold c at hp
        constructor
        · linarith only [hp.1, h₁, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht')]
        · linarith only [hp.2, h₁, mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr ht')]
      · exact add_nonneg (mul_nonneg (by linarith only [ht']) (rad_nonneg _))
          (mul_nonneg ht (by dsimp [c];linarith only [ha, hab]))
    · obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ((compact_band a b).isClosed.isOpen_compl.mem_nhds hz)
      refine ⟨0, r, hr, ?_⟩
      rintro _ rfl y hy dy
      exact False.elim (h dy hy)

private theorem band_strict {a b} (ha : 0<a) {x}
    (hx : band a b ∈ 𝓝 x) : rad x ∈ Ioo a b := by
  have hp := ha.trans_le (mem_of_mem_nhds hx).1
  have he : Icc a b ∈ 𝓝 (rad x) := by
    have h : Tendsto (· • dir x) (𝓝 (rad x)) (𝓝 x) :=
      by simpa only [show rad x • dir x = x from smul_inv_smul₀ hp.ne' _] using
        (show Tendsto (fun x => x) (𝓝 (rad x)) _ from tendsto_id).smul (tendsto_const_nhds (x := dir x))
    filter_upwards [h hx, lt_mem_nhds hp] with t ht hp'
    simpa [band, rad_smul, rad_dir (rad_pos_iff.mp hp), abs_of_pos hp'] using ht
  simpa using mem_interior_iff_mem_nhds.mpr he

private theorem shell_good {D} (h : Shell D) :
    ∃ S, D = cyl S ∧ Geometry {S} ∧ IsCompact S ∧
      ∀ {x y}, S ∈ 𝓝 x → S ∈ 𝓝 y →
        ∃ K, x ∈ K ∧ y ∈ K ∧ IsPreconnected K ∧ IsCompact K ∧ K ⊆ interior S := by
  rcases h with ⟨a, b, ha, hab, hb, rfl⟩ | ⟨p, r, hr, hb, rfl⟩
  · refine ⟨_, rfl, band_geometry ha hab hb, compact_band .., fun {x y} hx hy => ?_⟩
    have hxr := band_strict ha hx
    have hyr := band_strict ha hy
    exact ⟨band (min (rad x) (rad y)) (max (rad x) (rad y)),
      ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩,
      connected_band (ha.trans (lt_min hxr.1 hyr.1)), compact_band ..,
      fun _ hz => interior_maximal (s := band a b) (t := rad ⁻¹' Ioo a b)
        (fun _ h => ⟨h.1.le, h.2.le⟩)
        (isOpen_Ioo.preimage continuous_rad)
        ⟨(lt_min hxr.1 hyr.1).trans_le hz.1, hz.2.trans_lt (max_lt hxr.2 hyr.2)⟩⟩
  · refine ⟨_, rfl, ?_, isCompact_closedBall p r, fun {x y} hx hy =>
      ⟨_, left_mem_segment ℝ x y, right_mem_segment .., (convex_segment ..).isPreconnected,
        by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop),
        (convex_closedBall p r).interior.segment_subset
          (mem_interior_iff_mem_nhds.mpr hx) (mem_interior_iff_mem_nhds.mpr hy)⟩⟩
    have he : {p} ∩ ball p (r/3) = ({p} : Set V₀) :=
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_ball_self (by positivity)))
    simpa only [he, image_singleton, slice] using
      ball_family (K := {p}) hr (by rintro _ rfl; exact hb) p

theorem shell_closed {D} (h : Shell D) : IsClosed D := by
  obtain ⟨_, rfl, _, compact, _⟩ := shell_good h
  exact PDE.isClosed_copies compact

theorem Advance.finish [TorBoxAPI] {d} (ha : Advance d)
    {D U} (h : Shell D) (hu : Patch D U) :
    Moves d D D (D ∩ U) := by
  obtain ⟨S, rfl, hg, compact, conn⟩ := shell_good h
  have small {x} (hx : x ∈ S) : ‖x‖ < 1/2 :=
    (hg.small _ rfl _ hx).trans_lt (by norm_num)
  have hp : PDE.IsPeriodicSet (cyl S ∩ U) :=
    (PDE.isPeriodicSet_copies _).inter hu.1
  obtain ⟨y', hy'⟩ := hu.2
  let y := PDE.reduce y'
  have hy₀ : y ∈ S := (PDE.mem_copies_iff (fun _ => small)).mp (interior_subset hy').1
  have hy : cyl S ∩ U ∈ 𝓝 y :=
    mem_interior_iff_mem_nhds.mp (hp.interior.reduce_mem.mpr hy')
  have hyr : S ∈ 𝓝 y := by
    filter_upwards [hy, continuous_norm.continuousAt.eventually (gt_mem_nhds (small hy₀))]
      with z hz hz'
    simpa only [PDE.reduce_eq hz'] using
      (PDE.mem_copies_iff (fun _ => small)).mp hz.1
  obtain ⟨δ, hδ, h⟩ := ha _ hg
  apply (h _ rfl).trans
  apply patching
    (compact.of_isClosed_subset (core_closed (hg.closed _ rfl) δ)
      (core_subset hδ.le))
    (fun A => Moves d (cyl S) A _) Moves.empty
    (fun h h' => Moves.split h h')
  intro x hx
  obtain ⟨K, hxk, hyk, hc, compactK, hk⟩ := conn (x := x)
    (mem_of_superset (closedBall_mem_nhds x hδ) hx) hyr
  obtain ⟨s, hs, hsy⟩ := nhds_basis_closedBall.mem_iff.mp hy
  obtain ⟨r, hr, hrk⟩ := compactK.exists_cthickening_subset_open isOpen_interior hk
  have hk' (z) (hz : z ∈ K) : slice z (min r s) ⊆ S := by
    intro z' hz'
    have hw := hrk (closedBall_subset_cthickening hz r
      (closedBall_subset_closedBall (min_le_left ..) hz'))
    exact interior_subset hw
  refine ⟨_, lt_min hr hs, Moves.mono
    (chain hc ha (hg.small _ rfl) (lt_min hr hs) hk' ⟨y, hyk, ?_⟩ x hxk)
    le_rfl (cyl_mono ball_subset_closedBall) le_rfl⟩
  rintro z ⟨j, hj⟩
  exact (hp z j).mp (hsy (closedBall_subset_closedBall (min_le_right ..) hj))

/-! ## Passage to simultaneous estimates

We need one solver with sharp bounds at all absolute orders.
Overspill yields an unlimited high order at which to apply the
finite-order theorem, so that we also have a sharp coefficient bound
at the (correspondingly unlimited) requisite order. This uses
conditioning: overspill the *conditioned* existence of the bound. -/

private theorem spill {i k : ℕ} (hik : i < k) (p : Hy (ℕ × ℝ → Prop))
    (h : ∀ n : ℕ, ∃ b : Hy ℝ, Std k b ∧ Ev (p (n, b))) :
    ∃ n : Hy ℕ, Near atTop n ∧ Std k n ∧ ∃ b : Hy ℝ, Std k b ∧ Ev (p (n, b)) := by
  obtain ⟨n, hn, hp⟩ := overspill (fun n => n ≤ fresh i ∧
    ∃ b, condition k p (n, b)) (fun n => by
      obtain ⟨b, hb, h⟩ := h n
      have hle : Ev (n ≤ fresh i) :=
        by
          by_contra hn
          exact not_std_fresh ((Std.const n).of_le
            ((ev_not.mpr hn).mono fun h => le_of_not_ge h))
      filter_upwards [hle, (condition_iff (p := p) (x := (n, b)) (k := k) (by ustd [hb])).mpr h]
        with _ ha hb using ⟨ha, _, hb⟩)
  have hsn : Std k n := (std_fresh hik).of_le (hp.mono fun h => h.1)
  have hs : Std k (fun b => condition k p (n, b)) := by
    ustd [std_condition (p := p) (k := k), hsn]
  obtain ⟨b, hb, h⟩ := hs.ev_exists.mp (hp.mono fun h => h.2)
  exact ⟨_, hn, hsn, _, hb, (condition_iff (by ustd [hsn, hb])).mp h⟩

private def request (s : ℝ) (n : ℕ) : Range := by
  classical
  exact ⟨insert 6 (insert s ((Finset.range (n+1)).image Nat.cast)), Finset.mem_insert_self ..⟩

private theorem classic [TorBoxAPI] (advance : ∀ d, Advance d)
    (r : Range) (b : ℝ) {D U} (h : Shell D) (hp : Patch D U) :
    ∃ C, 0 < C ∧ ∀ T, TorBall (sob r.k) T b →
      ∃ P Q, Solves T D U P Q ∧ (ContDiff ℝ ∞ T → Improves P Q) ∧
        ∀ s ∈ r.orders, ∀ t ∈ r.orders, Estimate s t C P Q := by
  obtain ⟨_, hc, h⟩ := (advance ⟨r, b⟩).finish h hp
  refine ⟨_, hc, fun T ht => ?_⟩
  obtain ⟨P, Q, e, boost, h⟩ := h T ht
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · intro f hf hs
    obtain ⟨g, h⟩ := h f hf hs
    obtain ⟨_, ha⟩ := hf
    obtain ⟨hp, hp', _⟩ := e 6 r.six _ _ ⟨_, ha⟩ ha
    rw [fullOp_eq (hp.contDiff (k := 2) (by norm_num))
      ((hp'.contDiff (k := 1) (by norm_num)).differentiable (by decide))] at g
    exact ⟨g, h⟩
  · intro hcd k hk f hf
    have hr : Regular f := hf.lower (by exact_mod_cast hk)
    obtain ⟨_, ha⟩ := hr
    obtain ⟨hp, _⟩ := e 6 r.six _ _ ⟨_, ha⟩ ha
    have hd := (hp.contDiff (k := 1) (by norm_num)).differentiable (by decide)
    have hej : readJet (P f) = Change.jet (P f) :=
      funext fun _ => Prod.ext rfl (funext fun i => congrFun (derivL_eq hd i) _)
    rw [← hej]
    exact boost hcd k hk f hf
  · intro s hs t ht f a hf ha
    obtain ⟨hp, hp', hq⟩ := e s hs f a hf ha
    exact ⟨hp, hp', hq.wmono (sob_mono (Range.le_top ht))⟩

theorem solver_of_advance [TorBoxAPI] (advance : ∀ d, Advance d) :
    SolverAPI where
  closed _ := shell_closed
  solve s T D U hd hu hD hU hT := by
    obtain ⟨n, hn, hs, b, hb, h⟩ := spill (by decide : 1 < 2)
      (fun p => TorBall (sob (request s p.1).k) T p.2) (fun m => by
        obtain ⟨_, h, g⟩ := hT (request s m).k
        obtain ⟨b, hb, _, hle⟩ := Budget.bound_level_iff.mp g
        refine ⟨b, hb, ?_⟩
        filter_upwards [h, hle] with _ h hle
        exact TorBall.mono h ((le_abs_self _).trans (by simpa using hle)))
    let claim (r : Range) (b : ℝ) D U C : Prop := 0 < C ∧ ∀ T, TorBall (sob r.k) T b →
      ∃ P Q, Solves T D U P Q ∧ (ContDiff ℝ ∞ T → Improves P Q) ∧
        ∀ s ∈ r.orders, ∀ t ∈ r.orders, Estimate s t C P Q
    have hc : Std 2 (claim (request s n) b D U) := by ustd [hs, hb, hd, hu]
    obtain ⟨C, hc, hC⟩ := hc.ev_exists.mp (by
      filter_upwards [hD, hU] with _ hd hu using classic advance _ _ hd hu)
    have hx := (hC.and h).mono fun hx => hx.1.2 _ hx.2
    obtain ⟨P, hx⟩ := ev_exists.mp hx
    obtain ⟨Q, hx⟩ := ev_exists.mp hx
    refine ⟨P, Q, C, hx.mono (fun h => h.1), hx.mono (fun h => h.2.1), hc,
      hC.mono (fun h => h.1), fun m => ?_⟩
    have hm : Ev ((m : ℝ) ∈ (request s n).orders) :=
      (near_atTop.mp hn m).mono fun h => by simp [request]; omega
    constructor <;>
      filter_upwards [hm, hx] with _ hm hx <;>
      exact hx.2.2 _ (by first | exact hm | simp [request]) _ hm

/-! ## Absorbing a small lower-order error

Neumann iteration. Convergence at one order transports bounds at all
orders; encoding the solution as a globally linear formula avoids
having to discuss subspaces of regular sources.
-/

abbrev Endo := Source →ₗ[ℝ] Source

def pic (E : Endo) : ℕ → Endo
  | 0 => 0
  | n+1 => LinearMap.id - E.comp (pic E n)

def absorb (E : Endo) : Endo where
  toFun f x := limOp atTop (pic E · f x)
  map_add' f g := by funext x; simp only [map_add, Pi.add_apply]; exact map_add _ _ _
  map_smul' c f := by
    funext x; simp only [map_smul, Pi.smul_apply]
    rw [RingHom.id_apply, ← map_smul]; rfl

theorem absorb_ok (E : Endo) (r : Range)
    (h : ∀ {s}, s ∈ r.orders → ∀ {f a}, Regular f → TorBall (sob s) f a →
      TorBall (sob s) (E f) (1/2 * a))
    {f} (hf : Regular f) :
    Regular (absorb E f) ∧ absorb E f + E (absorb E f) = f ∧
    (∀ {s}, s ∈ r.orders → ∀ {a}, TorBall (sob s) f a →
      TorBall (sob s) (absorb E f) (2*a)) ∧
    (∀ S, (∀ {g}, Regular g → support g ⊆ S → support (E g) ⊆ S) →
      support f ⊆ S → support (absorb E f) ⊆ S) := by
  obtain ⟨a, ha⟩ := hf
  have rate {g b} (hb : TorBall (sob 6) g b) := h r.six ⟨_, hb⟩ hb
  have hw : Fits (sob (n := 3) 6)⁻¹ 1 := fits_one_sob (by norm_num)
  change TorBall _ f a at ha
  have id (x y) : (f - E x) - (f - E y) = - E (x - y) := by rw [map_sub]; abel
  obtain ⟨g, hg, eq⟩ := (torGauge_valid _).contraction (torGauge_complete hw)
    (g := fun x => f - E x) (c := 1/2) (R := 2*a) (by norm_num) (by norm_num)
    (by rw [map_zero, sub_zero, ← mul_assoc, show (1-1/2:ℝ)*2=1 by norm_num, one_mul]; exact ha)
    (fun _ _ _ _ _ hd => by rw [id]; exact (rate hd).neg)
  have eq := sub_eq_zero.mp (TorBall.eq_zero eq)
  have step (n) : pic E (n+1) f = f - E (pic E n f) := rfl
  have distance (n) : TorBall (sob 6) (pic E n f - g) ((1/2)^n * (2*a)) := by
    induction n with
    | zero => rw [pic, LinearMap.zero_apply, zero_sub, pow_zero, one_mul]; exact TorBall.neg hg
    | succ n ih =>
      rw [step, eq, id, pow_succ', mul_assoc]
      exact (rate ih).neg
  have ht : TendstoUniformly (pic E · f) g atTop := by
    apply tor_uniform_of_gauge hw
    intro ε hε
    have hm : Tendsto (fun n : ℕ => (1/2)^n * (2*a)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
        (by norm_num) (by norm_num)).mul_const (2*a)
    exact (hm.eventually (gt_mem_nhds hε)).mono fun n hn => (distance n).mono hn.le
  have he : absorb E f = g := funext fun x => limOp_eq _ (ht.tendsto_at x)
  rw [he]
  have hreg (n) : Regular (pic E n f) := by
    have := (distance n).add hg
    rw [sub_add_cancel] at this
    exact ⟨_, this⟩
  refine ⟨⟨_, hg⟩, eq_sub_iff_add_eq.mp eq, ?_, ?_⟩
  · intro s hs b hb
    refine TorBall.of_uniform ht (.of_forall fun n => ?_)
    induction n with
    | zero => exact .zero_of_nonneg (mul_nonneg (by norm_num) hb.nonneg)
    | succ n ih => exact (hb.sub (h hs (hreg n) ih)).mono (by linarith only)
  · intro S hs hf x hx
    by_contra hn
    apply hx
    exact tendsto_nhds_unique (ht.tendsto_at x)
      (tendsto_const_nhds.congr (fun n => Eq.symm (notMem_support.mp (by
        have : support (pic E n f) ⊆ S := by
          induction n with
          | zero => simp [pic]
          | succ n ih =>
            exact (support_sub ..).trans (union_subset hf (hs (hreg _) ih))
        exact fun hm => hn (this hm)))))

theorem derivL_off {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Field E} {x : V₀} (h : f =ᶠ[𝓝 x] 0) (i) :
    derivL i f x = 0 := by
  have hd : DifferentiableAt ℝ f x := differentiableAt_const 0 |>.congr_of_eventuallyEq h
  have : derivL i f x = pd i f x :=
    limOp_eq _ (hd.hasFDerivAt.lim (Pi.single i 1) (c := id) tendsto_norm_atTop_atTop)
  rw [this, (h.pd i).eq_of_nhds]
  simp [pd]

theorem low_support {D} (hc : IsClosed D) {z : Pair} (h : support z ⊆ D) (T) :
    support (lowOp T z) ⊆ D := by
  intro x hx
  by_contra hn
  have he : z =ᶠ[𝓝 x] 0 := mem_of_superset (hc.isOpen_compl.mem_nhds hn) fun _ hy =>
    notMem_support.mp fun hm => hy (h hm)
  have he' : fst z =ᶠ[𝓝 x] 0 := he.mono fun _ hy => congrArg Prod.fst hy
  have : readJet z x = 0 := Prod.ext he.eq_of_nhds (funext (derivL_off he'))
  exact hx ((congrArg (T x) this).trans (map_zero _))

theorem Geometry.compact {F} (hg : Geometry F) {S} (hs : S ∈ F) : IsCompact S :=
  (isCompact_closedBall (0 : V₀) (1/3)).of_isClosed_subset (hg.closed S hs) fun x hx =>
    mem_closedBall_zero_iff.mpr (hg.small _ hs x hx)

/-- Principal-part advance with tiny jets in each Sobolev order. -/
def Seed (r : Range) (F : Set (Set V₀)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∃ (P : Source →ₗ[ℝ] Pair) (Q : Endo),
    (∀ s ∈ r.orders, Estimate s r.top C P Q) ∧
    Boost P Q ∧
    (∀ s ∈ r.orders, ∀ f a, Regular f → TorBall (sob s) f a →
      TorBall (sob s) (readJet (P f)) (ε * a)) ∧
    ∀ S ∈ F, ∀ f, Regular f → support f ⊆ cyl S →
      (fun x => (divergence₁ (divergence (fst (P f))) x, divergence (snd (P f)) x)) + Q f = f ∧
      IsSymm (P f) ∧ support (P f) ⊆ cyl S ∧ support (Q f) ⊆ cyl (core S δ)

theorem need_seed [TorBoxAPI] (h : ∀ r F, Geometry F → Seed r F) (d) : Advance d := by
  intro F hg
  obtain ⟨K, hK, bnd⟩ := product_bound d.r d.B
    (ContinuousLinearMap.id ℝ (Change.Jet →L[ℝ] Load))
  obtain ⟨δ, hδ, C, hC, P, Q, est, boost, tiny, sol⟩ := h d.r F hg ((1/2)/K) (by positivity)
  refine ⟨δ, hδ, fun S hs => ⟨C*2, by positivity, fun T ht => ?_⟩⟩
  let E := (lowOp T).comp P
  have small {s} (hs : s ∈ d.r.orders) {f a} (hf : Regular f)
      (ha : TorBall (sob s) f a) : TorBall (sob s) (E f) (1/2 * a) :=
    (bnd _ hs ht (tiny _ hs _ _ hf ha)).mono (by rw [← mul_assoc, mul_div_cancel₀ _ hK.ne'])
  refine ⟨P.comp (absorb E), Q.comp (absorb E), ?_, ?_, fun f hf hsf => ?_⟩
  · intro s hs f a hf ha
    obtain ⟨hr, _, hb, _⟩ := absorb_ok E d.r small hf
    rw [mul_assoc]
    exact est _ hs _ _ hr (hb hs ha)
  · -- Gain for smooth T. Bootstrap against the exact Neumann equation.
    intro hcd k hk f hf
    obtain ⟨hr, he, _⟩ := absorb_ok E d.r small (hf.lower (by exact_mod_cast hk))
    suffices ∀ j : ℕ, 6 ≤ j → j ≤ k → Mem j (absorb E f) from
      boost k hk _ (this k hk le_rfl)
    intro j hj hjk
    induction j, hj using Nat.le_induction with
    | base => simpa using hr
    | succ j hj ih =>
      obtain ⟨hg, _⟩ := boost j hj _ (ih (Nat.le_of_succ_le hjk))
      have hErr : Mem (j+1) (E (absorb E f)) :=
        hg.mul_smooth (tor_mem_smooth ht.per hcd) (ContinuousLinearMap.id ..)
      rw [eq_sub_iff_add_eq.mpr he, Nat.cast_succ]
      exact (torGauge_valid _).sub_mem (hf.lower (by exact_mod_cast hjk)) hErr
  · obtain ⟨hr, he, _, hsupp⟩ := absorb_ok E d.r small hf
    obtain ⟨he', rest⟩ := sol S hs _ hr (hsupp _
      (fun hr hs' => low_support (PDE.isClosed_copies (hg.compact hs))
        (sol S hs _ hr hs').2.2.1 T) hsf)
    refine ⟨?_, rest⟩
    rw [fullOp_apply, add_right_comm, LinearMap.comp_apply, LinearMap.comp_apply, he']
    exact he

/-! ## Reduction to a divergence primitive

A pipe takes a vector source `f` and expresses it as
`div (p f) + b f`. Here `p` returns symmetric matrices, preserves
support in members of the family, gains one derivative and can be
chosen small (at the cost of that gain). The operator `b` advances
support and is smoothing.

To build a seed, the vector part is then clear; for the scalar part we
have a double divergence. Write a scalar source `f` as
`div w + b₀`, with `w` the first row of `p(f,0,0)`, `b₀` the first
component of `b(f,0,0)`. Use a second pipe on `w` and on the vector
part. For the tiny jets, choose the second pipe small depending on
the gain estimate of the first.
-/

structure Pipe where
  p : Field V₀ →ₗ[ℝ] Field Sq
  b : Field V₀ →ₗ[ℝ] Field V₀
  cost : ℝ
  depth : ℝ

structure Good (r : Range) (F : Set (Set V₀)) (A : Set V₀) (ε : ℝ) (m : Pipe) : Prop where
  pos : 0 < m.cost
  depth : 0 < m.depth
  bound {s} : s ∈ r.orders → ∀ {f a}, TorBall (sob s) f a →
    TorBall (sob (s+1)) (m.p f) (m.cost * a) ∧
    TorBall (sob s) (m.p f) (ε * a) ∧
    TorBall (sob (r.top+1)) (m.b f) (m.cost * a)
  gain {s f} : Mem s f → Mem (s+1) (m.p f) ∧ ∀ t, Mem t (m.b f)
  sol {S} : S ∈ F → ∀ {f}, Regular f → support f ⊆ cyl S ∩ A →
    divergence (m.p f) + m.b f = f ∧ (∀ x, (m.p f x).IsSymm) ∧
      support (m.p f) ⊆ cyl S ∧ support (m.b f) ⊆ cyl (core S m.depth)

def Ready (r : Range) (F : Set (Set V₀)) (A : Set V₀) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m, Good r F A ε m

def Range.widen (r : Range) : Range :=
  ⟨r.orders ∪ r.orders.image (·+1), Finset.mem_union_left _ r.six⟩

theorem Range.mem_widen {r : Range} {s} (h : s ∈ r.orders) :
    s ∈ r.widen.orders ∧ s+1 ∈ r.widen.orders :=
  ⟨Finset.mem_union_left _ h, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩

theorem Range.top_le (r : Range) : r.top ≤ r.widen.top :=
  Range.le_top (Range.mem_widen (Finset.max'_mem _ _)).1

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev H (s) (f : Field E) (a) := TorBall (sob s) f a

theorem reg_cd [FiniteDimensional ℝ E] {f : Field E} (hf : Regular f) :
    ContDiff ℝ 1 f :=
  let ⟨_, ha⟩ := hf
  TorBall.contDiff (k := 1) ha (by norm_num)

theorem image {s} {f : Field E} {a} (hf : H s f a) (P : E →L[ℝ] F)
    (h : ∀ x, ‖P x‖ ≤ ‖x‖) : H s (fun x => P (f x)) a :=
  hf.contract (P.opNorm_le_bound zero_le_one (by simpa))

theorem combine {s} {f : Field E} {g : Field F} {a b}
    (hf : H s f a) (hg : H s g b) :
    H s (fun x => (f x, g x)) (a+b) := by
  convert (image hf (ContinuousLinearMap.inl _ _ F) (by simp)).add
    (image hg (ContinuousLinearMap.inr _ E _) (by simp)) using 1
  ext <;> simp

theorem pack {s} {f : Fin 3 → Field E} {a} (h : ∀ i, H s (f i) a) :
    H s (fun x i => f i x) (3*a) := by
  have := TorBall.sum (t := Finset.univ) (fun i _ =>
    image (h i) (ContinuousLinearMap.single _ (fun _ => E) i) (by simp [Pi.norm_single]))
  convert this using 1
  · ext; simp [Pi.single_apply]
  · simp

end

def vec : Source →ₗ[ℝ] Field V₀ where
  toFun f x := Pi.single 0 (f x).1
  map_add' _ _ := by ext x i; simp [Pi.single_apply]; split <;> simp
  map_smul' _ _ := by ext x i; simp [Pi.single_apply]

def rest : Source →ₗ[ℝ] Field V₀ where
  toFun f x := (f x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row : Field Sq →ₗ[ℝ] Field V₀ where
  toFun f x := f x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowC : Sq →L[ℝ] V₀ := LinearMap.toContinuousLinearMap {
  toFun := (· 0)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

theorem vec_H {s} {f : Source} {a} (hf : H s f a) : H s (vec f) a :=
  image (image hf (ContinuousLinearMap.fst ..) (fun _ => le_max_left ..))
    (ContinuousLinearMap.single _ (fun _ : Fin 3 => ℝ) 0) (by simp [Pi.norm_single])

theorem rest_H {s} {f : Source} {a} (hf : H s f a) : H s (rest f) a :=
  image hf (ContinuousLinearMap.snd ..) (fun _ => le_max_right ..)

theorem row_H {s f a} (hf : H s f a) : H s (row f) a :=
  image hf rowC fun m => norm_le_pi_norm (fun i j => m i j) 0

theorem row_div {f} (hd : Differentiable ℝ f) (x) :
    divergence₁ (row f) x = divergence f x 0 := by
  rw [divergence_eq hd]
  change ∑ j, derivL j (row f) x j = _
  exact Finset.sum_congr rfl fun j _ => congrArg (· j)
    ((congrFun (derivL_eq (rowC.differentiable.comp hd) j) x).trans (pd_clm_comp rowC (hd x)))

theorem deriv_H {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} {f : Field E} {a} (hf : H (s+1) f a) (hd : ContDiff ℝ 1 f) (i) :
    H s (derivL i f) a := by
  rw [derivL_eq (hd.differentiable (by decide))]
  simpa using hf.pd_lower hd i

theorem div_H {s f a} (hf : H (s+1) f a) (hd : ContDiff ℝ 1 f) :
    H s (divergence₁ f) (3*a) := by
  convert TorBall.sum (t := Finset.univ) (fun i _ => (deriv_H hf hd i).apply i) using 1
  · funext x; rw [Finset.sum_apply]; rfl
  · simp

theorem jet_H {s z a b} (hf : H (s+1) (fst z) a) (hg : H s (snd z) b)
    (hd : ContDiff ℝ 1 (fst z)) :
    H s (readJet z) (a + b + 3*a) :=
  combine (combine (hf.wmono (sob_mono (by linarith only))) hg)
    (pack (deriv_H hf hd))

def trunk (m : Pipe) := row.comp (m.p.comp vec)

def build (m n : Pipe) : Source →ₗ[ℝ] Pair where
  toFun f x := (n.p (trunk m f) x, n.p (rest f) x)
  map_add' _ _ := by funext x; simp only [map_add]; rfl
  map_smul' _ _ := by funext x; simp only [map_smul]; rfl

def balance (m n : Pipe) : Endo where
  toFun f x := (m.b (vec f) x 0 + divergence₁ (n.b (trunk m f)) x, n.b (rest f) x)
  map_add' _ _ := by
    funext x; simp only [map_add, Pi.add_apply]; rw [add_add_add_comm]; rfl
  map_smul' _ _ := by
    funext x; simp only [map_smul, Pi.smul_apply]; rw [← smul_add]; rfl

namespace Good

variable {r : Range} {F : Set (Set V₀)} {m n : Pipe} {e η : ℝ}

theorem flow {A} (hm : Good r F A e m) {s} (hs : s ∈ r.orders)
    {f a} (hf : H s f a) :
    H (s+1) (trunk m f) (m.cost * a) :=
  row_H (hm.bound hs (vec_H hf)).1

theorem reg {A} (hm : Good r F A e m) {f} (hf : Regular f) : Regular (m.p f) :=
  let ⟨_, ha⟩ := hf
  ⟨_, (hm.bound r.six ha).2.1⟩

theorem flow_reg {A} (hm : Good r F A e m) {f} (hf : Regular f) : Regular (trunk m f) :=
  let ⟨_, ha⟩ := hf
  ⟨_, row_H (hm.bound r.six (vec_H ha)).2.1⟩

theorem gains (hm : Good r F univ e m) (hn : Good r.widen F univ η n) :
    ∃ C > 0, ∀ s ∈ r.orders, Estimate s r.top C (build m n) (balance m n) := by
  have hp := hm.pos
  have hq := hn.pos
  refine ⟨m.cost + 3*(n.cost*m.cost) + n.cost, by positivity, ?_⟩
  intro s hs f a _ hf
  obtain ⟨hw, hw'⟩ := Range.mem_widen hs
  obtain ⟨p, _, b⟩ := hn.bound hw' (hm.flow hs hf)
  obtain ⟨p', _, b'⟩ := hn.bound hw (rest_H hf)
  have ha : 0 ≤ m.cost * a := mul_nonneg hp.le hf.nonneg
  rw [add_mul, add_mul, mul_assoc 3, mul_assoc]
  refine ⟨?_, p'.mono (le_add_of_nonneg_left (add_nonneg ha (by positivity))), ?_⟩
  · rw [show s+2=s+1+1 by ring]
    exact p.mono (by linarith only [ha, p.nonneg, p'.nonneg])
  · have hb : H (r.top+1) _ _ := b.wmono (sob_mono (by gcongr; exact r.top_le))
    have hd := hb.contDiff (k := 1) (by norm_num; linarith only [Range.le_top r.six])
    exact combine
      (((hm.bound hs (vec_H hf)).2.2.wmono
        (sob_mono (show r.top ≤ _ by linarith only))).apply 0 |>.add (div_H hb hd))
      (b'.wmono (sob_mono (by linarith only [r.top_le])))

theorem boost (hm : Good r F univ e m) (hn : Good r.widen F univ η n) :
    Boost (build m n) (balance m n) := by
  intro k hk f hf
  have hw : Mem (k+1) (trunk m f) := by
    obtain ⟨_, ha⟩ := hf
    obtain ⟨_, ha⟩ := (hm.gain ⟨_, vec_H ha⟩).1
    exact ⟨_, row_H ha⟩
  obtain ⟨⟨_, h₁⟩, hb⟩ := hn.gain hw
  obtain ⟨_, ha⟩ := hf
  obtain ⟨⟨_, h₂⟩, hr⟩ := hn.gain ⟨_, rest_H ha⟩
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨_, jet_H h₁ h₂ (TorBall.contDiff (k := 1) h₁ (by push_cast; linarith only [hk']))⟩, ?_⟩
  intro t
  obtain ⟨_, ha⟩ := (hm.gain ⟨_, vec_H ha⟩).2 t
  obtain ⟨_, hc⟩ := hr t
  obtain ⟨_, hd⟩ := hb (t+1)
  exact ⟨_, combine ((TorBall.apply ha 0).add (div_H hd (reg_cd (hb 6)))) hc⟩

theorem tiny (hm : Good r F univ e m) (hn : Good r.widen F univ η n)
    {s} (hs : s ∈ r.orders) {f a} (hf : Regular f) (ha : H s f a) :
    H s (readJet (build m n f)) ((η * (4*m.cost+1)) * a) := by
  obtain ⟨hw, hw'⟩ := Range.mem_widen hs
  rw [show η*(4*m.cost+1)*a = η*(m.cost*a) + η*a + 3*(η*(m.cost*a)) by ring]
  exact jet_H (hn.bound hw' (hm.flow hs ha)).2.1 (hn.bound hw (rest_H ha)).2.1
    (reg_cd (hn.reg (hm.flow_reg hf)))

end Good

def On {E : Type} [Zero E] (S : Set V₀) (f : Field E) := support f ⊆ S

theorem On.off {E : Type} [Zero E] {S} {f : Field E}
    (h : On S f) {x} (hn : x ∉ S) : f x = 0 :=
  notMem_support.mp fun hx => hn (h hx)

theorem on_of {E : Type} [Zero E] {S} {f : Field E}
    (h : ∀ x ∉ S, f x = 0) : On S f :=
  fun x hx => by_contra fun hn => hx (h x hn)

theorem balance_on {C} (hc : IsClosed C) {m n : Pipe} {f}
    (h : On C (m.b (vec f))) (hw : On C (n.b (trunk m f)))
    (hr : On C (n.b (rest f))) : On C (balance m n f) := by
  refine on_of fun x hx => Prod.ext ?_ (hr.off hx)
  have he : _ =ᶠ[𝓝 x] (0 : Field V₀) :=
    (hc.isOpen_compl.eventually_mem hx).mono fun _ hy => hw.off hy
  change m.b (vec f) x 0 + ∑ i, derivL i (n.b (trunk m f)) x i = 0
  simp [derivL_off he, h.off hx]

theorem seed_of_ready {F} (hg : Geometry F)
    (h : ∀ r, Ready r F univ) (r) : Seed r F := by
  intro ε hε
  obtain ⟨m, hm⟩ := h r 1 zero_lt_one
  have hp : 0 < 4*m.cost+1 := by have := hm.pos; positivity
  obtain ⟨n, hn⟩ := h r.widen (ε / (4*m.cost+1)) (by positivity)
  obtain ⟨C, hC, est⟩ := hm.gains hn
  refine ⟨_, lt_min hm.depth hn.depth, C, hC, _, _, est, hm.boost hn,
    (fun _ hs _ _ hf ha => by simpa [div_mul_cancel₀ _ hp.ne'] using hm.tiny hn hs hf ha),
    fun S hs f hf hsf => ?_⟩
  have hv : Regular (vec f) := let ⟨_, ha⟩ := hf; ⟨_, vec_H ha⟩
  have hr : Regular (rest f) := let ⟨_, ha⟩ := hf; ⟨_, rest_H ha⟩
  obtain ⟨ev, _, sv, bv⟩ := hm.sol hs hv (by
    rw [inter_univ]
    exact on_of fun x hx => by
      change (Pi.single 0 (f x).1 : V₀) = _
      simp [On.off hsf hx])
  obtain ⟨er, yr, sr, br⟩ := hn.sol hs hr (by
    rw [inter_univ]
    exact on_of fun _ hx => congrArg Prod.snd (On.off hsf hx))
  obtain ⟨ew, yw, sw, bw⟩ := hn.sol hs (hm.flow_reg hf) (by
    rw [inter_univ]
    exact on_of fun _ hx => congrArg rowC (On.off sv hx))
  refine ⟨?_, fun x => ⟨yw x, yr x⟩, on_of (fun _ hx => Prod.ext (On.off sw hx) (On.off sr hx)), ?_⟩
  · funext x
    refine Prod.ext ?_ (congrFun er x)
    change divergence₁ (divergence (n.p (trunk m f))) x +
      (m.b (vec f) x 0 + divergence₁ (n.b (trunk m f)) x) = (f x).1
    rw [add_comm (m.b _ _ _), ← add_assoc, ← Pi.add_apply, ← map_add, ew]
    change divergence₁ (row (m.p (vec f))) x + _ = _
    rw [row_div ((reg_cd (hm.reg hv)).differentiable (by decide)),
      ← Pi.add_apply, ← Pi.add_apply, ev]
    change (Pi.single 0 (f x).1 : V₀) 0 = _
    simp
  · apply balance_on _
      (bv.trans (cyl_mono (core_anti (min_le_left ..))))
      (bw.trans (cyl_mono (core_anti (min_le_right ..))))
      (br.trans (cyl_mono (core_anti (min_le_right ..))))
    exact PDE.isClosed_copies ((hg.compact hs).of_isClosed_subset
      (core_closed (hg.closed _ hs) _) (core_subset (lt_min hm.depth hn.depth).le))

/-! ## Localization of the pipe -/

namespace Ready

variable {F : Set (Set V₀)} {r : Range}

theorem improve {A A'} (h : Ready r F A)
    (le : ∀ S ∈ F, cyl S ∩ A' ⊆ cyl S ∩ A) : Ready r F A' := by
  intro ε hε
  obtain ⟨m, hm⟩ := h ε hε
  exact ⟨m, hm.pos, hm.depth, hm.bound, hm.gain,
    fun hs _ hf ht => hm.sol hs hf (ht.trans (le _ hs))⟩

theorem empty : Ready r F ∅ := by
  intro ε hε
  refine ⟨⟨0, 0, 1, 1⟩, zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro s _ f a hf
    have han : 0 ≤ 1*a := by simpa using hf.nonneg
    exact ⟨.zero_of_nonneg han, .zero_of_nonneg (mul_nonneg hε.le hf.nonneg), .zero_of_nonneg han⟩
  · intro _ _ _
    exact ⟨(torGauge_valid _).zero_mem, fun _ => (torGauge_valid _).zero_mem⟩
  · intro S _ f _ hs
    simp only [inter_empty, subset_empty_iff, support_eq_empty_iff] at hs
    simp [hs]

private theorem cut {A D S : Set V₀} {φ : Mask} {f : Field V₀}
    (le : D ∩ support φ ⊆ A) (hs : support f ⊆ cyl S ∩ D) :
    support (mult φ f) ⊆ cyl S ∩ A :=
  (supp_mult ..).trans fun _ ⟨hf, h⟩ => ⟨(hs hf).1, le ⟨(hs hf).2, h⟩⟩

theorem split [TorBoxAPI] {A A' D φ} (h : Ready r F A) (h' : Ready r F A')
    (hc : Clear φ) (l : D ∩ support φ ⊆ A) (l' : D ∩ support (1-φ) ⊆ A') :
    Ready r F D := by
  obtain ⟨c, fee⟩ := hc.fee r V₀
  obtain ⟨c', fee'⟩ := hc.comp.fee r V₀
  intro ε hε
  have hp := add_pos fee.pos fee'.pos
  obtain ⟨m, hm⟩ := h _ (div_pos hε hp)
  obtain ⟨m', hm'⟩ := h' _ (div_pos hε hp)
  refine ⟨⟨m.p.comp (mult φ) + m'.p.comp (mult (1-φ)),
    m.b.comp (mult φ) + m'.b.comp (mult (1-φ)),
    m.cost*c + m'.cost*c', min m.depth m'.depth⟩,
    add_pos (mul_pos hm.pos fee.pos) (mul_pos hm'.pos fee'.pos),
    lt_min hm.depth hm'.depth, ?_, ?_, ?_⟩
  · intro s hs f a hf
    obtain ⟨q, w, e⟩ := hm.bound hs (fee.bound hs hf)
    obtain ⟨q', w', e'⟩ := hm'.bound hs (fee'.bound hs hf)
    simp only [add_mul, mul_assoc]
    exact ⟨q.add q', (w.add w').mono (by
      rw [← mul_add, ← add_mul, ← mul_assoc, div_mul_cancel₀ _ hp.ne']), e.add e'⟩
  · intro s f hf
    obtain ⟨p, b⟩ := hm.gain (hc.mem hf)
    obtain ⟨p', b'⟩ := hm'.gain (hc.comp.mem hf)
    exact ⟨p.add p', fun t => (b t).add (b' t)⟩
  · intro S hs f hf ht
    obtain ⟨e, y, p, b⟩ := hm.sol hs (fee.reg hf) (cut l ht)
    obtain ⟨e', y', p', b'⟩ := hm'.sol hs (fee'.reg hf) (cut l' ht)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    exact ⟨by rw [add_add_add_comm, e, e', mult_add], fun x => (y x).add (y' x),
      (support_add ..).trans (union_subset p p'),
      (support_add ..).trans (union_subset
        (b.trans (cyl_mono (core_anti (min_le_left ..))))
        (b'.trans (cyl_mono (core_anti (min_le_right ..)))))⟩

end Ready

/-- A patch and velocity ball with propagation. The tube endpoint
at time t>0 lands at depth proportional to t. -/
def View (F : Set (Set V₀)) (A U : Set V₀) (c : ℝ) : Prop :=
  ∀ S ∈ F, ∀ w ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
    x - t • w ∈ cyl S ∩ A → x ∈ cyl (core S (c*t))

theorem local_view {F} (hg : Geometry F) {z} (hz : ‖z‖ ≤ 1/3) :
    ∃ s > 0, ∃ U, IsOpen U ∧ U.Nonempty ∧ ∃ c > 0, View F (cyl (ball z s)) U c := by
  obtain ⟨v, r, hr, h⟩ := hg.cones z
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (hz.trans_lt (show _ < 1/2 by norm_num))))
  refine ⟨_, lt_min hr hs, ball v (r/2), isOpen_ball, ⟨v, mem_ball_self (by positivity)⟩,
    r/2, by positivity, ?_⟩
  rintro S hs w hw t ht x ⟨⟨j, hy⟩, ha⟩
  let y := x - t • w + grid j
  have hpy : y ∈ cyl (ball z (min r s)) := (PDE.isPeriodicSet_copies _ _ j).mpr ha
  have hsmall' := PDE.mem_copies_iff (x := y)
    (fun _ h => hsmall (ball_subset_ball (min_le_right r s) h))
  have dy := hsmall'.mp hpy
  rw [PDE.reduce_eq ((hg.small _ hs y hy).trans_lt (by norm_num))] at dy
  refine ⟨j, fun x' hx' => ?_⟩
  have hn : dist x' (x + grid j) ≤ r/2 * t := hx'
  rcases ht.1.eq_or_lt with e|hp
  · subst t
    rw [mul_zero] at hn
    rw [dist_eq_zero.mp (le_antisymm hn dist_nonneg)]
    simpa [show grid j = PDE.latt j from rfl] using hy
  let w' := w + t⁻¹ • (x' - (x + grid j))
  have hw' : dist w' w ≤ r/2 := by
    rw [dist_eq_norm, show w'-w = _ from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hp).mpr (by rwa [mul_comm])
  have eq : y + t • w' = x' := by
    dsimp [y, w']; rw [smul_add, smul_inv_smul₀ hp.ne']; abel
  rw [← eq]
  refine h S hs y hy (lt_min_iff.mp dy).1 w' ?_ t ht
  change dist w v < r/2 at hw
  exact (dist_triangle w' w v).trans_lt (by linarith only [hw', hw])

theorem View.ready [Tube.API] {F A U c} (hv : View F A U c)
    (ho : IsOpen U) (hne : U.Nonempty) (hc : 0 < c) (r) :
    Ready r F A := by
  intro ε hε
  obtain ⟨K, _, hk, p, b, h⟩ := Tube.API.pipe (by decide) ho hne
  obtain ⟨M, hM, tiny⟩ := finite_bound r.orders (fun s d =>
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ {f a}, H s f a → H s (p t f) (d*t*a))
    (fun le h t ht _ _ hf => (h t ht hf).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le ht.1.le) hf.nonneg))
    (fun s _ => let ⟨_, _, hb⟩ := h.small s; ⟨_, fun t ht _ _ hf => (hb t ht).2 hf⟩)
  let t := min (ε/M) 1
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) zero_lt_one, min_le_right ..⟩
  obtain ⟨C, hC, bnd⟩ := finite_bound r.orders (fun s d =>
      ∀ {f a}, H s f a → H (s+1) (p t f) (d*a) ∧ H (r.top+1) (b t f) (d*a))
    (fun le h _ _ hf =>
      let le := mul_le_mul_of_nonneg_right le hf.nonneg
      ⟨(h hf).1.mono le, (h hf).2.mono le⟩)
    (fun s _ => by
      obtain ⟨c, _, hc⟩ := h.gain s
      obtain ⟨d, _, hd⟩ := h.smoothing s (r.top+1) ht
      refine ⟨max c d, fun hf => ?_⟩
      exact ⟨TorBall.mono ((hc _ ht).2 hf) (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg),
        TorBall.mono (hd hf) (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)⟩)
  refine ⟨⟨p t, b t, C, c*t⟩, hC, mul_pos hc ht.1, ?_, ?_, ?_⟩
  · intro s hs f a hf
    have hM' : M*t ≤ ε := (le_div_iff₀' hM).mp (min_le_left ..)
    exact ⟨(bnd _ hs hf).1, (tiny _ hs _ ht hf).mono
      (mul_le_mul_of_nonneg_right hM' hf.nonneg), (bnd _ hs hf).2⟩
  · rintro s f ⟨_, hf⟩
    obtain ⟨_, _, hg⟩ := h.gain s
    refine ⟨⟨_, (hg _ ht).2 hf⟩, fun v => ?_⟩
    obtain ⟨_, _, hd⟩ := h.smoothing s v ht
    exact ⟨_, hd hf⟩
  · intro S hs f hf ha
    have cd := reg_cd hf
    obtain ⟨a, hf⟩ := hf
    change H _ f a at hf
    refine ⟨?_, h.symm _ _, fun x hx => ?_, fun x hx => ?_⟩
    · funext x i
      change divergence (p t f) x i + b t f x i = _
      have hd := (bnd _ r.six hf).1.contDiff (k := 1) (by norm_num)
      rw [divergence_eq (hd.differentiable (by decide)), h.identity ht hf.per cd, sub_add_cancel]
    · obtain ⟨v, hv', s, hs', hy⟩ := h.prop_P ht hf.per hf.continuous hx
      exact cyl_mono (core_subset (mul_nonneg hc.le hs'.1))
        (hv S hs v (hk hv') s ⟨hs'.1, hs'.2.trans ht.2⟩ x (ha hy))
    · obtain ⟨v, hv', hy⟩ := h.prop_B ht hf.per hf.continuous hx
      exact hv S hs v (hk hv') t ⟨ht.1.le, ht.2⟩ x (ha hy)

theorem ready [Tube.API] [TorBoxAPI] {F} (hg : Geometry F) (r) : Ready r F univ := by
  have h := patching (isCompact_closedBall (0 : V₀) (1/3)) (Ready r F)
    Ready.empty (fun h => Ready.split h) (fun z hz =>
      let ⟨_, hs, _, ho, hne, _, hc, hv⟩ := local_view hg (mem_closedBall_zero_iff.mp hz)
      ⟨_, hs, hv.ready ho hne hc r⟩)
  exact h.improve fun S hs _ ht =>
    ⟨ht.1, cyl_mono (fun _ hx => mem_closedBall_zero_iff.mpr (hg.small S hs _ hx)) ht.1⟩

/-- Supported column solver, sharp-level estimates at simultaneous
absolute orders. -/
public theorem makeSolver [Tube.API] [TorBoxAPI] : SolverAPI :=
  solver_of_advance (need_seed (fun r _ hg => seed_of_ready hg (ready hg) r))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Column.makeSolver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column
