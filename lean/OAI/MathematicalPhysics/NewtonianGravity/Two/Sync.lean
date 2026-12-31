module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Compiler
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Estimate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Placement
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tags
import OAI.MathematicalPhysics.NewtonianGravity.Two.Power
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Generate
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp Filter
open scoped Topology ContDiff

private def dyadWords (d : ℕ) : Set (PC d → PC d) :=
  {f | ∃ w : Word d, w.Dyadic ∧ w.act = f}

variable {d : ℕ}

private theorem closed_dyad : ClosedComp (dyadWords d) := by
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact ⟨_, hv.append hu, funext (Word.act_append v u)⟩

private theorem inclosure (w : Word d) : InClosure (dyadWords d) w.act := by
  induction w with
  | nil =>
    exact ⟨fun _ => id, fun _ => ⟨[], Word.dyadic_nil, rfl⟩, fun _ _ => cConv_id⟩
  | cons a w ih =>
    obtain ⟨g, t⟩ := a
    obtain ⟨W, hW, hw⟩ := ih
    obtain ⟨u, hu, h⟩ := mem_closure_iff_seq_limit.mp (IsDyad.dense t)
    have hs : CConvOn ∞ atTop Set.univ (fun n => g.step (u n)) (g.step t) :=
      fun _ _ => cConv_param (.of_forall fun _ => (g.contDiff_step.of_le le_top).contDiffAt) h
    refine ⟨fun n => W n ∘ g.step (u n), fun n => closed_dyad (hW n) ?_, ?_⟩
    · exact ⟨[(g, u n)], Word.dyadic_cons.mpr ⟨hu n, Word.dyadic_nil⟩, rfl⟩
    · exact hw.comp hs (fun _ _ => trivial)

private theorem generates_dyad (hd : 2 ≤ d) : Generates (std d) (dyadWords d) 1 := by
  refine generates_one_of_powShear (isSymp_std _) (fun v n t => ?_)
  obtain ⟨w, hw⟩ := Word.exists_power hd v n t
  rw [show powShear (std d) v n t = w.act from (funext hw).symm]
  exact inclosure w

public theorem kickApprox (h : EquivApprox) : KickApprox := by
  constructor
  intro d ι _ hd K f g hf hg
  obtain ⟨W, hW, hw⟩ := h.approx_one (isSymp_std _) closed_dyad (inclosure [])
    (generates_dyad hd) hf hg
  choose w hw' he using hW
  refine ⟨w, hw', fun i => ?_⟩
  simpa only [he] using hw i

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-!
## A pair version of convergence

To compare finite runs of fixed length, we combine qualitative convergence
with a bound on the difference through one degree less. This property
composes.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

open Filter Set Metric
open scoped ContDiff Topology

variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Pair (k : ℕ) (l : Filter ι) (d : ι → ℝ)
    (x : E) (f g : ι → E → F) (a : E → F) : Prop where
  left : CConv (k+1:ℕ) l x f a
  right : CConv (k+1:ℕ) l x g a
  diff : ∃ C, ∀ᶠ z in l ×ˢ 𝓝 x, CBound k (f z.1 - g z.1) z.2 (C * d z.1)

namespace Pair

variable {k : ℕ} {l : Filter ι} {d : ι → ℝ} {x : E}
  {f g : ι → E → F} {a : E → F}

theorem refl (h : CConv (k+1:ℕ) l x f a) : Pair k l d x f f a :=
  ⟨h, h, 0, Eventually.of_forall fun _ => by
    rw [sub_self, zero_mul]; exact CBound.zero⟩

theorem fixed (h : ContDiff ℝ ω a) : Pair k l d x (fun _ => a) (fun _ => a) a :=
  refl (cConv_fixed (Eventually.of_forall fun _ => (h.of_le le_top).contDiffAt))

theorem congr {f' g' : ι → E → F} (h : Pair k l d x f g a)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, f' z.1 z.2 = f z.1 z.2)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, g' z.1 z.2 = g z.1 z.2) :
    Pair k l d x f' g' a := by
  obtain ⟨C, hC⟩ := h.diff
  refine ⟨h.left.congr hf .rfl, h.right.congr hg .rfl, C, ?_⟩
  obtain ⟨_, ha, _, hb, hfg⟩ := eventually_prod_iff.mp (hf.and hg)
  filter_upwards [hC, tendsto_fst.eventually ha, tendsto_snd.eventually hb.eventually_nhds]
    with z hz hi hy
  exact hz.congr (hy.mono fun _ h => congrArg₂ (· - ·) (hfg hi h).1 (hfg hi h).2)

theorem comp [FiniteDimensional ℝ E] [CompleteSpace G]
    {p q : ι → F → G} {b : F → G}
    (hp : Pair k l d (a x) p q b) (hf : Pair k l d x f g a) :
    Pair k l d x (fun i y => p i (f i y)) (fun i y => q i (g i y)) (fun y => b (a y)) := by
  refine ⟨hp.left.comp hf.left, hp.right.comp hf.right, ?_⟩
  obtain ⟨C, hc⟩ := hf.diff
  obtain ⟨D, hd⟩ := hp.diff
  have hkk : (k : ℕ∞ω) ≤ (k+1:ℕ) := by exact_mod_cast Nat.le_succ _
  obtain ⟨M₁, -, h₁⟩ := hf.left.eventually_bound k hkk
  obtain ⟨M₂, -, h₂⟩ := hf.right.eventually_bound k hkk
  let M := max M₁ M₂
  obtain ⟨N, -, h₃⟩ := hp.left.eventually_bound (k+1) le_rfl
  obtain ⟨_, hi, r, hr, h⟩ := Metric.eventually_prod_nhds_iff.mp h₃
  refine ⟨lipCoeff k M * N * C + k.factorial * D * max 1 M₂ ^ k, ?_⟩
  have hb := ball_mem_nhds (a x) hr
  filter_upwards [hc, hf.right.tendsto_nhds.eventually hd, h₁, h₂, tendsto_fst.eventually hi,
    hf.left.tendsto.eventually hb, hf.right.tendsto.eventually hb] with z hc hd h₁ h₂ hi hl hr
  have hseg (y) (hy : y ∈ segment ℝ (f z.1 z.2) (g z.1 z.2)) :
      CBound (k+1) (p z.1) y N :=
    h hi ((convex_ball _ _).segment_subset hl hr hy)
  have H₁ := CBound.comp_sub hseg (h₁.sub_center.mono (le_max_left _ _))
    (h₂.sub_center.mono (le_max_right _ _)) hc
  have H₂ := hd.comp h₂
  refine ((H₁.add H₂).mono (le_of_eq ?_)).congr
    (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  dsimp only [M]
  ring

theorem eventually_diff (h : Pair k l d x f g a) {cost : ι → ℝ}
    (hc : Tendsto cost l atTop) (hd : ∀ i, 0 < d i) :
    ∀ᶠ z in l ×ˢ 𝓝 x, CBound k (f z.1 - g z.1) z.2 (cost z.1 * d z.1) := by
  obtain ⟨C, hC⟩ := h.diff
  filter_upwards [hC, tendsto_fst.eventually (hc.eventually (eventually_ge_atTop C))]
    with z hz hcz
  exact hz.mono (mul_le_mul_of_nonneg_right hcz (hd _).le)

end Pair

/-- Convenience to go from convergence-at-each-point to bounds uniform
on slowly enlarged compact sets. -/
theorem uniform {X : Type*} [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ}
    {s : Set X} (hs : IsCompact s) (he : Tendsto ε l (𝓝 0)) {P : ι → X → Prop}
    (hp : ∀ x ∈ s, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ cthickening (ε i) s, P i x := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ s, P z.1 z.2 := hs.mem_prod_nhdsSet_of_forall hp
  obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, hsub⟩ := (hasBasis_nhdsSet_cthickening hs).mem_iff.mp hb
  filter_upwards [ha, he.eventually (ge_mem_nhds hr)] with i hi hir x hx
  exact hab hi (hsub (cthickening_mono hir _ hx))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

open Renewal Symp Set Metric Filter
open scoped Topology ContDiff FastNormed FastBox

variable {d : ℕ} {m : Machine d}

/-- Analytic symplectic germ. -/
def Reg (f : PC d → PC d) (x : PC d) : Prop :=
  AnalyticAt ℝ f x ∧
  ∀ᶠ y in 𝓝 x, Preserves (std d) (std d) (fderiv ℝ f y)

theorem Reg.comp {f g} {x : PC d} (hg : Reg g (f x)) (hf : Reg f x) :
    Reg (g ∘ f) x := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  have h := hf.1.continuousAt
  filter_upwards [hf.1.eventually_analyticAt, h.eventually hg.1.eventually_analyticAt,
    hf.2, h.eventually hg.2] with y h₁ h₂ a b
  rw [fderiv_comp _ h₂.differentiableAt h₁.differentiableAt]
  exact b.comp a

theorem reg_word (w : Word d) (x) : Reg w.act x :=
  ⟨w.contDiff_act.contDiffAt.analyticAt, Eventually.of_forall w.preserves⟩

theorem conformal_one {f : PC d ≃ PC d} {s} :
    Conformal f s 1 ↔ ∀ x ∈ s, Reg f x := by
  constructor
  · intro h x hx
    exact ⟨h.analytic _ hx, by simpa only [one_smul] using h.preserves _ hx⟩
  · intro h
    exact ⟨fun x hx => (h x hx).1, fun x hx => by simpa only [one_smul] using (h x hx).2⟩

namespace Reading

/-! ## Finite run estimates

Use an index running over all comparisons between two possible realizations
of the machine (at one level), with renewal hypothesis and tolerance `ε`.
We want bounds for sufficiently small `ε`, with some finite cost factor.
We prove these as an eventual statement, even with the choice `ε⁻¹` (any
other rate tending to infinity would also do since, once established for
a single tolerance, the bounds persist).

First fix a point of the nominal compact. Then applying `Pair` from the
start towards a given cut is legal as long as *nominally* we stay in
edge interiors; this is ensured by the compilation. This proves the
required bounds locally. Finally use compactness and finiteness.
-/

structure Test (m : Machine d) (k : ℕ) where
  ε : ℝ
  T : Table m
  U : Table m
  δ : ℝ
  left : Root T (k+1) ε
  right : Root U (k+1) ε
  pos : 0 < δ
  close : T.Close U k δ

variable {k : ℕ}

def late : Filter (Test m k) := comap Test.ε (𝓝[>] 0)

theorem shrinks : Tendsto Test.ε (late (m := m) (k := k)) (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

theorem grows : Tendsto (fun i => i.ε⁻¹) (late (m := m) (k := k)) atTop :=
  tendsto_inv_nhdsGT_zero.comp tendsto_comap

/-- Locally successful run. -/
structure Good (k : ℕ) (F : Table m → Equiv.Perm (PC d)) (x : PC d) : Prop where
  pair : Pair k (late (m := m) (k := k)) Test.δ x
    (fun i => F i.T) (fun i => F i.U) (F nominal)
  reg : ∀ᶠ z in late (m := m) (k := k) ×ˢ 𝓝 x, Reg (F z.1.T) z.2

theorem Good.trans {F G : Table m → Equiv.Perm (PC d)} {x : PC d}
    (hf : Good k F x) (hg : Good k G (F nominal x)) :
    Good k (fun T => (F T).trans (G T)) x := by
  refine ⟨hg.pair.comp hf.pair, ?_⟩
  filter_upwards [hf.reg, hf.pair.left.tendsto_nhds.eventually hg.reg] with z hz hz'
  exact hz'.comp hz

theorem kick (w : Word d) (x) : Good k (fun _ : Table m => w.equiv) x :=
  ⟨Pair.fixed w.contDiff_act, Eventually.of_forall fun _ => reg_word w _⟩

theorem lookup (e : m.Edge) (b) {x} (hx : x ∈ interior e.K) :
    Good k (fun T => orient b (T e)) x := by
  have conv (V : Test m k → Table m) (hv : ∀ i, Root (V i) (k+1) i.ε) :
      CConv (k+1:ℕ) late x (fun i => orient b (V i e)) (orient b (nominal e)) := by
    refine cConv_nat.mpr ⟨?_, e.K, mem_interior_iff_mem_nhds.mp hx, fun a ha => ?_⟩
    · rw [orient_nominal]; exact contDiffAt_id
    · exact (shrinks.eventually (ge_mem_nhds ha)).mono
        fun i hi y hy => ((hv i).small e b y hy).mono hi
  have inK : ∀ᶠ z in late (m := m) (k := k) ×ˢ 𝓝 x, z.2 ∈ e.K :=
    tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨⟨conv _ Test.left, conv _ Test.right, 1, inK.mono fun z hz => ?_⟩,
    inK.mono fun z hz => conformal_one.mp (z.1.left.regular e b) _ hz⟩
  rw [one_mul]
  exact z.1.close e b _ hz

theorem next_iff {F : Table m → Equiv.Perm (PC d)} (e : m.Edge) {x}
    (hin : F nominal x ∈ interior e.K) :
    Good k F x ↔ Good k (fun T => (F T).trans (T.act e)) x := by
  constructor
  · intro h
    exact ((h.trans (lookup e false hin)).trans (kick e.word _) :)
  · intro h
    have hi := h.trans (kick e.word.rev _)
    have eq (T : Table m) :
        ((F T).trans (T.act e)).trans e.word.rev.equiv = (F T).trans (T e) := by
      rw [Table.act, Equiv.trans_assoc, Equiv.trans_assoc, Word.equiv_rev]
      rw [show e.G = e.word.equiv from rfl, Equiv.self_trans_symm]; rfl
    rw [funext eq] at hi
    have hF := hi.trans (lookup e true hin)
    refine (?_ : (fun T => _) = F) ▸ hF
    funext T
    rw [Equiv.trans_assoc]
    change (F T).trans ((T e).trans (T e).symm) = _
    rw [Equiv.self_trans_symm]; rfl

variable {p q : m.Phase} {l : List m.Edge} {K : Set (PC d)} {w : Word d}
  (hr : Realizes p q l K w) {b : Bool} {x : PC d} (hx : x ∈ src K w b)

include hr hx

theorem nil_nom : probe l b [] nominal x ∈ K := by
  cases b
  · exact hx
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [probe_true_nil, hr.run_nominal]
    change w.equiv.symm (w.equiv y) ∈ _
    rw [Equiv.symm_apply_apply]
    exact hy

theorem strict (u e) (hu : u ++ [e] <+: l) :
    probe l b u nominal x ∈ interior e.K := by
  obtain ⟨v, huv⟩ := hu
  rw [List.append_assoc] at huv
  cases b <;> exact hr.strict _ (nil_nom hr hx) u e v huv.symm

theorem disk (hm : m.Regular) (u) (hu : u <+: l) :
    probe l b u nominal x ∈ ball 0 m.radius := by
  obtain ⟨v, rfl⟩ := hu
  cases v with
  | cons e v =>
    exact hm.input e (interior_subset (strict hr hx u e ⟨v, by rw [List.append_assoc]; rfl⟩))
  | nil =>
    rw [List.append_nil] at *
    apply hr.finish hm
    refine ⟨_, nil_nom hr hx, ?_⟩
    change w.equiv _ = _
    rw [← hr.run_nominal]
    cases b <;> rfl

/-- All cuts are good or none are, since between neighboring cuts we
can compose either way. One of the ends is the identity. -/
theorem good (k) (u) (hu : u <+: l) : Good k (probe l b u) x := by
  have chain (u) (hu : u <+: l) :
      Good k (probe l b u) x ↔ Good k (probe l b []) x := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u e ih =>
      refine Iff.trans ?_ (ih ((List.prefix_append u _).trans hu))
      rw [funext (fun T => probe_append l u T b [e])]
      exact (next_iff e (strict hr hx u e hu)).symm
  apply (chain u hu).mpr
  cases b
  · exact kick [] _
  · apply (chain l (by simp)).mp
    rw [funext (probe_true_all l)]
    exact kick [] _

structure Bounds (i : Test m k) (l u : List m.Edge) (b : Bool) (y : PC d) : Prop where
  disk : probe l b u i.T y ∈ ball 0 m.radius
  reg : Reg (probe l b u i.T) y
  bound : CBound (k+1) (probe l b u i.T) y i.ε⁻¹
  close : CBound k (⇑(probe l b u i.T) - ⇑(probe l b u i.U)) y (i.ε⁻¹ * i.δ)
  strict (e) : u ++ [e] <+: l →
    probe l b u i.T y ∈ interior e.K ∧ i.T e (probe l b u i.T y) ∈ interior e.K

theorem bounds (hm : m.Regular) (u) (hu : u <+: l) :
    ∀ᶠ z in late (m := m) (k := k) ×ˢ 𝓝 x, Bounds z.1 l u b z.2 := by
  have g := good hr hx k u hu
  have gt := g.pair.left.tendsto
  have hfin : Set.Finite {e | u ++ [e] <+: l} := by
    have := hm.finite_edge
    exact Set.toFinite _
  have hs : ∀ᶠ z in late (m := m) (k := k) ×ˢ 𝓝 x,
      ∀ e, u ++ [e] <+: l →
        probe l b u z.1.T z.2 ∈ interior e.K ∧ z.1.T e (probe l b u z.1.T z.2) ∈ interior e.K := by
    refine (eventually_all_finite hfin).mpr fun e he => ?_
    have hh := strict hr hx u e he
    have hn := isOpen_interior.mem_nhds hh
    exact (gt.eventually hn).and ((g.trans (lookup e false hh)).pair.left.tendsto.eventually hn)
  obtain ⟨C, -, hc⟩ := g.pair.left.eventually_bound (k+1) le_rfl
  filter_upwards [gt.eventually (isOpen_ball.mem_nhds (disk hr hx hm u hu)), g.reg, hc,
    tendsto_fst.eventually (grows.eventually (eventually_ge_atTop C)),
    g.pair.eventually_diff grows Test.pos, hs] with z hd hr hb hbc hc hs
  exact ⟨hd, hr, hb.mono hbc, hc, hs⟩

omit hr hx

theorem estimate : Estimate := by
  intro d m hm p q l K w hk hr k
  have hfin : Set.Finite {u | u <+: l} := by simpa only [List.mem_inits] using l.inits.finite_toSet
  have all : ∀ᶠ i in late (m := m) (k := k),
      ∀ b x, x ∈ cthickening i.ε (src K w b) → ∀ u, u <+: l → Bounds i l u b x := by
    refine eventually_all.mpr fun b => uniform ?_ shrinks fun x hx =>
      (eventually_all_finite hfin).mpr fun u hu => bounds hr hx hm u hu
    cases b
    · exact hk
    · exact hk.image w.continuous_act
  obtain ⟨ε, he, hh⟩ := ((eventually_mem_nhdsWithin.and (eventually_comap.mp all))).exists
  let pack {T : Table m} (ht : Root T (k+1) ε) : Test m k :=
    ⟨ε, T, T, 1, ht, ht, one_pos, .refl zero_le_one⟩
  refine ⟨ε, he, ε⁻¹, inv_pos.mpr he, ?_⟩
  exact
    { disk := fun ht b x hx u hu => (hh (pack ht) rfl b x hx u hu).disk
      strict := fun ht b x hx u e hu =>
        (hh (pack ht) rfl b x hx u ((List.prefix_append ..).trans hu)).strict e hu
      conformal := fun ht b u hu => conformal_one.mpr fun x hx => (hh (pack ht) rfl b x hx u hu).reg
      bound := fun ht b x hx u hu => (hh (pack ht) rfl b x hx u hu).bound
      compare := fun ht hu hδ hc b x hx u ha =>
        (hh ⟨_, _, _, _, ht, hu, hδ, hc⟩ rfl b x hx u ha).close }

end Reading

public theorem estimate : Estimate := Reading.estimate

/-! ## Placement

The placement will use a single test with *wider* input domains than
the machine. This buffer allows us to use ordinary convergence on
neighborhoods. We first prove all the analytic assertions, given
such a test.
-/

section Inverse

/-! ### Inversion

Since we work with permutations, any local inverse agrees with
the stored inverse wherever it succeeds.
-/

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {l : Filter ι}

theorem invConv {f : ι → E → Equiv.Perm (PC d)} {p : E → Equiv.Perm (PC d)}
    {k : ℕ∞ω} (hk : 1 ≤ k) {target : E → PC d}
    (ht : ContDiff ℝ k target)
    {a : E} {x : PC d} (hx : p a x = target a)
    (hf : CConv k l (a, x) (fun i z => f i z.1 z.2) (fun z => p z.1 z.2))
    (hi : (fderiv ℝ (p a) x).IsInvertible) :
    CConv k l a (fun i z => (f i z).symm (target z)) (fun z => (p z).symm (target z)) := by
  have h := hf.sub (cConv_fixed
    (Eventually.of_forall fun _ => (ht.comp contDiff_fst).contDiffAt))
  have h' : (fderiv ℝ (fun z => p a z - target a) x).IsInvertible := by
    rwa [fderiv_sub_const]
  have hi := h.implicit hk (sub_eq_zero.mpr hx) h'
  exact hi.conv.congr
    (hi.solves.mono (fun _ he => (Equiv.symm_apply_eq _).mpr (sub_eq_zero.mp he).symm))
    (hi.limit.mono (fun _ he => (Equiv.symm_apply_eq _).mpr (sub_eq_zero.mp he).symm))

theorem invSimple {f : ι → Equiv.Perm (PC d)} {k : ℕ} {x : PC d}
    (hf : CConv (k+1:ℕ) l x (fun i => f i) id) :
    CConv (k+1:ℕ) l x (fun i => (f i).symm) id := by
  refine invConv (p := fun _ => Equiv.refl _) (f := fun i _ => f i) ?_ contDiff_id rfl ?_ ?_
  · exact_mod_cast Nat.succ_pos k
  · exact hf.comp cConv_id.snd
  · change (fderiv ℝ id x).IsInvertible
    rw [fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl .., rfl⟩

theorem Pair.inverse {f g : ι → Equiv.Perm (PC d)} {k : ℕ} {x : PC d} {δ : ι → ℝ}
    (h : Pair k l δ x (fun i => f i) (fun i => g i) id) :
    Pair k l δ x (fun i => (f i).symm) (fun i => (g i).symm) id := by
  -- Compose (g, f) on opposite sides by each inverse.
  have hs : Pair k l δ x (fun i => g i) (fun i => f i) id := by
    obtain ⟨C, hC⟩ := h.diff
    exact ⟨h.right, h.left, C, hC.mono fun _ hy =>
      hy.neg.congr (Eventually.of_forall fun _ => (neg_sub ..).symm)⟩
  refine ((Pair.refl (invSimple h.left)).comp (hs.comp (.refl (invSimple h.right)))).congr ?_ ?_ <;>
    simp

theorem invAnalytic {p : E → Equiv.Perm (PC d)} {target : E → PC d}
    (ht : ContDiff ℝ ω target)
    {a : E} {x : PC d} (hx : p a x = target a)
    (hp : AnalyticAt ℝ (fun z : E × PC d => p z.1 z.2) (a, x))
    (hr : Reg (p a) x) :
    AnalyticAt ℝ (fun z => (p z).symm (target z)) a := by
  have h := invConv (f := fun _ : Unit => p) (l := ⊤) le_top ht hx
    (cConv_fixed (hp.eventually_analyticAt.mono fun _ hy => hy.contDiffAt))
    (hr.2.self_of_nhds.isInvertible (isSymp_std d))
  exact h.contDiffAt.analyticAt

theorem Reg.symm {f : Equiv.Perm (PC d)} {x} (h : Reg f (f.symm x)) : Reg f.symm x := by
  have ha := invAnalytic (p := fun _ => f) contDiff_id (f.apply_symm_apply x)
    (h.1.comp_of_eq contDiffAt_snd.analyticAt rfl) h
  refine ⟨ha, ?_⟩
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually h.1.eventually_analyticAt,
    ha.continuousAt.eventually h.2] with y hy hy' hp
  have hd := fderiv_comp y hy'.differentiableAt hy.differentiableAt
  rw [show f ∘ f.symm = id from funext f.right_inv, fderiv_id] at hd
  exact hp.rightInverse fun v => DFunLike.congr_fun hd.symm v

end Inverse

/-! ### Estimates on a placement -/

theorem Reg.congr {f g} {x : PC d} (h : Reg f x) (he : g =ᶠ[𝓝 x] f) : Reg g x := by
  refine ⟨h.1.congr he.symm, ?_⟩
  filter_upwards [h.2, he.eventually_nhds] with y hy hy'
  rw [EventuallyEq.fderiv_eq hy']; exact hy

abbrev Chart (g : Equiv.Perm (PC d)) := IsChart (std d) (std d) g 1

theorem Chart.reg {g : Equiv.Perm (PC d)} (h : Chart g) (x : PC d) : Reg g x :=
  ⟨h.analytic.contDiffAt.analyticAt, Eventually.of_forall fun y => by
    simpa only [one_smul] using h.preserves y⟩

namespace Placement

variable (p : Placement m)

def out (e : m.Edge) := e.G.trans (p.shift e.tgt)

theorem chart_shift (a) : Chart (p.shift a) := IsChart.addRight _ _

theorem chart_out (e) : Chart (p.out e) :=
  e.word.isChart.trans_one (p.chart_shift _)

theorem chart_back (e) : Chart (p.out e).symm :=
  (p.chart_out e).symm_one (isSymp_std d)

/-- Right errors given as permutations extending the required formula. -/
def Extends (f : PC d → PC d) (T : Table m) : Prop :=
  ∀ e, EqOn (T e) ((p.out e).symm ∘ f ∘ p.shift e.src) (p.wide e)

/-- Hypotheses for placement estimates. -/
structure Base : Prop where
  src : ∀ e, p.test.g (p.index e) = p.shift e.src
  tgt : ∀ e, p.test.h (p.index e) = p.out e
  wide : ∀ e : m.Edge, e.K ⊆ interior (p.wide e)

variable {p} (hb : p.Base) {k : ℕ} {ε : ℝ}

include hb in
theorem Fits.reg {f} (h : p.Fits f k ε) (e) {x} (hx : x ∈ p.wide e) :
    Reg (f ∘ p.shift e.src) x := by
  refine Reg.comp ?_ (Chart.reg (p.chart_shift _) x)
  rw [← hb.src]
  exact ⟨h.analytic _ _ hx, h.preserves _ _ hx⟩

include hb in
theorem Fits.small {f} (h : p.Fits f k ε) (e) :
    Small (k+1) (p.wide e) ε (f ∘ p.shift e.src - ⇑(p.out e)) := by
  rw [← hb.src, ← hb.tgt]
  exact h.match_gate _

theorem From.extends_map {f T} (h : p.From f T) : p.Extends f T :=
  fun e x hx => (p.out e).eq_symm_apply.mpr (h.act e x hx).symm

include hb in
theorem From.reg {f T} (h : p.From f T) (hf : p.Fits f k ε)
    (e) {x} (hx : x ∈ interior (p.wide e)) : Reg (T e) x :=
  (Reg.comp (Chart.reg (p.chart_back e) _) (hf.reg hb e (interior_subset hx))).congr
    (Eventually.mono (isOpen_interior.mem_nhds hx) fun _ hy => h.extends_map e (interior_subset hy))

include hb in
theorem From.regular {f T} (h : p.From f T) (hf : p.Fits f k ε) : T.Regular := by
  intro e b
  refine conformal_one.mpr fun x hx => ?_
  cases b
  · exact h.reg hb hf e (hb.wide e hx)
  · exact (h.reg hb hf e (h.cover e hx)).symm

include hb in
theorem inject (e) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ f, p.Fits f k ε → InjOn (f ∘ p.shift e.src) (p.wide e) := by
  have hK := p.test.inputs.patch (p.index e)
  have hi := hK.compact.image (p.chart_out e).analytic.continuous
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hi
    (p.chart_back e).contDiff.locallyLipschitz.locallyLipschitzOn
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε < (1 : ℝ) :=
    (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  filter_upwards [ev] with ε hε f hf x hx y hy hxy
  by_contra hn
  have hlow := hC.norm_sub_le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  simp only [Equiv.symm_apply_apply] at hlow
  have h := hf.small hb e
  have hupp := hK.convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.bound hz).contDiffAt.differentiableAt (by exact_mod_cast Nat.succ_ne_zero k))
    (fun _ hz => (h.bound hz).norm_fderiv_le (Nat.succ_pos _)) hx hy
  rw [Pi.sub_apply, Pi.sub_apply, hxy, sub_sub_sub_cancel_left, norm_sub_rev y x] at hupp
  exact (lt_irrefl ‖x - y‖) (calc
    _ ≤ C * (ε * ‖x - y‖) :=
      hlow.trans (mul_le_mul_of_nonneg_left hupp C.coe_nonneg)
    _ < _ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) hε)

include hb in
theorem extension (hm : m.Regular) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ f, p.Fits f k ε → ∃ T, p.Extends f T := by
  have := hm.finite_edge
  filter_upwards [eventually_all.mpr (fun e => inject hb e k)] with ε he f hf
  have h (e : m.Edge) := p.test.inputs.patch (p.index e)
  suffices hb : ∀ e : m.Edge, ∃ g : Equiv.Perm (PC d),
      EqOn g ((p.out e).symm ∘ f ∘ p.shift e.src) (p.wide e) from Classical.skolem.mp hb
  intro e
  refine exists_equiv_eqOn (h e).compact.isBounded
    (fun _ hx _ hy heq => he e f hf hx hy ((p.out e).symm.injective heq)) ?_
  exact ((h e).compact.image_of_continuousOn (fun _ hx =>
    ((p.chart_back e).analytic.continuous.continuousAt.comp
      (hf.reg hb e hx).1.continuousAt).continuousWithinAt)).isBounded

structure Test (p : Placement m) (k : ℕ) where
  ε : ℝ
  f : PC d → PC d
  g : PC d → PC d
  T : Table m
  U : Table m
  δ : ℝ
  fits_f : p.Fits f k ε
  fits_g : p.Fits g k ε
  left : p.Extends f T
  right : p.Extends g U
  pos : 0 < δ
  diff : ∀ i x, x ∈ p.test.K i → CBound k (f - g) (p.test.g i x) δ

def late : Filter (Test p k) := comap Test.ε (𝓝[>] 0)

include hb in
theorem pair (k) (e : m.Edge) {x} (hx : x ∈ e.K) (b) :
    Pair k (late (p := p) (k := k)) Test.δ x
      (fun i => orient b (i.T e)) (fun i => orient b (i.U e)) id := by
  have hxw : p.wide e ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hb.wide e hx)
  have he : Tendsto Test.ε (late (p := p) (k := k)) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have inK : ∀ᶠ z in late (p := p) (k := k) ×ˢ 𝓝 x, z.2 ∈ p.wide e :=
    tendsto_snd.eventually hxw
  have conv (g : Test p k → PC d → PC d) (h : ∀ i, p.Fits (g i) k i.ε) :
      CConv (k+1:ℕ) late x (fun i => g i ∘ p.shift e.src) (p.out e) :=
    cConv_nat.mpr ⟨(p.chart_out e).contDiff.contDiffAt, _, hxw,
      fun a ha => (he.eventually (ge_mem_nhds ha)).mono fun i hi _ hy =>
        (((h i).small hb e).bound hy).mono hi⟩
  have pair' : Pair k (late (p := p) (k := k)) Test.δ x
      (fun i => i.f ∘ p.shift e.src) (fun i => i.g ∘ p.shift e.src) (p.out e) := by
    refine ⟨conv _ Test.fits_f, conv _ Test.fits_g, 1, inK.mono fun z hz => ?_⟩
    have hd := z.1.diff (p.index e) _ hz
    rw [hb.src, shift_apply, add_comm] at hd
    rw [one_mul]
    refine hd.translate.congr (Eventually.of_forall fun y => ?_)
    exact congrArg (z.1.f - z.1.g) (add_comm y _)
  have q := (Pair.fixed (p.chart_back e).analytic).comp pair'
  rw [show (fun y => (p.out e).symm (p.out e y)) = id from funext (p.out e).symm_apply_apply] at q
  have q' : Pair k (late (p := p) (k := k)) Test.δ x
      (fun i => i.T e) (fun i => i.U e) id :=
    q.congr (inK.mono fun z hz => z.1.left e hz) (inK.mono fun z hz => z.1.right e hz)
  cases b
  · exact q'
  · exact q'.inverse

include hb in
/- Given extension tables and a sufficiently good gate match, the
right-error permutations take compact interiors in either direction as
required. Even for the inverse, no control of arbitrary extensions is
needed: use the implicit function theorem where the forward maps are
known and converging on the wider domains, and use injectivity of each
permutation. -/
theorem estimates (hm : m.Regular) (k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in late (p := p) (k := k), p.From i.f i.T ∧ Root i.T k η ∧
      i.T.Close i.U k (i.ε⁻¹ * i.δ) := by
  have := hm.finite_edge
  have cover : ∀ᶠ i in late (p := p) (k := k),
      ∀ e, MapsTo (i.T e).symm e.K (interior (p.wide e)) :=
    eventually_all.mpr fun e => IsCompact.ng_eventually_forall (hm.edge e).compact fun x hx =>
      (pair hb k e hx true).left.tendsto.eventually
        (isOpen_interior.mem_nhds (hb.wide e hx))
  have small : ∀ᶠ i in late (p := p) (k := k), i.T.Close nominal k η := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun b =>
      IsCompact.ng_eventually_forall (hm.edge e).compact fun x hx => ?_
    rw [orient_nominal]
    exact (pair hb k e hx b).left.eventually_sub k (by exact_mod_cast Nat.le_succ _) hη
  have diff : ∀ᶠ i in late (p := p) (k := k), i.T.Close i.U k (i.ε⁻¹ * i.δ) :=
    eventually_all.mpr fun e => eventually_all.mpr fun b =>
      IsCompact.ng_eventually_forall (hm.edge e).compact fun x hx =>
        (pair hb k e hx b).eventually_diff (tendsto_inv_nhdsGT_zero.comp tendsto_comap) Test.pos
  filter_upwards [cover, small, diff] with i hc hs hd
  have hf : p.From i.f i.T :=
    ⟨fun e x hx => ((p.out e).eq_symm_apply.mp (i.left e hx)).symm, hc⟩
  exact ⟨hf, ⟨hf.regular hb i.fits_f, hs⟩, hd⟩

include hb in
theorem family {η : ℝ}
    (hroot : ∀ f, p.Fits f k ε → ∃ T : Table m, p.From f T ∧ Root T k η)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {F : P → PC d → PC d} {u : P}
    (hu : p.test.Matches (k+1) ε (F u))
    (ha : ∀ i x, x ∈ p.test.K i → AnalyticAt ℝ (Function.uncurry F) (u, p.test.g i x))
    (hp : ∀ i x, x ∈ p.test.K i → ∀ᶠ z in 𝓝 (u, p.test.g i x),
      Preserves (std d) (std d) (fderiv ℝ (F z.1) z.2)) :
    ∃ T : P → Table m, RootFamily T u k η ∧ ∀ᶠ v in 𝓝 u, p.From (F v) (T v) ∧ Root (T v) k η := by
  -- Fits persists, so the root construction applies memberwise.
  have hm : ∀ᶠ v in 𝓝 u, p.test.Matches (k+1) ε (F v) := by
    apply hu.eventually
    rintro i _ ⟨x, hx, rfl⟩
    exact cConv_param (g := Function.uncurry F)
      ((ha _ _ hx).eventually_analyticAt.mono fun _ hy => hy.contDiffAt) tendsto_id
  have hr : ∀ᶠ v in 𝓝 u, ∀ i x, x ∈ p.test.K i → Reg (F v) (p.test.g i x) := by
    refine eventually_all.mpr fun i =>
      IsCompact.ng_eventually_forall (p.test.inputs.patch i).compact fun x hx => ?_
    have hc : ContinuousAt (p.test.g i) x :=
      (((p.test.inputs.patch i).smooth.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds).continuousAt
    have ht : Tendsto (fun z => (z.1, p.test.g i z.2)) (𝓝 u ×ˢ 𝓝 x) (𝓝 (u, p.test.g i x)) :=
      tendsto_fst.prodMk_nhds (hc.tendsto.comp tendsto_snd)
    filter_upwards [ht.eventually (ha i x hx).eventually_analyticAt,
      ht.eventually (hp i x hx).eventually_nhds] with z hz hz'
    exact ⟨hz.comp (analyticAt_const.prod analyticAt_id),
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz'⟩
  have hf : ∀ᶠ v in 𝓝 u, p.Fits (F v) k ε := (hm.and hr).mono fun _ h =>
    ⟨h.1, fun i x hx => (h.2 i x hx).1, fun i x hx => (h.2 i x hx).2⟩
  have : Nonempty (Table m) := ⟨nominal⟩
  choose! T ht using fun v => hroot (F v)
  have hT := hf.mono (fun v hv => ht v hv)
  have huT := hT.self_of_nhds
  refine ⟨T, ⟨hT.mono (fun _ h => h.2.regular), huT.2.small, fun e b x hx => ?_⟩, hT⟩
  -- Forward tables are prescribed on the wider domains, so inverse
  -- tables also analytic by regularity and the cover property.
  have forward {y} (hy : y ∈ interior (p.wide e)) :
      AnalyticAt ℝ (fun z : P × PC d => T z.1 e z.2) (u, y) := by
    have hF := ha (p.index e) _ (interior_subset hy)
    rw [hb.src] at hF
    have hin := (p.chart_shift e.src).analytic.comp
      (show ContDiff ℝ ω (Prod.snd : P × PC d → PC d) from contDiff_snd)
    have h₁ := hF.comp_of_eq (contDiffAt_fst.analyticAt.prod
      (hin.contDiffAt (x := (u, y))).analyticAt) rfl
    refine ((Chart.reg (p.chart_back e) _).1.comp h₁).congr ?_
    rw [nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually hT,
      tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hy)] with z h₁ h₂
    exact (h₁.1.extends_map e h₂).symm
  cases b
  · exact forward (hb.wide e hx)
  · have hy := huT.1.cover e hx
    refine invAnalytic (a := (u, x)) (p := fun z => T z.1 e) contDiff_snd
      ((T u e).apply_symm_apply x) ?_ (huT.1.reg hb hf.self_of_nhds e hy)
    exact (forward hy).comp_of_eq
      ((contDiffAt_fst.fst.prodMk contDiffAt_snd).analyticAt) rfl

include hb in
theorem works (hm : m.Regular) (k) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∃ C > 0, p.Works k η ε C := by
  obtain ⟨ε, hb', hExt, hEst⟩ := (eventually_mem_nhdsWithin.and
    ((extension hb hm k).and (eventually_comap.mp (estimates hb hm k hη)))).exists
  have hroot (f) (hf : p.Fits f k ε) : ∃ T, p.From f T ∧ Root T k η := by
    obtain ⟨T, hT⟩ := hExt f hf
    let i : Test p k := ⟨ε, f, f, T, T, 1, hf, hf, hT, hT, one_pos, fun i x _ => by
      rw [sub_self]; exact CBound.zero.mono zero_le_one⟩
    exact ⟨T, (hEst i rfl).1, (hEst i rfl).2.1⟩
  exact ⟨ε, hb', ε⁻¹, inv_pos.mpr hb',
    { root := hroot _
      compare := fun hf hg hf' hg' hp hd => (hEst ⟨_, _, _, _, _, _, hf, hg,
        hf'.extends_map, hg'.extends_map, hp, hd⟩ rfl).2.2
      family := family hb hroot }⟩

end Placement

/-! ### Layout

Put the finitely many phases at separated translation tags. Then for
every slot, the input domains at one tag are disjoint, as are output
domains (at the next tag). This also works for domains enlarged a bit.
The gate slot leaves room for the access boxes on both sides.
-/

theorem Chart.patch {g : Equiv.Perm (PC d)} (h : Chart g) {K}
    (hk : IsCompact K) (hc : Convex ℝ K) :
    PatchEmb (std d) K g :=
  ⟨hk, hc, Eventually.of_forall fun _ => h.contDiff.contDiffAt, g.injective.injOn,
    Eventually.of_forall fun _ => by simpa only [one_smul] using h.preserves _⟩

theorem layout (hd : 2 ≤ d) {q} (hq : Request.Valid q) (hm : m.Enlarges q) :
    ∃ p : Placement m, p.Valid q := by
  have := hm.finite
  have := hm.finite_edge
  obtain ⟨tag, ht⟩ := exists_tags (by omega : 1 ≤ d) m.Phase m.radius
  let s a := Equiv.addRight (tag a)
  have hs a : Chart (s a) := IsChart.addRight ..
  let g (e : m.Edge) := s e.src
  let h (e : m.Edge) := e.G.trans (s e.tgt)
  have image (e : m.Edge) : h e '' e.K = s e.tgt '' e.image :=
    image_comp (s e.tgt) e.G e.K
  have in_disk e := (hm.input e).trans ball_subset_closedBall
  have out_disk e := (hm.output e).trans ball_subset_closedBall
  have ne {e f : m.Edge} (hne : e ≠ f) (he : e.src = f.src) :
      e.toVersion ≠ f.toVersion := by
    cases e; cases f
    cases he
    exact fun h => hne (by cases h; rfl)
  have hgin : Patches (std d) (fun e => e.K) (fun e => g e) :=
    ⟨fun e => (hs _).patch (hm.edge e).compact (hm.edge e).convex,
      fun e f hef => ht.sep (in_disk e) (in_disk f) fun he =>
        (hm.slot _).inputs e.mem (by rw [he]; exact f.mem) (ne hef he)⟩
  have hout : Patches (std d) (fun e => e.K) (fun e => h e) := by
    refine ⟨fun e => Chart.patch (e.word.isChart.trans_one (hs e.tgt))
      (hm.edge e).compact (hm.edge e).convex, fun e f hef => ?_⟩
    dsimp only
    rw [image, image]
    refine ht.sep (out_disk e) (out_disk f) fun he => ?_
    have he := m.next.injective he
    exact (hm.slot _).outputs e.mem (by rw [he]; exact f.mem) (ne hef he)
  -- Boxes
  let D : Set (Rn d) := closedBall 0 q.radius
  have hole : D ×ˢ D = q.hole := closedBall_prod_same 0 0 q.radius
  have hole_disk : q.hole ⊆ closedBall 0 m.radius := closedBall_subset_closedBall hm.radius.le
  have patch a : PatchEmb (std d) (D ×ˢ D) (s a) := by
    rw [hole]; exact (hs a).patch (isCompact_closedBall ..) (convex_closedBall ..)
  have wait (e : m.Edge) (he : m.gate = e.src) :=
    hm.wait e.toVersion (he.symm ▸ e.mem)
  have hx : ∀ᶠ r in 𝓝 0, ∀ e : m.Edge,
      Disjoint (s m.gate '' cthickening r (D ×ˢ D)) (g e '' cthickening r e.K) := by
    refine eventually_all.mpr fun e => (patch _).eventually_disjoint (hgin.patch e) ?_
    rw [hole]
    exact ht.sep hole_disk (in_disk e) fun he => (wait e he).2.symm
  have hy : ∀ᶠ r in 𝓝 0, ∀ e : m.Edge,
      Disjoint (s (m.next m.gate) '' cthickening r (D ×ˢ D)) (h e '' cthickening r e.K) := by
    refine eventually_all.mpr fun e => (patch _).eventually_disjoint (hout.patch e) ?_
    rw [hole, image]
    refine ht.sep hole_disk (out_disk e) fun he => ?_
    have hw := wait e (m.next.injective he)
    have heq : e.image = e.K := by
      rw [Version.image, Version.G, hw.1]
      exact image_id _
    rw [heq]; exact hw.2.symm
  have hz : ∀ᶠ r in 𝓝 0, ∀ e : m.Edge, cthickening r e.K ⊆ ball 0 m.radius :=
    eventually_all.mpr fun e => eventually_cthickening_subset (hm.edge e).compact
      (isOpen_ball.mem_nhdsSet.mpr (hm.input e))
  have hi := hgin.eventually_cthickening (isSymp_std _)
  have ho := hout.eventually_cthickening (isSymp_std _)
  obtain ⟨r, hr, hx, hy, hz, hi, ho⟩ :=
    (eventually_mem_nhdsWithin.and ((hx.and (hy.and (hz.and (hi.and ho)))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let test : GateTest d :=
    { ι := m.Edge
      K := fun e => cthickening r e.K
      g := fun e => g e
      h := fun e => h e
      inputs := hi
      outputs := ho
      D := D
      A := D
      D_compact := isCompact_closedBall ..
      A_compact := isCompact_closedBall ..
      D_convex := convex_closedBall ..
      A_convex := convex_closedBall ..
      D_nhds := closedBall_mem_nhds _ hq.pos
      A_nhds := closedBall_mem_nhds _ hq.pos
      exit := s m.gate
      entry := s (m.next m.gate)
      exit_patch := patch _
      entry_patch := patch _
      exit_disjoint := fun e =>
        (hx e).mono_left (image_mono (self_subset_cthickening _))
      entry_disjoint := fun e =>
        (hy e).mono_left (image_mono (self_subset_cthickening _)) }
  have hc : IsCompact (⋃ a, s a '' m.disk) :=
    isCompact_iUnion fun a => (isCompact_closedBall ..).image (hs a).analytic.continuous
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  let p : Placement m := ⟨test, id, tag, max 1 R⟩
  have hb : p.Base :=
    ⟨fun _ => rfl, fun _ => rfl, fun e =>
      subset_interior_iff_mem_nhdsSet.mpr (cthickening_mem_nhdsSet _ hr)⟩
  exact ⟨p,
    { pos := lt_of_lt_of_le one_pos (le_max_left 1 R)
      dyadic := ht.dyadic
      maps := fun a _ he => ball_subset_ball (le_max_right 1 R)
        (hR (mem_iUnion.mpr ⟨a, _, he, rfl⟩))
      disjoint := ht.disjoint
      index := Function.bijective_id
      src := hb.src
      tgt := hb.tgt
      wide := hb.wide
      disk := hz
      D := rfl
      A := rfl
      box := by intro b; cases b <;> rfl
      works := Placement.works hb hm.toRegular }⟩

public theorem canPlace : CanPlace := fun hd => layout hd

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
