module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import Mathlib.MeasureTheory.Integral.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Product projections

Pullback constant along fibers, and fiber integration (with common
compact support locally).

For fiber integration use Fubini, i.e., the product test with a cutoff
on the fiber. In the local rules rely on compactness of the support
bound to get suitable uniform neighborhoods for the input. We treat
also integration in families, via the open-box criterion `pwOn_iff`
(to avoid repeating arguments for parameter derivatives).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

-- Uniform setting (coordinates and measures on both spaces).

set_option linter.unusedSectionVars false

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {F j : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FDReal F]
  [Axes F j] [Fintype j]
  [MeasureSpace F] [BorelSpace F] [IsAxesVolume F]
include j
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {D : Set E} {S : Set F} {x : E}

/-! ### Pushforward -/

section
variable {u v : 𝒲 (E × F → V)}

theorem Test.tensor {φ : E → ℝ} {ψ : F → ℝ} (h : Test D φ) (g : Test S ψ) :
    Test (D ×ˢ S) (fun z => φ z.1 * ψ z.2) := /-impl-/ by
  refine Test.of_supp ((h.smooth.comp contDiff_fst).mul (g.smooth.comp contDiff_snd))
    (h.compact.prod g.compact) (Set.prod_mono h.supp g.supp) ?_
  intro z hz
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_closure a, subset_closure b⟩

theorem probe_prod {φ : E × F → ℝ} {f : E × F → V}
    (h : COn ⊤ f (D ×ˢ S)) (t : Test (D ×ˢ S) φ) :
    probe f φ = ∫ x, ∫ y, φ (x, y) • f (x, y) := /-impl-/ by
  have := IsAxesVolume.haar E
  have := IsAxesVolume.haar F
  exact integral_prod _ (t.smul_right h).integrable

theorem probe_integral {f : E × F → V} (h : COn ⊤ f (D ×ˢ Set.univ))
    (hs : ∀ x ∈ D, ∀ y, f (x, y) ≠ 0 → y ∈ S)
    {ψ : F → ℝ} (g : Test Set.univ ψ) (e : ∀ y ∈ S, ψ y = 1)
    {φ} (t : Test D φ) :
    probe (fun x => ∫ y, f (x, y)) φ = probe f (fun z => φ z.1 * ψ z.2) := /-impl-/ by
  rw [probe_prod h (t.tensor g)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases a : φ x = 0
  · rw [a, zero_mul]
  by_cases b : f (x, y) = 0
  · rw [b, smul_zero, smul_zero]
  rw [e _ (hs x (t.mem a) y b), mul_one]

-- begin internal

omit ι in
private theorem cutoff (hc : IsCompact S) :
    ∃ ψ : F → ℝ, Test Set.univ ψ ∧ ∀ y ∈ S, ψ y = 1 :=
  let ⟨ψ, g, e⟩ := exists_test_one hc (D := Set.univ) (by simp)
  ⟨ψ, g, fun y hy => (e y hy).self_of_nhds⟩

-- end internal

theorem Valid.integral (h : Valid (D ×ˢ Set.univ) u) (hd : IsOpen D)
    (hc : IsCompact S) (hs : ∀ x ∈ D, ∀ [Tick], ∀ y, u (x, y) ≠ 0 → y ∈ S) :
    Valid D (fun x => ∫ y, u (x, y)) := /-impl-/ by
  have := IsAxesVolume.haar F
  constructor
  · intro _ x hx
    apply IntJet.reg
    exact intJet_compact_support hc (fun y _ => h.smooth _ ⟨hx, trivial⟩)
      ((hd.eventually_mem hx).mono fun z hz _ => hs z hz _)
  · intro φ t
    obtain ⟨ψ, g, e⟩ := cutoff hc
    refine Eq.mpr (congrArg Converges ?_) (h.conv (t.tensor g))
    funext
    exact probe_integral h.smooth (fun x hx => hs x hx) g e t

theorem Valid.pair_integral (h : Valid (D ×ˢ Set.univ) u)
    (hs : ∀ x ∈ D, ∀ [Tick], ∀ y, u (x, y) ≠ 0 → y ∈ S)
    {ψ : F → ℝ} (hψ : Test Set.univ ψ) (he : ∀ y ∈ S, ψ y = 1)
    {φ} (hφ : Test D φ) :
    pair (fun x => ∫ y, u (x, y)) φ = pair u (fun z => φ z.1 * ψ z.2) := /-impl-/ by
  refine congrArg wlim ?_
  funext
  exact probe_integral h.smooth (fun x hx => hs x hx) hψ he hφ

omit ι j in
theorem Internal.tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {s : Set Y} {Q : X × Y → Prop} (c : IsCompact s)
    (h : ∀ y ∈ s, ∀ᶠ z in 𝓝 (p, y), Q z) : ∀ᶠ x in 𝓝 p, ∀ y ∈ s, Q (x, y) := /-impl-/
  c.eventually_forall_of_forall_eventually h

/-- Fiber integration preserves weak equality; need equality of inputs
over the given base point (at germs) along the fiber support. -/
theorem wEq_integral (h : ∀ y ∈ S, WEq u v (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ x' in 𝓝 x, ∀ [Tick], ∀ y, u (x', y) ≠ 0 → y ∈ S)
    (ht : ∀ᶠ x' in 𝓝 x, ∀ [Tick], ∀ y, v (x', y) ≠ 0 → y ∈ S) :
    WEq (fun z => ∫ y, u (z, y)) (fun z => ∫ y, v (z, y)) x := /-impl-/ by
  have e := Internal.tube hc (fun y hy => (h y hy).near)
  obtain ⟨D, d, hd, hx⟩ := mem_nhds_iff.mp ((hs.and ht).and e)
  have s z (m : z ∈ D) [Tick] := (d m).1.1
  have t z (m : z ∈ D) [Tick] := (d m).1.2
  have g : WEqOn u v (D ×ˢ Set.univ) := by
    rintro ⟨x', y⟩ ⟨hx', _⟩
    by_cases hy : y ∈ S
    · exact (d hx').2 y hy
    have z := (hd.prod hc.isClosed.isOpen_compl).eventually_mem
      (show (x', y) ∈ _ from ⟨hx', hy⟩)
    refine (WAt.zero.eq (z.mono ?_)).symm.trans (WAt.zero.eq (z.mono ?_))
    · exact fun w hw => (not_not.mp (mt (s _ hw.1 w.2) hw.2)).symm
    · exact fun w hw => (not_not.mp (mt (t _ hw.1 w.2) hw.2)).symm
  have a := g.left.valid
  have b := g.right.valid
  obtain ⟨ψ, tψ, f⟩ := cutoff hc
  refine ⟨(a.integral hd hc s).wAt (hd.mem_nhds hx),
    (b.integral hd hc t).wAt (hd.mem_nhds hx), D, hd.mem_nhds hx, ?_⟩
  intro φ hφ
  rw [a.pair_integral s tψ f hφ, b.pair_integral t tψ f hφ]
  exact g.pair_eq (hφ.tensor tψ)

theorem wAt_integral (h : ∀ y ∈ S, WAt u (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ x' in 𝓝 x, ∀ [Tick], ∀ y, u (x', y) ≠ 0 → y ∈ S) :
    WAt (fun z => ∫ y, u (z, y)) x := /-impl-/
  (wEq_integral (fun y hy => (h y hy).refl) hc hs hs).left

end

/-! ### Pullback -/

section
variable {u v : 𝒲 (E → V)}

theorem Test.integral {φ : E × F → V} (h : Test (D ×ˢ Set.univ) φ) :
    Test D (fun x => ∫ y, φ (x, y)) := /-impl-/ by
  have := IsAxesVolume.haar F
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x => ?_)
    (h.compact.image continuous_fst) (by rintro _ ⟨_, hz, rfl⟩; exact (h.supp hz).1) ?_
  · apply IntJet.reg
    exact intJet_compact_support (h.compact.image continuous_snd)
      (fun _ _ => h.smooth.contDiffAt)
      (.of_forall fun x y hy => ⟨(x, y), subset_closure hy, rfl⟩)
  · intro x hx
    by_contra hn
    have e (y) : φ (x, y) = 0 :=
      not_not.mp fun hy => hn ⟨(x, y), subset_closure hy, rfl⟩
    exact hx (by simp [e])

theorem probe_fst {f : E → V} (h : COn ⊤ f D) {φ : E × F → ℝ}
    (t : Test (D ×ˢ Set.univ) φ) :
    probe (fun z => f z.1) φ = probe f (fun x => ∫ y, φ (x, y)) := /-impl-/ by
  rw [probe_prod (f := fun z => f z.1) (fun z hz => (h _ hz.1).comp z contDiffAt_fst) t]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    integral_smul_const (fun y => φ (x, y)) (f x))

theorem Valid.fst (h : Valid D u) :
    Valid (D ×ˢ Set.univ) (fun z : E × F => u z.1) := /-impl-/ by
  refine ⟨fun z hz => (h.smooth _ hz.1).comp z contDiffAt_fst, ?_⟩
  intro φ t
  refine Eq.mpr (congrArg Converges ?_) (h.conv t.integral)
  funext
  exact probe_fst h.smooth t

theorem Valid.pair_fst (h : Valid D u) {φ : E × F → ℝ} (hφ : Test (D ×ˢ Set.univ) φ) :
    pair (fun z => u z.1) φ = pair u (fun x => ∫ y, φ (x, y)) := /-impl-/ by
  refine congrArg wlim ?_
  funext
  exact probe_fst h.smooth hφ

theorem wEq_fst (z : E × F) :
    WEq (fun z => u z.1) (fun z => v z.1) z ↔ WEq u v z.1 := /-impl-/ by
  constructor
  · intro h
    have e : ∀ᶠ y in 𝓝 z.2, WEq (fun z => u z.1) (fun z => v z.1) (z.1, y) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.near
    obtain ⟨ρ, t, _, a⟩ := exists_test_density e
    have supp (w : 𝒲 (E → V)) : ∀ᶠ x in 𝓝 z.1, ∀ [Tick], ∀ y,
        ρ y • w x ≠ 0 → y ∈ tsupport ρ :=
      .of_forall fun x _ y hy => subset_closure (left_ne_zero_of_smul hy)
    have g := wEq_integral (fun y hy =>
      (show WEq _ _ (z.1, y) from t.supp hy).smul (a := fun z => ρ z.2)
        (.of_forall fun _ => (t.smooth.comp contDiff_snd).contDiffAt))
      t.compact (supp u) (supp v)
    simpa only [integral_smul_const, a, one_smul] using g
  · intro h
    obtain ⟨D, d, o, m⟩ := mem_nhds_iff.mp h.near
    have g : WEqOn u v D := fun _ hx => d hx
    have a := g.left.valid
    have b := g.right.valid
    refine (wEqOn_iff (o.prod isOpen_univ)).mpr ?_ z (show z ∈ D ×ˢ Set.univ from ⟨m, trivial⟩)
    refine ⟨a.fst, b.fst, ?_⟩
    intro φ t
    rw [a.pair_fst t, b.pair_fst t]
    exact g.pair_eq t.integral

theorem wAt_fst (z : E × F) :
    WAt (fun z => u z.1) z ↔ WAt u z.1 := /-impl-/
  ⟨fun h => ((wEq_fst z).mp h.refl).left, fun h => ((wEq_fst z).mpr h.refl).left⟩

end

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {A : Type} {u v : A → 𝒲 (P × E × F → V)} {p : P}

/-! ### Pushforward in families -/

omit ι j in
theorem Internal.tube_prod {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {p : A} {x : X} {s : Set Y} {Q : A × X × Y → Prop}
    (c : IsCompact s) (h : ∀ y ∈ s, ∀ᶠ z in 𝓝 (p, x, y), Q z) :
    ∀ᶠ z in 𝓝 (p, x), ∀ y ∈ s, Q (z.1, z.2, y) := /-impl-/ by
  let i := Homeomorph.prodAssoc A X Y
  exact Internal.tube (p := (p, x)) (Q := fun z => Q (i z)) c fun y hy =>
    i.continuous.continuousAt.eventually (h y hy)

theorem fiber_near (h : ∀ y ∈ S, PWAt u p (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], ∀ y, u a (z.1, z.2, y) ≠ 0 → y ∈ S) :
    ∀ᶠ z in 𝓝 (p, x), ∀ y, PWAt u z.1 (z.2, y) := /-impl-/ by
  have e : ∀ᶠ z in 𝓝 (p, x), ∀ y ∈ S, PWAt u z.1 (z.2, y) :=
    Internal.tube_prod hc fun y hy => (h y hy).near
  filter_upwards [e, eventually_eventually_nhds.mpr hs] with ⟨q, x'⟩ he hh y
  by_cases hy : y ∈ S
  · exact he y hy
  · refine PWAt.zero.congr ?_
    filter_upwards [(continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually hh,
      continuous_snd.snd.continuousAt.eventually (hc.isClosed.isOpen_compl.eventually_mem hy)]
      with w M N a _
    exact (not_not.mp (mt (M a w.2.2) N)).symm

/-- Fiber integration of parametric distributions. -/
theorem pwAt_integral (h : ∀ y ∈ S, PWAt u p (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], ∀ y, u a (z.1, z.2, y) ≠ 0 → y ∈ S) :
    PWAt (fun a => fun z => ∫ y, u a (z.1, z.2, y)) p x := /-impl-/ by
  have := IsAxesVolume.haar F
  obtain ⟨s, D, o, m, d, n, g⟩ := mem_nhds_prod_iff'.mp ((fiber_near h hc hs).and hs)
  have f : PWOn u s (D ×ˢ Set.univ) :=
    fun q hq z hz => (@g (q, z.1) ⟨hq, hz.1⟩).1 z.2
  have supp q (hq : q ∈ s) a x (hx : x ∈ D) [Tick] := (@g (q, x) ⟨hq, hx⟩).2 a
  refine (pwOn_iff o d).mpr ?_ p m x n
  refine ⟨?_, ?_, ?_⟩
  · intro a _ z hz
    apply IntJet.reg
    refine intJet_compact_support hc (fun y _ => ?_) ?_
    · exact ((f _ hz.1 (z.2, y) ⟨hz.2, trivial⟩).smooth a).comp (z, y)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    · exact ((o.prod d).eventually_mem hz).mono fun w hw y => (g hw).2 a y
  · exact fun a q hq => (f.slice a hq).integral d hc (supp q hq a)
  · intro φ t
    obtain ⟨ψ, b, e⟩ := cutoff hc
    apply (f.family.uniform (t.tensor b)).congr o
    rintro ⟨a, k⟩ q hq
    let : Tick := ⟨k⟩
    exact (probe_integral (f.slice a hq).smooth (fun x hx => supp q hq a x hx) b e t).symm

theorem pwEq_integral (h : ∀ y ∈ S, PWEq u v p (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], ∀ y, u a (z.1, z.2, y) ≠ 0 → y ∈ S)
    (ht : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], ∀ y, v a (z.1, z.2, y) ≠ 0 → y ∈ S) :
    PWEq (fun a => fun z => ∫ y, u a (z.1, z.2, y))
      (fun a => fun z => ∫ y, v a (z.1, z.2, y)) p x := /-impl-/ by
  refine ⟨pwAt_integral (fun y hy => (h y hy).left) hc hs,
    pwAt_integral (fun y hy => (h y hy).right) hc ht, ?_⟩
  have e := Internal.tube_prod hc (fun y hy => (h y hy).eq_near)
  filter_upwards [e, eventually_eventually_nhds.mpr (hs.and ht)] with ⟨q, x⟩ he g a
  have f := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually g
  exact wEq_integral (fun y hy => he y hy a) hc
    (f.mono fun _ h => h.1 a) (f.mono fun _ h => h.2 a)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
