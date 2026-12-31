module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Compactly supported local diffeomorphisms are bijective

Also global smoothness of parameterized inverses via the implicit
function theorem. Used in Paper III's chamber solver.
-/

namespace OAI.Analysis.Calculus

public section

namespace InverseFunction
open Set Filter Function
open scoped Topology ContDiff

/-- A closed local homeomorphism with a singleton fiber has only singleton
fibers over a connected target. -/
lemma bijective_local_of_unique {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [PreconnectedSpace Y] {f : X → Y}
    (hl : IsLocalHomeomorph f) (hc : IsClosedMap f)
    (hu : ∃ y, ∃! x, f x = y) : Bijective f := by
  have ho := hl.isOpenMap
  let s := {y | ∃! x, f x = y}
  have hs : s = univ := by
    apply IsClopen.eq_univ _ (show s.Nonempty from hu)
    constructor
    swap
    · apply isOpen_iff_forall_mem_open.2
      rintro y ⟨x, hxy, huniq⟩
      obtain ⟨U, hU, hx, hi⟩ := hl.isLocallyInjective x
      refine ⟨f '' U \ f '' Uᶜ, ?_, (ho _ hU).sdiff (hc _ hU.isClosed_compl),
        ⟨x, hx, hxy⟩, ?_⟩
      · rintro z ⟨⟨a, ha, rfl⟩, h⟩
        refine ⟨a, rfl, fun b hb => hi ?_ ha hb⟩
        by_contra hb'
        exact h ⟨b, hb', hb⟩
      · rintro ⟨a, ha, he⟩
        exact ha (huniq a he ▸ hx)
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.2
      intro y hy
      by_cases h : y ∈ range f
      · obtain ⟨a, ha⟩ := h
        have hm : ¬ ∀ b, f b = y → b = a := fun w => hy ⟨a, ha, w⟩
        push Not at hm
        obtain ⟨b, hb, hne⟩ := hm
        obtain ⟨U, V, hU, hV, hau, hbv, hd⟩ := t2_separation hne.symm
        refine ⟨f '' U ∩ f '' V, ?_, (ho _ hU).inter (ho _ hV),
          ⟨a, hau, ha⟩, ⟨b, hbv, hb⟩⟩
        rintro z ⟨⟨a', ha', hfa⟩, ⟨b', hb', hfb⟩⟩ ⟨x, -, hx⟩
        exact disjoint_left.mp hd (hx a' hfa ▸ ha') (hx b' hfb ▸ hb')
      · refine ⟨(range f)ᶜ, ?_, hc.isClosed_range.isOpen_compl, h⟩
        rintro z hz ⟨x, hx, -⟩
        exact hz ⟨x, hx⟩
  have hall (y : Y) : ∃! x, f x = y := show y ∈ s from hs ▸ mem_univ y
  exact ⟨fun _ _ e => (hall _).unique e rfl, fun y => (hall y).exists⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {n : WithTop ℕ∞}

/-- A compactly supported perturbation of identity with invertible
derivative everywhere is a bijection. -/
lemma bijective_compact_local {f : E → E} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    (hi : ∀ x, (fderiv ℝ f x).IsInvertible)
    {K : Set E} (hK : IsCompact K) (hid : ∀ x ∉ K, f x = x) :
    Bijective f := by
  nontriviality E
  apply bijective_local_of_unique
  · intro x
    obtain ⟨L, e⟩ := hi x
    have hd : HasFDerivAt f (L : E →L[ℝ] E) x := by
      rw [e]
      exact (hf.differentiable hn x).hasFDerivAt
    exact ⟨_, hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn, rfl⟩
  · have h : f =ᶠ[cocompact E] id :=
      (eventually_mem_set.mpr hK.compl_mem_cocompact).mono hid
    exact (isProperMap_iff_tendsto_cocompact.mpr
      ⟨hf.continuous, tendsto_id.congr' h.symm⟩).isClosedMap
  · obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).mp
      (hK.union (hK.image hf.continuous)).ne_univ
    refine ⟨y, y, hid y (fun h => hy (.inl h)), fun x hx => ?_⟩
    exact (hid x (fun h => hy (.inr ⟨x, h, hx⟩))).symm.trans hx

variable {P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Smooth dependence of unique zeros at invertible vertical derivative. -/
lemma contDiffAt_of_unique_zero {f : P × E → F} {g : P → E} {p : P}
    (hf : ContDiffAt ℝ n f (p, g p)) (hn : n ≠ 0)
    (hi : (fderiv ℝ (fun x => f (p, x)) (g p)).IsInvertible)
    (hu : ∀ᶠ q in 𝓝 p, ∀ x, f (q, x) = 0 ↔ x = g q) :
    ContDiffAt ℝ n g p := by
  have e := ((hf.differentiableAt hn).hasFDerivAt.comp (g p)
    (hasFDerivAt_prodMk_right p _)).fderiv
  simp only [Function.comp_def] at e
  rw [e] at hi
  apply (hf.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  have hp : f (p, g p) = 0 := (hu.self_of_nhds _).mpr rfl
  filter_upwards [hu, hf.eventually_apply_implicitFunction hn hi] with q uq eq
  exact ((uq _).mp (eq.trans hp)).symm

/-- Joint smoothness of parameterized inverse maps. -/
lemma contDiff_invFun {f : P → E → F}
    (hf : ContDiff ℝ n (uncurry f)) (hn : n ≠ 0)
    (hi : ∀ p x, (fderiv ℝ (f p) x).IsInvertible)
    (hb : ∀ p, Bijective (f p)) :
    ContDiff ℝ n (uncurry fun p => invFun (f p)) := by
  refine contDiff_iff_contDiffAt.mpr fun py => ?_
  apply contDiffAt_of_unique_zero
    (f := fun z => f z.1.1 z.2 - z.1.2) _ hn
  · simpa only [fderiv_sub_const] using hi py.1 _
  · refine Eventually.of_forall fun q x => sub_eq_zero.trans ?_
    have e := invFun_eq ((hb q.1).2 q.2)
    exact ⟨fun h => (hb q.1).1 (h.trans e.symm), fun h => h ▸ e⟩
  · exact ((hf.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd).contDiffAt

end InverseFunction

end

end OAI.Analysis.Calculus
