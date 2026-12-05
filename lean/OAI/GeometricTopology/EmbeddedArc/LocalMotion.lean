module

public import OAI.GeometricTopology.EmbeddedArc.Approximation
public import OAI.GeometricTopology.EmbeddedArc.Transport

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding Module
open scoped ContDiff NNReal unitInterval
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {f : ℝ → E} {U L Z : Set E} {P : Set ℝ}

-- Fixed positions
abbrev fixedLocus (P : Set ℝ) : Set parameterPlane :=
    {0} ×ˢ parameterInterval ∪ parameterInterval ×ˢ P
omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem eventually_mapsTo {f : parameterPlane → E} {z : parameterPlane → ℝ} (h : ContDiff ℝ ∞ f)
    (d : ContDiff ℝ ∞ z) {S : Set parameterPlane} {V : Set E}
   (s : IsCompact S) (u : IsOpen V) (p : MapsTo f S V) : ∀ᶠ r in 𝓝 0, MapsTo (perturb f z r) S V := by
 suffices e : ∀ᶠ r in 𝓝 0,∀y∈S, perturb f z r y∈V from e.mono (fun r v=> fun _ => v _)
 refine s.eventually_forall_of_forall_eventually (fun y d' => ?_)
 exact (ArcPerturbation.smooth_family h d).continuous.continuousAt.preimage_mem_nhds (x := ((0 : E × E), y))
   (u.mem_nhds (by simpa [perturb] using p d'))

/-- Isolate generic positions, including the rail through the fixed loops. -/
theorem smooth_run (p : SmoothArc f) {F : parameterPlane → E} (n : 3 < finrank ℝ E)
    (t : P ⊆ parameterInterval) (u : IsCompact P)
    (o : IsOpen U) (k : IsOpen Z) (l : CurveUnion E L)
    (fL : MapsTo f (parameterInterval \ P) Lᶜ) (c : ContinuousOn F parameterSquare) (v : MapsTo F parameterSquare U)
    (start : EqOn F (f ∘ Prod.snd) (fixedLocus P)) (stop : MapsTo F terminalEdge Z) :
    ∃ q : SmoothHomeomorph E, q.SupportedIn (U\L) ∧ MapsTo (q ∘ f) parameterInterval Z := by
 classical
 let MeridianCollar := fixedLocus P
 have I' : MeridianCollar ⊆ parameterSquare := union_subset (Set.prod_mono (singleton_subset_iff.mpr start_tick) Subset.rfl) (Set.prod_mono Subset.rfl t)
 have cc : IsCompact MeridianCollar := (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod u)
 obtain ⟨G, h, H, b, T⟩ := exists_relative_approximation cc I' (fun x y => (SmoothNear.of contDiff_snd).comp (p.smoothNear _ (I' y).2)) start c v o stop k
 obtain ⟨S, U', J, K, M⟩ := exists_open_between_and_isCompact_closure cc (U := interior {x| G x = f x.2}) isOpen_interior (subset_interior_iff_mem_nhdsSet.mpr H)
 obtain ⟨e, m, w,-⟩ := M.isClosed.isOpen_compl.exists_contDiff_support_eq (n :=⊤)
 let z (x : parameterPlane) := e x^2; have W : ContDiff ℝ ∞ z := w.pow 2
 have Y : ∀ᶠ r in 𝓝 0, MapsTo (perturb G z r) parameterSquare U ∧ MapsTo (perturb G z r) terminalEdge Z := (eventually_mapsTo h W isCompact_square o b).and (eventually_mapsTo h W isCompact_terminalEdge k T)
 obtain ⟨r, h', m'⟩ := ArcPerturbation.exists_regular_injective_perturbation h W n L l Y
 let g := Function.curry (perturb G z r); change ∀ y ∈ support z, _ at m'
 change MapsTo (perturb G z r) parameterSquare U ∧ MapsTo (perturb G z r) terminalEdge Z at h'
 have z0 (x : parameterPlane) : x ∉ support z ↔ x ∈ closure S := by rw [not_congr (show x ∈ support z ↔ x ∈ support e from by simp [mem_support, z]), m]; simp
 have agree (x y) (t0 : (x, y) ∉ support z) : g x y = f y ∧ deriv (g x) y = deriv f y := by
   have t1 := K (z0 (x, y) |>.1 t0)
   obtain ⟨j, J⟩ := ArcPerturbation.perturbation_eq_of_zero h w (x, y) (m ▸ (show (x, y) ∉ (closure S)ᶜ from by simpa [← z0] using t0)) r
   refine ⟨j.trans (show G (x, y) = f y from (show (x, y) ∈ {x| G x = f x.2} from interior_subset t1)), J.trans ?_⟩
   apply EventuallyEq.deriv_eq; exact ((show Continuous (fun y : ℝ => (x, y)) from by fun_prop).continuousAt.preimage_mem_nhds
     (mem_interior_iff_mem_nhds.mp t1))
 have d (x) (u : x ∈ parameterInterval) : SmoothArc (g x) := by
   have c0 : ContDiff ℝ ∞ (g x) := (ArcPerturbation.smooth_perturb h W r).comp (f := fun y => (x, y)) (contDiff_const.prodMk contDiff_id)
   refine ⟨fun _ _ => SmoothNear.of c0, fun y w => ?_, fun y b z0 k e =>?_⟩
   · by_cases z : (x, y) ∈ support z
     · exact (m' _ z).2.1
     rw [(agree x y z).2]; exact p.deriv_ne_zero _ w
   by_cases t : (x, y) ∈ support z
   · exact (m' _ t).2.2 z0 e
   by_cases s : (x, z0) ∈ support z
   · exact ((m' _ s).2.2 y e.symm).symm
   exact p.injective b k (((agree _ _ t).1.symm.trans e).trans (agree _ _ s).1)
 obtain ⟨W0, R,-, O, A, D, Z'⟩ := generalized_tube_lemma isCompact_Icc u U' (show parameterInterval ×ˢ P ⊆ S from subset_union_right.trans J)
 have A' (x) (t : x ∈ parameterInterval) : g 0 x = f x := (agree 0 x ((z0 _).2 (subset_closure (J (Or.inl ⟨rfl, t⟩))))).1
 obtain ⟨q, Hw, H⟩ := CanSlide.slide_endpoints (f := g) (P := parameterInterval ∩ Rᶜ) (U := U\L) (o.sdiff l.compact.isClosed)
    (fun _ _ => SmoothNear.of (show ContDiff ℝ ∞ _ from (ArcPerturbation.smooth_perturb h W r : ContDiff ℝ ∞ (uncurry g)))) (isCompact_Icc.inter_right O.isClosed_compl) inter_subset_left d
    (fun x a y e => ⟨h'.1 (show (x, y) ∈ parameterSquare from ⟨a, e.1⟩), by
      by_cases t : (x, y) ∈ support z; exact (m' _ t).1
      rw [(agree x y t).1]; exact fL (show y ∈ parameterInterval \ P from ⟨e.1, fun p => e.2 (D p)⟩)⟩)
    (fun x d t e => (agree _ _ ((z0 _).2 (subset_closure (Z' (show (x, t) ∈ _ from ⟨A d, Classical.byContradiction (fun y => e.2 ⟨e.1, y⟩)⟩))))).1.trans (A' _ e.1).symm)
 refine ⟨q, Hw, fun x h =>?_⟩; rw [comp_apply,← A' x h, H x h]; exact h'.2 (show ((1 : ℝ), x) ∈ terminalEdge from ⟨rfl, h⟩)
end
end GeometricTopology.EmbeddedArc

end

end OAI
