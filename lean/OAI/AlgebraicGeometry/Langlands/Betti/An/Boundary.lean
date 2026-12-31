module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Manifold
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.AlgebraicGeometry.Langlands.Betti.An.PolyNull
import OAI.AlgebraicGeometry.Langlands.Betti.An.Master
import OAI.AlgebraicGeometry.Langlands.Betti.An.Degree

/-!
# Analytic boundary
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open MvPolynomial

lemma normal (s : Smooth X.hom) : NormalP X.left :=
  (@NormalP.spec _ _ complexTest (inferInstanceAs (IsDomain ℂ)) (inferInstanceAs (IsIntegrallyClosed ℂ))).smooth s

lemma domain_axis (s : Smooth X.hom) (x : X.left.Pt) :
    ∃ (n : ℕ) (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (z : Fin n → A),
      OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) ∧ Axis z ∧ IsDomain A := by
  obtain ⟨n, A, f, z, o, ⟨y, rfl⟩, h⟩ := exists_axis s x
  have norm := (normal s).openImm o
  obtain ⟨U, O, M, H⟩ := norm.exists_preirreducible y
  obtain ⟨a, ⟨t, rfl⟩, k⟩ := exists_shrink O M
  have hi := H.preimage (shrink_open a).pt
  rw [Set.eq_univ_of_forall (s := ptMap (shrink a).left ⁻¹' U)
    (fun _ ↦ k (Set.mem_range_self _))] at hi
  have : PreirreducibleSpace (ofAlg (Away a)).left.Pt := ⟨hi⟩
  have hc : ConnectedSpace (ofAlg (Away a)).left.Pt := { toNonempty := ⟨t⟩ }
  exact ⟨n, .of ℂ (Away a), shrink a ≫ f, _, (shrink_open a).comp o,
    ⟨t, ptMap_comp _ _ _⟩, h.restrict (φ := aw a) (shrink_open a).etale,
    (norm.openImm (shrink_open a)).domain hc⟩

section
variable (s : Smooth X.hom) {U : Set X.left.Pt} (o : IsOpen U) (d : Dense U)
include s o d

lemma avoids (x : An X) :
    ∃ (n : ℕ) (p : An X → V n) (g : Box n),
      (∀ {m}, AG.PureDim X.left m → n = m) ∧ IsoAt p x ∧ g ≠ 0 ∧
        ∀ᶠ t in 𝓝 x, t.pt ∉ U → eval (p t) g = 0 := by
  obtain ⟨n, A, f, z, O, m, h, dom⟩ := domain_axis s x.pt
  obtain ⟨y, rfl⟩ : x ∈ Set.range (map f) := by rw [range_map_open O]; exact m
  have := chart_ft s.locallyFinitePresentation.locallyFiniteType O
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := d.inter_open_nonempty _ O.isOpen ⟨_, m⟩
  obtain ⟨a, ha, l⟩ := exists_shrink (x := v) (o.preimage (continuous_ptMap f.left)) hv
  rw [shrink_range] at ha l
  have nz : a ≠ 0 := by
    change a ∉ ((toSpec A) v).asIdeal at ha
    intro e
    exact ha (by rw [e]; exact Ideal.zero_mem _)
  obtain ⟨g, ng, b⟩ := bad_values z h.pure a nz
  obtain ⟨p, i, e⟩ := extend_axis h O y
  refine ⟨_, p, g, fun {_} w ↦ h.dimension O s w y.pt, i, ng, ?_⟩
  rw [← (localIso_open O).map_nhds y, eventually_map]
  refine .of_forall fun t ht ↦ ?_
  rw [show p (map f t) = vector z t from congrFun e t]
  exact b t (by_contra fun w ↦ ht (l (a := t.pt) w))

public lemma dense : Dense ((pt : An X → _) ⁻¹' U) := by
  intro x
  obtain ⟨_, p, g, _, i, ng, b⟩ := avoids s o d x
  have h := poly_dense ng (p x)
  rw [mem_closure_iff_frequently, ← i.map_nhds, frequently_map] at h
  rw [mem_closure_iff_frequently]
  exact (h.and_eventually b).mono (fun _ ⟨nz, e⟩ ↦ by_contra (mt e nz))

lemma boundary {n : ℕ} (w : AG.PureDim X.left n) :
    PatchNull n ((pt : An X → _) ⁻¹' U)ᶜ := by
  refine local_null _ (fun x _ ↦ ?_)
  obtain ⟨m, p, g, N, i, ng, b⟩ := avoids s o d x
  obtain rfl := N w
  exact ⟨p, _, i, poly_null ng, b⟩

end

variable {n : ℕ}

lemma clear_normal (s : Smooth X.hom) [IrreducibleSpace X.left.Pt] : Clear X := by
  intro A f o x
  have : PreirreducibleSpace (ofAlg A).left.Pt := o.pt.preirreducibleSpace
  have hc : ConnectedSpace (ofAlg A).left.Pt := { toNonempty := ⟨x⟩ }
  exact ((normal s).openImm o).domain hc

public lemma cusp (ss : SS X) (c : ConnectedSpace X.left.Pt)
    (d : AG.PureDim X.left n) : Cusp (An X) n := by
  have := (normal ss.smooth).irreducible c
  obtain ⟨M⟩ := master ss.smooth d ss.finiteType.quasiCompact (clear_normal ss.smooth)
  let g i (x : An (ofAlg M.A)) := x.value (M.g i)
  have := M.finite
  have := M.domain
  have := chart_ft ss.finiteType.locallyFiniteType M.chart
  have nz (i) (x) : g i x ≠ 0 := ((M.units i).map x.value).ne_zero
  refine (show CuspData n (map M.f) g from
    ⟨localIso_open M.chart, map_injective M.chart.mono, ?_, fun _ ↦ holo_value _, nz, ?_, ?_, ?_⟩).cusp
  · rw [range_map_open M.chart]
    exact boundary ss.smooth M.chart.isOpen M.dense d
  · refine isProperMap_of_comp_of_t2 ?_ continuous_fst (closed_vector M.gen).isProperMap
    exact (continuous_vector M.g).prodMk (continuous_pi fun i ↦ (continuous_value _).inv₀ (nz i))
  · intro x
    obtain ⟨B, t, z, φ, k, O, m, h, E, w⟩ := M.axes x.pt
    obtain ⟨y, rfl⟩ : x ∈ Set.range (map t) := by rw [range_map_open O]; exact m
    obtain ⟨p, i, e⟩ := extend_axis h O y
    refine ⟨p, i, k, .of_forall ?_⟩
    rintro _ u rfl j
    rw [← E, map_comp]
    exact (congrFun (congrFun e (map (spAlg φ) u)) j).trans (congrArg u.value (congrFun w j))
  · intro k
    obtain ⟨p, m, h, b⟩ := generic_bound (M.g ∘ k) M.pure
    exact DegreeBound.of_total m ((poly_dense h).mono (fun v ↦ b v))

end OAI.AlgebraicGeometry.Langlands.Betti.An
