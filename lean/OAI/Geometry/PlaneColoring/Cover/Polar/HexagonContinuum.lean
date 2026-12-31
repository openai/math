module

public import OAI.Geometry.PlaneColoring.LocalCoverGeometry
public import OAI.GeometricTopology.Continuum.Unicoherence
import Mathlib.Analysis.Convex.Contractible

/-!
# Polar Hex: forcing a continuum through a crown
-/

open OAI.GeometricTopology.Continuum

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

namespace Polar

lemma cut {p : Palette} {e} (hc : PaletteConnected p e) (P : Color → Prop)
    (hp : ∃ a ∈ p, P a) (hn : ∃ b ∈ p, ¬ P b) :
    ∃ a ∈ p, ∃ b ∈ p, e a b ∧ P a ∧ ¬ P b := by
  classical
  obtain ⟨a,ha,hpa⟩ := hp
  obtain ⟨b,hb,hpb⟩ := hn
  obtain ⟨c,hc,d,hd,he⟩ := hc (p.filter P) (Finset.filter_subset ..)
    ⟨_,Finset.mem_filter.mpr ⟨ha,hpa⟩⟩ ⟨b,by simp [hb,hpb]⟩
  obtain ⟨hc,hpc⟩ := Finset.mem_filter.mp hc
  obtain ⟨hd,hpd⟩ := Finset.mem_sdiff.mp hd
  exact ⟨_,hc,_,hd,he,hpc,fun h => hpd (Finset.mem_filter.mpr ⟨hd,h⟩)⟩

section
variable {X : Type*} [TopologicalSpace X] {f : X → ℂ} {P : X → Color → Prop}

lemma open_pure (hf : Continuous f)
    (h : ∀ x a, a ∈ H.M (f x) → ∀ᶠ y in 𝓝 x, P x a ↔ P y a) :
    IsOpen {x | ∀ a ∈ H.M (f x), P x a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ a ∈ H.M (f y), P y a
  rw [eventually_all]
  intro a
  by_cases ha : a ∈ H.M (f x)
  · exact (h _ _ ha).mono fun _ he _ => he.mp (hx _ ha)
  exact (hf.continuousAt.eventually (H.eventually_M_subset (f x))).mono
    fun _ hs hy => (ha (hs hy)).elim

lemma invariant [PreconnectedSpace X] (hf : Continuous f)
    (h : ∀ x a, a ∈ H.M (f x) → ∀ᶠ y in 𝓝 x, P x a ↔ P y a)
    (hstep : ∀ x a b, H.Edge (f x) a b → P x a → P x b)
    (hinit : ∃ x, ∃ a ∈ H.M (f x), P x a) :
    ∀ x, ∀ a ∈ H.M (f x), P x a := by
  let U := {x | ∀ a ∈ H.M (f x), P x a}
  have hall {x} (hp : ∃ a ∈ H.M (f x), P x a) : x ∈ U := by
    intro b hb
    by_contra hn
    obtain ⟨_,_,_,_,he,ha,hb⟩ := cut (H.edge_connected (f x)) _ hp ⟨_,hb,hn⟩
    exact hb (hstep _ _ _ he ha)
  have hopen : IsOpen Uᶜ := by
    have eq : Uᶜ = {x | ∀ a ∈ H.M (f x), ¬ P x a} := by
      ext x
      refine ⟨fun hx a ha hp => hx (hall ⟨_,ha,hp⟩), fun hx hu => ?_⟩
      obtain ⟨a,ha⟩ := H.M_nonempty (f x)
      exact hx _ ha (hu _ ha)
    rw [eq]
    exact open_pure hf fun x a ha => (h x a ha).mono fun _ => not_congr
  have hu : IsClopen U := ⟨isOpen_compl_iff.mp hopen, open_pure hf h⟩
  obtain ⟨x,hx⟩ := hinit
  exact fun y => (hu.eq_univ ⟨x,hall hx⟩).ge (mem_univ y)

end

private lemma barrier {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hs : ∀ r, (s,r) ∈ U) (ht : ∀ r, (t,r) ∉ U) :
    ∃ K, K ⊆ frontier U ∧ IsPreconnected K ∧ ∀ r, ∃ u, (u,r) ∈ K := by
  let V := connectedComponentIn U (s,0)
  let B := connectedComponentIn Vᶜ (t,0)
  obtain ⟨-,hf,hc⟩ := full_component (U := V) ho.connectedComponentIn
    isPreconnected_connectedComponentIn (t,0)
  refine ⟨frontier B,hf.trans component_frontier,hc,?_⟩
  intro r
  have vert (u : ℝ) (W) (hu : ∀ r, (u,r) ∈ W) :
      (u,r) ∈ connectedComponentIn W (u,0) := by
    have hh : IsPreconnected (range fun z : ℝ => (u,z)) :=
      isPreconnected_range (continuous_const.prodMk continuous_id')
    exact hh.subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.mpr hu) (mem_range_self r)
  have hs' : (s,r) ∈ Bᶜ := fun h => connectedComponentIn_subset Vᶜ _ h (vert s U hs)
  have ht' : (t,r) ∈ B := vert _ _ fun r h => ht r (connectedComponentIn_subset U _ h)
  have hor : IsPreconnected (range fun z : ℝ => (z,r)) :=
    isPreconnected_range (continuous_id'.prodMk continuous_const)
  have cov : univ ⊆ closure B ∪ closure Bᶜ := fun _ _ =>
    (em _).imp (fun h => subset_closure h) (fun h => subset_closure h)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := isPreconnected_closed_iff.mp hor _ _
    isClosed_closure isClosed_closure ((subset_univ _).trans cov)
    ⟨_,mem_range_self t,subset_closure ht'⟩ ⟨_,mem_range_self s,subset_closure hs'⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨_,hu⟩

@[expose] def atRay (x : ℂ) (r t : ℝ) := x + r • ray t

lemma dist_atRay (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (t) : dist (atRay x r t) x = r := by
  simp [atRay, dist_eq_norm, abs_of_nonneg hr]

lemma eventually_polar {P : ℂ → Prop} (h : ∀ᶠ y in 𝓝[≠] x, P y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, P (atRay x r t) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr t
  have hd := dist_atRay x hr.1.le t
  exact hsub ⟨Metric.mem_ball.mpr (hd.trans_lt hr.2), dist_pos.mp (hd.symm ▸ hr.1)⟩

/-- If a predicate splits the palettes and two rays force different
outcomes, we get a connected set approaching the crown where we always
have a crossing edge. The predicate may also depend on (lifted) direction,
as long as it locally doesn't change where relevant. -/
lemma hex (P : ℝ → Color → Prop) (Q : ℂ → Prop)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ H.M (atRay x r s), P s a)
    (ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ H.M (atRay x r t), ¬ P t a)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u, let y := atRay x r u
      (∀ a ∈ H.M y, ∀ᶠ v in 𝓝 u, P u a ↔ P v a) ∧
      (∀ a b, H.Edge y a b → P u a → ¬ P u b → Q y)) :
    ∃ K, IsPreconnected K ∧ x ∈ closure K ∧ (closure K).Nontrivial ∧ ∀ y ∈ K, Q y := by
  obtain ⟨R,hR,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((hs.and ht).and h)
  let r := fun z => min R (Real.exp z)
  have hr z : r z ∈ Ioc 0 R := ⟨lt_min hR (Real.exp_pos _), min_le_left ..⟩
  let f := fun z : ℝ × ℝ => atRay x (r z.2) z.1
  have hf : Continuous f := continuous_const.add
    ((continuous_const.min continuous_snd.rexp).smul (continuous_ray.comp continuous_fst))
  let U := {z | ∀ a ∈ H.M (f z), P z.1 a}
  let V := {z | ∀ a ∈ H.M (f z), ¬ P z.1 a}
  have he z a (ha : a ∈ H.M (f z)) : ∀ᶠ w in 𝓝 z, P z.1 a ↔ P w.1 a :=
    continuous_fst.continuousAt.eventually (((hsub (hr z.2)).2 z.1).1 _ ha)
  have ho : IsOpen U := open_pure hf he
  have hv : IsOpen V := open_pure hf fun _ _ ha => (he _ _ ha).mono fun _ => not_congr
  have hdis : V ⊆ Uᶜ := by
    intro z hz hu
    obtain ⟨a,ha⟩ := H.M_nonempty (f z)
    exact hz _ ha (hu _ ha)
  obtain ⟨K,hK,hc,hspan⟩ := barrier (s := s) (t := t) ho
    (fun z => (hsub (hr z)).1.1) (fun z => hdis (hsub (hr z)).1.2)
  have hd z : dist (f z) x = r z.2 := dist_atRay x (hr _).1.le _
  have hx : x ∈ closure (f '' K) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨u,hu⟩ := hspan (Real.log (ε/2))
    refine ⟨_,⟨_,hu,rfl⟩,?_⟩
    rw [dist_comm, hd]
    exact (min_le_right ..).trans_lt ((Real.exp_log (half_pos hε)).trans_lt (half_lt_self hε))
  refine ⟨_,hc.image f hf.continuousOn,hx,?_,?_⟩
  · obtain ⟨u,hu⟩ := hspan 0
    exact ⟨_,subset_closure ⟨_,hu,rfl⟩,_,hx,
      dist_pos.mp ((hd _).symm ▸ (hr _).1)⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hn : z ∉ U := fun h => (hK hz).2 (ho.interior_eq.ge h)
    have hn' : z ∉ V :=
      closure_minimal (fun _ h k => hdis k h) hv.isClosed_compl (hK hz).1
    simp [U,V] at hn hn'
    obtain ⟨_,_,_,_,he,ha,hb⟩ := cut (H.edge_connected _) _ hn' hn
    exact ((hsub (hr z.2)).2 z.1).2 _ _ he ha hb

end Polar

end OAI.Geometry.PlaneColoring.Cover
