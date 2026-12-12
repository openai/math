module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Criterion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Generation by neighborhoods

If H is locally dense in a group, any neighborhood of 1 in H
generates (up to closure) the connected component. Consequently,
for a matrix representation with image on the component spanning,
the image of the neighborhood spans.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open Filter _root_.Topology Matrix Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} {E : Set G}

lemma propagate (h1 : 1 ∈ E) (hc : IsPreconnected E) (hd : E ⊆ closure (H : Set G))
    (P : H → Prop) (p1 : P 1) (pe : ∀ᶠ g in 𝓝 (1 : H), ∀ h, P h → P (h*g)) :
    E ⊆ closure (Subtype.val '' {x | P x}) ∧ ∀ x : H, x.val ∈ E → P x := by
  rw [nhds_subtype (H : Set G)] at pe
  obtain ⟨u, hu, he⟩ := pe
  let A := closure (Subtype.val '' {x | P x})
  let B := closure (Subtype.val '' {x | ¬ P x})
  have cover : E ⊆ A ∪ B := by
    unfold A B
    rw [← closure_union, ← image_union]
    exact hd.trans <| closure_mono fun x hx =>
      ⟨⟨x,hx⟩,em (P ⟨x,hx⟩), rfl⟩
  have notB {x} (hx : x ∈ E) (xb : x ∈ B) : False := by
    obtain ⟨y, -, ya, yb⟩ := isPreconnected_closed_iff.mp hc A B
      isClosed_closure isClosed_closure cover
      ⟨1,h1,subset_closure ⟨1,p1,rfl⟩⟩ ⟨x,hx,xb⟩
    obtain ⟨s, hs, t, ht, sub⟩ := mem_nhds_prod_iff.mp <|
      (continuous_fst.inv.mul continuous_snd).continuousAt (x := (y,y)) (U := u)
        (by simpa using hu)
    obtain ⟨_,ha,a,hpa,rfl⟩ := mem_closure_iff_nhds.mp ya s hs
    obtain ⟨_,hb,b,hpb,rfl⟩ := mem_closure_iff_nhds.mp yb t ht
    have hh : (a⁻¹*b).val ∈ u := sub (a := (a.val,b.val)) ⟨ha,hb⟩
    exact hpb (by simpa using he (a := a⁻¹*b) hh a hpa)
  exact ⟨fun _ hx => (cover hx).resolve_right (notB hx),
    fun x hx => of_not_not fun h => notB hx (subset_closure ⟨x,h,rfl⟩)⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma span_nhds (h1 : 1 ∈ E) (hc : IsPreconnected E) (hd : E ⊆ closure (H : Set G))
    (r : G →* Matrix n n ℂ) (cont : Continuous r) (span : Submodule.span ℂ (r '' E) = ⊤)
    {x : H} {s : Set H} (hs : s ∈ 𝓝 x) :
    Submodule.span ℂ ((r ∘ Subtype.val) '' s) = ⊤ := by
  classical
  let V (u : Set H) := Submodule.span ℂ ((r ∘ Subtype.val) '' u)
  have ex : ∃ d : ℕ, ∃ u ∈ 𝓝 x, u ⊆ s ∧ Module.finrank ℂ (V u) = d :=
    ⟨_,s,hs,subset_rfl,rfl⟩
  obtain ⟨u,hu,us,min⟩ := Nat.find_spec ex
  obtain ⟨a,ha,b,hb,sub⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.mul continuous_snd).continuousAt (x := (x,1)) (U := u) (by simpa)
  have mul {y z : H} (hy : y ∈ a) (hz : z ∈ b) : y*z ∈ u :=
    sub (a := (y,z)) ⟨hy,hz⟩
  have au : a ⊆ u := fun y hy => by simpa using mul hy (mem_of_mem_nhds hb)
  have eq : V a = V u := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (image_mono au))
    (min.le.trans (Nat.find_min' ex ⟨a,ha,au.trans us,rfl⟩))
  have mem {y : H} (hy : y ∈ u) : r y ∈ V u := Submodule.subset_span ⟨_,hy,rfl⟩
  let P (g : H) := r x * r g ∈ V u
  have p1 : P 1 := by simpa [P] using mem (mem_of_mem_nhds hu)
  have pe : ∀ᶠ g in 𝓝 (1 : H), ∀ h, P h → P (h*g) := by
    filter_upwards [hb] with g hg h hh
    have le : V u ≤ (V u).comap (LinearMap.mulRight ℂ (r g)) := by
      refine eq.ge.trans <| Submodule.span_le.mpr ?_
      rintro _ ⟨y,hy,rfl⟩
      change r y * r g ∈ V u
      rw [← map_mul]
      exact mem (mul hy hg)
    change r x * r (h.val*g.val) ∈ V u
    rw [map_mul, ← mul_assoc]
    exact le hh
  have inc : E ⊆ {g | r x * r g ∈ V u} :=
    (propagate h1 hc hd P p1 pe).1.trans <| closure_minimal
      (image_subset_iff.mpr subset_rfl)
      ((V u).closed_of_finiteDimensional.preimage (continuous_const.mul cont))
  have full : ⊤ ≤ (V u).comap (LinearMap.mulLeft ℂ (r x)) := by
    refine span.ge.trans <| Submodule.span_le.mpr ?_
    rintro _ ⟨g,hg,rfl⟩
    exact inc hg
  apply top_unique
  refine le_trans ?_ (Submodule.span_mono (image_mono us))
  intro z hz
  have : r x * (r x.val⁻¹ * z) ∈ V u := full (show r x.val⁻¹ * z ∈ ⊤ from trivial)
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at this

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
