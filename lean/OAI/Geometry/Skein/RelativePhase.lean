import OAI.Geometry.Skein.SeparatingCut.ParallelTori
import OAI.Geometry.Skein.SeparatingCut.PhasedPairing

/-!
When phases lift and the seam is connected, equal underlying representatives admit a change of phase
fixed near a common cut. This identifies the cap classes obtained after an isotopy of the
intervening cylinder.
-/

/-! ## Same one-face relative lift class -/

namespace OAI.Geometry.Skein.ChartIsotopy

open scoped Function ContDiff _root_.Topology _root_.Manifold DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut SeparatingCut.Phases
noncomputable section

variable {S : Ambient}

private lemma isPreconnected_height_preimage {P : Set ℝ} [PreconnectedSpace S.Y]
    (t : IsPreconnected P)
   (d : P ⊆ SeparatingCut.collarInterval) : IsPreconnected (S.height ⁻¹' P) := by
 have e : (P ×ˢ (univ : Set S.Y)) ⊆ S.collar.source := fun x i => S.collar_source.symm ▸ d i.1
 have j : S.collar '' (P ×ˢ univ) = S.height ⁻¹' P := by
    ext x; constructor; · rintro ⟨z, i, rfl⟩; change S.height (S.collar z) ∈ P; exact (S.collar_height _ (e i)).symm ▸ (show _ from i.1)
    intro p; have m : x ∈ S.collar.target := S.collar_target.symm ▸ d p; exact ⟨S.collar.symm x, ⟨(S.height_symm m) ▸ p, trivial⟩, S.collar.apply_symm_apply m⟩
 rw [← j]; exact (t.prod isPreconnected_univ).image _ (S.collar.continuousOn.mono e)

variable [ConnectedSpace S.Y]

private lemma exists_relative_phase {F G : PhasedClosedFilling S} {m : Cut S}
    {l : PhasedBoundary m.face} (θ : S.X→ℝ) (a : ContinuousOn θ F.rep.puncturedSlab)
    (e : EqOn ((Circle.exp ∘ θ)*F.u) G.u F.rep.puncturedSlab) (h : F.CanCut l) (v : G.CanCut l) :
    ∃ ξ, ContinuousOn ξ F.rep.puncturedSlab ∧ PhasedFilling.ZeroNearBoundary m.face ξ ∧
      EqOn ((Circle.exp∘ξ)*F.u) G.u F.rep.puncturedSlab := by
 let Q : Set S.X := S.height ⁻¹' {m.time}
 have mem (x) (p : x ∈ Q) : F.rep.puncturedSlab ∈ 𝓝 x := h.raw.puncturedSlab_mem p
 have near (x) (p : x ∈ Q) : (Circle.exp ∘ θ) =ᶠ[𝓝 x] 1 := by
   filter_upwards [mem x p, (h.seen x p).trans (v.seen x p).symm] with y g c
   change Circle.exp _ = 1; exact mul_right_cancel ((e g).trans (c.symm.trans (one_mul _).symm))
 have prep :=
   isPreconnected_height_preimage (S := S) (isPreconnected_singleton : IsPreconnected
       ({m.time} : Set ℝ)) (singleton_subset_iff.mpr m.wide)
 have inc : Q ⊆ F.rep.puncturedSlab := fun x p => mem_of_mem_nhds (mem x p)
 let p : S.X := S.collar ((m.time), Classical.choice (show Nonempty S.Y from inferInstance))
 have hp : p ∈ Q := S.collar_height _ (S.collar_source.symm ▸ m.wide)
 refine ⟨fun w => θ w-θ p, a.sub continuousOn_const, ?_, fun y yt => ?_⟩
 · have ctrl : {x : S.X}→ x ∈ Q→ θ x = θ p := fun {x} y => by
      apply Circle.isCoveringMap_exp.constOn_of_comp (by exact prep) (a.mono inc) _ y hp
      intro x u z v; exact ((near x u).self_of_nhds).trans ((near z v).self_of_nhds).symm
   intro x hx
   obtain ⟨B, t, vB, b⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (θ p)
   have bp : ∀ᶠ w in 𝓝 x, θ w ∈ B :=
       ((a x (inc hx)).continuousAt (mem x hx)).eventually (t.mem_nhds ((ctrl hx).symm ▸ vB))
   filter_upwards [near x hx, bp] with z lambdae t
   change θ z-θ p = 0; apply sub_eq_zero.mpr; apply b t vB; exact lambdae.trans ((near p hp).self_of_nhds).symm
 have w : Circle.exp (θ p) = 1 := (near p hp).self_of_nhds
 have e' : Circle.exp (θ y)*F.u y = G.u y := e yt
 simpa [Circle.exp_sub, w] using e'

lemma exists_relative_phaseChange (u : PhaseLiftability S) {F G : PhasedClosedFilling S} {m : Cut S}
    (l : PhasedBoundary m.face)
    (t : F.rep = G.rep) (h : F.CanCut l) (v : G.CanCut l) : ∃ x : PhasedFilling.PhaseChange F G,
      PhasedFilling.ZeroNearBoundary m.face x.θ := by
 have ph := G.phase;rw [← t] at ph
 obtain ⟨θ, r, z⟩ := compare_of_logs (u.logs F.rep) F.phase ph
 obtain ⟨ξ, r', q, z'⟩ := exists_relative_phase θ r z h v
 exact ⟨⟨t, ξ, r', PhasedFilling.quiet_lo _, PhasedFilling.quiet_hi _, z'⟩, q⟩

lemma capClasses_eq (u : PhaseLiftability S) {m : Cut S} (l : PhasedBoundary m.face)
    (a b : PhasedFilling l (PhasedBoundary.high S)) (p q : PhasedFilling (PhasedBoundary.low S) l)
      (r : a.rep = b.rep) (t : p.rep = q.rep) :
    a.cls = b.cls ∧ p.cls = q.cls := by
 let x := a.glue p; let y := b.glue q
 obtain ⟨w, h⟩ :=
   exists_relative_phaseChange u l (F := x) (G := y)
     (by simp only [x, y, PhasedFilling.glue_rep, r, t]) (a.glue_ready p) (b.glue_ready q)
 exact ⟨a.cls_glue_upper p |>.symm.trans ((PhasedFilling.cls_phaseChange
         (w.upper (a.glue_ready p) (b.glue_ready q) h)).trans (b.cls_glue_upper q)),
  a.cls_glue_lower p |>.symm.trans ((PhasedFilling.cls_phaseChange (w.lower (a.glue_ready p) (b.glue_ready q) h)).trans (b.cls_glue_lower q))⟩

theorem glue_eq_of_isotopy (p : PhaseLiftability S) {i j : Cut S} {a : PhasedBoundary i.face}
    {b : PhasedBoundary j.face} {f g : PhasedFilling a b}
    {m : PositiveDiffeomorph S} (t : m.IsotopicIn (S.gap i.time j.time))
      (r : (f.push m t.within).rep = g.rep)
    (k : PhasedFilling (PhasedBoundary.low S) a) (z : PhasedFilling b (PhasedBoundary.high S)) :
      (z.glue f).cls = (z.glue g).cls ∧ (f.glue k).cls = (g.glue k).cls := by
  let v := f.push m t.within
  have hh : v.rep = g.rep := r
  have l : v.cls = f.cls := (PhasedFilling.cls_move _ m t).symm
  have u :=
    (capClasses_eq p a (z.glue v) (z.glue g) k k (by simp only [PhasedFilling.glue_rep, hh]) rfl).1
  have w :=
    (capClasses_eq p b z z (v.glue k) (g.glue k) rfl (by simp only [PhasedFilling.glue_rep, hh])).2
  simp_rw [← gluePhased_cls, l] at *
  exact ⟨u, w⟩

end

end OAI.Geometry.Skein.ChartIsotopy
