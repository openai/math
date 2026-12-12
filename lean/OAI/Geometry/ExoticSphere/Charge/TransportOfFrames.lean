import OAI.Geometry.ExoticSphere.Charge.PhasedTangles

/-!
An isotopy of placements transports a phased tangle while controlling the germ along its frame.
-/

/-! ## Moving with a fixed frame -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.FramedFamily Skein.EnhancedSewing Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.PhasedTangle hiding Fiber

variable {M N : Manifold.Collars.CollaredPiece 2}

variable {X Y : Manifold.Collars.OrientedManifold 3}

theorem carry_germ (e f : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold)
    (g : ∀ x ∈ TangleCategory.support w, e.f =ᶠ[𝓝 x] f.f) : pushFrame e w = pushFrame f w := by
  have a := PushesFrame.canonical e w
  have b := PushesFrame.canonical f w
  have s : TangleCategory.support (pushFrame e w) = TangleCategory.support (pushFrame f w) := by
    rw [a.supp_eq, b.supp_eq]
    exact image_congr fun x hx => (g x hx).self_of_nhds
  funext y
  by_cases h : y ∈ TangleCategory.support (pushFrame e w)
  · obtain ⟨x, hx, rfl⟩ := a.supp_eq ▸ h
    apply (placeHere e _).cancel.mp
    rw [a.back']
    refine (congrFun b.back' x).symm.trans ?_
    exact (pullFrame_congr _ (g x hx).symm).self_of_nhds
  exact (zero_of_off h).trans (zero_of_off (s ▸ h)).symm

theorem carry_fixed (e : Manifold.Collars.OrientedEmbedding X X) (w : Frame X.toOpenManifold)
    (fix : ∀ x ∈ TangleCategory.support w, e.f =ᶠ[𝓝 x] id) : pushFrame e w = w := by
  rw [carry_germ e (.refl _) w fix]
  exact (PushesFrame.canonical _ w).unique ⟨pullFrame_id w, fun x h => (h ⟨x, rfl⟩).elim⟩

variable {S : PhasedCategories}

private lemma sep (e : Manifold.Collars.OrientedEmbedding M.inside M.inside) :
    Pairwise (fun _ _ : Unit => Disjoint (range e.f) (range e.f)) :=
  fun _ _ h => (h (Subsingleton.elim _ _)).elim

private local instance : T2Space R.X := inferInstanceAs (T2Space ℝ)

lemma PhaseInvariance.transport_along_isotopy (r : PhaseInvariance S)
    (x : PhasedTangles.PhasedTangle M)
    (e : ℝ → Manifold.Collars.OrientedEmbedding M.inside M.inside) (wide : PlacesFamilyOn R
        (Icc 0 1 : Set ℝ) e)
    (he : (e 0).f = id) :
    ∃ z : PhasedTangles.PhasedTangle M, PhasedTangles.Retracts S x z ∧
      PushesFrame (e 1) x.frame z.frame ∧
      tsupport z.field ⊆ (e 1).f '' tsupport x.field := by
  let z (t) : PhasedTangles.PhasedTangle M :=
    pushforward .lifted (fun _ : Unit => M) M (fun _ => e t) (sep _) (fun _ => x)
  have p :=
    r.equivalent_endpoints z (pushforward_wide (P := R) (J := Unit)
        (show IsCompact (Icc 0 1 : Set ℝ) from isCompact_Icc) .lifted (fun t _ => e t)
    (fun t => sep (e t)) (fun _ => wide) (fun _ => x))
  have o (t) : placedFamily .lifted (fun _ : Unit => M) M (fun _ => e t) (fun _ => x) (z t) :=
    pushforward_placedFamily ..
  have eq : z 0 = x := by
    have f := (o 0).frame ()
    have u := (o 0).phase ()
    rw [he, pullFrame_id] at f
    rw [he, comp_id] at u
    exact PhasedTangle.ext f u
  have c : PushesFrame (e 1) x.frame (z 1).frame :=
    ⟨(o 1).frame (), fun y h => ((o 1).off y (fun _ => h)).1⟩
  refine ⟨z 1, eq ▸ p, c, closure_minimal ?_
    (x.compact_support.image (e 1).embedding.continuous).isClosed⟩
  intro y hy
  by_contra h
  apply hy
  have fw : y ∉ TangleCategory.support (z 1).frame := by
    rw [c.supp_eq]
    rintro ⟨v, hv, rfl⟩
    exact h ⟨v, subset_closure (fun he => hv (congrArg Fiber.frame he)), rfl⟩
  refine Fiber.ext (zero_of_off fw) ?_
  by_cases g : y ∈ range (e 1).f
  · obtain ⟨v, rfl⟩ := g
    exact (congrFun ((o 1).phase ()) v).trans (congrArg Fiber.phase
      (x.field_zero (fun hv => h ⟨v, hv, rfl⟩)))
  exact ((o 1).off y (fun _ => g)).2

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere
