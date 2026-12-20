module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Iter
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi

/-!
# Commuting geometric code with finite direct sums
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node

open Coding Function

variable {k : Type} [Field k] {d : ℕ} {X : Scheme.{0}}
  (N : Node k d X) (q : Setup d)
  {I : Type} [Finite I] (P : I → X.Mod)

def pi : (N.code q (ModSh.pi P)).Hom (Code.pi fun i => N.code q (P i)) :=
  .pi fun i => N.map q (ModSh.proj P i)

theorem pi_proj (j : Coding.Site d) (v : ModSh.pi P (N.point j)) :
    ((N.pi q P).cor j).f ((N.spot j).proj q.B _ v) =
      fun i => (N.spot j).proj q.B _ (v i) := rfl

theorem iso_pi : (N.pi q P).Iso := by
  refine ⟨(ModSh.piOver P _).bijective, fun j => ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v
    obtain ⟨v,rfl⟩ := (N.spot j).surj_proj q.B _ v
    rw [pi_proj]
    intro h
    choose w hw using fun i => ((N.spot j).proj_zero q.B _ (v i)).mp (congrFun h i)
    exact ((N.spot j).proj_zero q.B _ v).mpr ⟨w, funext hw⟩
  · intro v
    choose w hw using fun i => (N.spot j).surj_proj q.B _ (v i)
    exact ⟨_, (N.pi_proj q P j w).trans (funext hw)⟩

theorem iso_twist_pi (L : X.Line) :
    ∃ f : (N.code q ((ModSh.pi P).twist L)).Hom
        (Code.pi fun i => N.code q ((P i).twist L)), f.Iso :=
  ⟨_, (N.iso_pi q _).comp (N.iso_map q (ModSh.twistPi P L))⟩

/-- A morphism invertible at marked points induces a site-injective
comparison on copies of the codes. -/
theorem copies_hom {I J : Type} [Finite I] [Finite J] {M M' : X.Mod}
    (f : (ModSh.pi fun _ : I => M).Hom (ModSh.pi fun _ : J => M'))
    (hf : ∀ i, Bijective (f (N.point i))) (L : X.Line) :
    ∃ g : ((N.code q (M.twist L)).copies I).Hom ((N.code q (M'.twist L)).copies J),
      g.SiteInjective := by
  obtain ⟨u,hu⟩ := N.iso_twist_pi q (fun _ : I => M) L
  obtain ⟨v,hv⟩ := N.iso_twist_pi q (fun _ : J => M') L
  have h : (N.map q (f.twist L)).SiteInjective :=
    fun i => (N.map_corner_bijective q (f.twist L) i (hf i)).1
  exact ⟨_, hv.siteInjective.comp (h.comp hu.symm.siteInjective)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node
