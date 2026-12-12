module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.PacketLocation

/-!
# Bounding/producing candidate sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

private lemma to_closed {U : Type} [Var U] {a : Set U → ℕ} (ha : ClosureInvariant a)
    {X Z : Set U} (lc : ZLC X) (ho : OptimalFor a X Z) :
    OptimalFor a (zcl X) (zcl Z) := by
  let := zar U

  apply OptimalFor.extend_closed _ ha (IsLocallyClosed.isOpen_coborder lc) zc_zcl
  rwa [show zcl X ∩ coborder X = X from closure_inter_coborder]

variable {T} [ERep T.I] [Easy T.I]
variable (hs : T.Spec) (hb : T.Bounded)
include hs hb

lemma Stage.can_candidates {I J : FI} [ERep I] [Easy I] [ERep J] [Easy J]
    (S : Stage T I J) (ha : ClosureInvariant S.amp) (c : ZC S.space) :
    Can (INPUT X, ALL (_ : ZLC X) (_ : X ⊆ S.space),
      FIND l : Finset _, ∀ Z, OptimalFor S.amp X Z → Z ∈ l) := by
  obtain ⟨F,hF,bound⟩ := hb
  have := eff_nat_iff.mpr hF
  have := S.eff_drop
  eff_intro X lc sub
  eff_obtain b h := (S.can_rep hs) (zcl X) zc_zcl (zcl_minimal sub c)
  · eff
  let n := b.1 + (1 + Fintype.card J)
  eff_obtain l hl := (can_pool hs (J := J)) (F n)
  · unfold n; eff
  eff_use l.image (fun W => (S.drop '' W) ∩ X)
  · eff
  · intro Z ho
    have o := h.opt ha (to_closed ha lc ho)
    have ow := bound n 1 J (by decide) (by unfold n; omega) (by unfold n; omega)
      _ _ (h.1.mono (Nat.le_add_right ..)) o
    exact Finset.mem_image.mpr ⟨_, (hl _).mpr ow, by rw [S.round, ho.closed]⟩

lemma can_base :
    Can (INPUT X, ALL (_ : ZLC X) (_ : X ⊆ T.base 1),
      FIND l : Finset _, ∀ Z, Optimal (T.special 1) X Z → Z ∈ l) :=
  Stage.can_candidates hs hb (baseStage T) (amplitude_stable (T.special 1)) hs.zc_base

lemma can_super (I : FI) [ERep I] [Easy I] : Can (superTask T I) :=
  Stage.can_candidates hs hb (spaceStage T I) T.amp_stable hs.zc_space

end OAI.AlgebraicGeometry.ZilberPink.Listing
