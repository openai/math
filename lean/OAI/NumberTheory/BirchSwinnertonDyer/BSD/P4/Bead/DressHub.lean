module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.LayoutAccess

/-!
# Bead gauges are recognized by the hub
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 _root_.CategoryTheory CategoryTheory Skip Log

@[expose] public noncomputable section

variable (C : Context) (s : Spec) (w : Wrd Unit) (τ : ℕ) (L : Leg)

theorem hub_sees {d} (hd : d = hubBase C L) (x : C.model.axes) :
    ((tray C s w τ).box d).Sees x ((s.on C x).dress w τ L) where
  blank := hub_blank ..
  valid := valid _ _ _ _
  subset := (hub_range C x).ge
  addr := tray_addr C s w τ hd x

/-- Actual hub representative is compatible on the nose
with pointwise sight, by our choice of basis. -/
theorem hub_see {d} (hd : d = hubBase C L) (x : C.model.axes) :
    (hub_sees C s w τ L hd x).see =
      (hubRep C s w τ L hd).change (VP.eval x) := by
  subst d
  let h := hub_sees C s w τ L rfl x
  let B := s.on C x
  let r := hubRep C s w τ L rfl
  have he : (B.dressIso w τ L).hom = (h.defaultBasis.cmp r).inv :=
    congrArg (·.hom) (dressIso_access B w τ L)
  have hr : h.ray = h.defaultBasis.ray ≫ₛ
      here ((reps _).map (h.defaultBasis.cmp r).inv) := by
    rw [← he]
    exact h.ray_basis
  apply (RepBy.ray_inj _).mp
  refine hr.trans ?_
  rw [h.defaultBasis.ray_cmp r, Skip.assoc, repSkip_right, Iso.hom_inv_id]
  exact (RepBy.ray_change _ r).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
