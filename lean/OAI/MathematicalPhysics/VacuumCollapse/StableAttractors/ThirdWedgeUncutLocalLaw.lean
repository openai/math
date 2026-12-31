module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw

/-!
# Locality at and away from the station read patch

For the reduced equation `F`, constraint `C` and constraint-wave `cF`:
away from the read patch these are just the base local operators (`*_off`);
anywhere their joint (plot × spacetime) germs are determined by the corresponding
input germs and the germs on the patch (`*_congr`, allowing the base auxiliary
data themselves to vary on the plot). Thus one can check the equation locally
on the tapes, through variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace ER

open Filter Topology Function

/-- The feedback reads have exact patch support for every plot, and no direct
output off that patch. Extra fields (cap, cosmological term and force) are zero. -/
structure Law.Patched (W : Set (X 4)) (t : ℝ) (s : Law) : Prop where
  closed : IsClosed W
  ia : ReadParam t W s.ia
  ic : ReadParam t W s.ic
  cap : s.cap = 0
  f : s.base.f = 0
  lam : s.base.lam = 0
  off : ∀ x ∉ W, (∀ u, s.ia u x = 0) ∧ (∀ v, s.ic v x = 0)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.StationFIR.patched [Epoch] (h : Ep.StationFIR) :
    Ev ((Ep.station.law .inner).Patched Ep.readPatch Ep.Δ) := by
  evt [h.ia.param_exact, h.ic.param_exact, h.cap, h.f, h.lam, h.off] with ha hc hcap hf hl ho
  exact ⟨h.patch, ha, hc, hcap, hf, hl, ho⟩

def Law.withAux (s : Law) (b : AuxF) : Law :=
  { s with base := { s.base with a := b } }

namespace Law.Patched
variable {W : Set (X 4)} {t : ℝ} {s : Law} (h : s.Patched W t)

include h in
theorem withAux (b : AuxF) : (s.withAux b).Patched W t :=
  ⟨h.closed, h.ia, h.ic, h.cap, h.f, h.lam, h.off⟩

private theorem match_at {E : Type} {u v : X 4 → E} {x : X 4} (hu : u =ᶠ[𝓝 x] v) :
    Match {x} 0 u v := by
  apply Match.at0_iff.mpr
  rintro _ rfl
  exact hu

private theorem matched {E : Type} {u v : X 4 → E} {x : X 4}
    (hu : Match {x} 0 u v) : u x = v x := (hu.at0 rfl).eq_of_nhds

section Off
variable {x : X 4} (hx : x ∉ W)
include h hx

private theorem freeze_link (u : TenF) :
    FrozenLink {x} 0 (s.freeze u) s.base := by
  have clear := h.closed.isOpen_compl.mem_nhds hx
  constructor
  · apply match_at
    filter_upwards [clear] with y hy
    exact show s.base.a y + _ = _ by rw [(h.off y hy).1, add_zero]
  · apply match_at
    exact Eventually.of_forall fun y => show s.base.lam y * _ = s.base.lam y by
      rw [h.lam, Pi.zero_apply, zero_mul]
  · apply match_at
    filter_upwards [clear] with y hy
    change s.base.f y + s.cap u y - s.ic (s.C u) y = _
    rw [h.cap, Pi.zero_apply, Pi.zero_apply, add_zero, (h.off y hy).2, sub_zero]

theorem F_off (u : TenF) : s.F u x = s.base.F u x :=
  matched ((h.freeze_link hx u).F (.refl u))

theorem C_off (u : TenF) : s.C u x = s.base.C u x :=
  matched ((h.freeze_link hx u).C (.refl u))

theorem cF_off (u : TenF) (v : VecF) : s.cF u v x = s.base.cF u v x := by
  have l := h.freeze_link hx u
  have m : Match {x} 0 (s.ic v) 0 := by
    apply match_at
    filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
    exact (h.off y hy).2 v
  have z : s.base.div u 0 x = 0 := by
    funext i
    simp [Frozen.div, Raw.div, grad4, pd, unpack]
  rw [Law.cF, matched (l.cF (.refl u) (.refl v)), matched (l.div (.refl u) m), z,
    smul_zero, sub_zero]

end Off

variable {Q : Type} [TopologicalSpace Q] {p : Q} (b : Q → AuxF)

private theorem slice {E : Type} {u v : Q → X 4 → E} {x : X 4}
    (e : uncurry u =ᶠ[𝓝 (p, x)] uncurry v) :
    ∀ᶠ z : Q × X 4 in 𝓝 (p, x), Match {z.2} 0 (u z.1) (v z.1) := by
  filter_upwards [e.eventually_nhds] with z hz
  have ht : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact match_at (ht.eventually hz)

variable {u v : Q → TenF} (read : ∀ x ∈ W, uncurry u =ᶠ[𝓝 (p, x)] uncurry v)
include h read

private theorem pre_link (x : X 4) :
    ∀ᶠ z : Q × X 4 in 𝓝 (p, x),
      FrozenLink {z.2} 0 ((s.withAux (b z.1)).pre (u z.1))
        ((s.withAux (b z.1)).pre (v z.1)) := by
  have m : uncurry (fun q => s.ia (u q)) =ᶠ[𝓝 (p, x)] uncurry (fun q => s.ia (v q)) :=
    h.ia.germ (u := u) (v := v) fun y hy => read y hy.1
  filter_upwards [slice m] with z hz
  refine ⟨(Match.refl (b z.1)).add hz, match_at ?_, match_at ?_⟩
  · exact Eventually.of_forall fun y =>
      show s.base.lam y * _ = s.base.lam y * _ by rw [h.lam, Pi.zero_apply, zero_mul, zero_mul]
  · exact Eventually.of_forall fun y =>
      show _ + s.cap (u _) y = _ + s.cap (v _) y by rw [h.cap]; rfl

theorem C_congr {x : X 4} (local_eq : uncurry u =ᶠ[𝓝 (p, x)] uncurry v) :
    uncurry (fun q => (s.withAux (b q)).C (u q)) =ᶠ[𝓝 (p, x)]
      uncurry (fun q => (s.withAux (b q)).C (v q)) := by
  filter_upwards [slice local_eq, h.pre_link b read x] with z hm hl
  exact matched (hl.C hm)

private theorem frozen_link (x : X 4) :
    ∀ᶠ z : Q × X 4 in 𝓝 (p, x),
      FrozenLink {z.2} 0 ((s.withAux (b z.1)).freeze (u z.1))
        ((s.withAux (b z.1)).freeze (v z.1)) := by
  have m : uncurry (fun q => s.ic ((s.withAux (b q)).C (u q))) =ᶠ[𝓝 (p, x)]
      uncurry (fun q => s.ic ((s.withAux (b q)).C (v q))) :=
    h.ic.germ fun y hy => h.C_congr b read (read y hy.1)
  filter_upwards [h.pre_link b read x, slice m] with z hl hm
  exact ⟨hl.a, hl.lam, hl.f.sub hm⟩

theorem F_congr {x : X 4} (local_eq : uncurry u =ᶠ[𝓝 (p, x)] uncurry v) :
    uncurry (fun q => (s.withAux (b q)).F (u q)) =ᶠ[𝓝 (p, x)]
      uncurry (fun q => (s.withAux (b q)).F (v q)) := by
  filter_upwards [slice local_eq, h.frozen_link b read x] with z hm hl
  exact matched (hl.F hm)

theorem cF_congr {x : X 4} (local_eq : uncurry u =ᶠ[𝓝 (p, x)] uncurry v)
    {c d : Q → VecF} (read' : ∀ y ∈ W, uncurry c =ᶠ[𝓝 (p, y)] uncurry d)
    (local_eq' : uncurry c =ᶠ[𝓝 (p, x)] uncurry d) :
    uncurry (fun q => (s.withAux (b q)).cF (u q) (c q)) =ᶠ[𝓝 (p, x)]
      uncurry (fun q => (s.withAux (b q)).cF (v q) (d q)) := by
  have m : uncurry (fun q => s.ic (c q)) =ᶠ[𝓝 (p, x)] uncurry (fun q => s.ic (d q)) :=
    h.ic.germ fun y hy => read' y hy.1
  filter_upwards [slice local_eq, slice local_eq', slice m, h.frozen_link b read x]
    with z hm hm' hic hl
  change Law.cF _ _ _ _ = Law.cF _ _ _ _
  rw [Law.cF, Law.cF, matched (hl.cF hm hm'), matched hm]
  exact congrArg (fun y => _ - _ • y) (matched (hl.div hm hic))

end Law.Patched
end ER

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
