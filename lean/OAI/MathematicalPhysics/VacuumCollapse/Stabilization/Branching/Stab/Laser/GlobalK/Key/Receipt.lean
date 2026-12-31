module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Game
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPayload
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

/-!
# Interior receipt rule

Connects the interior pinned game to the macro solve.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port.Control

variable (K : Key)

/-- In exchange for a through-forcing and provisional incoming phase,
we can accept any through-wave, emission and incoming phase as follows.

* On the diamond it is a macro visit: there exists a polar part `p`, and
  the through-wave plus the polar part solves with the through-forcing
  plus the emitted source.
* Subtract the provisional phase from the delivered one at the seam.
  Add the short read of the through-wave and polar part. The emission obeys
  the device law at this input.
-/
def receipt (i : Fin K.count) (δ r : Hy ℝ) (dev : Hy Device) (h : Hy ℝ) : Receipt :=
  fun T f ψp d =>
    ∃ p : Hy MeanFn, K.Visit i T δ r f d.w p d.z ∧
      Ev (Device.Demands dev h δ r d.z ((d.ψ - ψp) ∘ K.seam i .back + K.readShort i (d.w+p)))

lemma Core.offset {K : Key} (c : K.Core) {i : Fin K.count} {s : Half} {T : ℝ}
    (hT : K.Range T) {p : Hy PhaseFn}
    (hp : BoundedOn K.ω.sub (K.overlap i T ∩ K.lane i s 12) p) :
    Offset K.ω.sub (p ∘ K.seam i s) := by
  intro l hl
  have h1 : Ev (K.fleet.size l < 12) :=
    hl.ev ((isOpen_lt (K.fleet.cd_size (m := ∞)).continuous continuous_const).mem_nhds
      (show K.fleet.size 0 < 12 by simp [Fleet.size]))
  have h2 : Ev (l ∈ K.fleet.labels) := h1.mono fun h => h.trans (by norm_num)
  have hm : Ev (K.seam i s l ∈ K.overlap i T ∩ K.lane i s 12) := by
    filter_upwards [h1,h2] with _ h hl
    exact ⟨c.seam_overlap _ _ hT hl, l, c.seam_on _ _ hl, h⟩
  have h : SmoothJetAt K.ω.sub 1 (K.seam i s) l :=
    ⟨c.seam_tame _ _ _ h1, fun _ => h2.mono fun hl => c.seam_cd _ _ hl⟩
  refine h.comp_left (g := p) ⟨hp.jet _ hm, fun _ => ?_⟩
  filter_upwards [hp.smooth, hm] with _ h hm using h _ hm

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
