module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# Applying the reverse policy

For input to the reverse pass: package a calibrated optical kit
as an east device. For output: unpack an east device as a kit.
The unpacking is uniform if the same device works at multiple
sites of a common period: extract the card at any one site using
the mount predicate; then at all sites the same kit works. In
both directions we preserve measurement rank.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl

variable [SiteCore] [SiteData]

class PassAPI : Prop where
  license {f e} : Partner f e → PolicyLicense e
  gauge {f e s d u} (hp : Partner f e) (hg : PolicyGrade e s)
      (hm : EastMount e s d u) :
    d.Gauge (75 * e.θ.S / 100) s.P s.e u
  /-- Identify the physical meter derivative with the full set of
  optical reading derivatives in reversed chamber coordinates. -/
  diff_eq {f e s} (hp : Partner f e) (hg : PolicyGrade e s)
      {c : Card} {u} (hw : c.kit.Works (f.job s.P) f.θ.S)
      (hi : c.Installed (f.job s.P) s.rev.i u s.record)
      {v : Fabric} (hv : Echo s.p v) (hc : IsCd e.eastDepth v) (du) (b) :
    let j := f.job s.P
    EqOn ((c.device j).dval s.e u (geP v) du) b ↑(c.device j).rows ↔
      diff j c.kit s.rev.i (c.knob j u) (gi (PRS.face true v)) (step j du) = parse j b
  /-- Extract with fixed kit. -/
  unpack {f e s} (hp : Partner f e) (hg : PolicyGrade e s)
      {c : Card} {u} (hw : c.kit.Works (f.job s.P) f.θ.S)
      (hm : EastMount e s (c.device (f.job s.P)) u) :
    c.Installed (f.job s.P) s.rev.i u s.record

namespace Partner

export PassAPI (license gauge diff_eq unpack)

variable {f e : Env} (hp : Partner f e) {s : Site}
include hp

lemma supports_iff :
    e.policy.Supports s ↔ Posture f false s.rev.shell ∧ SiteMarks f s.rev := by
  rw [hp.partner]; rfl

lemma card {d u} (hm : EastMount e s d u) :
    ∃ c : Card, c.kit.Works (f.job s.P) f.θ.S ∧ d = c.device (f.job s.P) := by
  have := hm.mount
  rw [hp.partner] at this
  obtain ⟨c,hc,hd,-⟩ := this
  exact ⟨c,hc,hd⟩

lemma pack [PassAPI] (hg : PolicyGrade e s) (hs : e.policy.Supports s)
    {c : Card} {u} (hw : c.kit.Works (f.job s.P) f.θ.S)
    (hi : c.Installed (f.job s.P) s.rev.i u s.record) :
    EastMount e s (c.device (f.job s.P)) u := by
  apply hp.license.valid hg hs
  rw [hp.partner]
  exact ⟨c,hw,rfl,hi⟩

end Partner

omit [SiteCore] [SiteData] in
/-- Make a card from a given kit, preserving the presets exactly. -/
lemma card_of_mount {j : Job} {g z p} {k : MarkKit}
    (hm : k.Mounted j enclosure g z p) :
    ∃ c : Card, ∃ u, c.kit = k ∧ c.knob j u = z ∧ c.Installed j g u p := by
  let c : Card := ⟨k,k.red j g,z⟩
  exact ⟨c, _, rfl, c.knob_programSlots j, by
    constructor
    · rw [c.knob_programSlots]
      exact hm
    · rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
