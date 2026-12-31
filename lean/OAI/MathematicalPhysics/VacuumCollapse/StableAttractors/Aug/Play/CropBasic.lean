module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI

-- internal

/-!
# Restricting to a smaller domain

Play structure restricts almost tautologically along inclusion of aligned
domains. In particular

* `Crop.solves`: keep periodic solution, even candidate seam regularity
  (`Crop.candidate`).
* `Crop.lin`: the linearization restricts too.
* `Crop.holds`: if the smaller domain is a valid stage, the representing
  state just projects.

If both plays are hosts we can also intertwine evolution. See `Crop.step` (next file).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

open Set

variable {c : Source.Config} {p : Play c} {D : Set (X 4)} {I : Set ℝ} {k : ℕ}

/-- Change domain; used to shrink the domain. -/
@[expose] def crop (p : Play c) (D : Set (X 4)) : Play c := {p with D := D}

lemma seam_proj (hp : p.Valid) (m : ℤ) (x : State c) :
    p.project (m * p.L) x = p.project 0 x := /-impl-/ by
  simpa using hp.project_shift x m 0

namespace Crop

lemma stage (D) {q : Play c} (he : q.toStage = p.toStage) :
    (q.crop D).toStage = (p.crop D).toStage :=
  congrArg (fun s : Stage => {s with D := D}) he

variable (h : D ⊆ p.D)
include h

local notation "q" => (p.crop D)

lemma slice (t) : (q).slice t ⊆ p.slice t := fun _ hx => h hx

lemma domain : (q).domain ⊆ p.domain := image_mono h

lemma lab (I) : (q).lab I ⊆ p.lab I := image_mono fun _ hx => ⟨h hx.1, hx.2⟩

lemma reg {x : Run c ℝ} (hx : p.Reg I k x) : (q).Reg I k x :=
  ⟨hx.slots, fun _ he => hx.g _ (Crop.lab h I he)⟩

lemma lin {free u x} (hx : p.LinWith free I u x) : (q).LinWith free I u x :=
  ⟨reg h hx.reg, hx.wave.mono (Crop.lab h I), hx.slots⟩

lemma same {x y : Run c ℝ} (hxy : p.Same I x y) : (q).Same I x y :=
  ⟨hxy.slots, hxy.g.mono (Crop.lab h I)⟩

lemma holds (hq : (q).Valid) (hk : 5 ≤ k) {t a} {v : State c} (hv : p.Holds k t a v) :
    (q).Holds k t a ((q).project t v) := /-impl-/
  (hq.holds_project hk hv.has).congr (hv.agree.symm.mono (slice h t))

/-- Can change profile at the same time: only affects the cusp/seam. -/
lemma solves_profile (hp : p.Solves) (φ : Source.Profile) :
    ({ q with feed := (p.rates, φ, p.force) } : Play c).Solves := /-impl-/ by
  have he := hp.periodic
  have hs := hp.sol
  exact ⟨⟨he.slots, he.g, he.force⟩,
    ⟨⟨hs.reg.slots, (reg h hs.reg).g⟩,
     ⟨hs.ok.pose, fun x hx => hs.ok.temporal x (Crop.lab h _ hx)⟩,
     hs.wave.mono (Crop.lab h _), hs.slots⟩,
    ⟨hp.reg.slots, (reg h hp.reg).g⟩⟩

lemma solves (hp : p.Solves) : (q).Solves :=
  solves_profile h hp p.profile

lemma candidate (hp : p.Candidate) : (q).Candidate := /-impl-/
  ⟨solves h hp.solves, Snap.Has.mono hp.data (slice h _)⟩

end Crop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
