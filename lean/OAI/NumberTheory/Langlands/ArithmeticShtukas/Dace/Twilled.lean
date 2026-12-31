module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Basket
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Blink
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.AirAt
import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime

/-!
# A paired basket from blinking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {σ : Strait t} {s : ℕ → ℕ}

omit [Serre.Available] in
private theorem widen {q : Qty} (j : t.face.supports q) (h : σ.Sound) :
    ∀ᶠ z in atTop, σ.Wide (q + t.face.extend z) := by
  obtain ⟨w,v⟩ := h.exists_wide
  filter_upwards [eventually_ge_atTop (t.face.pack (w-q))] with z hz
  refine v.mono ?_ (j.add (Face.supports_extend _ _))
  rw [← sub_le_iff_le_add']
  exact ((v.1.supports.sub j).extend_pack).symm.le.trans (t.face.extend_mono hz)

abbrev Plait (a : Room K r) (t : Twin) (s : ℕ → ℕ) :=
  Straw a t (t.face.degrees s) (t.face.window t.face)

def Teeth (p : Plait a t s) :=
  ∀ z, (p.ruler.tag z).width = t.face.extend z.level

lemma Teeth.wide {p : Plait a t s} (hp : Teeth p) (h : σ.Sound) (v : JointWord a t) :
    ∀ᶠ z in probeHigh _, σ.Wide (costAt p.p v z) := by
  apply eventually_map.mpr
  filter_upwards [widen v.has.supports h] with z hz
  change σ.Wide (v.width + (p.ruler.tag (Probe.bundle _ z)).width)
  rw [hp]
  exact hz

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

theorem twill [PairMintLaw] [Forge.DialLaw] [DayLaw] [CastLaw] [CanvasLaw] [Test.OperatorLaw]
    (W : u.Awake t.face (joint r)) (c : e.Held s t.face)
    (a₀ : Rigged a t) (o₀ : Rigged o t) (h : σ.Sound) :
    ∃ (p : Plait a t s) (q : Plait o t s), Braided W σ p.p q.p := by
  have b := c.air.atLayout u.adjusts allow_joint
  obtain ⟨z⟩ := b.blink (Face.daylot_ok (Finset.Subset.refl _))
  let p : Plait a t s := ⟨_,z.left.calibrated b.src.choose_spec⟩
  let q : Plait o t s := ⟨_,z.right.calibrated b.tgt.choose_spec⟩
  have x : Teeth p := fun i => congrArg Entry.width (Years.Daywheel.tag z.src i)
  have y : Teeth q := fun i => congrArg Entry.width (Years.Daywheel.tag z.tgt i)
  refine ⟨p,q,basket W p q (Face.window_covers _) ?_ a₀ o₀
    (fun i => (y i).trans (x i).symm) (x.wide h) ?_⟩
  · rw [Face.window_route,Face.route_self]
    exact Lab.Route.enters_id _
  · exact Projector.sync (P := beam e t) (t := a.stamp t.face) (u := o.stamp t.face)
      c.sync z.grid.cut _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
