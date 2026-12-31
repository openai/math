module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Renew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-! Cooked cuts agree with tossed ballot. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine Emission

open _root_.Filter Stereo Tide UV Origin Anchor
open scoped _root_.Topology

-- Projection aliases.
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {z : Origin l a}
variable {K : Career s U (fun _ => o.sys)} {G : Face} {σ : Bay G} {t : Buoy I B.N.op}
variable {T : I → Terrain l (fun _ => a)} {x : ℕ}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private theorem port_wr {B : Bench} (p : Lamp B) (f : p.eye.Fitted)
    (h : p.Bright) {X} (k : p.Cut X) (E) :
    f.port.ten.cylSb E k = p.wr k E := by
  obtain ⟨_,rfl⟩ := h.rich.range k
  erw [← Mor.push_top,h.wr_push,h.wr_top,TensorPP.cyl_push,← f.wr]
  exact congrArg _ (f.port.ten.cyl_top E (X := X))

abbrev raw (K : Career s U (fun _ => o.sys)) (r : Radian K.years) (t : Buoy I B.N.op) (i : I) :=
  (r.plate K.m).cut i (t.bag i)

abbrev tossed (K : Career s U (fun _ => o.sys)) (r : Radian K.years) (t : Buoy I B.N.op) :
    (K.radio t).Domain :=
  fun i => (K.radio t i).shot.toss (raw K r t i)

private abbrev cell (K : Career s U (fun _ => o.sys)) (t : Buoy I B.N.op) :
    Battery (K.years.machine K.m) :=
  fun i => (K.radio t i).shot.aux

omit [VelocityKit] [Serre.Available] in
private theorem tossing (K : Career s U (fun _ => o.sys)) (r : Radian K.years)
    (t : Buoy I B.N.op) :
    tossed K r t = garnish (gloss K) t.bag (raw K r t) (cell K t) := by
  funext i
  let b := (K.radio t i).shot
  exact congrArg (b.eval.map b.launch).push
    (port_wr (gloss K i) (b.x.a.socket b.v).fit
      ⟨(b.x.a.backlit b.v).rich⟩ (raw K r t i) b.aux)

omit [VelocityKit] in
theorem ReadyPose.vote {r : Radian K.years} (ready : ReadyPose r U K.m σ)
    (h : t.Valid (quay K G)) (w : σ.Wide t.fare) :
    ((K.radio t).table U).vote (tossed K r t) =
      r.portion U K.m t.fare (t.batch (quay K G)) := by
  obtain ⟨_,c⟩ := ready.cooked
  rw [tossing]
  exact c.garnished h.focal.toLit w (cell K t) h.holds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
