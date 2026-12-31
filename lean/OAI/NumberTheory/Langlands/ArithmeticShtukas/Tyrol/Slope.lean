module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Gateway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Accepted.Cold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.BasisLight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit

/-!
# Geometry of a short Spark passage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope

open _root_.Filter LatticeModifications FieldSetup Supply Wall ArcRY Alps Cyc

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {g : Config F} {p : Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {k : Stage g.d.N} {y : k.Packet}
variable (l : g.setup.Scope p) (X : Spark g) (x : Passage p y U V)


abbrev point (j : J) := x.isle g l X.colors j
abbrev coat := (g.plainLag l 0 X.colors).sched.paint X.face
abbrev dial := g.arcDial l X.face (coat l X)

lemma slots : X.face.slots = {X.slot} := by simp [Spark.face]

variable {l X x}

lemma lit (short : X.Short) (p : Nat.Primes) :
    Service.Lights (g := g) p X.face X.face X.colors :=
  Service.spark_lights p short (by rfl)

lemma valid (short : X.Short) : (dial l X).Valid := by
  obtain ⟨_,h⟩ := (lit short p).arcbasis l
  have t : Tendsto (fun _ : ℕ => X.colors) atTop
      (Service.nearLights (g := g) X.face X.colors) :=
    tendsto_comap_iff.mpr tendsto_const_nhds
  exact ((t.eventually h).exists.choose_spec 0).1

lemma alpine (short : X.Short) (hx : x.Valid) :
    (x.channel g l X.colors).Alpine X.face :=
  ⟨⟨_,slots X⟩,hx.weather l (lit short p).range,x.ratio _ _ _ hx⟩

lemma ci (hx : x.Valid) : V.CI :=
  ⟨_, tendsto_nat_floor_atTop.comp hx.toSprawls.mines⟩

variable {floor : ℕ} {r : Sash g l floor} {c : Census} {j : J}

lemma mild [Bunker.EstateAPI l.ground] (ff : Crown.Fuse) (good : ¬ p.val ∣ g.setup.n)
    (accept : r.Accepted c) (short : X.Short) (fine : x.Fine j) :
    (point l X x j).Mild (c.emblem l) (r.legend X.slot) X.face :=
  accept.mild ff good (lit short p).range fine (by rw [slots]; simp)

lemma holds (fine : x.Fine j) (e : Bool) :
    r.Holds ((point l X x j).T e) X.slot X.face :=
  ⟨rfl,slots X,r.fits (g.bay_standard _ _ _)
    (fine.1.pale X.colors ((point l X x j).z e) X.slot)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope
