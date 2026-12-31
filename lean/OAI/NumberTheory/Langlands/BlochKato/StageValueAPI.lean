module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Price
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid

/-!
# Reading the stage price

Assembly toolkit interface. This is also used without replicas,
e.g. to value motifs for winding positivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A : Lab finiteKit}

lemma Script.Good.tray {ι : Type} {d : ι → B.D} {t : ι → Tone A} (h : Good d t) :
    Tray d := ⟨h.slot,h.sep⟩

namespace Kit

variable (K : Kit F)

/-- Stage money realized from a remote tuple, using a chosen placement. -/
def float (p : Place A) (z : K.remote.Refs A) : Money F :=
  fun s => K.far s.1 s.2 p (z s.1 s.2)

/-- Pricing formula at every placement for thermal charts. -/
structure StageValue : Prop where
  price {A : Lab finiteKit} (p : Place A) [Fintype B.Bad]
    {ι : Type} [Fintype ι] {d : ι → B.D} {t : ι → Tone A}
    (h : Script.Good d t) (z : K.remote.Refs A) :
    K.pay ⟨Script.chart d t,z⟩ = K.price d (K.temp p ∘ t) (K.float p z)

class StageValueAPI : Prop where
  value {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] [T2Space G]
      {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
      {K : Kit F} (h : K.Valid) : K.StageValue

variable {K}

theorem Valid.stageValue [SecondCountableTopology G] [T2Space G]
    [StageValueAPI] (h : K.Valid) : K.StageValue :=
  StageValueAPI.value h

theorem Valid.meter (h : K.Valid) : K.toCart.Meter :=
  ⟨h.affine, ⟨rk_bot,h.bare.one,h.bare.supported⟩⟩

theorem Basic.rich_float [SiteAPI] (h : K.Basic) (p : Place A) (z : K.remote.Refs A) :
    Rich (K.float p z) := by
  have H (s : Bank B) := (h.small s.1 s.2).dense
    ((h.far s.1 s.2).mem p (z s.1 s.2))
  choose m a b using H
  let u n := fun s => m s n
  have c : Filter.Tendsto (cash ∘ u) Filter.atTop (nhds (K.float p z)) :=
    tendsto_pi_nhds.mpr b
  exact isClosed_closure.mem_of_tendsto c
    (.of_forall fun n => (show Coin (u n) from fun s => a s n).rich)

theorem Basic.float_zero [SiteAPI] (h : K.Basic) (p : Place A) : K.float p 0 = 0 :=
  funext fun s => (h.far s.1 s.2).zero p

end Kit
end OAI.NumberTheory.Langlands.BlochKato
