module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.SunPort
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.SlotPrice

/-!
# Era booking room for regular years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications


open ArithmeticIntersections Arith _root_.Filter Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable {W : Pallas g} {I : Type} {U : UFrame I}
variable {v : LongVisit g W.T.K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

/-- At a Near booking for a Swinging visit, the seating obligations for the whole Era. -/
lemma roundYear
    (r : W.YearReady)
    (swing : v.Swing U x)
    (deck : Deck U)
    {d : Oasis.Dial (W.scope v.d swing.good) (g.slot (W.scope v.d swing.good))}
    (nc : d.n = Regional.cradle g (W.scope v.d swing.good))
    (sub : d.pair.face ⊆ x.shape)
    (ρ : ℝ) :
    let u := (v.hover x (W.scope v.d swing.good)).near (o := W.o v.d swing.good)
      (W.still v.d swing.good)
    Ballroom d ρ deck u u := by
  rcases d with ⟨_,_,_,n,_,_,_,_,_,_⟩
  change n = _ at nc
  subst n
  obtain ⟨S,p⟩ := r.fleet
  have e : U.Cascade U deck.epoch.inn := fun _ => deck.epoch.eventually_iff.mp
  refine (swing.cascade e).mono fun i h => ?_
  obtain ⟨a, guild⟩ := p.guild h
  have sec := guild h
  obtain ⟨z,c⟩ := sec.calm
  refine ⟨_,sub,z,z,?_,?_⟩
  · intro A zoom rate
    obtain ⟨b,hb⟩ := sec.rich r.guide A zoom rate
    have pass := sec.pulls rate hb
    exact ⟨_,pass,pass⟩
  · have ears := (sec.hearing z).2
    let rig := (v.hover x (W.scope v.d swing.good)).rig
    exact ⟨_,rig,rig,sec.fair c,sec.fair c,_,_,_,Finset.Subset.rfl,_,_,
      ears,ears,.of_forall fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
