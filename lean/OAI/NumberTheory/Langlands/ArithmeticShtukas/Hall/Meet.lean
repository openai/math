module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Sight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Cupola
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.PicRoundTrip

/-!
# Year meeting along a lift
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Hall

variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

abbrev disc (i : I) := fun c => g.setup.dial (x.colors i c)

lemma roundTrip [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] : g.RoundTrip (Bandstand.rep W.T g) :=
  g.pic_roundTrip W.T.K

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] {W U e hd hs μ x r} {w : I → s.Packet → Idele g.E}

lemma disc_still (he : e.Eligible S U x) (hd : e.d.p ∉ g.S₀)
    (hw : e.Lift U (Bandstand.rep W.T g) w) :
    ∀ᶠ i in U.f, (g.stageMaple s).Still x.shape (disc x i) :=
  (he.barometer (g.scope_theta W.P e.d hd) hw (roundTrip W)).mono
    fun _ hi => (hi (g.lids _)).still

lemma Lane.meets (h : Lane W U e hd hs μ x r) (hw : e.Lift U (Bandstand.rep W.T g) w) :
    ∀ᶠ i in U.f, (W.mic e.d hd S hs).Meets (gear := W.gears)
      μ (g.stageMaple s) x.shape (disc x i) (e.rig (W.scope e.d hd) w) i (r i) := by
  filter_upwards [h.good,hw.rep,
    h.eligible.barometer (g.scope_theta W.P e.d hd) hw (roundTrip W)]
    with i hi hr hb
  obtain ⟨hv,θ,tag,hp,_,hc⟩ := hi
  refine ⟨hs,hv,e.curr i,θ,hr,hp,(hb (g.lids _)).weather ?_ ?_⟩
  · intro c _
    filter_upwards [hc] with j hj
    rw [hj.1]
    exact ⟨rfl,rfl⟩
  · intro c _
    filter_upwards [hc] with j hj
    rw [hj.1]
    exact hj.2

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
