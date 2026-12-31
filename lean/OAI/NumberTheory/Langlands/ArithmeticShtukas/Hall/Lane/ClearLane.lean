module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps

/-!
# Lane climate and stability
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology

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

namespace Lane

variable {W U e hd hs μ x r} {J : Type} {V : UFrame J}
    (h : Lane W U e hd hs μ x r)
include h

lemma variegated : g.Variegated s U x := h.eligible.variegated

lemma works : r.Works U := h.good.mono fun _ hi => hi.1

lemma blue : e.Blue x U (fun i => (r i).U) (fun i => (r i).terrain) := by
  refine h.good.mono fun _ hi => ?_
  obtain ⟨_,θ,tag,_,ht,hc⟩ := hi
  exact ⟨tag,ht,hc.mono fun _ hj => hj.1⟩

lemma rows : ∀ᶠ i in U.f, (e.sky (W.scope _ hd) x i).Fits x.shape ∧
    Terrain.Climate (r i).U x.shape (r i).terrain (e.sky (W.scope _ hd) x i) :=
  h.blue.rows h.eligible

lemma climate : Terrain.Climate (r.during U) x.shape r.site
    (e.skyline (W.scope _ hd) x U) := h.blue.climate h.eligible

lemma map (q : V.Reindex U) :
    Lane W V (e.map q) hd hs μ (x.reindex q) (fun j => r (q j)) :=
  ⟨h.eligible.map q,q.tendsto.eventually h.good⟩

lemma cascade {P : J → UFrame I} (c : V.Cascade U P) :
    ∀ᶠ j in V.f, Lane W (P j) e hd hs μ x r := by
  filter_upwards [h.eligible.cascade c,c h.good] with _ he hg using ⟨he,hg⟩

lemma epoch (E : U.Epoch) :
    ∀ᶠ i in U.f, Lane W (E.inn i) e hd hs μ x r := h.cascade E.cascade

end Lane

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
