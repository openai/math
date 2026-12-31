module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Squall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Haven
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Conduction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Shipyard
import OAI.NumberTheory.Langlands.SpoolLength

/-!
# Registry at the dock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {g : Config F}

section
variable (W : Agora g) [W.Installed] (e : Donor W.T.K) (he : e.p ∉ g.S₀)

theorem rent_aligned :
    (W.haven e he).seed = (W.road e he).place seedLane ∧
    (W.haven e he).test = (W.road e he).place testLane :=
  ⟨(W.fit e.p e.eval).seed,(W.fit e.p e.eval).test⟩

theorem haven_key [W.Equipped] :
    (W.haven e he).ship.tailor.Key W.shop :=
  (W.poster_keyed e.p e.eval 0).key

end

variable [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
    (W : Hanger g) [W.Equipped]

omit [Reamp] in
theorem piers [Stock.StepLaw]
    (S : Finset Nat.Primes) (h : Stage g.d.N)
    {σ : SpoolData W.bg.N.op} (s : Diagonal.Stage σ W.store)
    (wt : σ.mass = W.foundry.rank)
    {M : Type} (A : UFrame M) :
    ∃ p : Pier s (yachtOf (W.gdress S h)) A, p.Built :=
  build_pier _ _ _ fun X => by
    rw [wt, ← (W.gsilk S h).mass]
    rw [Pontoon.rank_hull]
    exact (W.gdress S h).m.len_eq X

variable {W} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}

theorem Cumulus.register (c : Cumulus W S h hs) (wt : c.σ.mass = W.foundry.rank)
    (r : c.d.Ready) : c.d.Register W.shop := by
  have := (W.gsilk S h).independent
  have := (W.gsilk S (h.next hs)).independent
  exact Harbor.register_of_official r W.official W.foundryReady.on (W.gsilk S _).mass wt
    ⟨W.routes.seedBank, W.routes.testBank, W.routes.seed_test, W.routes.spareBank⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Fields for vertical weather
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
    {hs : h.size < g.d.N}

structure Front (c : Cumulus W S h hs) (A : W.T.Atlas) : Prop where
  weight : Diagonal.UnitWeight c.σ
  winter : Diagonal.Winter (radioConsole c.d.g) (radioConsole c.d.h) weight A
    (some (px h hs)) (py h hs) (more h hs) c.k c.d.sky
  built {M : Type} (U : UFrame M) : (c.d.pier U).Built

variable {c : Cumulus W S h hs} {A : W.T.Atlas}

theorem Front.ready (f : c.Front A) : c.d.Ready :=
  ⟨f.winter.sky, f.winter.tie, f.built⟩

theorem Front.axes (f : c.Front A) : c.Axes := by
  intro j X p
  by_cases hj : j = some (py h hs)
  · subst j
    rw [Option.map_some, merge_y]
    exact f.winter.turn _ rfl _
  obtain ⟨j, rfl⟩ := (more_range h hs j).mpr hj
  rw [← (W.lock S).reindex_axis, f.winter.back]
  cases j
  · rfl
  · change _ = (W.lock S).axis (some (h.merge (Fin.castSucc _))) _
    rw [h.merge_castSucc]

variable [W.Equipped]

theorem Front.mass (f : c.Front A) : c.σ.mass = W.foundry.rank :=
  (funext f.weight).trans W.rank_eq.symm

theorem Front.register (f : c.Front A) : c.d.Register W.shop :=
  c.register f.mass f.ready

variable (W S h hs)

theorem exists_front [Diagonal.API] [Stock.StepLaw]
    [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]
    [(W.lock S).CanFold]
    (A : W.T.Atlas) [A.Valid] [A.Unit] :
    ∃ c : Cumulus W S h hs, c.Front A := by
  let G := W.gdress S (h.next hs)
  let H := W.gdress S h
  have : (stockOf G).Sound := (yachtOf G).sound_hull
  have : (stockOf H).Sound := (yachtOf H).sound_hull
  let σ := (SpoolData.length W.bg.N).op
  have wt : Diagonal.UnitWeight σ := fun _ => rfl
  obtain ⟨k, s, weather, winter⟩ := Diagonal.API.winter (radioConsole G)
    (radioConsole H) wt A (some (px h hs)) (py h hs)
    (fun h' => px_ne_py h hs (Option.some.inj h')) _ (more_range h hs)
  choose p hp using (fun {M : Type} (U : UFrame M) =>
    piers W S h s W.rank_eq.symm U)
  exact ⟨⟨inferInstance, k,σ, s, weather, p⟩, wt, winter, hp⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
