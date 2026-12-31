module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Path
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Compact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.Sounds

/-!
# Era climate of disk corridors
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open Supply Cyc Nub Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}
    {f : Face} {X : Col → g.clock.Color}
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X a))
    {I : Type} {U : UFrame I}

include hx

namespace Config

lemma coast_fits (k : s.Packet → ℤ) (z : Pt p) :
    (g.coast l y k z X).Fits f :=
  plain_fits (g.bay_standard y k z) hx

lemma coast_climate {k} {z : I → Pt p} (h : Distant U y k z) :
    Terrain.Climate U f (fun i => g.coast l y (k i) (z i) X)
      (g.plain l (g.lids p) X) where
  toLegal := (plain_fits (g.lids_standard l _) hx).legal
  venue _ _ i d := g.bay_deep h i d
  side _ _ := .of_forall fun _ => rfl
  colors _ _ := tendsto_const_nhds

end Config

namespace ArcRY.Stride

variable {d : Stride p y} {D : I → Stride p y}

lemma fits (z : Pt p) : (d.t g l X z).Fits f := Config.coast_fits l hx ..

lemma harbor {v}
    (e : ∀ᶠ i in U.f, v i = d.ves g l X)
    {z : Vesper.Ends v} (r : Vesper.Racked U v z) :
    ∃ w, ∃ o : d.band.a.End,
      Vesper.Welcomes U f v z w (d.t g l X o.val) := by
  obtain ⟨o,h⟩ := rack_limit r _ e
  obtain ⟨w,g,-⟩ := repack e h (d.guest g l X o.val f.slots) (fits l hx o.val).legal
  exact ⟨w,o,g⟩

lemma corner_stationary (h : d.Thick)
    (e : ∀ᶠ i in U.f, (D i).island g l X = d.island g l X) :
    Island.Corner U f (island g l X ∘ D) where
  balmy := {
    tunes := fun s _ => e.mono fun i hi => by
      change ((D i).island g l X).v.Tunes s
      rw [hi]
      exact d.tunes _ _ _ h s
    trap := by
      intro J V ρ z r
      obtain ⟨w,o,g⟩ := harbor l hx
        ((ρ.tendsto.eventually e).mono fun i hi => congrArg Island.v hi) r
      exact ⟨w,_,g,fits l hx _,.of_forall fun _ => trivial⟩
  }
  stays _ := .of_forall fun i => (D i).guest g l X _ _
  season b := ((fits (d:=d) l hx (d.z b)).fitting
    (e.mono fun _ hi => congrArg (Island.T · b) hi)).season

lemma lodge (h : Tendsto (mine ∘ D) U.f atTop)
    (z : Vesper.Ends (ves g l X ∘ D)) :
    Vesper.Welcomes U f (ves g l X ∘ D) z
      (fun i => ((D i).t g l X (z i).val).venue)
      (g.plain l (g.lids p) X) where
  stays := .of_forall fun i => (D i).guest g l X _ _
  climate := Config.coast_climate l hx
    ⟨high h,tendsto_atTop_mono (fun i => (z i).prop.1.le) h⟩

lemma corner_deep (h : Tendsto (mine ∘ D) U.f atTop) :
    Island.Corner U f (island g l X ∘ D) where
  balmy := {
    tunes := fun s _ => (thick h).mono fun i hi => (D i).tunes _ _ _ hi s
    trap := fun ρ z _ => ⟨_,_,lodge l hx (h.comp ρ.tendsto) z,
      Config.plain_fits (g.lids_standard l _) hx, .of_forall fun _ => trivial⟩
  }
  stays _ := .of_forall fun i => (D i).guest g l X _ _
  season b := ⟨.of_forall fun _ => fits l hx _,_,
    Config.plain_fits (g.lids_standard l _) hx,
    (lodge l hx h (fun i => ((D i).island g l X).z b)).climate⟩

end ArcRY.Stride
end OAI.NumberTheory.Langlands.ArithmeticShtukas
