module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Window
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Pour

/-!
# Parallel scans compare the actual chests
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

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

variable {v : JointWord a t} {w : JointWord o t} {L : Metal}
    {k : Chest M v} {l : Chest M w}

namespace Chest.Loaded

theorem pays (x : k.Loaded σ ρ Ω) (i : Window σ v L) :
    (k.row.map i.look).Visa (i.cash ρ Ω) i.seen.hom := by
  obtain ⟨_, h⟩ := x.earn i.wide _ i.good i.draw
  exact h

theorem rich (x : k.Loaded σ ρ Ω) (a₀ : Abundant σ ρ Ω) (i : Window σ v L) :
    Rich Ω L (k.row.map i.look) := by
  obtain ⟨e, _⟩ := x.pays i
  exact ⟨till a, i.f, 1, _, i.good, a₀.funds.complete,
    (a₀.money i.wide).rich (a₀.flush.buoy i.white), ⟨e.symm⟩⟩

theorem fat (x : k.Loaded σ ρ Ω) (a₀ : Abundant σ ρ Ω)
    {s : Scanner (jointDock a t).D}
    (h : ∀ᶠ p in s.high, ∃ i : Window σ v s.L, Nonempty (i.look ≅ s.read p)) :
    s.Fat Ω k.row :=
  h.mono fun _ ⟨i, ⟨e⟩⟩ => (x.rich a₀ i).iso (k.row.moveIso e)

end Chest.Loaded

omit [Serre.Available] in
private theorem peep {C D E : DGCat.{0}} (F : C ⟶ D) (G : Strict D E) :
    (F.h ⋙ G.h).Additive := by infer_instance

theorem Abundant.shelter (h : Abundant σ ρ Ω) (o : Overcast σ v) :
    ∃ k : Chest M v, k.Strong σ ρ Ω := by
  obtain ⟨k, x⟩ := h.issue v
  obtain ⟨s, g, c⟩ := o
  obtain ⟨m, t⟩ := taps_fat g (x.fat h c) (by
    filter_upwards [c] with p hp
    obtain ⟨i, ⟨e⟩⟩ := hp
    apply (Functor.additive_iff_of_iso e).mp
    dsimp only [Window.look, view, Stand.see]
    exact peep _ _)
  exact ⟨⟨k.tgt, k.cash, m⟩, ⟨x.earn⟩, t⟩

variable {F : (jointDock a t).D.Obj ⥤ (jointDock o t).D.Obj}
    {f : F.obj (cell (header v)) ⟶ cell (header w)}

theorem Parallel.overcast (h : Parallel σ f ρ τ Ω) : Overcast σ w := by
  obtain ⟨_, s, g, hi⟩ := h
  exact ⟨s, g, hi.mono fun _ ⟨_, j, _, e⟩ => ⟨j, e⟩⟩

theorem Parallel.visa (h : Parallel σ f ρ τ Ω) (o₀ : Abundant σ τ Ω)
    (x : k.Loaded σ ρ Ω) (y : l.Loaded σ τ Ω) :
    (k.row.map F).Visa l.row f := by
  obtain ⟨_, s, g, hi⟩ := h
  have rl := y.fat o₀ (hi.mono fun _ ⟨_, j, _, e⟩ => ⟨j, e⟩)
  have c : ∀ᶠ p in s.high, ((k.row.map F).map (s.read p)).Visa
      (l.row.map (s.read p)) ((s.read p).map f) := by
    refine hi.mono ?_
    rintro _ ⟨i, j, ⟨e, a⟩, ⟨n⟩⟩
    exact carryVisa (categorize (m := i.cash ρ Ω) (n := j.cash τ Ω)
      e i.seen j.seen (x.pays i) (y.pays j) a) n
  exact g.visa ((rl.and c).mono fun _ ⟨r, e, _⟩ => r.iso e.symm) rl f c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
