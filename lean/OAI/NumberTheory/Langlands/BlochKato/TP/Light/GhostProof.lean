module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.EchoSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.EchoDetect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.CombPie

/-!
# Light: ghost tuple theorem

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

namespace Lit
variable (l : p.Lit R)
include l

variable [R.Valid] (law : SealLaw R) {q : Pins K}
include law
variable {J : Type} {o : J → Echo K}
variable (g : ∀ j, (o j).Chamber R q.v)
    (u : ∀ j, MaxPlateau (o j).P q.v q.x q.y)

include g u

lemma grid (d) :
    Grid (p.pool q d) (p.base q d) (fun j => p.tooth q d (o j)) where
  base := l.base_le q d
  lower _ _ := base_le_tooth
  upper j i := l.tooth_le (g j) d i
  detects j := l.detect_tooth law (g j) (u j) d
  full j := l.epic_pool law (g j) d
  inside j k i := l.epic_tooth law (g j) (g k) d i

lemma split [Finite J] : p.Split q.v q.a q.b o where
  lower d h := by
    rw [l.block_entry g]
    exact base_entry h
  upper d h := by
    rw [l.block_entry g]
    exact (l.grid law g u d).entry_le h
  detect {d _} x k := by
    simp only [l.block_entry g] at k
    exact (l.grid law g u d).detect x k
  epic d x t := by
    simp only [l.block_entry g]
    exact (l.grid law g u d).epic.patch x t
  pair {d} x y := ⟨l.fill_base (q := q) ⟨x,y⟩,l.read_base q d⟩
  move s d h := by
    simp only [l.block_entry g,entry,l.move_base s,
      fun j => l.move_tooth (g j) s]
  incident {d x} j i w hx k := by
    simp only [l.block_entry g] at k
    have t := g j
    have v := l.unslack t.comb q.na q.nb w
    rw [← l.read_channel (t.comb.small i) v]
    exact ⟨hx,l.tooth_start t d i ((l.grid law g u d).incident (le_wAway hx) j i k)⟩

end Lit
end Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

theorem ghostAPI [R.Valid] (law : SealLaw R) : GhostAPI R := by
  intro _ _ _ _ _ _ _ l
  exact ⟨by
    intro v x y _ _ _ nx ny g u
    exact l.split (q := ⟨v,x,y,nx,ny⟩) law g u⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
