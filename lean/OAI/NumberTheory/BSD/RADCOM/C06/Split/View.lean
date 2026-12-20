module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Duel
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Sight

/-!
# Coupled views by conditioning at a base duel (service)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace

variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G} [Group G]

def Shore.domain (s : Shore o) : Domain s.B where
  Sees P x := W.Bundle P ∧ (s.pad P).Inv x

namespace Duel
variable (d : Duel o) (F : ℕ → Set G)

/-- Cap for measured cuts. -/
def cap : ℕ → W.G.Cut := fun n => d.V.cut (F n)

def leftSight : Sight d.l.B where
  toDomain := d.l.domain
  view P x n := x * (gen d.r.B).full ⊓ (gen P).full * d.cap F n

def rightSight : Sight d.r.B where
  toDomain := d.r.domain
  view P y n := gcyl d.r.B P d.l.B y ⊓ (gen P).full * d.cap F n

end Duel

class ViewTheory : Prop where
  coupled {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {d : Duel o} (h : d.Base)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n))
    {p : Scale} (hp : ∀ n, p.mass n = o.game.prob d (F n)) :
    (d.leftSight F).Coupled (d.rightSight F) (d.l.B * d.r.B) (d.cap F) p

end OAI.NumberTheory.BSD.RADCOM.Split
