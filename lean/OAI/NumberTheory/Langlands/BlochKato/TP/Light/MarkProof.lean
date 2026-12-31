module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Read
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Valid.Critical
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Light: marker proof via arbitrarily small energy

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

variable (K) in
/-- Sole marker-geometric input (anchor/coin cover). -/
def MissLaw : Prop :=
  ∀ {F : Profile K} {a b}, Gentle F → 0 ≤ a → Miss a b →
    ∃ c, Covered F a c ∧ c ⊓ b = 0

namespace Film

variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


namespace Lit
variable (l : p.Lit R)
include l

lemma empty_v (g : Gentle F) (h : p.v d = F.moment) :
    p.z F d = ⊥ := by
  have := l.clear
  apply (l.small_z g d).eq_bot
  have k := l.upper g d
  simpa [spanLen,h] using k

variable [R.Valid]

lemma apart (law : MissLaw K) (g : Gentle F) (ha : 0 ≤ a) (m : Miss a b) :
    (p.beam R).Apart F a b := by
  obtain ⟨_,c,h⟩ := law g ha m
  exact ⟨_,l.covers g c,h⟩

lemma critical (law : MissLaw K) {x} (g : R.Rated F r)
    (h : a ⊓ x = 0) (m : Miss a b)
    (u : p.u d = Pole.width a) (v : p.v d = F.moment)
    (w : p.Wide r (d + p.x x + p.y b - p.x a)) :
    p.w d ⊓ p.marked F a (d + p.x x + p.y b) = ⊥ ∧
    p.w d ⊔ p.marked F a (d + p.x x + p.y b) = p.w (d + p.x x + p.y b) := by
  have ha := Beam.posL h
  refine l.valid.critical g.gentle h (l.apart law g.gentle ha m) u v F.moment_nonneg
    (w.high g) ?_
  intro ε pos
  obtain ⟨q,gq⟩ := g.gentle
  obtain ⟨G,k,_,_,t,s⟩ := Rates.Valid.near_null (R := R) gq 0 ε pos
  have f := g.gentle.add k.gentle
  obtain ⟨B,c,j⟩ := l.apart law f ha m
  exact ⟨F + G, f,
    show F.moment ≤ (F+G).moment by simp,
    show (F+G).moment ≤ F.moment + ε by simpa using t.le,
    s.le,l.z_anti g.gentle f (by simp), ⟨B,Beam.posL j,c⟩, fun _ => l.empty_v f⟩

lemma marks (law : MissLaw K) : p.Marks R where
  turn := l.turn
  cover := l.cover
  stable g h m w :=
    let s := l.valid.stable_add g.gentle h (l.apart law g.gentle (Beam.posL h) m) (w.high g)
    ⟨s.reflects,s.fill⟩
  critical := l.critical law
  detect g := l.detect g
  divide g h w := l.divide g h w

end Lit
end Film

theorem markAPI [R.Valid] (law : MissLaw K) : MarkAPI R :=
  fun l => l.marks law

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
