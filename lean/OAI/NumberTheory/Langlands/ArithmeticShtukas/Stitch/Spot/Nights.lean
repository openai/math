module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Trial

/-!
# Licensing criterion for adverts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Spot

variable {C : Dial}
  (z : Spot L.d (Jordan μ) C Y.base.toDial)
  {s : Climate G W} {K : Set W}

/-- A particular booking, at the label corresponding to n. The
quantification over ∅ mask interior is only for bookkeeping; no
photo is needed there. -/
def Booking
    (sonar : Sonar L.d Y.base.toDial) (home : ℚ → Set Y.base.C.Obj)
    (last : Option (Partnering Y)) (p : Bridge X.base.toDial C)
    (f : ℝ) (hf : Floor f) (n : ℕ)
    (a : ℚ) (Ω : Jordan μ) : Prop :=
  let τ : Mountain.Task (Jordan μ) := ⟨a,L.label n,Ω⟩
  ∃ o, z.license τ sonar o ∧
    ∃ (D : Duplex (Jordan μ) X Y (L.label n)), ∃ fx fy,
      D.Matched Ω ∧ Collect home p Ω (z.y τ) o D fx fy ∧
        Photos last f hf Ω n D

def Nights
    (sonar : Sonar L.d Y.base.toDial) (home : ℚ → Set Y.base.C.Obj)
    (last : Option (Partnering Y)) (p : Bridge X.base.toDial C) : Prop :=
  ∀ n, n < dawn L → ∀ f, ∀ hf : Floor f,
    ∀ {Ω : Jordan μ} {a ξ}, 0 < μ.real Ω → z.day ⟨a,L.label n,Ω⟩ ξ →
      z.Booking sonar home last p f hf n a Ω

variable {i : Poster W L.d X} {j : Poster W L.d Y}
  {last : Option (Partnering Y)} {p : Bridge X.base.toDial C}

lemma advert [Probe.PricingAPI]
    {vx} (l : z.Lit s K vx j.house.fee)
    (fit : p.Fits i.house (z.house vx))
    (nights : z.Nights j.sonar j.house.home last p) :
    Advert L s K μ i j last := by
  obtain ⟨meal,t,ok,start⟩ := l
  refine ⟨z.booth vx t,p,ok j.house.home,fit,?_⟩
  intro n hn f hf ε hε
  obtain ⟨U,u,h⟩ := meal (L.label n) ε hε
  refine ⟨U,u,?_⟩
  intro Ω sub pos
  have w := h Ω sub pos
  obtain ⟨a,ξ,-,d⟩ := w.exists
  refine ⟨(start d).1,z.slope,?_⟩
  filter_upwards [w] with a ha
  obtain ⟨ξ,b,d⟩ := ha
  obtain ⟨o,l,D,x,y,m,c,v⟩ := nights n hn f hf pos d
  exact ⟨o,D,x,y,ξ,b,(start d).2 l,m,c,v⟩

end Spot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
