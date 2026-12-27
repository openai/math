module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BNLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Listener
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open MeasureTheory
open scoped RealInnerProductSpace

/-- A monotone requirement on a context pointed by a symbol. -/
structure Standard (K D : Type) [CommMonoidWithZero K] where
  accepts : Temp → ∀ {L : Type}, Factor Point K L → Base → (L → D) → Prop
  dvd {t L} {F G : Factor Point K L} {c s} :
    accepts t F c s → F ∣ G → accepts t G c s
  pull {t L} {F : Factor Point K L} {c s} :
    accepts t F c s → ∀ {M} (r : M → L), accepts t (Factor.pull r F) c (s ∘ r)
  shift {t L} {F : Factor Point K L} {c s} :
    accepts t F c s → ∀ d, accepts t (Factor.map (Space.map (· + d)) F) (c+d) s

variable {K : Type} [NontriviallyNormedField K]

/-- Choice of output algebras, and a temperature-wise probing recipe. -/
structure Bands (K : Type) [NontriviallyNormedField K] where
  alg : ∀ {ι L : Type} [Finite L] [Nonempty L]
    (_ : Zoom ι) (_ : Reel ι K L) (_ : ι → Base), BandAlg K
  eval : ∀ {ι L : Type} [Finite L] [Nonempty L]
    (z : Zoom ι) (F : Reel ι K L) (c), Listener L (alg z F c)
  probe : ∀ {D : Type}, TestWord K D → ℝ → Temp → Factor Point K D

namespace Bands

variable (A : Bands K) {ι L D : Type}

def mic [Finite L] [Nonempty L] (z : Zoom ι) (F : Reel ι K L) (c) (s : L → D) :
    Listener D (A.alg z F c) :=
  (A.eval z F c).comp s

def probeReel (z : Zoom ι) (w : TestWord K D) (b : ℝ) : Reel ι K D :=
  fun i ↦ A.probe w b (z.t i)

/-- A suite of standards tests a predicate in live contexts with a held symbol. -/
def ByStandards (T : MicTest K D) : Prop :=
  ∃ S : Set (Standard K D),
    ∀ {ι L : Type} [Finite L] [Nonempty L]
      {z : Zoom ι} {F : Reel ι K L} {c} {s : L → D},
      z.Live F → z.Holds F (locs c) s →
      (T (A.mic z F c s) ↔ ∀ p ∈ S, ∀ᶠ i in z.ul, p.accepts (z.t i) (F i) (c i) s)

lemma closed_by_standards
    (atom : ∀ (w : TestWord K D) b, A.ByStandards (fun l ↦ Deep b (l.hear w)))
    {T : MicTest K D} (h : ClosedTest T) :
    A.ByStandards T := by
  let S := {p : Standard K D |
    ∀ {ι L : Type} [Finite L] [Nonempty L] {z : Zoom ι} {F : Reel ι K L}
      {c} {s : L → D}, z.Live F → z.Holds F (locs c) s → T (A.mic z F c s) →
      ∀ᶠ i in z.ul, p.accepts (z.t i) (F i) (c i) s}
  use S
  intro _ _ _ _ z F c s live holds
  refine ⟨fun h _ p ↦ p live holds h, fun e ↦ h _ ?_⟩
  intro w b d
  obtain ⟨s,g⟩ := atom w b
  refine (g live holds).mpr (fun p hp ↦ e p ?_)
  intro _ _ _ _ _ _ _ _ v t r
  exact (g v t).mp (d _ r) p hp

structure Laws : Prop where
  interp {D : Type} (w : TestWord K D) (t : Temp) {r b₁ b₂ b : ℝ}
      (hr : r ∈ Set.Icc (0 : ℝ) 1) (e : b = (1-r)*b₁ + r*b₂) :
    Factor.Interp r (A.probe w b₁ t) (A.probe w b₂ t) (A.probe w b t)
  atom {D : Type} (w : TestWord K D) (b : ℝ) :
    A.ByStandards (fun l ↦ Deep b (l.hear w))
  displaced {ι L : Type} [Finite L] [Nonempty L]
      {z : Zoom ι} {F : Reel ι K L} {c} {x : L → K} {P : Page}
      {d : ι → Plane} {b b' : ℝ} {U : Cell}
      (v : z.Live F)
      (h : z.Holds F (locs c) x)
      (k : z.Holds F (fun i ↦ P.place (d i + (c i).plane)) x)
      (deep : ∀ l, Deep b (x l))
      (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b' ≤ b + ⟪d i,q⟫) :
    Deep b' ((A.alg z F c).pr.proj P U (A.eval z F c x))
  transport {ι L : Type} [Finite L] [Nonempty L]
      {z : Zoom ι} {F : Reel ι K L} {c c' : ι → Base} {d : Base}
      (v : z.Live F) (e : ∀ᶠ i in z.ul, c' i = c i + d) :
    ∃ s : Shuttle (A.alg z F c) (A.alg z F c'),
      ∀ {x : L → K} (_ : z.Holds F (locs c) x) (_ : z.Holds F (locs c') x)
        (P : Page) {U : Cell} {h : ℝ} (_ : ∀ q ∈ U, ⟪Base.plane d,q⟫ ≤ h),
        s.Rel h
          ((A.alg z F c).pr.proj P U (A.eval z F c x))
          ((A.alg z F c').pr.proj P U (A.eval z F c' x))
  force {ι L D : Type} [Finite L] [Nonempty L]
      {z : Zoom ι} {F : Reel ι K L} {c} {s : L → D} {w : TestWord K D} {b : ℝ}
      (v : z.Live F)
      (h : z.Holds F (locs c) s)
      (dvd : ∀ᶠ i in z.ul, Reel.attach c s (A.probeReel z w b) i ∣ F i) :
    Deep b ((A.mic z F c s).hear w)
  fee {ι L D : Type} [Finite L] [Nonempty L]
      {l : Lens ι K} {F : Reel ι K L} {c} {s : L → D}
      {w : TestWord K D} {b : ℝ} {P : Page} {V : Cell} {g : Plane → ℝ}
      (hF : l.Good F)
      (h : l.Holds F (locs c) s)
      (hv : 0 ∉ V)
      (hg : Integrable g Lam)
      (bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
        (q ∈ V → (A.alg l.toZoom F c).DeepAt P q (b - g q) ((A.mic l.toZoom F c s).hear w))) :
    l.Range F (Reel.attach c s (A.probeReel l.toZoom (.proj P V w) b)) 0
      (∫ q, g q ∂Lam)

end Bands

abbrev BandKit (K : Type) [NontriviallyNormedField K] := {A : Bands K // A.Laws}

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
