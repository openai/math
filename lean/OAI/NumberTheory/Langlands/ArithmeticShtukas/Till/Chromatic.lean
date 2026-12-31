module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Trial

/-!
# Making adverts: lower the degree (not the spacing) for the Trial after
the movies are secured. Sanction each day only sufficiently near the
limit. Allow the prices in the license to be written a different way
from the poster prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open LatticeModifications Sweep Replay Bill Stitch Mountain Cache Detect
open Filter _root_.Topology MeasureTheory UpperHalfPlane

section
variable {G : Grid} {d : ℕ}

/-- Reduce degree for the trial now that the camera requirements
are handled on a larger grid of the same spacing. -/
def lower (G : Grid) (d) (h : d ≤ G.d) : Grid :=
  { G with d, large := (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)).trans G.large }

theorem movie_lower (h : d ≤ G.d)
    {M : Type} {X Y : Cast} (D : Duplex M X Y (G.label 0))
    {f : ℝ} (P : Partner Y.C f) (s : ℕ → Finset M) (n : ℕ → ℕ) :
    D.Movie P s n →
    Duplex.Movie (G := lower G d h) D P s n := by
  rintro ⟨⟨r,m⟩,⟨B,A,i⟩,L,⟨p,b,c,e⟩,h⟩
  exact ⟨⟨r,m⟩,⟨B,A,i⟩,L,⟨p,b,c,e⟩,h⟩


lemma dawn_lower (h : d ≤ G.d) : dawn (lower G d h) ≤ dawn G := by
  simp only [dawn,turn,lower]
  omega

lemma lens_lower (h : d ≤ G.d) {X} :
    LensLaw G X → LensLaw (lower G d h) X := by
  rintro ⟨a,b,c,e,f,g⟩
  exact ⟨a,b,c,e,f,g⟩

end

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {L : Grid} {d : ℕ} {X Y : Cast}

lemma photos_lower (h : d ≤ L.d)
    {last : Option (Partnering Y)} {f : ℝ} {hf : Floor f} {Ω : Jordan μ}
    {n} (D : Duplex (Jordan μ) X Y (L.label n)) :
    Photos last f hf Ω n D →
    Photos (L := lower L d h) last f hf Ω n D := by
  cases n with
  | zero =>
    simp only [Photos]
    intro p a b c t k y m
    exact movie_lower h D _ _ _ (p a b c t k y m)
  | succ n => simp only [Photos]; exact id

variable {C B : Dial} {Q : ℍ → Price B.C.triCat}

abbrev tuned (B : Dial) (Q : ℍ → Price B.C.triCat) : Dial :=
  { B with price := Q }

abbrev hears (Q : ℍ → Price B.C.triCat) (s : Sonar d B) : Sonar d (tuned B Q) :=
  ⟨s.C, s.base, s.see⟩

abbrev stripped {M : Type} (o : Lotron d M C (tuned B Q)) : Lotron d M C B :=
  ⟨o.S, o.T, ⟨o.line.T, o.line.U, o.line.α, o.line.A, o.line.B, o.line.β,
    o.line.t, o.line.y, o.line.r, o.line.a⟩⟩

variable {q : ℍ → Price Y.base.C.triCat}
  (z : Spot d (Jordan μ) C (tuned Y.base.toDial q))

def Broadcast (sonar : Sonar d Y.base.toDial) (home : ℚ → Set Y.base.C.Obj)
    (last : Option (Partnering Y)) (p : Bridge X.base.toDial C)
    (n : ℕ) (f : ℝ) (hf : Floor f) (Ω : Jordan μ) (a : ℚ) (L : Grid) : Prop :=
  let τ : Mountain.Task (Jordan μ) := ⟨a,L.label n,Ω⟩
  ∃ o, z.license τ (hears q sonar) o ∧
    ∃ D : Duplex (Jordan μ) X Y (L.label n), ∃ fx fy,
      D.Matched Ω ∧ Collect home p Ω (z.y τ) (stripped o) D fx fy ∧
        Photos last f hf Ω n D

variable [Probe.PricingAPI]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {i : Poster W d X} {j : Poster W d Y}

/-- Arrange days, with degree still high enough for the camera.
Apply except for the `days` argument, which becomes the goal of
assembling a single broadcast. Proof adapted from our `Spot.advert` in Nights. -/
theorem advertise
    {s : Climate G W} {K : Set W} {last : Option (Partnering Y)}
    {p : Bridge X.base.toDial C} {vx}
    (h : d ≤ L.d)
    (hq : q = Y.base.price)
    (l : z.Lit s K vx j.house.fee)
    (fit : p.Fits i.house (z.house vx))
    (days : ∀ n, n < dawn L → ∀ f, ∀ hf : Floor f,
      ∀ Ω : Jordan μ, 0 < μ.real Ω → ∀ᶠ a in 𝓝[>] (0:ℚ),
        ∀ ξ, z.day ⟨a,L.label n,Ω⟩ ξ →
          Broadcast (X := X) (Y := Y) z j.sonar j.house.home last p n f hf Ω a L) :
    Advert (lower L d h) s K μ i j last := by
  subst q
  obtain ⟨meal,t,ok,start⟩ := l
  refine ⟨z.booth vx t,p,ok j.house.home,fit,?_⟩
  intro n hn f hf ε hε
  obtain ⟨U,u,m⟩ := meal (L.label n) ε hε
  refine ⟨U,u,?_⟩
  intro Ω sub pos
  have w := m Ω sub pos
  obtain ⟨a,ξ,-,k⟩ := w.exists
  refine ⟨(start k).1,z.slope,?_⟩
  filter_upwards [w, days n (hn.trans_le (dawn_lower h)) f hf Ω pos] with a ha broadcast
  obtain ⟨ξ,b,k⟩ := ha
  obtain ⟨o,l,D,x,y,r,c,v⟩ := broadcast ξ k
  exact ⟨o,D,x,y,ξ,b,(start k).2 l,r,c,photos_lower h D v⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
