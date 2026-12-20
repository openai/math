module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Pouch

/-!
# Wind book and day convexity estimates

For cross-letter secant bounds. A Wind carries pairs of stamps
held by the Long player and packet respectively. We need a
transport estimate when mixes (stamps of paired sums) are
placed further out on given affine lines.

Ward: underlying convexity estimates and c/hit shortening.
Secant: transport estimate.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

/-- Cost convexity tested by real upper bounds. -/
structure ConvexTab (f : ℝ → EReal) : Prop where
  le {a b r s : ℝ} (hr : f a ≤ r) (hs : f b ≤ s)
    {t} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    f ((1-t)*a+t*b) ≤ ↑((1-t)*r+t*s)

/-- A moving double stamp on β; negative bias. -/
def double (D : Deck) (p : Nat.Primes) (o d e : Base) (x : ξ → β)
    (s k : ℝ) : Pouch D p ξ :=
  badge D p (s • (o + k • d)) x +
  badge D p (s • (o + k • e)) x +
  cash (-(s*k * Play.bias β d e))

/-- Two-scaled matrix observation. -/
def punch (D : Deck) (v : FinPlace F) (q : Charge.Card F) (x : ξ → q.X)
    (b o : Base) (m n : ℝ) : Pouch D v.1 ξ :=
  stash (q.dusk v x (D.a.site b) (D.a.site o) m n)

/-- A moving hit. -/
def thump (D : Deck) (v : FinPlace F) (q : Charge.Card F) (x : ξ → q.X)
    (o d : Base) (s k : ℝ) : Pouch D v.1 ξ :=
  punch D v q x (s • (o + k • d)) (s • o) (s*k) s

lemma grab_double [Finite ξ] [Finite α] [Nonempty α] (o d e : Base) (x : ξ → β)
    (s k : ℝ) (f : α → ξ) :
    grab f (double D p o d e x s k) = double D p o d e (x ∘ f) s k := by
  simp only [double, map_add, grab_badge, grab_cash]

lemma grab_punch (v : FinPlace F) (q : Charge.Card F) (x : ξ → q.X)
    (b o : Base) (m n : ℝ) (f : α → ξ) :
    grab f (punch D v q x b o m n) = punch D v q (x ∘ f) b o m n := by
  simp only [punch, grab_stash, Charge.Card.pre_dusk]

lemma grab_thump (v : FinPlace F) (q : Charge.Card F) (x : ξ → q.X)
    (o d : Base) (s k : ℝ) (f : α → ξ) :
    grab f (thump D v q x o d s k) = thump D v q (x ∘ f) o d s k :=
  grab_punch ..

namespace Play

lemma glance_duo (s k : ℝ) (o d e : Base) (l v) :
    glance l v (duo c s k o d e : Play c ξ) =
      double _ _ o d e id (factor s l) (cut k l) := rfl

lemma glance_hit (s k : ℝ) (o d : Base) (q : Charge.Card F) (x : ξ → q.X) (l v) :
    glance l v (hit c s k o d q x) =
      thump _ v.val q x o d (factor s l) (cut k l) := rfl

end Play

/-- Moving estimates on a given day. -/
structure Ward (v : FinPlace F) (g : Day D.S v.1) : Prop where
  stamps {ξ I : Type} [Finite ξ] [Nonempty ξ] [Fintype I]
    {Y : I → Type} (x : ∀ i, ξ → Y i) (b d : I → Base) (z : Pouch D v.1 ξ) :
    ConvexTab fun t => tab g (z + ∑ i, badge D v.1 (b i + t • d i) (x i))
  double_price (ξ : Type) [Finite ξ] [Nonempty ξ] (o d e : Base)
    {s k : ℝ} (_hs : 0 < s) (_hk : 0 < k) :
    tab g (double D v.1 o d e (@id ξ) s k + badge D v.1 (s • o) id) = 0
  double_cut {ξ β : Type} [Finite ξ] [Nonempty ξ] [Finite β] [Nonempty β]
    (o d e : Base) (x : ξ → β) {k} (_hk : k ∈ Set.Ioc (0:ℝ) 1) :
    Discount g (double D v.1 o d e x 1 1) (double D v.1 o d e x 1 k)
  thump_cut {ξ : Type} [Finite ξ] [Nonempty ξ]
    {q : Charge.Card F} (_hq : q.Good) (x : ξ → q.X)
    (o d : Base) (_hd : ‖d‖ = q.H) {k} (_hk : k ∈ Set.Ioc (0:ℝ) 1) :
    Discount g (thump D v q x o d 1 1) (thump D v q x o d 1 k)

class WardAPI : Prop where
  day {F : NF} {M A} {c : Camp F M A} (G : Gala c) (v j) :
    Ward v.val (G.day v j)

/-- A pair of letters and its line of motion. x is the fresh one;
y belongs to the packet; b is the anchor for x. -/
structure Gust (Ω ξ : Type) where
  R : Type
  [add : AddCommGroup R]
  x : ξ → R
  y : Ω → R
  b : Base
  d : Base

attribute [instance] Gust.add

def Gust.mix (a : Gust Ω ξ) : Ω × ξ → a.R :=
  a.x ∘ Prod.snd + a.y ∘ Prod.fst

def Gust.atPos (a : Gust Ω ξ) (t : ℝ) : Base :=
  a.b + t • a.d

/-- Wind for all the gusts in one comparison. -/
structure Wind (Ω ξ : Type) where
  I : Type
  [many : Fintype I]
  gust : I → Gust Ω ξ

attribute [instance] Wind.many

namespace Wind

variable (w : Wind Ω ξ)

/-- Packet letters cover all required readings. -/
def Matches (i j : Ω) : Prop :=
  ∀ k, (w.gust k).y i = (w.gust k).y j

variable (D p)

/-- Moving fresh stamps. -/
def xs (t : ℝ) : Pouch D p ξ :=
  ∑ i, badge D p ((w.gust i).atPos t) (w.gust i).x

/-- Moving packet stamps. -/
def ys (t : ℝ) : Pouch D p Ω :=
  ∑ i, badge D p ((w.gust i).atPos t) (w.gust i).y

/-- Moving mixed stamps. -/
def mixes (t : ℝ) : Pouch D p (Ω × ξ) :=
  ∑ i, badge D p ((w.gust i).atPos t) (w.gust i).mix

/-- End packet stamps. -/
def launch (r : ℝ) : Pouch D p Ω :=
  ∑ i, badge D p (r • core) (w.gust i).y

end Wind

class SecantAPI : Prop where
  bound {F : NF} {D : Deck} {v : FinPlace F} {g : Day D.S v.1} (ward : Ward v g)
    {Ω ξ : Type} [Finite Ω] [Nonempty Ω] [Finite ξ] [Nonempty ξ] (w : Wind Ω ξ)
    {P : Pouch D v.1 Ω} {L : Pouch D v.1 ξ} {z l b h : ℝ}
    (hP : tab g P = z) (hL : tab g L = l) (hold : L + w.xs D v.1 0 ≤ L)
    (back : tab g (P + w.ys D v.1 (-1)) ≤ b)
    (tip : tab g (grab Prod.fst P + grab Prod.snd L + w.mixes D v.1 1) ≤ h) :
    tab g (P + w.ys D v.1 0) ≤ ↑((b + h - l)/2)

end OAI.NumberTheory.BSD.RADCOM.CT
