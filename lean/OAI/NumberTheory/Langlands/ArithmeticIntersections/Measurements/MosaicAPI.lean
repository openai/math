module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core

/-!
# Vertical harmonic comparison: multisite replacement at a quotation

Auxiliary grade-one wire low to high time (`seats` bundle),
with terminal charging by `launch` and `land` (`Post` scalar matrices).
A `Kiosk` inserts one new small leg at a vertical intermediate site.
Its factor can depend on the auxiliary wire seat, and use live signals there,
charging against their supplies.

`API` says we can insert a fixed number of these legs in the cap-extraction
quotation, paying a constant (relative to the original bill), if local charges
stay bounded for each leg. In particular, **uniform** in all the sizes
and scores of the kit, stamp, caps and legs. No need to order the intermediate
sites or rule out collisions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Oscillator Literal

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Stamp extraction, open in an extra polynomial factor. -/
def Oscillator.Frame.ticket (f : Frame s) (M : Osc p L) (cap : Caps) (T : Stamp s p N L)
    (l : L) (u : T.tag.Val) (i : s.ι)
    (b : (f.dst M noPenalty cap T).Row i) (a : (f.src M noPenalty cap T).Row i) :
    Poly p Var →ₗ[QpBar p] QpBar p :=
  (f.kernel M cap l i b.1 a.1).comp (LinearMap.mulLeft _ (T.tile l u i b.2 a.2))

theorem Oscillator.Frame.ticket_apply (f : Frame s) (M : Osc p L) (cap : Caps)
    (T : Stamp s p N L) (l u i b a P) :
    f.ticket M cap T l u i b a P =
      f.kernel M cap l i b.1 a.1 (T.tile l u i b.2 a.2 * P) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal Vertical Salon

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

abbrev seats : Space s where
  grade := 1
  basis := Chair
  bound := ⟨1, .of_forall fun i => by simp [Chair]⟩

/-- Output at one vertical site. -/
structure Kiosk (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  time : ℝ
  I : Type
  [finite : Finite I]
  score : I → ℝ
  X : Type
  [finiteX : Finite X]
  z : X → Signal p L
  weight : X → ℝ
  piece : I → Post s (Poly p X)

attribute [instance] Kiosk.finite Kiosk.finiteX

abbrev Kiosk.tag (g : Kiosk s p L) : Tag N := .single (0, g.time) g.score

abbrev Kiosk.val (g : Kiosk s p L) (l : L) (u : g.I) (i : s.ι) (k : Chair i) :=
  MvPolynomial.aeval (fun j => g.z j l) (g.piece u i k k)

structure Kiosk.OK {c : LocalScene p N} [Finite L] (g : Kiosk c.s p L) (K : Kit c.s p N L)
    (s t rent : ℝ) : Prop where
  low : s < g.time
  high : g.time < t
  live : ∀ j, K.Live g.time (g.z j)
  supply : ∀ j, Supply c 1 K (0, g.time) (g.z j) (g.weight j)
  safe : ∀ u, Post.Safe c.frame (g.piece u) g.weight (g.score u - rent)

def diagram {J : Type} [Fintype J] (c : LocalScene p N) (K : Kit c.s p N L)
    (g : J → Kiosk c.s p L) (cap : Caps) (T : Stamp c.s p N L)
    (s t : ℝ) (launch land : Post c.s (QpBar p)) :
    Entries (QpBar p) L
      (c.frame.src K.osc noPenalty cap T ⊗ᵦ .leaf seats s)
      (c.frame.dst K.osc noPenalty cap T ⊗ᵦ .leaf seats t)
      (T.tag ⊗ₜₛ Tags.pi fun j => (g j).tag) :=
  fun l u i b a => ∑ k,
    (land i b.2 k * launch i a.2 k) *
      c.frame.ticket K.osc cap T l u.1 i b.1 a.1 (∏ j, (g j).val l (u.2 j) i k)

class API : Prop where
  replace {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] (c : LocalScene p N)
    {s t : ℝ} (h : s < t) (rent : ℝ) (J : Type) [Fintype J] :
    ∃ C : ℝ, ∀ {L : Type} [Finite L] (K : Kit c.s p N L) (_hK : K.Good)
      (g : J → Kiosk c.s p L) (cap : Caps) (T : Stamp c.s p N L)
      (_hT : T.Legal K.osc)
      (_ok : ∀ j, (g j).OK K s t rent)
      (launch land : Post c.s (QpBar p)) (a b : ℝ),
      Post.Sound c.frame launch a → Post.Sound c.frame land b →
      let d := diagram c K g cap T s t launch land
      Valid c.budget _ _ _ d ∧
      c.reader.read _ _ _ d ≤ (bill c K T).shift ↑(C - a - b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
