module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Spark
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Mirror

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Beacon
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information

namespace Pad
variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G]
  (S : Pad W G) {σ : Type}

/-- Mean-zero families on a pad's separator. -/
structure Plain (x : σ → Fl W) : Prop extends Good W S.sep x where
  aux : W.Register S.aux

/-- Fresh reading displacement. Quantified over all abelian output groups
(enough for joint readings by tensor product and for the desired stabilization). -/
def Calm (q : Param) (τ : ℝ) (x : σ → Fl W) : Prop :=
  ∀ {α γ : Type} [AddCommGroup γ] (e : S.book.Enc α) {r : α → γ}, Uniform r →
  ∀ (f : γ → G) (v : σ),
    let y := ((β q)⁻¹ • e.read r) * x v
    y.d₂ ((S.shift e (f ∘ r)).act y) ≤ τ

variable {D : ℕ}

/-- Digit displacement witnessed on the folded flag. -/
def movement {B : ℕ} (p : Polar W G D σ) (x : σ → Fl W)
    (b : S.book.Enc (ZMod B)) (t : G) : ℝ :=
  let y := (p.P S.sep x).ll (W.H b.box)
  y.d₁ ((S.shift b (fun a => (a.val : ℤ) • t)).act y)

/-- Shifted inputs for digit weights z. -/
def aimed (x : σ → Fl W) {α : Type} (e : S.book.Enc α)
    {d : ℕ} (z : α → Fin d → ℤ) (g : Fin d → G) (v : σ) : Fl W :=
  (S.shift e (fun a => dot (z a) g)).act ((x v).ll (W.H e.box))

/-- Requirements on inputs with a given movement threshold. -/
structure Bright (q : Param) (p : Polar W G D σ) (x : σ → Fl W) (m : ℝ)
    : Prop extends S.Plain x where
  moves : ∃ (b : S.book.Enc (ZMod (B q))) (t : G), m ≤ S.movement p x b t
  shines {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 ≤ a)
    {α : Type} (e : S.book.Enc α) (z : α → Fin d → ℤ)
    (hz : ∀ r i, |(z r i : ℝ)| ≤ a) :
    p.Glows q (e.box * S.sep) a Set.univ (S.aimed x e z)

end Pad

namespace Beacon

/-- Seeded binned inputs. -/
class Seeds : Prop where
  seed {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat]
    {G : Type} [AddCommGroup G] [Fintype G] {D : ℕ}
    {σ : Type} [Fintype σ] [Nonempty σ]
    (q : Param) (reach : ∃ j, N q j = D) (book : W.Bookable)
    {J : ℝ} (hJ : J ≤ q.t)
    (p : Polar W G D σ) (ready : p.Ready J) :
    ∃ (S : Pad W G) (x : σ → Fl W),
      S.Bright q p x 1e-18 ∧ S.Calm q 1e-23 x

/-- Stabilization. -/
class Stabilize : Prop where
  calm {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat]
    {G : Type} [AddCommGroup G] {D : ℕ}
    {σ : Type} [Fintype σ]
    {q : Param} {p : Polar W G D σ} (valid : p.P.Valid)
    {S : Pad W G} {x : σ → Fl W}
    (bright : S.Bright q p x 1e-18) (calm : S.Calm q 1e-23 x)
    {τ : ℝ} (pos : 0 < τ) :
    ∃ (S' : Pad W G) (x' : σ → Fl W),
      S'.Bright q p x' 1e-19 ∧ S'.Calm q τ x'

/-- Conclusion for controlled lenses. -/
structure Flare (q : Param) {p : Param} {W : Coh} [W.Metric]
    {G : Type} [AddCommGroup G] {σ : Type}
    (P : Polar W G p.D σ) (g : Gadget W p G) : Prop where
  bound {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 ≤ a)
    {J w} {L : Lens W G d} (lights : P.Lights J w L)
    {t err : ℝ} (fit : Fits q J d a w p.D t err)
    {α : Type} (e : g.book.Enc α) (z : α → Fin d → ℤ)
    (hz : ∀ r i, |(z r i : ℝ)| ≤ a) :
    L.Bound (e.box * g.sep) (fun h => g.out e (fun r => dot (z r) h)) t (g.theta + err)

class Flame : Prop where
  kindle {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat]
    {G : Type} [AddCommGroup G] [Fintype G]
    {σ : Type} [Fintype σ] [Nonempty σ]
    (q p : Param) (reach : ∃ j, N q j = p.D) (book : W.Bookable)
    {J : ℝ} (hJ : J ≤ q.t)
    (P : Polar W G p.D σ) (ready : P.Ready J) :
    ∃ (g : Gadget W p G) (b : g.book.Enc (ZMod (B q))),
      g.Spark b ∧ Flare q P g

end Beacon
end OAI.NumberTheory.BSD.RADCOM.C14
