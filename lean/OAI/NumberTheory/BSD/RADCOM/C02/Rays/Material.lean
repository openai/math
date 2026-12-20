module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Record
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Path
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Box
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open OAI.NumberTheory.RankCircuits Filter Topology
open CT Fan Dusk
open OAI.NumberTheory.HeckeWeil Ent

variable {F : NF} {M : Tape.WeightPlan} {p : Nat.Primes} {A : Rows ℕ}

abbrev Range (p : Nat.Primes) (A : Rows ℕ) := ℝ → Vox p A

structure Range.Good (D : TPM.Deck E) (M : Tape.WeightPlan) (m : ℝ) (x : Range p A) :
    Prop where
  close {t} : 0 ≤ t → (x t).Close
  zero : (x 0).Like D (Vox.origin p A)
  cross {t u} : 0 ≤ t → 0 ≤ u → (x t).Cross D M N (x u) (m * (t-u)^2)
  stamp {t} : 0 ≤ t → (x t).Stamped D

lemma Range.Good.echo {D : TPM.Deck E} {m : ℝ} {x : Range p A} (h : x.Good D M m)
    {t} (ht : 0 ≤ t) : (x t).Echo D M N (m * t^2) where
  close := h.close ht
  self := by simpa using h.cross ht ht
  left := by simpa using (h.cross ht le_rfl).like .refl h.zero
  right := by simpa using (h.cross le_rfl ht).like h.zero .refl

open Witt (Digit)
open Tape (PosLat)

abbrev Draft (M : Tape.WeightPlan) (p : Nat.Primes) :=
  ∀ G : Digit p M, G.Pos → Vox p (labels G.reg) → Prop

abbrev labelsGate {A B : Reg M.scale} (g : Gate A B) :
    (labels A).Gate (labels B) := g

abbrev joinGate (A B : Reg M.scale) :
    ((labels A).prod (labels B)).Gate (labels (A ×ₑ B)) :=
  fun _ => .refl _

structure Draft.Good (D : TPM.Deck E) (m : Draft M p) : Prop where
  has (G : Digit p M) (a : G.Pos) : ∃ x, m G a x
  echo {G a x} : m G a x → ∃ v, x.Echo D M N v
  cross {G a x b y} : m G a x → m G b y → x.Cross D M N y (PosLat.d2 a b)
  d2_self (G : Digit p M) (a : G.Pos) : PosLat.d2 a a = 0
  scalar (G : Digit p M) {t} : 0 ≤ t →
    m G (PosLat.shift ⊥ t) (Vox.record p (labels G.reg) t)
  product {G a x H b y} : m G a x → m H b y →
    m (G.prod H) (a.prod b) ((x.tensor y).act (joinGate G.reg H.reg))
  pull (G : Digit p M) {H : Digit p M} (g : RIso G.reg H.reg) {b y} :
    m H b y → m G (Digit.Pos.pull G g.hom b) (y.act (labelsGate g.gate).symm)


abbrev shearGate {A B : Reg M.scale} (f : Value A B) :
    ((labels A).prod (labels B)).Gate ((labels A).prod (labels B)) :=
  Gate.shear f

def Shears (D : TPM.Deck E) {A B : Reg M.scale} (x : Vox p (labels A))
    (y : Vox p (labels B)) (f : Value A B) : Prop :=
  ((x.tensor y).act (shearGate f)).Like D (x.tensor y)

structure Caption (D : TPM.Deck E) (v : FinPlace F) (m : Draft M v.1)
    (R : Tape.Request F M) (W : Tape.Modulus) (ψ : ℕ → Profile R.B.band)
    (x : Range v.1 (labels (R.reg W))) : Prop where
  good : x.Good D M R.mass
  bills {t} : 0 < t → ∀ᶠ n in Tape.limFilter, ∀ ι a, ∃ b,
    ((x t).rep N).bill D n ι a =
      (∑ j : Fin (N n), ∑ k : R.d.idx n,
        postX D v R n (ψ n)
          (fun z : captionRows R W n => z j k)
          (Tape.n n * t) ι a) + cash b
  shear {t w} : 0 < t → Witt.Precise v.1 w R.B t →
    ∃ y, m _ (Witt.box (v.2.comp R.σ) R.d w R.B t) y ∧
      Shears D (x t) y (Tape.digit R.K R.d W v.1 w)

class Records : Prop where
  good (D : TPM.Deck E) (M : Tape.WeightPlan) (p : Nat.Primes)
      (A : Reg M.scale) :
    Range.Good D M A.rate (Vox.record p (labels A))

class Material : Prop where
  has (D : TPM.Deck E) (M : Tape.WeightPlan) :
    ∃ m : ∀ p, Draft M p,
      (∀ p, (m p).Good D) ∧
      ∀ (F : NF) (R : Tape.Request F M) (W : Tape.Modulus),
        ∃ ψ : ℕ → Profile R.B.band, Tendsto (fun n => (ψ n).error) Tape.limFilter (𝓝 0) ∧
        ∀ v : FinPlace F, (∀ n, v.1.val ^ layers R.B n ∣ W.val n) →
          ∃ x, Caption D v (m v.1) R W ψ x

end OAI.NumberTheory.BSD.RADCOM.Rays
