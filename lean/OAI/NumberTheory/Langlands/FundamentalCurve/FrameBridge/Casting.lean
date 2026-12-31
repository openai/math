module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Gate
public import OAI.NumberTheory.Langlands.ED.PriceAPI
public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FramePair
import OAI.NumberTheory.Langlands.ED.FieldPass.CrossPrice
import OAI.NumberTheory.Langlands.ED.Diagram.Priced
import OAI.NumberTheory.Langlands.ED.FieldPass.FieldPassOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical

/-!
# Limit of joint event prices

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter MeasureTheory
open scoped Ac Topology

/-! ## Claiming joint event prices in the box-pencil -/

section

section ticket
variable [Division] {d : Type} [Fintype d] {e : Type} [Fintype e]
variable {S : Arith} {M : Type} [MeasurableSpace M]

set_option backward.isDefEq.respectTransparency.types false in
structure Receipt (s : Scalar S) (A : Diagram d S.B) (B : Diagram e S.B)
    (E : Set M) (p : Mor (A 0 ⊗ₒ B 0) (A 0 ⊗ₒ B 0))
    (mass : ℝ) (price : (d ⊕ e → ℤ) → ℝ) where
  scalar : s.Valid
  X : Diagram (d ⊕ e) S.B
  horiz : s.Horizontal X
  split : TensorSplit A B X
  ext : X.EndAtZero
  m : Label (X 0) M
  proj : (baseSplit split).inv ≫ₐ X.proj m E 0 ≫ₐ (baseSplit split).hom = p
  priced : X.Priced m E
  law : m.law.real E = mass
  cost (x : d ⊕ e → ℤ) : (X.price m (fun i => x i) (fun i => x i) E).re = price x


variable [Division.Laws] [PencilExtension.{0}] {J : Type} {u : UFrame J}
variable {T : Arith}
variable {s : Scalar S} {τ : Scalar T} {v' : Passage u (fun _ => S) T}
variable {A : J → Diagram d S.B} {A' : Diagram d T.B}
variable {B : J → Diagram e S.B} {B' : Diagram e T.B}
variable {E : J → Set M} {E' : Set M}
variable {p : ∀ n, Mor (A n 0 ⊗ₒ B n 0) (A n 0 ⊗ₒ B n 0)}
variable {p' : Mor (A' 0 ⊗ₒ B' 0) (A' 0 ⊗ₒ B' 0)}
variable {m : J → ℝ} {m' : ℝ}
variable {z : J → (d ⊕ e → ℤ) → ℝ} {z' : (d ⊕ e → ℤ) → ℝ}

theorem Receipt.limit
    (compat : ∀ x, v'.unit.mor v'.unit (fun _ => s x) = τ x)
    (a : FieldPass v' A A') (b : FieldPass v' B B')
    (h : ∀ n, Nonempty (Receipt s (A n) (B n) (E n) (p n) (m n) (z n)))
    (h' : Nonempty (Receipt τ A' B' E' p' m' z'))
    (hp : let c := (a.bridge 0).tensor (b.bridge 0); c.Arrives c p p') :
    Tendsto m u.f (𝓝 m') ∧ ∀ x, Tendsto (fun n => z n x) u.f (𝓝 (z' x)) := by
  let r n := (h n).some
  obtain ⟨r'⟩ := h'
  have l := FieldPass.cross_price a b (fun n => (r n).split) r'.split
    (fun n => (r n).scalar) r'.scalar compat
    (fun n => (r n).horiz.pencil) r'.horiz r'.ext (fun n => (r n).priced) r'.priced
    (by simp only [proj]; exact hp)
  constructor
  · have h := l.law
    have mfun : (fun n => ((r n).m.law).real (E n)) = m :=
      funext fun n => (r n).law
    erw [r'.law, mfun] at h
    exact h
  · intro x
    have hx : GaussRat.toComplex ∘ (fun i => (x i : GaussRat)) = fun i => (x i : ℂ) := by
      ext
      simp
    simpa only [hx,cost] using l.price (fun i => (x i : GaussRat))

end ticket

variable [Division] {d : Type} [Fintype d] {e : Type} [Fintype e] {S : Arith} [Full S]
variable {s : Scalar S} {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H} {A : FramedList Q d Y} {B : FramedList Q e Z}
def bill (s : Scalar S) (r : Label (Q ⊗ₒ Q) H) (A : FramedList Q d Y)
    (B : FramedList Q e Z) (E : Set ((Y × Z) × H)) (x : d ⊕ e → ℤ) : ℝ :=
  (A.crossPrice s B r (fun i => x i) (fun i => x i) E).re

variable [Division.Laws] [PencilExtension.{0}] [FrameAPI]

omit [StandardBorelSpace Y] [StandardBorelSpace Z] [MeasurableInv H]
  [StandardBorelSpace H] [FrameAPI] in
theorem GoodFrame.exists_split (ha : GoodFrame s r A) (hb : GoodFrame s r B) :
    ∃ X, s.Horizontal X ∧ Nonempty (TensorSplit A.full B.full X) :=
  Thread.exists_split (r := r) ⟨ha.scalar, ha.edge.weak, ha.toValid, hb.toValid⟩

variable {X : Diagram (d ⊕ e) S.B} {E : Set ((Y × Z) × H)}

omit [Division.Laws] [PencilExtension] in
theorem GoodFrame.proj (ha : GoodFrame s r A) (hb : GoodFrame s r B)
    (hx : s.Horizontal X) (i : TensorSplit A.full B.full X)
    (he : MeasurableSet E) :
    (baseSplit i).inv ≫ₐ X.proj ((A.weave B r).iso (baseSplit i).symm) E 0 ≫ₐ
      (baseSplit i).hom = project (A.weave B r) E := by
  have h := ha.pair hb
  rw [← FrameAPI.project_eq_proj ha.scalar hx (h.split hx i).paints he,
      FrameAPI.project_iso h.integral _ he]
  simp

theorem GoodFrame.receipt (ha : GoodFrame s r A) (hb : GoodFrame s r B)
    (he : MeasurableSet E) :
    Nonempty (Receipt s A.full B.full E (project (A.weave B r) E)
      ((A.weave B r).law.real E) (bill s r A B E)) := by
  obtain ⟨X,hx,⟨i⟩⟩ := ha.exists_split hb
  have h := (ha.pair hb).split hx i
  exact ⟨{
    scalar := ha.scalar
    X := X
    horiz := hx
    split := i
    ext := Diagram.endAtZero_iff.mpr (hx.determined ha.scalar)
    m := _
    proj := ha.proj hb hx i he
    priced := h.paints.priced (hx.family ha.scalar) he
    law := by rw [Meter.iso_law]
    cost := by intro x; rw [bill,h.price _ _ E he]
  }⟩

end

/-! ## Arrival of a joint claim through linked events -/

section

section
variable {J : Type} {u : UFrame J} {S T : Arith}
variable {v' : Passage u (fun _ => S) T}
variable {X Y Z W : J → S.B} {X' Y' Z' W' : T.B}
variable (a : Bridge v' X X') (b : Bridge v' Y Y') (c : Bridge v' Z Z') (d : Bridge v' W W')

private theorem arrives_interchange :
    ((a.tensor b).tensor (c.tensor d)).Arrives ((a.tensor c).tensor (b.tensor d))
      (fun _ => (tInterchange ..).hom) (tInterchange ..).hom :=
  (a.arrives_tAssoc b (c.tensor d)).seq <|
    (a.arrives_aid.tensor <|
      (b.arrives_tAssoc_inv c d).seq <|
      ((b.arrives_tBraid c).tensor d.arrives_aid).seq (c.arrives_tAssoc b d)).seq <|
    a.arrives_tAssoc_inv c (b.tensor d)

private theorem arrives_act24 {p : ∀ n, Mor (Y n ⊗ₒ Y n) (Y n ⊗ₒ Y n)}
    {p' : Mor (Y' ⊗ₒ Y') (Y' ⊗ₒ Y')}
    (h : (b.tensor b).Arrives (b.tensor b) p p') :
    let e := (a.tensor b).tensor (c.tensor b)
    e.Arrives e (fun n => act24 (p n) (X n) (Z n)) (act24 p' X' Z') :=
  (arrives_interchange a b c b).seq <|
    ((a.tensor c).arrives_aid.tensor h).seq (arrives_interchange a b c b).inv
end


variable {J : Type} {u : UFrame J} {S T : Arith} [Full S] [Full T]
variable {v' : Passage u (fun _ => S) T} {s : Scalar S} {τ : Scalar T}
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H} {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') H}
variable {c : Bridge v' (fun _ => Q) Q'}

structure Wall (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) H) (r' : Label (Q' ⊗ₒ Q') H)
    (c : Bridge v' (fun _ => Q) Q') : Prop where
  scalar : s.Valid
  scalar' : τ.Valid
  compat (x) : v'.unit.mor v'.unit (fun _ => s x) = τ x
  edge : Edge r
  edge' : Edge r'
  arrives {E} : MeasurableSet E →
    (c.tensor c).Arrives (c.tensor c) (fun _ => project r E) (project r' E)

variable [Division] {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {d : Type} [Fintype d]
variable {e : Type} [Fintype e]

structure Link (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) H) (r' : Label (Q' ⊗ₒ Q') H)
    (c : Bridge v' (fun _ => Q) Q')
    (A : J → FramedList Q d Y) (A' : FramedList Q' d Y)
    (E : Set Y) : Prop where
  measurable : MeasurableSet E
  good (n) : GoodFrame s r (A n)
  good' : GoodFrame τ r' A'
  arrival : ∃ a : FieldPass v' (fun n => (A n).A) A'.A,
    let k := (a.bridge 0).tensor c
    k.Arrives k (fun n => project (A n).m E) (project A'.m E)

variable [Division.Laws] [PencilExtension.{0}] [FrameAPI]
variable {A : J → FramedList Q d Y} {A' : FramedList Q' d Y}
variable {B : J → FramedList Q e Z} {B' : FramedList Q' e Z}

theorem Wall.price (w : Wall s τ r r' c) {E F G}
    (ha : Link s τ r r' c A A' E) (hb : Link s τ r r' c B B' F)
    (hg : MeasurableSet G) :
    let C := (E ×ˢ F) ×ˢ G
    Tendsto (fun n => ((A n).weave (B n) r).law.real C) u.f (𝓝 ((A'.weave B' r').law.real C)) ∧
    ∀ x, Tendsto (fun n => bill s r (A n) (B n) C x) u.f (𝓝 (bill τ r' A' B' C x)) := by
  have he := ha.measurable
  have hf := hb.measurable
  have hc := (he.prod hf).prod hg
  obtain ⟨a,ha0⟩ := ha.arrival
  obtain ⟨b,hb0⟩ := hb.arrival
  dsimp only at ha0 hb0 ⊢
  refine Receipt.limit w.compat (a.tensor c) (b.tensor c)
    (fun n => (ha.good n).receipt (hb.good n) hc) (ha.good'.receipt hb.good' hc) ?_
  have hi n := ((ha.good n).pair (hb.good n)).project_rect he hf hg
  have ho := (ha.good'.pair hb.good').project_rect he hf hg
  simp only [hi, ho]
  exact (ha0.tensor hb0).seq
    (arrives_act24 (a.bridge 0) c (b.bridge 0) (w.arrives hg))

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
