module
public import OAI.NumberTheory.HeckeWeil.EN.ShortExact
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Projection along onto maps (in the sense of `Onto`). -/
class OntoResults (G : Geo s) {A B : Reg s} (p : Value A B) : Prop where
  project_iff [EmAPI] [ProjLaw G] (hp : Onto p) (x : Em G A) (y : Em G B) :
    y ≤ project p x ↔ Emit x.val p y.val
  emit_project [EmAPI] [ProjLaw G] (hp : Onto p) (x : Em G A) :
    Emit x.val p (project p x).val
  push_eq [EmAPI] [ProjLaw G] (hp : Onto p) (b) (x : Em G A) :
    push b p x = project p x ⊓ anchor b
  push_eq_project [EmAPI] [ProjLaw G] (hp : Onto p) {b} {x : Em G A} (hx : x ≤ anchor b) :
    push b p x = project p x
  project_anchor [EmAPI] [ProjLaw G] (hp : Onto p) (t) :
    project p (anchor t : Em G A) = anchor t
  project_shift [EmAPI] [ProjLaw G] (hp : Onto p) (x : Em G A) (t) :
    project p (shift x t) = shift (project p x) t
  project_mono [EmAPI] [ProjLaw G] (hp : Onto p) :
    Monotone (project (G := G) p)
  project_cap [EmAPI] [ProjLaw G] (hp : Onto p) {a b} {x : Em G A} (hx : InCap a b x) :
    InCap a b (project p x)
  project_inf [EmAPI] [ProjLaw G] (hp : Onto p) (x y : Em G A) :
    project p (x ⊓ y) = project p x ⊓ project p y
  project_comp [EmAPI] [ProjLaw G] (hp : Onto p) {C} {g : Value C A} (hg : Onto g) (x : Em G C) :
    project (p ∘ₑ g) x = project p (project g x)
  gap_project [EmAPI] [ProjLaw G] (hp : Onto p) (x y : Em G A) :
    gap (project p x) (project p y) ≤ gap x y
  dist_project [EmAPI] [ProjLaw G] (hp : Onto p) (x y : Em G A) :
    dist (project p x) (project p y) ≤ dist x y
  continuous_project [EmAPI] [ProjLaw G] (hp : Onto p) :
    Continuous (project (G := G) p)
  project_pull [EmAPI] [ProjLaw G] (hp : Onto p) (a) (y : Em G B) :
    project p (pull a p y) = y ⊔ anchor a
  pull_inf_project [EmAPI] [ProjLaw G] (hp : Onto p) {a} {x : Em G A} (hx : anchor a ≤ x)
      (y : Em G B) :
    pull a p (y ⊓ project p x) = pull a p y ⊓ x

  -- Inflation above the floor is isometric
  len_inflate [EmAPI] [ProjLaw G] (hp : Onto p) {a} {y : Em G B} (hy : anchor a ≤ y) :
    len (pull a p y) - len (anchor a : Em G A) = len y - len (anchor a : Em G B)
  len_inflate_zero [EmAPI] [ProjLaw G] (hp : Onto p) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 p y) = len y
  gap_inflate [EmAPI] [ProjLaw G] (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
      (hz : anchor a ≤ z) :
    gap (pull a p y) (pull a p z) = gap y z
  dist_inflate [EmAPI] [ProjLaw G] (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
      (hz : anchor a ≤ z) :
    dist (pull a p y) (pull a p z) = dist y z
  inflate_le [EmAPI] [ProjLaw G] (hp : Onto p) {a} {y z : Em G B} (hz : anchor a ≤ z) :
    pull a p y ≤ pull a p z ↔ y ≤ z
  inflate_inj [EmAPI] [ProjLaw G] (hp : Onto p) {a} {y z : Em G B} (hy : anchor a ≤ y)
      (hz : anchor a ≤ z) :
    pull a p y = pull a p z ↔ y = z
  inflate_inf [EmAPI] [ProjLaw G] (hp : Onto p) {a} (y : Em G B) {z : Em G B} (hz : anchor a ≤ z) :
    pull a p (y ⊓ z) = pull a p y ⊓ pull a p z
  inflate_inf_anchor [EmAPI] [ProjLaw G] (hp : Onto p) {a b} (h : a ≤ b) (y : Em G B) :
    pull a p (y ⊓ anchor b) = pull a p y ⊓ anchor b
  inflate_clip [EmAPI] [ProjLaw G] (hp : Onto p) {a c d} (h : a ≤ c) (h' : c ≤ d) (y : Em G B) :
    pull c p (clip y c d) = clip (pull a p y) c d

  pull_project [EmAPI] [ProjLaw G] (hp : Onto p) {C D} {q : Value C D} (hq : Onto q)
      {f : Value C A} (hf : Quasi f) {g : Value D B} (hg : Quasi g)
      (h : p ∘ₑ f = g ∘ₑ q) (a) (x : Em G A) :
    pull a g (project p x) ≤ project q (pull a f x)

namespace Onto
export OntoResults (
  project_iff emit_project push_eq push_eq_project project_anchor project_shift project_mono
  project_cap project_inf project_comp gap_project dist_project continuous_project project_pull
  pull_inf_project len_inflate len_inflate_zero gap_inflate dist_inflate inflate_le inflate_inj
  inflate_inf inflate_inf_anchor inflate_clip pull_project)
end Onto

/-- Restriction along monos (in the sense of `MonoMap`). -/
class MonoMapResults (G : Geo s) {A B : Reg s} (i : Value A B) : Prop where
  restrict_iff [EmAPI] [ProjLaw G] (hi : MonoMap i) (x : Em G A) (y : Em G B) :
    restrict i y ≤ x ↔ Emit x.val i y.val
  restrict_emit [EmAPI] [ProjLaw G] (hi : MonoMap i) (y : Em G B) :
    Emit (restrict i y).val i y.val
  pull_eq [EmAPI] [ProjLaw G] (hi : MonoMap i) (a) (y : Em G B) :
    pull a i y = restrict i y ⊔ anchor a
  pull_eq_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) {a} {y : Em G B} (hy : anchor a ≤ y) :
    pull a i y = restrict i y
  restrict_anchor [EmAPI] [ProjLaw G] (hi : MonoMap i) (t) :
    restrict i (anchor t : Em G B) = anchor t
  restrict_shift [EmAPI] [ProjLaw G] (hi : MonoMap i) (y : Em G B) (t) :
    restrict i (shift y t) = shift (restrict i y) t
  restrict_mono [EmAPI] [ProjLaw G] (hi : MonoMap i) :
    Monotone (restrict (G := G) i)
  restrict_cap [EmAPI] [ProjLaw G] (hi : MonoMap i) {a b} {y : Em G B} (hy : InCap a b y) :
    InCap a b (restrict i y)
  restrict_sup [EmAPI] [ProjLaw G] (hi : MonoMap i) (y z : Em G B) :
    restrict i (y ⊔ z) = restrict i y ⊔ restrict i z
  restrict_comp [EmAPI] [ProjLaw G] (hi : MonoMap i) {C} {g : Value C A} (hg : MonoMap g)
      (y : Em G B) :
    restrict (i ∘ₑ g) y = restrict g (restrict i y)
  gap_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) (y z : Em G B) :
    gap (restrict i y) (restrict i z) ≤ gap y z
  dist_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) (y z : Em G B) :
    dist (restrict i y) (restrict i z) ≤ dist y z
  continuous_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) :
    Continuous (restrict (G := G) i)
  restrict_push [EmAPI] [ProjLaw G] (hi : MonoMap i) (b) (x : Em G A) :
    restrict i (push b i x) = x ⊓ anchor b
  push_sup_restrict [EmAPI] [ProjLaw G] (hi : MonoMap i) (x : Em G A) {b} {y : Em G B}
      (hy : y ≤ anchor b) :
    push b i (x ⊔ restrict i y) = push b i x ⊔ y

  restrict_pull [EmAPI] [ProjLaw G] (hi : MonoMap i) {C D} {j : Value C D} (hj : MonoMap j)
      {f : Value D B} (hf : Quasi f) {g : Value C A} (hg : Quasi g)
      (h : i ∘ₑ g = f ∘ₑ j) (a) (x : Em G B) :
    restrict j (pull a f x) = pull a g (restrict i x)

namespace MonoMap
export MonoMapResults (
  restrict_iff restrict_emit pull_eq pull_eq_restrict restrict_anchor restrict_shift restrict_mono
  restrict_cap restrict_sup restrict_comp gap_restrict dist_restrict continuous_restrict
  restrict_push push_sup_restrict restrict_pull)
end MonoMap

/-- Compatibility of images for short exact sequences. -/
class ExactResults (G : Geo s) {A B C : Reg s} (i : Value A B) (p : Value B C) : Prop where
  kernel [EmAPI] [ProjLaw G] (he : ShortExact i p) {a b} (h : a ≤ b) :
    push b i (anchor a : Em G A) = pull a p (anchor b)
  graded_len [EmAPI] [ProjLaw G] (he : ShortExact i p) (x : Em G B) :
    len (project p x) + len (restrict i x) = len x
  graded_gap [EmAPI] [ProjLaw G] (he : ShortExact i p) (x y : Em G B) :
    gap (project p x) (project p y) + gap (restrict i x) (restrict i y) ≤ gap x y
  graded_dist [EmAPI] [ProjLaw G] (he : ShortExact i p) (x y : Em G B) :
    dist (project p x) (project p y) ^ 2 + dist (restrict i x) (restrict i y) ^ 2 ≤
      dist x y ^ 2
  restrict_inflate [EmAPI] [ProjLaw G] (he : ShortExact i p) (a) (y : Em G C) :
    restrict i (pull a p y) = anchor a
  project_preimage [EmAPI] [ProjLaw G] (he : ShortExact i p) (b) (y : Em G A) :
    project p (push b i y) = anchor b
  peel [EmAPI] [ProjLaw G] (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a p (project p x) ≤ x
  descend [EmAPI] [ProjLaw G] (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a p (project p x) = x ↔ restrict i x ≤ anchor a
  descend_iff [EmAPI] [ProjLaw G] (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a i x = anchor a ↔ ∃ y : Em G C, anchor a ≤ y ∧ pull a p y = x

  project_inflate [EmAPI] [ProjLaw G] (he : ShortExact i p) {D E F} {j : Value D E} {q : Value E F}
      (h' : ShortExact j q)
      {r : Value D A} (hr : Onto r) {s' : Value E B} (hs : Onto s')
      {t : Value F C} (ht : Onto t)
      (hi : i ∘ₑ r = s' ∘ₑ j) (hp : p ∘ₑ s' = t ∘ₑ q)
      {a} {x : Em G B} (hx : anchor a ≤ x) :
    project q (pull a s' x) = pull a t (project p x)

namespace ShortExact
export ExactResults (
  kernel graded_len graded_gap graded_dist restrict_inflate project_preimage peel descend
  descend_iff project_inflate)
end ShortExact

/-- Lacing using section coordinates. -/
class LaceResults (G : Geo s) : Prop where
  laced [EmAPI] [ProjLaw G] {A B C} {i : Value A B} {p : Value B C}
      {g : Gate (C ×ₑ A) B} (h : SectionCoords i p g)
      {a b} (hab : a ≤ b) {x : Em G C} {y : Em G A}
      (hx : InCap a b x) (hy : InCap a b y)
      (hc : CarryOK g a x y) :
    Laced i p g a b x y
  val_inflate [EmAPI] [ProjLaw G] {A B C} {i : Value A B} {p : Value B C}
      {g : Gate (C ×ₑ A) B} (h : SectionCoords i p g)
      {a} {x : Em G C} (hx : anchor a ≤ x) :
    (pull a p x).val = g.act (x.val ⊗ₑ anchor a)
  precision_descend [EmAPI] [ProjLaw G] {A B C} {p : Value B C}
      (hp : ∀ j x y, p j (x + y) = p j x + p j y)
      (hs : ∀ j, Function.Surjective (p j))
      {f : Value A B} (hf : Quasi f)
      (hr : ∀ j b, p j b = 0 → ∃ a, f j a = b)
      {a} {x : Em G B} (hx : anchor a ≤ x)
      (hk : pull a f x = anchor a) :
    pull a p (project p x) = x

  project_fst [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    project (Value.fst _ _) x = x.port
  restrict_inr [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    restrict (Value.inr _ _) x = x.ker

  rectify [EmAPI] [ProjLaw G] {A B} (x : G A) (f : Value A B) (y : Em G B) :
    ∃ w : G A, Emit w f y.val ∧ dist w x ≤ disp x f y.val
  lower_rectify [EmAPI] [ProjLaw G] {A} (x : G A) (a) :
    ∃ w : G A, Lower w a ∧ dist w x ≤ disp x (Value.id A) (anchor a)

namespace SectionCoords
export LaceResults (
  laced val_inflate)
end SectionCoords

export LaceResults (
  precision_descend project_fst restrict_inr rectify lower_rectify)

attribute [simp]
  LaceResults.project_fst LaceResults.restrict_inr

/-- ImageAPI plus exact sequences, lace, rectification. -/
class MapAPI : Prop extends ImageAPI where
  onto : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (p : Value A B) [ProjLaw G] [EA G], OntoResults G p
  monoMap : ∀ {s : Scale} (G : Geo s) {A B : Reg s} (i : Value A B) [ProjLaw G] [EA G],
      MonoMapResults G i
  exact : ∀ {s : Scale} (G : Geo s) {A B C : Reg s} (i : Value A B) (p : Value B C) [ProjLaw G]
      [EA G], ExactResults G i p
  lace : ∀ {s : Scale} (G : Geo s) [ProjLaw G] [EA G], LaceResults G

attribute [instance] MapAPI.onto MapAPI.monoMap MapAPI.exact MapAPI.lace

end OAI.NumberTheory.HeckeWeil.Ent
