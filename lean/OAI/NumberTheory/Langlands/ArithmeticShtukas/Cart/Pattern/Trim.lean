module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Course
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Brooch

/-! # Matching inks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern
open LatticeModifications PIT Supply _root_.CategoryTheory Filter

variable {σ D : Type} [AddCommGroup D] (p : Pattern σ D)

section

variable {J : Type} {B : Bench} {B' : J → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

abbrev chip (t : Print) (a : σ) := (p.mold t a).word (p.shape a)

structure Gold (E : Enamel R R') (t : Print) (x : Ink σ R) (y : ∀ i, Ink σ (R' i)) : Prop where
  aux (r) : E.Cross (x.aux r) (fun i => (y i).aux r)
  chip (a j) :
    E.MoverMate (x.coin a (p.mold t a).k (p.chip t a j))
      (fun i => (y i).coin a (p.mold t a).k (p.chip t a j))

abbrev faceplate (t : Print) (x : Ink σ R) : Atlas.Frame R p.dim :=
  ⟨.unit _ _, fun a => (p.capsule t x a).frame ()⟩

abbrev markplate (t : Print) (x : Ink σ R) : Pkt B.N Grade :=
  .single ⟨deg (p.mark t).word, x.aux t.value⁻¹⟩

variable {p} {E : Enamel R R'} {t : Print} {x : Ink σ R} {y : ∀ i, Ink σ (R' i)}

private lemma atlas (h : p.Gold E t x y) {t' : J → Print} (e : ∀ i, t' i = t) :
    E.AtlasMate (p.faceplate t x) (fun i => p.faceplate (t' i) (y i)) := by
  rw [funext e]
  refine ⟨.unit E, fun a => ?_⟩
  let φ : E.Film (p.capsule t x a) := {
    spark i := (p.capsule t (y i) a).spark
    aux i := (p.capsule t (y i) a).aux
    sparkMate j _ := h.chip a j
    cross := h.aux _
  }
  exact φ.frame ()

private lemma wrapped (h : p.Gold E t x y) {t' : J → Print} (e : ∀ i, t' i = t) :
    E.Wrapped (p.markplate t x) (fun i => p.markplate (t' i) (y i)) := by
  rw [funext e]
  exact .mk (.single ⟨_, _, _, h.aux _⟩)

end

variable {I J : Type} {M : Machine I} {N : Machine J}

def Matched (B : Bridge M N) (t : I → Print) (u : J → Print)
    (x : ∀ i, Ink σ (M.R i)) (y : ∀ j, Ink σ (N.R j)) :=
  ∀ᶠ w in B.f, (∀ k, u (B.r w k) = t (B.l w)) ∧
    p.Gold (B.enamel w) (t (B.l w)) (x (B.l w)) (fun k => y (B.r w k))

variable {p} {B : Bridge M N} {t : I → Print} {u : J → Print}
variable {x : ∀ i, Ink σ (M.R i)} {y : ∀ j, Ink σ (N.R j)}

lemma Matched.stamp (h : p.Matched B t u x y) :
    B.Wrapped (p.stamp t x).batch (p.stamp u y).batch :=
  h.mono fun _ z => wrapped z.2 z.1

private def π (D I : Type) [AddCommGroup D] : Entry I D →+ Qty × D where
  toFun f := (f.width, f.yaw)
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Finite σ]

lemma Matched.ruler (h : p.Matched B t u x y) (l) :
    B.Pair ((p.count t x).ruler.sheet l) ((p.count u y).ruler.sheet l) := by
  have e : π D I (Atlas.tag 0 (p.ray I) l.level) = π D J (Atlas.tag 0 (p.ray J) l.level) := by
    unfold Atlas.tag
    simp only [map_add, map_zero, map_sum]
    rfl
  exact ⟨h.mono (fun _ z => (atlas z.2 z.1).pkt l.level), congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma Matched.navigate (h : p.Matched B t u x y) {a b} (f : a ⟶ b) :
    B.Matched ((p.count t x).ruler.reel.map f) ((p.count u y).ruler.reel.map f) :=
  h.mono fun _ z => (atlas z.2 z.1).arrow f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern
