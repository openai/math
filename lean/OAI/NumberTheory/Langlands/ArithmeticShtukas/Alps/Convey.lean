module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Canopy
public import OAI.NumberTheory.Langlands.Cableway

/-!
# The login foil by cableway
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
private lemma slide {C : Ac} [Abel C] {X Y U V X' Y' U' V' : C}
    {p : Sq X Y} {q : Sq U V} {p' : Sq X' Y'} {q' : Sq U' V'}
    {a b f g f' g'}
    (ha : p.Hinge p' a) (hb : q.Hinge q' b)
    (h : p.Square q f g) (k : p'.Square q' f' g')
    (e : f ≫ₐ b = a ≫ₐ f') :
    g ≫ₐ hb.iso.hom = ha.iso.hom ≫ₐ g' :=
  Sq.Square.unique (h.seq hb.square) (by rw [e]; exact ha.square.seq k)

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

namespace Season.Vase

variable {k : x.Season} {E κ : Type} [AddCommGroup D] [AddCommGroup E]
variable (a : j.Vase s r U f D ι) (b : k.Vase s r U f E κ)
variable (e : k.level ≤ j.level) (φ : E →+ D)

theorem convey (ha : a.taut) (hb : b.taut)
    (price : ∀ (p : b.Cargo), b.value p → a.value (p.relabel φ) →
      ∀ h, a.ridgeLine (p.relabel φ) h =
        (Season.high t U e).reach (rd.quay p.box).wire (b.ridgeLine p h))
    (fix : ∀ p, a.value p →
      (rd.quay p.box).Fixed (Season.high t U e) z.ray (z.rises j U)) :
    Nonempty (b.Foil a rd z φ) := by
  let m := Mast.native z j U
  let n := Mast.lower U z e
  have h {p : b.Cargo} (hp : b.value p) (kp : a.value (p.relabel φ)) :
      (m.win a rd (p.relabel φ)).Hinge (n.win b rd p) (z.lower U rd e p.box) :=
    a.cable rd z b e (P := p.box) (p.relabel φ).tag p.tag
      (price p hp kp) (fix (p.relabel φ) kp)
  refine ⟨{
    af := n.bail b rd
    scales := (n.fare b rd).scales
    iso {p} hp kp := (Coat.foyer _).liftIso (h (p := p) hp kp).iso
    natural := ?_
  }⟩
  intro p q hp kp hq kq f l r ok
  obtain ⟨g,bg⟩ := rd.boards v f ok
  have ok' : (rd.guard v k.L).OK U f :=
    ok.mono fun i ho _ _ _ => t.ink_res _ _ _ (e i) _ (ho _ _ _)
  have l1 := m.exact.square (view_square rd z ha kp kq ⟨r,ok⟩ bg)
  have l2 := n.exact.square (view_square rd z hb hp hq ⟨l,ok'⟩ (bg.lower e))
  have l3 := slide (h (p := p) hp kp) (h (p := q) hq kq) l1 l2 (z.cast_lower e bg)
  exact l3

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
