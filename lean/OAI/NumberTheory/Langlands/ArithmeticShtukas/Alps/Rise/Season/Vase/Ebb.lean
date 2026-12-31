module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pose.Reberth
public import OAI.NumberTheory.Langlands.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges

/-!
# Ebb jetty: wide to narrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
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
open Cart

variable {k : x.Season}
variable (a : j.Vase s r U f D ι) (b : k.Vase s r U f D ι)
variable (e : k.level ≤ j.level)

/-- Ebb conditions, on two vases. Same valued sheet. Narrowing compatibility
of the unwashed price, fixation (in the wide pose). Soundings in the target. -/
structure Ebb (a : j.Vase s r U f D ι) (b : k.Vase s r U f D ι)
    (rd : x.RawD s r) (z : x.Pose v) (e : k.level ≤ j.level) : Prop where
  head : a.head = b.head
  sound : ∃ d, b.Sound d
  price {p : a.Cargo} : a.value p → ∀ h, a.ridgeLine p h =
      (Season.high t U e).reach (rd.quay p.box).wire (b.ridgeLine p h)
  fix {p : a.Cargo} : a.value p →
    (rd.quay p.box).Fixed (Season.high t U e) z.ray (z.rises j U)

variable {a b rd z}

lemma Couple.sameBox {p p'} (h : Couple a b (x.selfBridge s r U) p p') :
    ∀ᶠ i in U.f, p.box i = p'.box i :=
  h.wrapped.mono fun _ hi => (mirror.eq hi).symm

namespace Ebb
variable {e} (h : Ebb a b rd z e)
include h

lemma value {p} (hp : a.value p) : b.value p := by
  change Valuable a.old.st b.head p
  rw [← h.head]
  exact hp

omit h [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma via {C D : Ac} (F : AF C D) {X Y X' Y' : C} {U V : D}
    {f : Mor U V} {g : Mor X Y} {g' : Mor X' Y'} {m n} {i j}
    (l : f ≫ₐ n = m ≫ₐ F.map g) (r : g ≫ₐ j = i ≫ₐ g') :
    f ≫ₐ n ≫ₐ F.map j = (m ≫ₐ F.map i) ≫ₐ F.map g' := by
  rw [← Mor.seq_assoc,l,Mor.seq_assoc, ← AF.map_seq,r,F.map_seq,Mor.seq_assoc]

def jetty : Jetty a b (x.selfBridge s r U) rd rd
    (Mast.native z j U) (Mast.lower U z e) where
  link {p _} hp := z.lower U rd e p.box ≫ₐ
    (Mast.lower U z e).AF.map (z.reberth rd k hp.sameBox).hom
  hinge {p p'} hp := by
    obtain ⟨d,s⟩ := h.sound
    have h1 := a.cable rd z b e (P := p.box) p.tag p.tag
      (h.price hp.left) (h.fix hp.left)
    have h2 := z.reberth_hinge rd s (h.value hp.left) hp.right hp.sameBox hp.yaw
    exact h1.seq (h2.map (Mast.lower U z e).exact)
  rig {_ _ _ _} hp hq {f f' _} hm b := by
    obtain ⟨g',h',r⟩ := z.reberth_cast rd (f := f) (f' := f') hp.sameBox hq.sameBox hm (b.lower e)
    exact ⟨g',h', via (Mast.lower U z e).AF (z.cast_lower e b) r⟩

end Ebb
end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
