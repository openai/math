module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pavilion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Quay

/-!
# Replay of pennants: price oracles at a width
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

variable {J : Type} {V : UFrame J}

structure Pennant (I : Type) where
  width : I → Width
  factor : I → ℝ
  pos (i) : 0 < factor i

abbrev Season.pennant (j : x.Season) : Pennant I := ⟨j.level,j.factor,j.pos⟩

namespace Pennant

variable (a : Pennant I)

abbrev along (π : V.Reindex U) : Pennant J :=
  ⟨a.width ∘ π,a.factor ∘ π,fun _ => a.pos _⟩

variable (a : Pennant I) (z : x.Pose v) (U : UFrame I) (rd : x.RawD s r)

abbrev current : Sky z.halo U a.width where
  factor i := z.adjust i (a.factor i)
  nonneg i := (z.positive _ _ (a.pos i)).le

abbrev Cut {i} (p : rd.pk i) :=
  Sb (((x.shell t i).armor.eye (a.width i)).eval (p.val ((x.engine s r).R i)))

abbrev Forecast (D : Type) :=
  D → Bool → ∀ i (p : rd.pk i), a.Cut rd p → Prop

abbrev fleet (P : rd.gang) :=
  air (forward z.rawF (rd.quay P).wall) (a.current z U)

abbrev Drop (P : rd.gang) := ∀ i, a.Cut rd (P i)

abbrev sea {P : rd.gang} (c : a.Drop rd P) : Sb (a.fleet z U rd P) :=
  (a.current z U).plan.sub _ fun i =>
    ((z.probe i).film (a.width i)).wash _ <|
      (rd.frame v (a.width i) (P i)).pull (c i)


abbrev tide {P Q} (g : rd.Entry P Q) :
    Mor (a.fleet z U rd P) (a.fleet z U rd Q) :=
  (a.current z U).plan.map _ _ fun i => ((z.probe i).film (a.width i)).sp (g i)

variable (v) in
abbrev Flags {P Q} (f : MX (x.engine s r) P Q) (g : rd.Entry P Q) :=
  ∀ᶠ i in U.f, rd.Boards v (a.width i) (f i ()) (g i)

end Pennant

abbrev RawD.sample (π : V.Reindex U) :
    (x.pre π).RawD s (fun j => r (π j)) :=
  fun j => rd (π j)

abbrev repeatMap (π : V.Reindex U) {P Q} (f : MX (x.engine s r) P Q) :
    MX ((x.pre π).engine s (fun j => r (π j))) (fun j => P (π j)) (fun j => Q (π j)) :=
  fun j => f (π j)

namespace Pennant

variable (rd : x.RawD s r) (π : V.Reindex U)
variable (a : Pennant I) (b : Pennant J)
variable (z : x.Pose v) (w : (x.pre π).Pose v)

/-- At exact replay. Arbitrary moods; transport along boarding/picture transfer. -/
structure Ketch (d : a.Forecast rd D) (d' : b.Forecast (rd.sample π) D) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : EMeasured C]
  [linear : QLinear C]
  l : AF (a.current z U).plan.cat C
  r : AF (b.current w V).plan.cat C
  exactL : l.Exact
  exactR : r.Exact
  costL X : elen C (l X) = elen _ X
  costR X : elen C (r X) = elen _ X
  iso (P) : IsoA (l (a.fleet z U rd P)) (r (b.fleet w V (rd.sample π) (fun j => P (π j))))
  price (P) (c : a.Drop rd P) y h :
    (∀ᶠ i in U.f, d y h i (P i) (c i)) →
    ∃ c' : b.Drop (rd.sample π) (fun j => P (π j)),
      (∀ᶠ j in V.f, d' y h j (P (π j)) (c' j)) ∧
      (iso P).hom.push (l.sub (a.sea z U rd c)) = r.sub (b.sea w V (rd.sample π) c')
  natural {P Q} {g : rd.Entry P Q} {f} :
    a.Flags v U rd f g →
    b.Flags v V (rd.sample π) (repeatMap π f) (fun j => g (π j)) ∧
      l.map (a.tide z U rd g) ≫ₐ (iso Q).hom =
        (iso P).hom ≫ₐ r.map (b.tide w V (rd.sample π) (fun j => g (π j)))

attribute [instance] Ketch.abel Ketch.measured Ketch.linear


variable {π} (U) in
abbrev flash : Ray (x.shell t) a.width where
  J := I
  V := U
  r := id
  B := z.halo
  m := a.current z U
  F := z.rawF
  s := z.ray

abbrev glimpse : Ray (x.shell t) a.width where
  J := J
  V := V
  r := π
  B := w.halo
  m := (a.along π).current w V
  F := w.rawF
  s := w.ray

/-- Forecast can be kept at replayed packet. -/
def Echo (d : a.Forecast rd D) (d' : (a.along π).Forecast (rd.sample π) D) :=
  ∀ y h j p c, d y h (π j) p c → d' y h j p c



variable {rd π a z w}
variable {d : a.Forecast rd D} {d' : (a.along π).Forecast (rd.sample π) D}
variable {K : Type} {T : UFrame K} {C : K → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] {m : Bulk T C}

def Echo.ketch (e : Echo rd π a d d')
    [QLinear m.plan.cat] (p : Pavilion (a.flash U z) (a.glimpse π w) m) :
    Ketch rd π a (a.along π) z w d d' where
  C := m.plan.cat
  l := p.left
  r := p.right
  exactL := p.left_exact
  exactR := p.right_exact
  costL := p.left_cost
  costR := p.right_cost
  iso P := p.meet.iso (rd.quay P).wall
  price P c _ _ g := ⟨fun j => c (π j),
    (π.tendsto.eventually g).mono fun j => e _ _ j _ _,
    p.meet.wash (rd.quay P).wall fun i => (rd.frame v (a.width i) (P i)).pull (c i)⟩
  natural {P Q g _} h := by
    have s := π.tendsto.eventually h
    refine ⟨s.mono fun _ i => ⟨i.ok,i.fits⟩, ?_⟩
    exact p.meet.commute p.left_exact p.right_exact
      (X := (rd.quay P).wall) (Y := (rd.quay Q).wall)
      (f := fun i => (x.shell t i).W.coeff (g i) (a.width i).val)
      (h.mono fun i hi => (z.probe i).rel hi.ok)
      (s.mono fun j hj => (w.probe j).rel hj.ok)

end Pennant
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
