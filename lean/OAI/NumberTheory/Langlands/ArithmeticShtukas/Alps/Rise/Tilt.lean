module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.List
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reprint.Repayment
import OAI.NumberTheory.Langlands.LatticeModifications.Growing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# The tilting criterion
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


variable {r' : x.Forms t} (rd' : x.RawD s r')
variable (j)
open Cart

variable {j}
variable {a : j.Vase s r U f D ι} {b : j.Vase s r' U f D ι}
variable {d : j.Sounding s r D} {d' : j.Sounding s r' D}

structure Slope (s : g.Shop) (r r' : x.Forms t) (i : I) : Prop where
  prev : (r i).Sound
  next : (r' i).Sound
  enlarges : (r' i).Enlarges (r i)
  on : g.costumer.On
  ready : (t.costume s (x.host i)).Ready

namespace Season.Vase

lemma housed {p : a.Cargo} (h : a.value p) :
    ∀ᶠ i in U.f, (p.box i).Housed (trayWords r i) := by
  obtain ⟨_,_,w⟩ := h.swarm.width
  filter_upwards [w,h.swarm.allowed.valid] with i u m
  intro j
  rw [← (u j).1]
  exact Housed.deg ((p.box.subset_use i j).trans m)

variable {rd rd'}
lemma Tilt.post (ha : a.Buoyant) (hb : b.Buoyant) (h : Tilt rd rd' a b d d') (u : x.Reads)
    (m n) :
    ∃ P : Cart.Post (x.inclBridge s r r' U) (a.desk rd v u m) (b.desk rd' v u n), P.Level :=
  (h.jetty (x.pose v u)).post ha hb (by change U.f.NeBot; infer_instance)
    (fun _ => rfl) _ _

end Season.Vase


variable [JacketKit] [Dust.ChartKit]

lemma Slope.growth {i} (k : Slope s r r' i) : rd.Growth rd' i :=
  k.ready.kin k.on k.prev k.next k.enlarges rfl rfl (rd.jD i) (rd'.jD i)

namespace Season.Vase

variable (h : ∀ᶠ i in U.f, Slope s r r' i)
include h

omit h [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit]
  [JacketKit] [Dust.ChartKit] in
private lemma rest_top {C : Ac} [Abel C] {X Y : C} (e : X = Y) (b : Bool) :
    (if b then (⊥ : Sb X) else ⊤) ≍ (if b then (⊥ : Sb Y) else ⊤) := by rw [e]

lemma tilt_flat (l : a.Sound Sounding.flat) (rgt : b.Sound Sounding.flat) :
    Tilt rd rd' a b Sounding.flat Sounding.flat where
  left := l
  right := rgt
  housed := housed
  grows := h.mono fun _ k => k.growth ..
  tips := by
    filter_upwards [h] with i k
    rintro y t p hp _ rfl
    have u := Machine.same_wire (M := x.engine s r) (R := (x.engine s r').R)
      (k.growth rd rd').gear hp
    exact ⟨_,rfl,rest_top (congrArg (j.lamp _ i).eval u) t⟩


variable {T : D → Bool → Plate (M := x.engine s r) (j.lamp t)}
variable {T' : D → Bool → Plate (M := x.engine s r') (j.lamp t)}

lemma tilt_paid (l : a.Sound (Sounding.paid T)) (rgt : b.Sound (Sounding.paid T'))
    (eqs : ∀ i, Slope s r r' i → ∀ y b X, X ⊆ trayWords r i → X.Plain →
      (T y b).cut i X ≍ (T' y b).cut i X) :
    Tilt rd rd' a b (Sounding.paid T) (Sounding.paid T') where
  left := l
  right := rgt
  housed := housed
  grows := h.mono fun _ k => k.growth ..
  tips := by
    filter_upwards [h] with i k
    rintro y b p hp _ ⟨u,m,rfl⟩
    have e : Reprint (x.engine s r) (x.engine s r').R i (trayWords r i) :=
      ⟨(k.growth rd rd').gear⟩
    exact ⟨_, ⟨_,fun n => e.valid (m n) (Reprint.housed_word (hp n)),rfl⟩,
      e.repayment (T y b) (T' y b) (eqs i k y b) hp m⟩

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
