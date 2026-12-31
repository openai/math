module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Axis
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ribbon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Neighbors
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Mirror

/-!
# Reflection through a calendar lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector Anchor Origin
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {T : Theme I} {T' : Theme J}
variable {x : Years K T} {y : Years K T'}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable {k : Calendar x b y}
variable {m : T.Records} {n : T'.Records}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {o : Origin l a}
variable {d : Stereo.Twin} {σ : Strait d}

structure Plane (k : Calendar x b y) (o : Origin l a) (σ : Strait d)
    (Q : StripPair l U (x.viewer m).lamp) (Q' : StripPair l V (y.viewer n).lamp)
    (r : Recipe U (x.viewer m).lamp (Plaque S))
    (r' : Recipe V (y.viewer n).lamp (Plaque S)) : Prop where
  left : Axis k o σ.left Q.x Q'.x
  right : Axis k o σ.right Q.y Q'.y
  gilt : Gilt (k.harbor d.face m n)
  plug : (k.harbor d.face m n).Plugged
  nav : Navigation plug
  issue : Issue plug σ.Wide r r'

namespace Plane

variable {Q : StripPair l U (x.viewer m).lamp} {Q' : StripPair l V (y.viewer n).lamp}
variable {r : Recipe U (x.viewer m).lamp (Plaque S)}
variable {r' : Recipe V (y.viewer n).lamp (Plaque S)}
variable (h : Plane k o σ Q Q' r r')

include h

private lemma pane {j A z B} (wx : σ.left.Wide j) (wy : σ.right.Wide z)
    (ha : Admits (x.harbor U d.fx m) j A)
    (hb : Admits (x.harbor U d.fy m) z B)
    (hc : Admits (x.harbor U d.face m) (j+z) (A.mul B))
    {ι : Type*} [Finite ι] (f : ι → Sides (x.viewer m).lamp A)
    (g : ι → Sides (x.viewer m).lamp B) :
    σ.Wide (j+z) ∧
    ∃ A' B', ∃ (c : Looking U V (x.viewer m).lamp (y.viewer n).lamp A B A' B'),
      Admits (y.harbor V d.fx n) j A' ∧
      Admits (y.harbor V d.fy n) z B' ∧
      Admits (y.harbor V d.face n) (j+z) (A'.mul B') ∧
      (∀ e, o.Valid e → c.left.sees (cut Q.x j A e) (cut Q'.x j A' e)) ∧
      (∀ e, o.Valid e → c.right.sees (cut Q.y z B e) (cut Q'.y z B' e)) ∧
      (∀ Ω, c.prism.sees (r.k (j+z) (A.mul B) Ω) (r'.k (j+z) (A'.mul B') Ω)) ∧
      ∀ i, c.domain (f i) (g i) := by
  let u : (k.harbor d.face m n).Band := ⟨_, fun _ => id, h.plug.whole⟩
  obtain ⟨A',B',s,t,v⟩ := neighbors h.gilt u h.nav.spans A B f g
  have w : σ.Wide (j+z) := by
    obtain ⟨_,_,_,sc⟩ := hc
    exact ⟨sc.white,
      wx.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (wy.1.nonneg _))),
      wy.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_left (wx.1.nonneg _)))⟩
  exact ⟨w, A', B', mirror s t h.plug
      (h.left.nav.holds ha) (h.right.nav.holds hb) (h.nav.holds hc) h.gilt,
    h.left.nav.admits (shutter d.fx s) ha,
    h.right.nav.admits (shutter d.fy t) hb,
    h.nav.admits (woven s t) hc,
    h.left.sees s ha wx h.plug, h.right.sees t hb wy h.plug,
    h.nav.sees h.issue (woven s t) hc w, fun i => v i i⟩

theorem base (moved : Q'.BaseAt o σ n r') : Q.BaseAt o σ m r := by
  intro j A z B _ _ _ _ _ _ _ _ _ wx wy a b c Ω s t i X Y ex ey
  obtain ⟨_, A', B', k, ⟨_,_,_,a'⟩, ⟨_,_,_,b'⟩, ⟨_,_,_,c'⟩, lx, ly, l, dom⟩ :=
    h.pane wx wy ⟨_,_,_,a⟩ ⟨_,_,_,b⟩ ⟨_,_,_,c⟩ (fun _ : Unit => X) (fun _ => Y)
  exact k.base lx ly l (moved wx wy a' b' c') (dom ()) i ex ey

theorem quota {fee fee'}
    (g : r.Good (m.station U d.face) σ.Wide fee)
    (g' : r'.Good (n.station V d.face) σ.Wide fee')
    {plan : Blueprint l} {w}
    (moved : plan.Quota o σ n fee' Q' w) :
    plan.Quota o σ m fee Q w := by
  intro j A z B _ _ _ _ _ _ _ _ _ wx wy a b c ε Ω D _ ap le X Y ex ey
  obtain ⟨wi, A', B', k, ⟨_,_,_,a'⟩, ⟨_,_,_,b'⟩, ⟨_,_,_,c'⟩, lx, ly, l, dom⟩ :=
    h.pane wx wy ⟨_,_,_,a⟩ ⟨_,_,_,b⟩ ⟨_,_,_,c⟩
      (fun i : D => X i.val.1) (fun i => Y i.val.2)
  have num := moved wx wy a' b' c' ap le
  rw [mul_assoc] at num ⊢
  exact k.numeric (Ω := Ω) lx ly l (g.earns wi c) (g'.earns wi c')
    num X Y (fun i hi => dom ⟨i,hi⟩) ex ey

end Plane

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
