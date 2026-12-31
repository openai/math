module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Rudder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

namespace Tusk

variable {J : Type} {V : UFrame J} {y : Brine K S V} {w : Bow y}
  {b : U.Branch V} {g : SSP.Gate x.W y.W} {H : Flight z w b g}

set_option backward.isDefEq.respectTransparency.types false in
/-- Address on each side of a flight. At an absent left word, use
unit Palm (this case will do no entangling). At a present left word,
arbitrary paired payload. Arguments encode the trace of Echo; we
don't need to be given the actual wake. -/
inductive Twin (H : Flight z w b g) :
    Address z F G (joint r) → Address w F G (joint r) → Type _
  | plain {d : z.Y G (joint r)} {d' : w.Y G (joint r)}
      (right : d'.w = d.w ∘ b.base) :
      Twin H ⟨none, d⟩ ⟨none, d'⟩
  | pair {c : z.Cell F (joint r)} {c' : w.Cell F (joint r)}
      {d : z.Y G (joint r)} {d' : w.Y G (joint r)}
      (left : c'.y.w = c.y.w ∘ b.base) (width : c.y.width = c'.y.width)
      (right : d'.w = d.w ∘ b.base)
      (p : Palm H.helm c.X.1 c'.X.1) :
      Twin H ⟨some c, d⟩ ⟨some c', d'⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Small X input paired along the flight. -/
structure Bird (H : Flight z w b g) (e : z.Cell F (small r)) (e' : w.Cell F (small r)) where
  palm : Palm H.helm e.X.1 e'.X.1
  sync : e'.y.w = e.y.w ∘ b.base


variable {u : Address z F G (joint r)} {u' : Address w F G (joint r)}
  (q : Twin H u u')
  {e : z.Cell F (small r)} {e' : w.Cell F (small r)}
  (p : Bird H e e')

abbrev Bird.bud :=
  repeated (H := H.helm) (Bow.inside e) (Bow.inside e') p.palm p.sync

namespace Twin

include q in
theorem left : u'.xword.w = u.xword.w ∘ b.base := by
  cases q with
  | plain => rfl
  | pair h => exact h

include q in
theorem right : u'.right.w = u.right.w ∘ b.base := by cases q <;> assumption

/-- The Palm for the payload of these addresses. -/
@[instance_reducible] def palm : Palm H.helm u.V.1 u'.V.1 := by
  cases q with
  | plain => exact H.helm.unit
  | pair _ _ _ p => exact p

@[instance_reducible]
def bud (d : Disjoint F.slots G.slots) :=
  repeated (H := H.helm) (Bow.inside (u.cell d)) (Bow.inside (u'.cell d)) q.palm <| by
    funext j
    exact congrArg₂ (· ∪ ·) (congrFun q.left j) (congrFun q.right j)

abbrev leftS :=
  repeated (H := H.helm) u.leftS u'.leftS H.helm.unit q.left

abbrev rightT :=
  repeated (H := H.helm) u.rightT u'.rightT H.helm.unit q.right

abbrev leftT :=
  repeated (H := H.helm) u.leftT u'.leftT q.palm q.left

abbrev baseS :=
  repeated (H := H.helm) (Bow.inside u.baseS) (Bow.inside u'.baseS) q.palm q.right

@[instance_reducible]
def baseT : Bud H.helm (Bow.inside (u.baseT e)) (Bow.inside (u'.baseT e')) := by
  cases q with
  | plain => exact p.bud
  | pair h _ _ v =>
    refine repeated _ _ (p.palm.zip v) ?_
    funext j
    exact congrArg₂ (· ∪ ·) (congrFun p.sync j) (congrFun h j)

end Twin

structure Mate (H : Flight z w b g) (a : Tusk z r F G d d') (c : Tusk w r F G d d') where
  X : Antenna H a.X c.X
  Y : Antenna H a.Y c.Y

end Tusk

namespace Tusk.Mate

variable {J : Type} {V : UFrame J} {y : Brine K S V} {w : Bow y}
  {b : U.Branch V} {g : SSP.Gate x.W y.W} {H : Flight z w b g}
variable {a : Tusk z r F G d d'} {c : Tusk w r F G d d'} (v : Mate H a c)
variable {u : Address z F G (joint r)} {u' : Address w F G (joint r)}
  (q : Twin H u u')
  {e : z.Cell F (small r)} {e' : w.Cell F (small r)}
  (p : Bird H e e')
  (t : Line ℚ d) (s : Line ℚ d')

include v q in
theorem agreement :
    (a.XS u).stencil = (c.XS u').stencil := by
  cases q with
  | plain => exact v.X.agreement
  | pair _ h =>
    rename_i l l' _ _ _ _ _
    change {a.X.stencil with origin := F.pack l.y.width + a.X.stencil.origin} =
      {c.X.stencil with origin := F.pack l'.y.width + c.X.stencil.origin}
    rw [h, v.X.agreement]

@[instance_reducible] def xsReel :
    Folio H.helm ((a.XS u).reel.packet t) ((c.XS u').reel.packet t) := by
  cases q with
  | plain => exact v.X.reel t
  | pair l =>
    exact (repeated (H := H.helm) _ _ H.helm.unit l).box.mul (v.X.reel t)

/-- Shift-compatible antenna. -/
@[instance_reducible] def XS : Antenna H (a.XS u) (c.XS u') where
  agreement := v.agreement q
  stamp := v.X.stamp
  reel := v.xsReel q
  tick k := by
    cases q with
    | plain => exact v.X.tick k
    | pair => exact (v.X.tick k).wl _


@[instance_reducible]
def billS : Folio H.helm (a.billS u e t) (c.billS u' e' t) :=
  (v.X.stamp.mul p.bud.box).mul (v.xsReel q t)

@[instance_reducible]
def billT : Folio H.helm (a.billT u s) (c.billT u' s) :=
  (v.Y.stamp.mul q.rightT.box).mul (v.Y.reel s)

abbrev slotS := q.baseS.wr (v.billS q p t).wire

abbrev slotT := (q.baseT p).wr (v.billT q s).wire

@[instance_reducible]
def test : Folio H.helm (a.test e t s) (c.test e' t s) :=
  (p.bud.box.mul (v.X.reel t)).mul (v.Y.reel s)

@[instance_reducible]
def film : Folio H.helm (a.film u e t s) (c.film u' e' t s) :=
  ((v.X.stamp.mul v.Y.stamp).mul (q.bud a.split).box).mul (v.test p t s)

@[instance_reducible]
def filmS : Folio H.helm (a.filmS u e t s) (c.filmS u' e' t s) :=
  (v.Y.stamp.mul (v.slotS q p t).box).mul (v.Y.reel s)

@[instance_reducible]
def filmT : Folio H.helm (a.filmT u e t s) (c.filmT u' e' t s) :=
  (v.X.stamp.mul (v.slotT q p s).box).mul (v.X.reel t)

end Tusk.Mate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
