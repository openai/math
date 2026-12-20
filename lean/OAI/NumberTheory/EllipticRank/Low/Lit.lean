module
public import OAI.NumberTheory.EllipticRank.Low.Light

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Lamp

variable {b : Booth} {ℓ : Lamp b} {a c : b.W}
variable {U : ℓ.H.Zone (core a)} {u : ℓ.L.Zone a}
variable {V : ℓ.H.Zone (core c)} {v : ℓ.L.Zone c}
variable {X : Band ℓ.H (core a)} {x : Band ℓ.L a}
variable {Y : Band ℓ.H (core c)} {y : Band ℓ.L c}

namespace Lit
variable (i : ℓ.Lit X x) {p q : ℓ.Ray a}
include i

theorem admits (hp : p ∈ₕ (ℓ.film X).num) : p ∈ₕ (ℓ.ambient a).num :=
  admitted i.n.has (by rwa [← num])

theorem lands (hp : p ∈ₕ (ℓ.film X).num) : ℓ.light p ∈ₕ x.obj.num :=
  i.n.light_mem (by rwa [← num])

theorem lift {t : ℓ.L.Pin ⊤ a} (ht : t ∈ₕ x.obj.num) :
    ∃ p, p ∈ₕ (ℓ.film X).num ∧ ℓ.light p = t := by
  rw [num]; exact i.n.lift ht

theorem aligned (hp : p ∈ₕ (ℓ.film X).num) (hq : q ∈ₕ (ℓ.film X).num) :
    x.obj.view _ (i.lands hp) = x.obj.view _ (i.lands hq) ↔
      (ℓ.film X).view p hp = (ℓ.film X).view q hq := by
  rw [view_eq,view_eq,light_sub (i.admits hp) (i.admits hq)]
  exact i.d.react (Zone.sub_mem _ (i.admits hp) (i.admits hq))

theorem existence :
    ∃ e : (ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤,
      ∀ p hp, e ((ℓ.film X).view p hp) = x.obj.view _ (i.lands hp) := by
  have h (z : (ℓ.film X).El b.tune.obs) :
      ∃ y, ∀ p hp, z = (ℓ.film X).view p hp → y = x.obj.view _ (i.lands hp) := by
    induction z using El.ind with | view p hp =>
    exact ⟨_,fun q hq => (i.aligned hp hq).mpr⟩
  choose g hg using h
  have k (p hp) : g ((ℓ.film X).view p hp) = x.obj.view _ (i.lands hp) := hg _ _ _ rfl
  have inj : Function.Injective g := by
    intro y z
    induction y using El.ind
    induction z using El.ind
    rw [k,k]; exact (i.aligned ..).mp
  have sur : Function.Surjective g := by
    intro y
    induction y using El.ind with | view t ht =>
    obtain ⟨p,hp,rfl⟩ := i.lift ht
    exact ⟨_,k p hp⟩
  have add (y z) : g (y+z) = g y + g z := by
    induction y using El.ind with | view p hp =>
    induction z using El.ind with | view q hq =>
    rw [k,k,add_view,add_view,k,view_eq,light_add (i.admits hp) (i.admits hq),sub_self]
    exact Zone.zero_mem _
  exact ⟨⟨Equiv.ofBijective g ⟨inj,sur⟩,add⟩,k⟩

def equiv : (ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤ := (existence i).choose

theorem equiv_view (hp) :
    i.equiv ((ℓ.film X).view p hp) = x.obj.view _ (i.lands hp) :=
  (existence i).choose_spec p hp

theorem accord (W : X.obj.Sub) (w : x.obj.Sub) :
    (∀ z, z ∈ₕ b.tune.cell W ↔ i.equiv z ∈ₕ w) ↔ ℓ.Hit W.zone w.zone := by
  rw [forall_view]
  refine Iff.trans (b := ∀ p : ℓ.Ray a, p ∈ₕ (ℓ.film X).num →
    (p ∈ₕ ℓ.rays W.zone ↔ ℓ.light p ∈ₕ w.zone)) ?_ ?_
  · apply forall_congr'; intro p
    apply forall_congr'; intro hp
    rw [i.equiv_view hp,Sub.view_mem,Sub.view_mem,cell]
  constructor
  · intro k
    refine ⟨i.has W,Screens.of_mem (fun t => ?_)⟩
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := i.lift (w.hi ht)
      exact (reflect (i.has W) (i.admits hp)).mpr ((k p hp).mpr ht)
    · intro ht
      obtain ⟨p,hp,rfl⟩ := lift_member (i.has W) ht
      exact (k p (by rw [num]; exact rays_mono W.hi hp)).mp hp
  · exact fun e p hp => (e.react (i.admits hp)).symm

def gate : Portal b.tune X.obj x.obj where
  view := i.equiv
  mass W w k := by
    have h := ((accord i W w).mp k).span.sub i.d.span
    rw [sub_sub_sub_cancel_right] at h
    exact h

theorem test {W : X.obj.Sub} {w : x.obj.Sub} :
    i.gate.Matches W w ↔ ℓ.Hit W.zone w.zone :=
  accord i W w

theorem view (hp) :
    i.gate.view ((ℓ.film X).view p hp) = x.obj.view _ (i.lands hp) :=
  equiv_view i hp

end Lit
end Lamp
