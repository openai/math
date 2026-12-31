module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Frame
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Erase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

/-!
# BP: lease from displayed windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss Filter
open scoped _root_.Topology

namespace Timbral

open CategoryTheory.Langlands

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m
local notation "L" => Stage.door (Scene.act T)
local notation "pit" => (m.V.prod a.g)

lemma actor_baton (g : d.vocal.Good) (A : Lab B.K) :
    rank (T).act.F (t.baton a m A) = 1 := by
  apply tendsto_nhds_unique ((T).double.rank_lim (t.baton a m A))
  have hr : rank d.R.F (d.emb (B.rep.wire A)) = 1 :=
    (len_gen _).symm.trans (g.length A)
  exact tendsto_const_nhds.congr fun _ => hr.symm

def Ticketed (x : Cellar d a m A e) : Prop :=
  ∀ he : 0 < e, (L).On he (t.splice a m x)

lemma ticketed_iff (he : 0 < e) {x : Cellar d a m A e} :
    t.Ticketed a m x ↔ (L).On he (t.splice a m x) := ⟨fun h => h he, fun h _ => h⟩

lemma rewind (h : t.Valid) (he : 0 < e) (y : CabinCut d m A e) :
    t.Ticketed a m (fun j => y j.1) ∧
    ∀ z, rinse a m h z he (t.splice a m (fun j => y j.1)) = t.flick a m y := by
  rw [ticketed_iff _ _ _ he]
  have k := (h.valid a).holds m.V
  have r : ((T).static k).wash he (t.flick a m y) =
      t.splice a m (fun j => y j.1) :=
    (T).static_stitch k he (X := t.baton a m A) y
  rw [← r]
  exact ⟨((T).static k).soap.on ((T).full_ends he _), fun z => (T).ep_static k z he _⟩

variable {t a m}

lemma lower_ticket (he : 0 < e) (le : e ≤ c) {x : Cellar d a m A e} :
    t.Ticketed a m (x.lower le) ↔ t.Ticketed a m x := by
  rw [ticketed_iff _ _ _ (he.trans_le le), ticketed_iff _ _ _ he, splice_lower]
  constructor
  · intro k
    simpa only [(monic_up _ _).pull_push] using k.up_pull he le
  · exact fun k => k.up_push le

lemma raise_ticket (he : 0 < e) (le : e ≤ c) {x : Cellar d a m A e} :
    t.Ticketed a m (x.raise le) ↔ t.Ticketed a m x := by
  rw [ticketed_iff _ _ _ (he.trans_le le), ticketed_iff _ _ _ he, splice_raise]
  constructor
  · intro k
    simpa only [(epic_down _ _).push_pull] using k.down_push he le
  · exact fun k => k.down_pull le

lemma Ticketed.box {x : Cellar d a m A e} {y : Cellar d a m D e}
    (hx : t.Ticketed a m x) (hy : t.Ticketed a m y) :
    t.Ticketed a m (x.box y) := by
  intro he
  rw [splice_box _ _ _ _ _ he]
  exact ((hx he).rectangle (hy he)).push _

lemma Ticketed.move {x : Cellar d a m A e} (hx : t.Ticketed a m x) (g : Lab.Gate A D) :
    t.Ticketed a m (x.move g) := by
  intro he
  rw [splice_move]
  exact (hx he).push _

variable (a m)

lemma relief (g : d.vocal.Good) (x : Cellar d a m A e)
    (h : ∀ ε : ℝ, 0 < ε → ∃ D y, t.Ticketed a m y ∧
      CineCut.cost (pit).ultra (x.stale D) y ≤ ε) :
    t.Ticketed a m x := by
  intro he
  apply (T).erase (t.theater a).bright.full he
  intro ε hε
  obtain ⟨D, y, hy, e'⟩ := h ε hε
  let k := (eval (T).act.F e).iso (t.knot a m A D)
  refine ⟨_, t.actor_baton a m g D, k.hom.pull (t.splice a m y), (hy he).pull _, ?_⟩
  rw [dist_comm, ← k.hom_monic.pull_push ((gadget _ _).rectangle _ _)]
  apply (k.hom.dist_pull_le _ _).trans
  have top : t.splice a m (A := D) (CineCut.still _ (d := e) ⊤) = ⊤ :=
    (T).double.top e _
  rw [t.cost_double a m, CineCut.stale, t.splice_box _ _ _ _ he, top] at e'
  exact e'

def pitLease (h : t.Valid) (g : d.vocal.Good) : Lease d.outpost.rep (pit).ultra where
  Has := t.Ticketed a m
  still S he := (t.rewind a m h he (CineCut.still _ S)).1
  closed _ k he := by
    apply ((L).closed_on he _).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, u⟩ := k (ε/2) (half_pos hε)
    rw [t.cost_double] at u
    exact ⟨_, hy he, u.trans_lt (half_lt_self hε)⟩
  sup {A e x y} _ hx hy he := by
    unfold splice
    rw [(T).double.sup]
    exact (hx he).sup (hy he)
  inf {A e x y} _ hx hy he := by
    unfold splice
    rw [(T).double.inf]
    exact (hx he).inf (hy he)
  lower hd le := lower_ticket hd le
  raise hd le := raise_ticket hd le
  move _ f hx := hx.move f
  pair hd he hx hy := Ticketed.box ((raise_ticket hd _).mpr hx) ((raise_ticket he _).mpr hy)
  erase _ := relief a m g _

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
