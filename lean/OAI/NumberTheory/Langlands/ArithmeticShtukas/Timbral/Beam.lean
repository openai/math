module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.View
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aria
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease.Screen.CineTint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

/-!
# BP: digit transmission at the screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss _root_.Filter
open scoped _root_.Topology

namespace Timbral

open CategoryTheory.Langlands

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m

variable {t} (h : t.Valid) (g : d.vocal.Good) (z : a.Ends m.J)
variable [BFSingAPI d.R.C] [BT.AptAPI.{0}]

local notation "S" => pitScreen a m h g z
local notation "spk" => Lease.Screen.spoke S g

variable {J : WireSys B.N} {f : Film p J d.cast}
  {good : ∀ {X}, J.pred X → Prop} (song : Song d f)
  (w : f.Wind d.R d.emb t.pod t.slots good)

abbrev radio : Receiver.{0} ((pitLease a m h g).hub g).pool m.V.ultra a.End :=
  ⟨(spk).bridge, a.price m.J, z⟩

local notation "recvr" => radio a m h g z

include w in
private lemma gleam (e : ℝ) (he : 0 ≤ e)
    (x : J.pred (B.rep.wire A)) :
    Spoke.Shows spk (a.price m.J) z (A := A) (fun q => glint (f.cut q.1.val e x)) := by
  have gl (u : _) : glint u = MC.tablet (A := d.outpost.rep.wire A) (d := e) u := by
    rw [glint, MC.tablet, LForm.Chart.lit, ← LForm.Chart.embed_shift]
    rfl
  simp only [gl]
  obtain rfl | he := he.eq_or_lt
  · have zero (u) : MC.tablet (A := d.outpost.rep.wire A) (d := 0) u = 0 := by
      obtain ⟨l, r⟩ := MC.tablet_mem le_rfl u
      rw [BT.shift_zero] at r
      exact le_antisymm r l
    simp only [zero]
    exact ((spk).tint (a.price m.J) z).base
  let film (q : a.End) := f.cut q.1.val e x
  apply (S).shows_tablet g he film
  show Views a m h z (A := A) _ _
  have j : t.splice a m (A := A) (film ∘ a.price m.J) = f.spinD d.R d.emb (T) e x := by
    apply ((T).double.eq_iff _ _).mpr
    apply tendsto_const_nhds.congr'
    change ∀ᶠ i in m.V.f, ∀ᶠ z in a.g.f, 0 = dist (f.cut (a.trim z).val.val e x) (f.cut z.val e x)
    exact Eventually.of_forall fun _ => a.trim_ae.mono fun q he => by rw [he, dist_self]
  have k := (h.valid a).holds m.V
  constructor
  · rw [ticketed_iff _ _ _ he, j]
    exact (w.lift (T) k he x).1
  · intro he
    rw [j]
    exact w.wash (T) k he x z

include w song in
lemma loud (v) :
    ((recvr).pull (B.rates v)).Loud (d.choir.model v) (bits a) := by
  intro n k hk o l r ho hl hlr hr hlr'
  have b := song v n hk hl hlr hr hlr' ho a.pos
    (fun z : a.End => z.1.val) (fun z => z.1.prop) (fun z => z.2.1.le)
  let A := Cantabile.leaf p k
  have q : ((recvr).pull (B.rates v)).Pass (A := A)
      (fun z => Cantabile.song (d.choir.model v) n k l r o z.1.val) := by
    rw [Receiver.pull_pass]
    exact Spoke.sends (D := spk) (l := a.price m.J) (r := z)
      (b _ ((spk).tint _ _) (gleam a m h g z w))
  exact (((recvr).pull (B.rates v)).both.mp q).1

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
