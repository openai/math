module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.LoomSeam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CloudBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.StripBlock

/-!
# Loom: panel surgery at raw prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom


variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

variable (c p L) in
abbrev Frock (A : Row L.cat) :=
  ∀ s (u : c.space p s), Patch (c.counter s u).K ((screen p L s).space A)

def Equidress (x y : Frock c p L A) : Prop :=
  ∃ t, ∀ i : c.Sky p, ∀ᶠ s in haze.f, Bind (x s (i.rep s)) (y s (i.rep s)) t

def dress (x : Frock c p L A) (i : c.Sky p) : ((c.harp i).film L).Strip A :=
  ⟨fun s => prop (x s (i.rep s))⟩

def price (x : Frock c p L A) (f : Mor A.obj A'.obj) (y : Frock c p L A')
    (J : ℝ) (s) (u : c.space p s) : EReal :=
  normalized (scale s) (Film.charge A J s)
    ((c.counter s u).p (scale s * J)
      ((x s u).connect ((screen p L s).map A A' f) (y s u)))

variable {x z : Frock c p L A} {y v : Frock c p L A'}


lemma price_tendsto (i : c.Sky p) (f : Mor A.obj A'.obj) (J) :
    Tendsto (fun s => price x f y J s (i.rep s)) haze.f
      (𝓝 ((dress x i).val f (dress y i) J)) := by
  refine (nlim.tendsto ..).congr fun s => ?_
  unfold price
  exact congrArg _ (bill (x s _) _ (y s _) _)

lemma Equidress.symm (h : Equidress x z) : Equidress z x := by
  obtain ⟨t,h⟩ := h
  exact ⟨t,fun i => (h i).mono fun _ b => ⟨b.right,b.left,b.flop,b.flip⟩⟩

lemma Equidress.route (h : Equidress x z) (i : c.Sky p) :
    (dress x i).Route (aid _) (dress z i) := by
  obtain ⟨t,h⟩ := h
  refine ⟨(h i).mono fun _ b => b.left,(h i).mono fun _ b => b.right,t,?_⟩
  refine (h i).mono fun _ b => ?_
  rw [Projection.map_aid]
  exact b.flip

lemma Equidress.le (h : Equidress x z) (g : Equidress y v)
    {i : c.Sky p} (hv : ((c.harp i).film L).Lawful)
    (f : Mor A.obj A'.obj) {J} (hJ : 0 < J) :
    (dress x i).val f (dress y i) J ≤ (dress z i).val f (dress v i) J := by
  have h₁ := (h.route i).pre hv rfl (g.route i).src hJ f
  have h₂ := (g.symm.route i).post hv (h.route i).tgt hJ f
  rw [Mor.aid_seq] at h₁
  rw [Mor.seq_aid] at h₂
  exact h₁.trans h₂


lemma obs (a : c.Cloud p L A) (b : c.Cloud p L A')
    (hv : ∀ i : c.Sky p, ((c.harp i).film L).Lawful)
    (h : Equidress a.patch x) (g : Equidress b.patch y)
    (f : Mor A.obj A'.obj) {J} (hJ : 0 < J) :
    haze.ObsLim (price x f y J) (a.val f b J) := by
  apply c.obs_rep
  intro i
  have ha : Tendsto (fun s => price a.patch f b.patch J s (i.rep s)) haze.f
      (𝓝 (a.val f b J i)) := by
    have r := a.obs f b J i.rep
    rw [UFrame.Germ.cls_rep] at r
    exact r
  rw [tendsto_nhds_unique ha (price_tendsto i f J),
    (h.le g (hv i) f hJ).antisymm (h.symm.le g.symm (hv i) f hJ)]
  exact price_tendsto i f J

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
