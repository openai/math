module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Trice
public import OAI.NumberTheory.Langlands.Seat

/-!
# Hoisting the lugger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

section
variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (m : Bulk U C) [Serre.Available.{0}]
  {X Y : ∀ i, C i}

theorem thread_inv {f : ∀ i, Mor (X i) (Y i)} {g : ∀ i, Mor (Y i) (X i)}
    (e : ∀ᶠ i in U.f, f i ≫ₐ g i = aid _) :
    m.thread f ≫ₐ m.thread g = aid _ :=
  (m.thread_seq f g).trans <| (m.thread_ae e).trans (m.plan.map_aid (m.obj X))

private theorem thread_push {f : ∀ i, Mor (X i) (Y i)}
    {s : ∀ i, Sb (X i)} {t : ∀ i, Sb (Y i)}
    (e : ∀ᶠ i in U.f, (f i).push (s i) = t i) :
    (m.thread f).push (m.shard s) = m.shard t :=
  (m.plan.sub_push (m.obj X) (m.obj Y) f s).symm.trans (m.shard_ae e)

end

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

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard
namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]
open Vista
namespace Leg
variable {b} (e : b.Leg)

section
variable {i : I} (p : b.rd.pk i) (q : b.rd'.pk i)

def out := (e.link i p).hom ≫ₐ ifSame _ (e.R i q)

def back := ifSame (e.R i q) _ ≫ₐ (e.link i p).inv

variable {p q}

lemma round_trip (h : b.repacket i p = q) :
    e.out p q ≫ₐ e.back p q = aid _ ∧ e.back p q ≫ₐ e.out p q = aid _ := by
  subst q; simp [out,back]



lemma out_eq : e.out p (b.repacket i p) = (e.link i p).hom := by simp [out]

lemma unload {d : e.a.Forecast b.rd D} {d' : e.a.Forecast b.rd' D} (s : b.Spinnaker e.a d d')
    (h : b.repacket i p = q) (hp : b.Hotel p)
    {y w c} (hc : d y w i p c) :
    ∃ c', d' y w i q c' ∧ (e.out p q).push (e.lft i p c) = e.rgt i q c' := by
  subst q
  refine ⟨_,s _ _ _ _ hp _ hc,?_⟩
  rw [out_eq]; exact e.link_price i p c

lemma unload_flags {p q : b.rd.pk i} {p' q' : b.rd'.pk i}
    (hp : b.repacket i p = p') (hq : b.repacket i q = q')
    {f : b.rd.mat p q} {g} (h : b.rd.Boards v (e.a.width i) f g)
    {f' : b.rd'.mat p' q'} (m : Across b i U f f') :
    ∃ g', b.rd'.Boards v (e.a.width i) f' g' ∧
      e.cast i g ≫ₐ e.out q q' = e.out p p' ≫ₐ e.cast' i g' := by
  subst p' q'
  simp only [out_eq]
  exact e.job_board i U p q f f' m g h

end


variable (U) in
abbrev air : Bulk U e.stage := e.a.current e.z U

abbrev fleet (U : UFrame I) (p : b.rd.gang) := (e.air U).obj fun i => e.L i (p i)
abbrev fleet' (U : UFrame I) (p : b.rd'.gang) := (e.air U).obj fun i => e.R i (p i)


variable {p q : b.rd.gang} {p' q' : b.rd'.gang}

abbrev go (p : b.rd.gang) (p' : b.rd'.gang) := fun i => e.out (p i) (p' i)

def gig (h : b.Voyage U p p') : IsoA (e.fleet U p) (e.fleet' U p') where
  hom := (e.air U).thread (e.go p p')
  inv := (e.air U).thread fun i => e.back (p i) (p' i)
  hom_inv := thread_inv (e.air U) (h.mono fun _ k => (e.round_trip k.1).1)
  inv_hom := thread_inv (e.air U) (h.mono fun _ k => (e.round_trip k.1).2)

abbrev beam (g : b.rd.Entry p q) := fun i => e.cast i (g i)
abbrev beam' (g : b.rd'.Entry p' q') := fun i => e.cast' i (g i)

variable {d : e.a.Forecast b.rd D} {d' : e.a.Forecast b.rd' D}

@[no_expose] def hoist (U : UFrame I) (s : b.Spinnaker e.a d d') : b.Lugger U e.a e.a e.z e.w d d' where
  l := AF.id (e.air U).plan.cat
  exact := AF.Exact.id _
  cost _ := rfl
  iso h := e.gig h
  price {p p'} h u y w t := by
    obtain ⟨u',r⟩ := stitchAE ((h.and t).mono fun _ a => e.unload s a.1.1 a.1.2 a.2)
    refine ⟨u',r.mono fun _ k => k.1,?_⟩
    rw [AF.id_sub]
    exact thread_push (e.air U) (r.mono fun _ k => k.2)
  sails {p q p' q'} hp hq {g f f'} h m := by
    obtain ⟨g',r⟩ := stitchAE (((hp.and hq).and (h.and m)).mono fun i a =>
      e.unload_flags (f' := f' i ()) (U := U) a.1.1.1 a.1.2.1 a.2.1 a.2.2)
    refine ⟨g',r.mono fun _ k => k.1,?_⟩
    let n := e.air U
    exact (n.thread_seq (e.beam g) (e.go q q')).trans <|
      Eq.trans (n.thread_ae (r.mono fun _ k => k.2))
        (n.thread_seq (e.go p p') (e.beam' g')).symm

end Leg

variable {b} {a : Pennant I} {u : x.Reads} {w : (x.recore k).Reads}

theorem Spinnaker.lugger (U : UFrame I) {d : a.Forecast b.rd D} {d' : a.Forecast b.rd' D}
    (s : b.Spinnaker a d d') (m : Policy.Recore ρ u w) :
    Nonempty (b.Lugger U a a (x.pose v u) ((x.recore k).pose v w) d d') := by
  cases m with
  | slot f p => exact ⟨Leg.hoist ⟨a,f,p⟩ U s⟩

end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
