module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Bearings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Dock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Play.Tack
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Reverse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.InKind

/-! Manning the motion orders. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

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
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail
variable (k : a.Trail)


variable [AddCommGroup D]

structure Oars : Prop where
  bearings : k.Bearings
  head : k.edict.head = a.old.head
  face : k.edict.st.F = a.old.st.F
  ward : ∃ p, Ward k.edict.st k.office.duo k.edict.head p
  approves : k.office.Approves k.edict.st k.edict.st.Open k.edict.head k.edict.toOrders
  apart {n : ℕ} {d : Fin n → D} : a.old.apart d → k.edict.apart d

namespace Oars
variable {k} (o : k.Oars)
include o

lemma earns {q : Motion a.engine n} {b : k.Play q} (m : b.Mirrors) {fee}
    (h : k.office.endorsed k.edict.st k.edict.st.Open k.edict.head (x.repeatFee fee) b.motion) :
    k.dose.Earns a.old.st a.old.head fee q := by
  rintro s x b₀ v u
  obtain ⟨_,w⟩ := o.ward
  exact b.plays o.bearings m (s.mono fun _ h => h.rank) (fun i _ => v i)
    (fare_of_endorsed w h (by rw [o.head]; exact v) u)


lemma orders : k.dose.Orders (a.edict a.beta) where
  accepts h := h.2 k.e k.spin
  relief {n d} h := by
    intro x b v u
    obtain ⟨_,w⟩ := o.ward
    exact (k.level n).plays o.bearings (k.level_mirrors n)
      (.of_forall fun i => (a.engine.bench i).rank_unit) (fun i _ => v i)
      (fare_of_separates w (o.approves.apart d (o.apart h))
        (by rw [o.head]; exact v) u)

lemma cures {l : Launch a.engine D} {d z}
    {b : k.Play l.q} (m : b.Mirrors) (s : b.Stands)
    (h : k.office.Washes k.edict.st k.edict.head d z
      ⟨l.n, x.repeatFee l.fee, b.motion⟩) :
    k.dose.Cures (a.edict a.beta) d z l := by
  intro x c e lab snd v u hk
  obtain ⟨_,w⟩ := o.ward
  have away (i : Cube.Vtx (l.n+1)) (r : Ringed u i) : Band.Away i := by
    intro g
    have z (a) : i (Fin.succ a) = false := congrFun g a
    have h : 2 ≤ Cube.level i := by have := r.1; omega
    rw [Cube.level, Fin.sum_univ_succ] at h
    cases f : i 0 <;> simp [f,z] at h
  exact b.extend.plays o.bearings (m.extend s snd)
    (snd.mono fun _ h => h.rank)
    (fun i r => v i (away i r))
    (fare_of_late w s
      (h x c (by rw [o.face]; exact e) (by rw [o.head]; exact lab) (by rw [o.head]; exact v))
      (by rw [o.head]; exact v) hk)

end Oars
end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
