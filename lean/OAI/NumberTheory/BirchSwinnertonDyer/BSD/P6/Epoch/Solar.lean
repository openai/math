module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessAura

/-!
# Epoch phase and its universal reprise

Identify the epoch phase on a spoke by the reprising property.
Deduce the family PM law, with the Del estimate.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}

open Time P6.Phase
variable {x : ℝ}

variable {F : Flavor I} {hx : x ∈ X.leaves} {w : (hs.wx b.u).Depth}

open Recon

variable (e hs)


lemma phase_root (k : Docking) (q : ℝ) (A : Short s) :
    e.phase hs k q A A.val.root = 𝟙 _ := by
  rw [phase_eq,Make.phaseImpl,dite_eq_right]
  exact Finset.notMem_erase _ _


lemma phase_reprise (k : Docking) (q : ℝ) (A : Short s)
    (hx : x ∈ (single e hs k q A).leaves) :
    (single e hs k q A).Reprise hx ((single e hs k q A).solar x)
      (e.phase hs k q A x) := by
  rw [phase_eq,Make.phaseImpl,dite_eq_left hx]
  exact (fixed_solar e hs _ q A hx).choose_spec



lemma phase_reprise_spark (k : Docking) (P : e.Roster hs .spark (fun _ => k)) :
    ∀ (h : x ∈ P.leaves),
      P.Reprise h (P.solar x) (e.phase hs k (P.q ()) (P.A ()) x) := by
  have eq : P = single e hs k (P.q ()) (P.A ()) :=
    P.uniq _ rfl rfl
  rw [eq]
  intro h
  exact phase_reprise e hs _ _ _ h


variable {e hs}

lemma Reprise.point {f} (hf : X.Reprise hx (X.solar x) f) (i) :
    (PCat.point (e.base s b) i).map f = e.phase hs (k i) (X.q i) (X.A i) x :=
  (hf.pull (b.change_point i)).unique (solar_cost (X := X.point i) hx)
    (phase_reprise_spark e hs (k i) (X.point i) hx)


lemma solar_of_fixed (hk : b.Orb k) (q : ℝ) (A : Short s)
    (hx : x ∈ (fixed e hs hk q A).leaves) {f : (fixed e hs hk q A).y ⟶ (fixed e hs hk q A).y}
    (hf : ∀ i, (PCat.point _ i).map f = e.phase hs (k i) q A x) :
    (fixed e hs hk q A).Reprise hx ((fixed e hs hk q A).solar x) f := by
  obtain ⟨g,hg⟩ := fixed_solar e hs hk q A hx
  exact (PCat.point_ext (fun i => (hg.point i).trans (hf i).symm)) ▸ hg


lemma phase_bound (X : e.Roster hs b k) {a : ℝ}
    (hx : x ∈ X.leaves) (ha : X.Barrier x a) :
    PCat.HasDel X.y X.y 0 (fun i => (e.phase hs).fromTime a (k i) (X.q i) (X.A i) x) := by
  obtain ⟨f,hf⟩ := ha.solar_exists hx
  refine PCat.HasDel.of_arrow _ (hf.unsolar ha).1 (fun i => ?_)
  rw [Functor.map_comp,hf.point]
  rfl

end Roster


def Locked.roster [Nonempty I] {A : I → Short s} {t y}
    (L : Locked t y A) {q} (hs : e.Zone s) (h : e.Good b k q A) :
    e.Roster hs b k where
  root := y
  face := t
  root_mem := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← L.root i, ← L.face i]; exact (A i).val.root_mem
  fits := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← L.face i]; exact (A i).face_subset
  A := A
  q := q
  vertex := L.root
  active := L.face
  good := h


lemma solar_bound (e : Epoch) (hs : e.Zone s) : (e.phase hs).Bound where
  root := Roster.phase_root e hs
  leaf := by
    intro I hI b k q B hB t y L x a hi ha
    let i := Classical.choice hI
    let X := L.roster hs hB
    exact X.phase_bound ((X.leaf_iff i x).mp (hi i)) ha

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
