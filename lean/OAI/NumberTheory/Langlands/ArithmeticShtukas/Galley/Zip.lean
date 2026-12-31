module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Issuer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna

/-!
# Zipping the loops

Label each tick with a packet match. Then as soon as we have stamps
too (and a flight), we can build an antenna horizontal match at any
face. The literal tick match itself can be spent repeatedly,
independently of the palette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Emission PIT Supply Probe Filter _root_.CategoryTheory
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]

section

variable {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}
    {T : Type} [SmallCategory T]

/-- Packets at each tick paired along a helmet, supporting tick arrows. -/
structure ZipReel (H : Helm x y b) (r : Reel x.M T) (s : Reel y.M T) where
  reel (t) : Folio H (r.packet t) (s.packet t)
  tick {t u} (k : t ⟶ u) : (reel t).Trades (reel u)
    ((r.map k).tape x.v.mask) ((s.map k).tape y.v.mask)


theorem zipReel (H : Helm x y b) (r : Reel x.M T) (s : Reel y.M T)
    (hm : ∀ᶠ i in x.U.f, ∀ h, Emission.Match (H.scope.foot i h).grade
      (r.frame i (x.v.mask i)) (fun j => s.frame j (y.v.mask j))) :
    Nonempty (ZipReel H r s) := by
  classical
  have ex (i) (h : H.Fair i) :
      ∃ p : Pair (H.foot i h).grade T,
        (Emission.Match (H.foot i h).grade (r.frame i (x.v.mask i))
          (fun j => s.frame j (y.v.mask j))) →
        p.left = r.frame i (x.v.mask i) ∧
        ∀ᶠ j in (b.over i).f, p.right j = s.frame j (y.v.mask j) := by
    by_cases hh : Emission.Match (H.foot i h).grade (r.frame i (x.v.mask i))
        (fun j => s.frame j (y.v.mask j))
    · exact ⟨hh.choose, fun _ => hh.choose_spec⟩
    exact ⟨{ packet := fun _ => ⟨.zero, Empty.elim⟩
             l := fun _ => 0
             r := fun _ _ => 0
             rel := fun _ j => j.elim }, fun m => (hh m).elim⟩
  choose p hp using ex
  have hit : ∀ᶠ i in x.U.f, ∀ h : H.Fair i,
      (p i h).left = r.frame i (x.v.mask i) ∧
      ∀ᶠ j in (b.over i).f, (p i h).right j = s.frame j (y.v.mask j) :=
    hm.mono fun i mi h => hp i h (mi h.good)

  let z t : Folio H (r.packet t) (s.packet t) :=
    { row := fun i h => (p i h).packet t
      hit := hit.mono fun i hi h =>
        ⟨congrArg (fun w => w.packet t) (hi h).1, (hi h).2.mono fun _ e =>
          congrArg (fun w => w.packet t) e⟩ }
  refine ⟨⟨z, fun {t u} k => hit.mono fun i hi h =>
    ⟨_, _, (p i h).rel k, ?_, (hi h).2.mono fun j e => ?_⟩⟩⟩
  · change (p i h).left.map k ≍ (r.frame i (x.v.mask i)).map k
    rw [(hi h).1]
  · change ((p i h).right j).map k ≍ (s.frame j (y.v.mask j)).map k
    rw [e]

end

namespace Looper

variable {x : Brine K S U} {y : Brine K S V} {T : Theme I} {T' : Theme J}
    {p : Port x T} {q : Port y T'} {m : T.Records} {n : T'.Records}
    {σ : Type} {D : Daylot σ} {b : U.Branch V}

abbrev Zip (a : Looper p m D) (a' : Looper q n D)
    (H : Helm (p.bow m).cruise (q.bow n).cruise b) :=
  ZipReel H a.ruler.reel a'.ruler.reel

variable {a : Looper p m D} {a' : Looper q n D}

lemma Echo.zip (H : Helm (p.bow m).cruise (q.bow n).cruise b)
    (h : a.Echo a' H.scope) : Nonempty (a.Zip a' H) :=
  zipReel _ _ _ h

@[instance_reducible]
def Zip.antenna {g : Gate x.W y.W} {H : Flight (p.bow m) (q.bow n) b g}
    (z : a.Zip a' H.helm) (f : Face)
    (stamp : Folio H.helm (p.cupStamp m f).batch (q.cupStamp n f).batch) :
    Antenna H (a.cup f).aperture (a'.cup f).aperture :=
  ⟨rfl, stamp, z.reel, z.tick⟩

end Looper
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
