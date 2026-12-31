module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Overtone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pluck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Modify

/-!
# Old lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

variable (k : (h.film L).price.Recovery)

variable [Nontrivial N] [LMS.RevalueAPI.{0}] [BFSingAPI (B.prime p).Tors]

theorem old_lens (cal : h.Harmonious) (res : (h.film L).Results) :
    h.OldLens L k where
  canonical {A} x := x.rep_bounded A.boundedSlopes_asB
  lyre hc := hc.song.strip L cal
  mild hc := hc.mild L cal
  rank {A} {c} hc :=
    (hc.song.rank L cal k).congr fun s => (h.sample s).rank_pt _
  left {A} {c d} hc hd hle := by
    erw [← L.inclR.map_aid A.obj]
    apply res.left
    change (h.staff L (song c)).strip.Move _ (h.staff L (song d)).strip
    rw [hc.song.strip L cal, hd.song.strip L cal]
    apply h.move_map L hc.good hd.good
    filter_upwards [hle] with s hs
    erw [Bundle.map_aid A.asB.bdl]
    exact (Form.le_iff ..).mp hs

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
