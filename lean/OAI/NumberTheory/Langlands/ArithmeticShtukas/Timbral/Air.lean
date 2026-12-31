module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aria
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Beam
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.TrackDiagonal

/-!
# Display BP
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss _root_.Filter
open scoped _root_.Topology

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m

variable {t} (h : t.Valid) (g : d.vocal.Good) (z : a.Ends m.J)
variable [BFSingAPI d.R.C] [BT.AptAPI.{0}]

variable {J : WireSys B.N} {f : Film p J d.cast}
  {good : ∀ {X}, J.pred X → Prop} (song : Song d f)
  (w : f.Wind d.R d.emb t.pod t.slots good)

variable [VelocityKit.{0}]
include h g song w

lemma track_fixed {δ k : ℝ} (pos : 0 < δ) (sm : 6*δ < 1) (hk : 1 ≤ k)
    {y : Track.One d a A} (hy : Hailer d.vocal d.choir.model (bits a) δ k A y) :
    Nonempty (t.Track a m (fun _ => y) (chance k) (toll δ k * chance k)) := by
  obtain ⟨crew, traj, ferry, beam, eq, unit⟩ := hy
  have : Nonempty a.End := Band.instNonemptyEnd a
  have walk (z : a.Ends m.J) :
      ((pitScreen a m h g z).spoke g).bridge.Ferry
        (traj ∘ a.price m.J) (traj ∘ z) δ :=
    ferry (radio a m h g z) (loud a m h g z song w)
  obtain ⟨slip⟩ := Slip.exists_of_ferry g (walk Classical.ofNonempty) pos sm k
  refine ⟨⟨fun q => t.splice a m (slip.plate q.width),
    fun q => slip.has q.pos q.pos, ?_, ?_, ?_⟩⟩
  · intro q z _
    obtain ⟨plate, showplate⟩ := (pitScreen a m h g z).target q.pos (slip.has q.pos)
    rw [rinse, showplate.eq q.pos, mul_left_comm]
    let target i := (d.vocal.score (beam (z i)).dir).ge k
    let term : Slip.Terminal g k (traj ∘ z) target :=
      ⟨fun i => beam (z i), fun i => eq (z i), fun i => unit (z i), fun _ => rfl⟩
    exact (t.loss_single a m (Slip.badge target q.width) plate).symm.trans_le
      (slip.wash hk pos (walk z) term q.pos showplate)
  · intro q
    rw [← t.size_double]
    exact slip.size q.pos
  · intro q b le
    have s := slip.reel q.pos le
    rw [t.cost_double, dist_eq_zero] at s
    exact ((T).double.down_push le _).symm.trans s

public theorem sing : t.Solo := by
  intro a m δ k pos sm hk A Y hail
  obtain ⟨u⟩ := track_diagonal (Y := Y) h
    (hail.mono fun i => track_fixed a m h g song w pos sm hk)
  exact ⟨_, u.reply h, u.rank⟩

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
