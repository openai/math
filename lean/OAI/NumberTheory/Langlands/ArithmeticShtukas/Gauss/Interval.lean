module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Billow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cassette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Chords
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! Chord of one row -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open LatticeModifications EN Compression

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {K : LabelKit} {G : Geo K} {P : Pool G U} {S : Receiver.{0} P V Z}
variable {R : RateAtlas K} {p : Nat.Primes} {Q : Choir R G p}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M A : Lab finiteKit}
variable {u : Msg ι Unit M} {bits : ℕ → Z → AinfC p}

def interval (Q : Choir R G p) (u : Msg ι Unit M) (T : Traj p ι)
    (a : RayBeam (R.Family G A)) (t : ℝ) (w : PosReal) :
    Chord G (.rate R w (M.prod A)) :=
  .rate w ((track Q u T t).tens (a.point t))

variable [PlayedAPI] [SpliceAPI] {m : Micro}

lemma interval_error {T : Traj p ι} (hq : Q.Valid) (hu : u.Valid) (hs : T.Sane)
    (hf : Resonant m) (fit : Q.InTune m u T) {t} (ht : 0 < t)
    (a : RayBeam (R.Family G A)) (w : PosReal) :
    dist ((interval Q u T a t w).atRate 0) (repeated
      ((RateAtlas.Family.beamTens (Q.sing m u T) a).point t w)) ^ 2 ≤
      1212*m.soot*t^2*w.val := by
  erw [dist_comm]
  change dist ((Q.sing m u T).point t w ⊗ₑ a.point t w)
    (track Q u T t w ⊗ₑ a.point t w)^2 ≤ _
  rw [dist_tens_sq,dist_self,zero_pow (by decide),add_zero,track_eq hq hu hs ht.le]
  exact debris_song hf w dist_nonneg (fit.error w ht.le)

variable [FiniteAPI] [ThermalNaturalAPI] [ActAPI] [Digit.ShellAPI] [Fr.API p]

lemma Session.interval [Nonempty Z] {T : Z → Traj p ι} (h : Session bits T)
    (hq : Q.Valid) (sw : SwapBound G) (loud : ∀ v, (S.pull (R v)).Loud (Q.model v) bits)
    (fire : Fired m) (ripe : Ripe m u)
    (hs : ∀ z, (T z).Sane ∧ (T z).Bounded m.coarse)
    {t} (ht : 0 < t) (a : RayBeam (R.Family G A)) (w : PosReal) :
    S.Coherent (fun z => interval Q u (T z) a t w) (1212*m.soot*t^2*w.val) := by
  apply Receiver.Coherent.rate
  intro v hv
  refine Bridge.Reach.mono (Bridge.Reach.tens (h.heard hq sw loud fire ripe hs ht v)
    (((S.pull (R v)).bridge.steady (a.point t v)).reach)) ?_
  rw [add_zero]
  have := m.soot_pos
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
