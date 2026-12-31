module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.LeaseHub
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Ferry

/-!
# Coupons in display windows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}


def CineCut.down (X : CineCut R I A e) (h : d ≤ e) : CineCut R I A d :=
  fun i => (Langlands.down _ h).push (X i)

structure Reel (L : Lease R U) (A : Lab K) (r : ℝ) where
  plate (d : ℝ) : CineCut R I A d
  has {d : ℝ} : 0 < d → L.Has (plate d)
  size {d : ℝ} : 0 < d → CineCut.size U (plate d) = d*r
  reel {d e : ℝ} (hd : 0 < d) (h : d ≤ e) : CineCut.cost U ((plate e).down h) (plate d) = 0

lemma CineCut.frame_down (U : Ultrafilter I) (hd : 0 < d) (h : d ≤ e)
    (X : CineCut R I A e) :
    (X.down h).frame U = shift (X.frame U) (d-e) ⊔ 0 :=
  CineCut.agree U hd _ (((X.rep U (hd.trans_le h)).shift _).sup (Limit.Strong.zero _))
    (fun _ => MC.tablet_down hd.le h _)

variable {L : Lease R U}

lemma reel_of_snip {c : ℝ → Mist U (R.space A)} {r : ℝ}
    (a : Snip 0 r c) (has : ∀ d, 0 < d → (L.shore A).has (c d)) :
    ∃ reel : Reel L A r, ∀ d, 0 < d → (reel.plate d).frame U = c d := by
  choose! X eq using fun d (hd : 0 < d) =>
    CineCut.exists_frame hd (p := c d) ⟨a.lo hd.le, a.hi hd.le⟩
  refine ⟨⟨X,?_,?_,?_⟩,eq⟩
  · intro d hd
    exact L.has_of_shore hd (by rw [eq _ hd]; exact has _ hd)
  · intro d hd
    rw [CineCut.size_frame _ hd, eq _ hd, a.count hd.le, add_sub_cancel_left]
  · intro d e hd h
    have he := hd.trans_le h
    have cut := a.layer (sub_nonneg.mpr h) hd.le (sub_add_cancel e d).le
    have bound : shift (c e) (d-e) ≤ shift 0 d :=
      (shift_le_shift_iff.mpr (a.hi he.le)).trans (by rw [shift_shift, add_sub_cancel])
    rw [see, neg_sub, inf_eq_left.mpr bound] at cut
    rw [CineCut.cost_frame _ hd, CineCut.frame_down _ hd, eq _ he, eq _ hd, cut, rdist_self]

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)

variable [AptAPI.{0}]

lemma Pilot.book {wagon : Gang K} {x : I → Trip G wagon} {δ}
    (p : Pilot (L.hub g) x δ) (k : ℝ) :
    ∃ reel : Reel L (wagon.seat 0) (chance k), ∀ d, 0 < d →
      (reel.plate d).frame U = (venue g).flag p.curve k d :=
  reel_of_snip (p.sail.flag (venue g) k).toSnip
    (fun _ hd => p.sail.flag_has p.access k hd.le)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
