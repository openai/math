module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.CoverLaws
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr

/-!
# Passing crossings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Cover
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

theorem cross {Y : V.C.RF}
    (a : L.Cover X Y) (hy : Y.WeakRF P)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) {B A : Box}
    (lines : L.Lines (fun i => (W i).place p) (V.place p))
    {m : ∀ i, ℝ → (W i).C.Arr}
    (hm : ∀ᶠ i in U, (X i).IsCross p d B A (m i)) (w : ℝ) :
    (lines.red hd (a.pt (.slot B w))).Arr
      (lines.red hd (a.pt (.slot A w)))
      (fun i => m i w) (Y.cross p d B A w) := by
  let s C u := lines.red hd (a.pt (.slot C u))
  let g u := (s B u).arr (s A u) (fun i => m i u)
  have h u : (s B u).Arr (s A u) (fun i => m i u) (g u) :=
    (s B u).arr_self _ (hm.mono fun _ k => k.on u)
  have k : Y.IsCross p d B A g := {
    on u := (h u).on
    eval u := ((h u).comp ((a.eval B u).red lines hd)).eq_of ((a.eval A u).red lines hd)
      (hm.mono fun _ z => z.eval u)
    rad q u v := ((h v).comp (((a.slot B).rad q u v).red lines hd)).eq_of
      ((((a.slot A).rad q u v).red lines hd).comp (h u)) (hm.mono fun _ z => z.rad q u v)
  }
  rw [hy.cross_unique hp hd k]
  exact h w

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Cover
