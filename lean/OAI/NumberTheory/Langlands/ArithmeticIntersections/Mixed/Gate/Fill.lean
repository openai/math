module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek

/-!
# Stream from clipped cap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open Arith

variable {R : Arith} [LMS.CompletionTheory.{0}] {u : R.Place} {A : Row R.B}

def sealWin (t : ℝ) (x : u.system A) : Sb (u.reduce 0 t A.bdl.obj) :=
  Classical.epsilon fun Y => (u.grow 0 t A.bdl Y).pt = x

theorem grow_sealWin [R.Complete] {t : ℝ} (ht : 0 ≤ t) {x : u.system A}
    (lo : 0 ≤ x) (hi : x ≤ shift 0 t) :
    (u.grow 0 t A.bdl (sealWin t x)).pt = x := by
  have hx : x ∈ Set.Icc (u.scalarLat A.bdl 0).pt (u.scalarLat A.bdl t).pt := by
    rw [Place.Lat.pt_scalarLat, Place.Lat.pt_scalarLat, shift_zero]
    exact ⟨lo, hi⟩
  rw [← Place.image_pt_Icc] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  unfold sealWin
  apply Classical.epsilon_spec (p := fun Y => (u.grow 0 t A.bdl Y).pt = y.pt)
  have hb : y.Between 0 t := ⟨ht,hy.1,hy.2⟩
  exact ⟨_, congrArg Place.Lat.pt hb.grow_peek⟩

end Gate

namespace Gate.Trip
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}
  {s : Trip z p F} {v : AbovePrime (T.K k) p}


def filled (s : Trip z p F) (i) (y : AinfC p) (t : ℝ) :
    Sb ((B.prime p).reduce 0 t (z.d.crop i).out.bdl.obj) :=
  sealWin t (s.dry i y t ⊔ 0)

def stream (s : Trip z p F) : Stream p (B.prime p) z.d.X where
  win y t := (z.r.prime p).win z.d.bridge 0 t (fun i => s.filled i y t)

theorem grow_filled (s : Trip z p F) (i y) {t} (ht : 0 ≤ t) :
    ((B.prime p).grow 0 t (z.d.crop i).out.bdl (s.filled i y t)).pt = s.dry i y t ⊔ 0 :=
  grow_sealWin ht le_sup_right (sup_le inf_le_right (by simpa using shift_mono le_rfl ht))

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
