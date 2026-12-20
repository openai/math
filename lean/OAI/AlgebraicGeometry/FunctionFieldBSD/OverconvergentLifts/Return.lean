module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Periodic subgroups
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
open La Function

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

lemma per_shift (f : X →+ X) (N d : ℕ) (hN : 0 < N) (hd : 0 < d) (x : X)
    (per : Returns f (f^[d] x - x))
    (tors : ∀ m, N • (f^[d*m] x - x) = 0) :
    Returns f x := by
  obtain ⟨e,he,p⟩ := per
  have per' : f^[d*e] (f^[d] x - x) = f^[d] x - x := by
    rw [mul_comm,iterate_mul]; exact iterate_fixed p d
  rw [iterate_map_sub,← iterate_add_apply,add_comm,iterate_add_apply,sub_eq_sub_iff_sub_eq_sub] at per'
  have q : f^[d*e] (f^[d*e] x - x) = f^[d*e] x - x := by
    have : f^[d] (f^[d*e] x - x) = _ := (iterate_map_sub ..).trans per'
    nth_rw 1 [iterate_mul]
    exact iterate_fixed this e
  have step (n : ℕ) : f^[d*e*n] x - x = n • (f^[d*e] x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,iterate_add_apply,succ_nsmul,← ih]
      have z : f^[d*e*n] (f^[d*e] x - x) = f^[d*e] x - x := by
        rw [iterate_mul]; exact iterate_fixed q n
      rw [add_comm, ← z,iterate_map_sub,sub_add_sub_cancel]
  exact ⟨d*e*N,by positivity, sub_eq_zero.mp ((step N).trans (tors e))⟩

lemma per_sub (f : X →+ X) (x y : X) (hx : Returns f x) (hy : Returns f y) :
    Returns f (x-y) := by
  obtain ⟨n,hn,ex,ey⟩ := hx.both hy
  exact ⟨n,hn,by rw [iterate_map_sub,ex,ey]⟩

/-- Five-lemma criterion that the stable subgroup of an extension
is precisely the periodic subgroup. -/
lemma per_extension (f : X →+ X) (A : AddSubgroup X)
    (stable : Set.MapsTo f A A) (g : X →+ Y) (b : Y → Y)
    (comm : Semiconj g f b) (N : ℕ) (hN : 0 < N)
    (tors : ∀ x, g x = 0 → N • x = 0)
    (ker : ∀ x, g x = 0 → (Returns f x ↔ x ∈ A))
    (quo : ∀ y, Returns b y ↔ y ∈ A.map g)
    (x : X) : Returns f x ↔ x ∈ A := by
  have all (z) (hz : z ∈ A) : Returns f z := by
    obtain ⟨d,hd,e⟩ := (quo _).mpr ⟨_,hz,rfl⟩
    apply per_shift _ _ d hN hd
    · exact (ker _ (by rw [map_sub,comm.iterate_right d,e,sub_self])).mpr
        (sub_mem (stable.iterate d hz) hz)
    · intro m
      apply tors
      rw [map_sub,comm.iterate_right (d*m),iterate_mul,iterate_fixed e,sub_self]
  refine ⟨fun h => ?_,all x⟩
  obtain ⟨z,hz,e⟩ := (quo _).mp (h.map _ comm)
  have : x-z ∈ A := (ker _ (by rw [map_sub,e,sub_self])).mp
    (per_sub _ _ _ h (all _ hz))
  simpa using add_mem this hz

lemma per_lang (A : AddSubgroup X) (f : X →+ X)
    (stable : Set.MapsTo f A A) (g : X →+ Y) (b : Y → Y)
    (comm : Semiconj g f b)
    (B : AddSubgroup Z) (a : Z → Z) (i : Z →+ X)
    (sq : Semiconj i a f)
    (ker : ∀ x, x ∈ B.map i ↔ x ∈ A ∧ g x = 0)
    (lang : ∀ d : ℕ, 0 < d → ∀ z ∈ B, ∃ w ∈ B, w - a^[d] w = z)
    (y : Y) (hy : Returns b y) (hs : y ∈ A.map g) :
    ∃ x ∈ A, Returns f x ∧ g x = y := by
  obtain ⟨x,hx,rfl⟩ := hs
  obtain ⟨d,hd,e⟩ := hy
  obtain ⟨z,hz,zi⟩ := (ker (f^[d] x-x)).mpr
    ⟨sub_mem (stable.iterate d hx) hx, by rw [map_sub,comm.iterate_right d,e,sub_self]⟩
  obtain ⟨w,hw,rfl⟩ := lang d hd z hz
  rw [map_sub,sq.iterate_right d] at zi
  obtain ⟨hi,hg⟩ := (ker _).mp ⟨w,hw,rfl⟩
  refine ⟨x+i w,add_mem hx hi,⟨d,hd,?_⟩,by rw [map_add,hg,add_zero]⟩
  rw [iterate_map_add, ← sub_add_cancel (f^[d] x) x, ← zi]; abel

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
