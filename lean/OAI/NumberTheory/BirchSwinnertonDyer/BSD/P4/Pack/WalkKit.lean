module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Fair.Patterns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Sprig

/-!
# Completing the colored cuts

Successive slots for each color (and for the extra, outgoing wire)
stabilize outside exponentially small rank. Take the limit projector
simultaneously for every set of slots.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack.Fair
open _root_.CategoryTheory CategoryTheory Log Filter Topology

variable {C : Context} {s : Bead.Spec}

/-- Limiting slot events with uniform exponential rank bound. -/
structure Reel (f : Fair C s) (w : Walk) where
  k : ℕ
  pos : 0 < k
  hit : Pool C → Tint → Set ℕ → C.R.A
  tame : C.R.plot.Tame (.basic 0)
    (fun i : Pool C × Tint × Set ℕ => hit i.1 i.2.1 i.2.2)
  lim (P t D) : Lim C.R.rankA (fun n => f.slot w P t D (k*(n+1))) (hit P t D)
  error (P t D) (n : ℕ) :
    C.R.rankA.scalar (hit P t D - f.slot w P t D (k*(n+1))) ≤ Real.exp (-n)

lemma reel_exists (f : Fair C s) (w : Walk) (hu : f.Uphill w) :
    Nonempty (Reel f w) := by
  obtain ⟨k,hk,h⟩ := f.speed w hu
  let I := Pool C × Tint × Set ℕ
  let b : Budget I := .basic 0
  let x (i : I × ℕ) := f.slot w i.1.1 i.1.2.1 i.1.2.2 (k*(i.2+1))
  have ht : C.R.plot.Tame b.bump x := by
    apply f.tame_slot w _ _ _ _ b.le_bump
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (Bound.Poly.const ..).mul (b.bump_bound.poly.add (.const ..))
  obtain ⟨y,hy,l⟩ := C.R.W.complete_plotA C.R.W_dim ht fun i n => by
    refine (h i.1 i.2.1 i.2.2 n _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans ?_
    simp [b,Budget.basic]
  have lim (i) : Lim C.R.rankA (fun n => x (i,n)) (y i) := l i
  refine ⟨k,hk,fun P t D => y (P,t,D), hy, fun P t D => lim (P,t,D),?_⟩
  intro P t D n
  exact ((lim (P,t,D)).sub (.const _)).le
    ((eventually_ge_atTop n).mono fun m hm =>
      h P t D n _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm)))

namespace Reel
variable {f : Fair C s} {w : Walk} (r : Reel f w) (P : Pool C)

lemma support (t D) : r.hit P t D ∈ pal C P.supp :=
  C.R.palette_closed _ (fun n => f.slot w P t D (r.k*(n+1))) (fun _ => f.slot_mem ..)
    (r.lim P t D)

abbrev q (n : ℕ) := r.hit P (some (w.hue n)) {n}

lemma out (n) : r.q P n ∈ pal C (P.supp \ area (P,n)) :=
  C.R.palette_closed _ (fun i => f.slot w P (some (w.hue n)) {n} (r.k*(i+1)))
    (fun _ => f.slot_out ..) (r.lim P _ _)

lemma success (n) : r.hit P none {n} = r.q P n * (f.c P n).b := by
  apply (r.lim P none _).eq ((r.lim P _ _).mul (.const _))
  exact (eventually_ge_atTop n).mono fun m hm =>
    f.slot_source w P (lt_of_lt_of_le (Nat.lt_succ_of_le hm) (Nat.le_mul_of_pos_left _ r.pos))

def cut (t : Tint) : Cut C.R.A where
  e n := r.hit P t {n}
  idem n :=
    ((r.lim P t _).mul (r.lim P t _)).eq (r.lim P t _)
      (.of_forall fun _ => (f.slot_mul w P t _ n n).trans (ite_eq_left rfl))
  orth {i j} ne :=
    ((r.lim P t _).mul (r.lim P t _)).eq (.const _)
      (.of_forall fun _ => (f.slot_mul w P t _ i j).trans (ite_eq_right ne))

lemma tail (t : Tint) (n : ℕ) : (r.cut P t).tail n = r.hit P t (Set.Ici n) := by
  induction n with
  | zero =>
    simp only [Cut.tail, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact ((r.lim P t _).eq (.const _) (.of_forall fun _ => f.initial ..)).symm
  | succ n ih =>
    rw [Cut.tail,Finset.sum_range_succ,← sub_sub]
    change (r.cut P t).tail n - r.hit P t {n} = _
    rw [ih]
    exact ((r.lim P t _).eq ((r.lim P t _).sub (r.lim P t _))
      (.of_forall fun _ => f.drop_step ..)).symm

def sieve : Sieve f where
  q := r.q
  cut := r.cut
  out := r.out
  e P t n := r.support P t {n}
  success := r.success
  tight := {
    tame := fun p N => r.tame.reindex (fun j => ((p j).1,(p j).2,{N j}))
      (Budget.Le.of_same_scale (.const ..) rfl)
    decay := by
      refine ⟨2*r.k+1, Nat.succ_pos _, ?_⟩
      rintro ⟨P,t⟩ n
      change C.R.rankA.scalar ((r.cut P t).tail _) ≤ _
      by_cases h : n = 0
      · simpa [h] using C.R.rankA.scalar_le_one ((r.cut P t).tail ((2*r.k+1)*n))
      rw [r.tail]
      have lt : r.k*(n+1) < (2*r.k+1)*n := by
        have := Nat.mul_le_mul_left r.k (by omega : 1 ≤ n)
        linarith [Nat.pos_of_ne_zero h]
      have a := r.error P t (Set.Ici ((2*r.k+1)*n)) n
      rwa [f.empty_slot w P t (Nat.mul_pos r.pos (Nat.succ_pos _)) lt, sub_zero] at a
  }

end Reel
end BSD.P4.Pack.Fair

namespace BSD.P4.Pack.WalkKit

private def byEdges (C : Context) (s : Bead.Spec) : Pool.FullKit C s :=
  let f := Fair.chosen C s
  let w := f.normWalk
  let r := (f.reel_exists w f.uphill_normWalk).some
  r.sieve.full w.hue (fun _ _ => rfl)

variable (C : Context) (s : Bead.Spec)

private structure Payload where
  kit : Pool.FullKit C s
  recipe : kit = byEdges C s

-- Avoid delta reduction into the construction, while retaining its formula.
private opaque payload : Payload C s := ⟨_,rfl⟩

public def chosen : Pool.FullKit C s := (payload C s).kit

end BSD.P4.Pack.WalkKit

end OAI.NumberTheory.BirchSwinnertonDyer
