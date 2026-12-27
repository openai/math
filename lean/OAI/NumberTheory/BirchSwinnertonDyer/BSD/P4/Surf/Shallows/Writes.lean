module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Wave

/-!
# Cleared computations on a tile

Use the transport rule, or more generally a presentation (`Writes`)
of an operator on a tile, i.e. a roof scalar with metadata of fee
and clearing exponent. These presentations compose; the metadata add.
Equations can purely be checked on the presenting scalars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Surf.Shallows
open Patch Space _root_.MeasureTheory MeasureTheory

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {n : ℕ} {Y : Space C T}
variable {edge : Cut Seam → Cut T} {phys : NNReal →+o Cut T} {E : Cut Seam}
variable (S : Shallows p n Y edge phys E)

variable {s : Set (PhasePair p)}
variable (m : MeasurableSet s)
variable {P Q : Cut T} {r t : ℚ≥0} {u v : Map Y Y}

abbrev lid (s : Set (PhasePair p)) : EdgeProfile p := E.val.roof S.compact s

/-- Scalar presentation of an operator on an event, with fee and clearance. -/
def Writes (m : MeasurableSet s) (P : Cut T) (r : ℚ≥0) (a : (S.lid s).R)
    (u : Map Y Y) : Prop :=
  S.xPow r * (S.ops.proj s * u) = Y.shift P * S.act m a

abbrev Says (m : MeasurableSet s) := S.Writes m 0 0

lemma xPow_zero : S.xPow 0 = 1 := by
  rw [xPow,AInf.zPow_zero,map_one,map_one]

lemma says_iff (a) : S.Says m a u ↔ S.ops.proj s * u = S.act m a := by
  rw [Says,Writes,xPow_zero,shift_zero,one_mul,one_mul]

lemma says_act (a) : S.Says m a (S.act m a) :=
  (says_iff ..).mpr (S.proj_mul_act ..)

lemma says_x {a : PhInt p n} {b : AInf p}
    (h : ∀ z ∈ s, a z.1 = WInt.map p n b) :
    S.Says m ((S.lid s).x b) (S.x.act a) :=
  (says_iff ..).mpr (S.act_x_eq m h).symm

lemma says_y {a : PhInt p n} {b : AInf p}
    (h : ∀ z ∈ s, a z.2 = WInt.map p n b) :
    S.Says m ((S.lid s).y b) (S.y.act a) :=
  (says_iff ..).mpr (S.act_y_eq m h).symm

lemma writes_shift (P : Cut T) (r : ℚ≥0) :
    S.Writes m P r ((S.lid s).x (AInf.zPow p r)) (Y.shift P) := by
  unfold Writes
  rw [S.act_xPow,(Y.shift_commute P _).left_comm,(Y.shift_commute ..).eq]

lemma writes_one (r : ℚ≥0) : S.Writes m 0 r ((S.lid s).x (AInf.zPow p r)) 1 := by
  simpa using S.writes_shift m 0 r

variable {S m} {a b : (S.lid s).R}

namespace Writes

lemma compare (hu : S.Writes m P r a u) (hv : S.Writes m P r b v) (e : a = b) :
    S.ops.proj s * u = S.ops.proj s * v := by
  unfold Writes at hu hv
  exact S.xPow_cancel r (by rw [hu,hv,e])

lemma add (hu : S.Writes m P r a u) (hv : S.Writes m P r b v) :
    S.Writes m P r (a+b) (u+v) := by
  unfold Writes at *
  rw [mul_add,mul_add,hu,hv,map_add,mul_add]

lemma sub (hu : S.Writes m P r a u) (hv : S.Writes m P r b v) :
    S.Writes m P r (a-b) (u-v) := by
  unfold Writes at *
  rw [mul_sub,mul_sub,hu,hv,map_sub,mul_sub]

lemma zero : S.Writes m P r 0 0 := by simp [Writes]

lemma sum {ι : Type*} {I : Finset ι} {a : ι → (S.lid s).R} {u : ι → Map Y Y}
    (h : ∀ i, S.Writes m P r (a i) (u i)) :
    S.Writes m P r (∑ i ∈ I, a i) (∑ i ∈ I, u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i I hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

lemma nsmul (hu : S.Writes m P r a u) (d : ℕ) : S.Writes m P r (d • a) (d • u) := by
  induction d with
  | zero => simpa using zero
  | succ d ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hu

lemma mul (hu : S.Writes m P r a u) (hv : S.Writes m Q t b v) :
    S.Writes m (P+Q) (r+t) (a*b) (u*v) := by
  unfold Writes at *
  rw [add_comm r,xPow_add,mul_assoc,← mul_assoc (S.ops.proj s),
    ← mul_assoc (S.xPow r),hu,mul_assoc (Y.shift P),
    ← (Y.shift_commute ..).left_comm, (S.xPow_commute_act ..).left_comm]
  conv_lhs =>
    rw [← S.act_mul_proj m a, mul_assoc,(S.proj_commute_xPow ..).left_comm, hv]
  rw [← (Y.shift_commute ..).left_comm,shift_add,map_mul,mul_assoc]

lemma left (hu : S.Writes m P r a u) (hv : S.Says m b v) :
    S.Writes m P r (b*a) (v*u) := by
  simpa using mul hv hu

lemma right (hu : S.Writes m P r a u) (hv : S.Says m b v) :
    S.Writes m P r (a*b) (u*v) := by
  simpa using mul hu hv

lemma raise (hu : S.Writes m P r a u) (t) :
    S.Writes m P (t+r) ((S.lid s).x (AInf.zPow p t) * a) u := by
  simpa using mul (S.writes_one m t) hu

lemma cross (hu : S.Writes m P r a u) (hv : S.Writes m P t b v)
    (e : (S.lid s).x (AInf.zPow p t) * a = (S.lid s).x (AInf.zPow p r) * b) :
    S.ops.proj s * u = S.ops.proj s * v := by
  have h := hv.raise r
  rw [add_comm r] at h
  exact (hu.raise t).compare h e

end Writes

variable {j : Job p ι} {F : ℝ}

lemma Ready.writes (h : S.Ready j P) (m : MeasurableSet s)
    (g : Table j S.compact s F) (i k) :
    S.Writes m P g.r (g.mat i k) (S.M j P i k) :=
  h.rule m g i k

lemma Ready.writes_drift (h : S.Ready j P) (m : MeasurableSet s)
    (g : Table j S.compact s F)
    {ux uy : ι → PhInt p n} {vx vy : ι → AInf p}
    (x : ∀ i z, z ∈ s → ux i z.1 = WInt.map p n (vx i))
    (y : ∀ i z, z ∈ s → uy i z.2 = WInt.map p n (vy i)) (i : ι) :
    S.Writes m P g.r (g.drift vx vy i) (S.drift j P ux uy i) := by
  refine Writes.sub (Writes.sum (fun k => (h.writes m g i k).right ?_))
    ((S.writes_shift m P g.r).right ?_)
  · cases j.o
    · exact S.says_y m (y k)
    · exact S.says_x m (x k)
  · cases j.o
    · exact S.says_x m (x i)
    · exact S.says_y m (y i)

end Surf.Shallows
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
