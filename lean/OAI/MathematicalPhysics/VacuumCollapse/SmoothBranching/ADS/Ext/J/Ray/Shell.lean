module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Cutting an energy shell after a mixed transformation

`S` is a type-II generating function (total, not a perturbation), `R` an ambient
Hamiltonian on the destination side. We solve four equations for `P`: the three old
spatial momentum equations and `R=0`. The resulting energy shell maps to `R=0`,
with characteristic and deformation identities.

The point of this version is robustness: at re-use of a station island, we may only
want to test nondegeneracy of that four-equation system, not of the mixed function
itself. We do not assume either leg alone is invertible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Shell

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Filter OpticK

variable [Zoom]

abbrev V := Fin 4 → K
abbrev N := Fin 3 → K
abbrev Z := Phase 4
abbrev Pt := Plate.Pt K

def spat (p : V) : N := fun i => p i.succ

section
variable (S R : Z → K)

/-- Destination from a mixed pair. `dx S` gives old momentum from that pair. -/
def dst (m : Z) : Z := (dp S m, m.2)

/-- Solve for `P` by setting this equal to `(0,n)`. -/
def test (q P : V) : K × N := (R (dst S (q,P)), spat (dx S (q,P)))

variable (P : Pt → V)

def graph (z : Pt) : K := -dx S (z.1, P z) 0

def map (z : Pt) : Z := dst S (z.1, P z)

end

/-- A germ of a regular solution. -/
structure Regular (S R : Z → K) (P : Pt → V) (z : Pt) : Prop where
  holS : HolAt S (z.1, P z)
  holR : HolAt R (map S P z)
  holP : HolAt P z
  solves : ∀ᶠ y in nhdsZ z, test S R y.1 (P y) = (0, y.2)
  simple : Function.Bijective (difZ (test S R z.1) (P z))

def normal (S R : Z → K) (m : Z) : V :=
  Function.invFun (difZ (test S R m.1) m.2) (1,0)

/-- The scale factor since characteristic normalization can change. -/
def ratio (S R : Z → K) (m : Z) : K :=
  difZ (dx S) m (0, normal S R m) 0

variable [ArcTheory] {S R : Z → K} {m : Z}

theorem holAt_dx (h : HolAt S m) : HolAt (dx S) m :=
  holAt_pi_iff.mpr fun _ => h.holAt_difZ_const _

theorem holAt_dp (h : HolAt S m) : HolAt (dp S) m :=
  holAt_pi_iff.mpr fun _ => h.holAt_difZ_const _

theorem holAt_dst (h : HolAt S m) : HolAt (dst S) m :=
  (holAt_dp h).pair HolAt.id.snd

theorem difZ_eq_dot (h : HolAt S m) (u : Z) :
    difZ S m u = dx S m ⬝ᵥ u.1 + dp S m ⬝ᵥ u.2 :=
  map_eq_dot h.difZLinear u

theorem hess (h : HolAt S m) (u v : Z) :
    difZ (fun y => difZ S y u) m v =
      difZ (dx S) m u ⬝ᵥ v.1 + difZ (dp S) m u ⬝ᵥ v.2 := by
  rw [difZ_eq_dot (h.holAt_difZ_const u)]
  congr 2
  · funext i
    rw [← (holAt_dx h).difZ_apply]
    exact h.difZ_comm _ _
  · funext i
    rw [← (holAt_dp h).difZ_apply]
    exact h.difZ_comm _ _

theorem difZ_dst (h : HolAt S m) (v : Z) :
    difZ (dst S) m v = (difZ (dp S) m v, v.2) :=
  (((holAt_dp h).hasDifZ v).pair (HasDifZ.id (x:=m) (v:=v)).snd).difZ

def trial (S R : Z → K) (m : Z) := test S R m.1 m.2

theorem holAt_trial (h : HolAt S m) (r : HolAt R (dst S m)) :
    HolAt (trial S R) m :=
  (r.comp (holAt_dst h)).pair (holAt_pi_iff.mpr fun _ => (holAt_dx h).apply _)

theorem difZ_trial (h : HolAt S m) (r : HolAt R (dst S m)) (v : Z) :
    difZ (trial S R) m v =
      (difZ R (dst S m) (difZ (dst S) m v), spat (difZ (dx S) m v)) :=
  ((((holAt_dst h).hasDifZ v).comp r).pair
    (hasDifZ_pi_iff.mpr fun _ => ((holAt_dx h).hasDifZ v).apply _)).difZ

theorem holAt_test (h : HolAt S m) (r : HolAt R (dst S m)) :
    HolAt (test S R m.1) m.2 := by
  have ht := (holAt_trial h r).comp (x:=m.2) (f:=fun p => (m.1,p)) ((HolAt.const _).pair HolAt.id)
  exact ht

theorem difZ_test (h : HolAt S m) (r : HolAt R (dst S m)) (v : V) :
    difZ (test S R m.1) m.2 v = difZ (trial S R) m (0,v) := by
  have ht := ((HasDifZ.const m.1).pair (HasDifZ.id (x:=m.2) (v:=v))).comp (holAt_trial h r)
  exact ht.difZ

private theorem shell_dot {H : Pt → K} {z : Pt} (h : HolAt H z) (x p : V) :
    p 0 + difZ H z (x, spat p) = difZ H z (x,0) + p ⬝ᵥ (Plate.charVec H z).1 := by
  have e : ((x, spat p) : Pt) =
      (x,0) + ∑ i, (spat p i) • (0, Pi.single i 1) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [dotProduct, Fin.sum_univ_succ, e, h.difZ_dir_add, h.difZ_dir_sum]
  simp only [Plate.charVec, Fin.cons_zero, Fin.cons_succ, h.difZ_dir_smul,
    smul_eq_mul, spat, Plate.dp, mul_one]
  exact add_left_comm ..

namespace Regular

variable {P : Pt → V} {z : Pt} (h : Regular S R P z)
include h

theorem hol_dst : HolAt (dst S) (z.1,P z) := holAt_dst h.holS

theorem hol_graph : HolAt (graph S P) z := by
  have hd := HolAt.comp (f:=fun y : Pt => (y.1, P y)) (holAt_dx h.holS)
    (HolAt.id.fst.pair h.holP)
  exact (hd.apply 0).neg

theorem hol_map : HolAt (map S P) z :=
  HolAt.comp (f:=fun y : Pt => (y.1, P y)) (g:=dst S) h.hol_dst
    (HolAt.id.fst.pair h.holP)

theorem dtest (v : V) : difZ (test S R z.1) (P z) v =
    difZ (trial S R) (z.1,P z) (0,v) :=
  difZ_test (m:=(z.1,P z)) h.holS h.holR _

theorem dnormal :
    difZ (trial S R) (z.1,P z) (0, normal S R (z.1,P z)) = (1,0) := by
  rw [← h.dtest]
  exact Function.invFun_eq (h.simple.2 _)

theorem hol_trial : HolAt (trial S R) (z.1,P z) := holAt_trial h.holS h.holR

theorem tangent (v : Pt) :
    difZ (trial S R) (z.1,P z) (v.1, difZ P z v) = (0,v.2) := by
  have hp := (HasDifZ.id (x:=z) (v:=v)).fst.pair (h.holP.hasDifZ v)
  have hd := hp.comp (g:=trial S R) h.hol_trial
  have he := hd.congr (g:=fun y : Pt => (0,y.2)) h.solves
  have hi := (HasDifZ.const (0:K)).pair (HasDifZ.id (x:=z) (v:=v)).snd
  exact he.uniq hi

theorem dgraph (v : Pt) : difZ (graph S P) z v =
    -difZ (dx S) (z.1,P z) (v.1, difZ P z v) 0 := by
  have hp := (HasDifZ.id (x:=z) (v:=v)).fst.pair (h.holP.hasDifZ v)
  have hd := hp.comp (g:=dx S) (holAt_dx h.holS)
  exact (hd.apply 0).neg.difZ

theorem dmap (v : Pt) : difZ (map S P) z v =
    difZ (dst S) (z.1,P z) (v.1, difZ P z v) := by
  have hp := (HasDifZ.id (x:=z) (v:=v)).fst.pair (h.holP.hasDifZ v)
  have hd := hp.comp (g:=dst S) h.hol_dst
  exact hd.difZ

private theorem ext_trial {u v : Z} (h₁ : u.1 = v.1)
    (e : difZ (trial S R) (z.1,P z) u = difZ (trial S R) (z.1,P z) v) : u = v := by
  refine Prod.ext h₁ (h.simple.1 ?_)
  rw [h.dtest, h.dtest, ← sub_eq_zero, ← h.hol_trial.difZ_dir_sub]
  have e' : (((0,u.2) : Z) - (0,v.2)) = u - v :=
    Prod.ext (by simp [h₁]) rfl
  rwa [e', h.hol_trial.difZ_dir_sub, sub_eq_zero]

/-- Pullback identity for the differentials defining the shell. -/
theorem pull (v : Z) :
    difZ (dx S) (z.1,P z) v 0 +
      difZ (graph S P) z (v.1, spat (difZ (dx S) (z.1,P z) v)) =
    ratio S R (z.1,P z) * difZ R (map S P z) (difZ (dst S) (z.1,P z) v) := by
  let x : Pt := (v.1, spat (difZ (dx S) (z.1,P z) v))
  let a := difZ R (map S P z) (difZ (dst S) (z.1,P z) v)
  have ev : v = a • ((0, normal S R (z.1,P z)) : Z) + (x.1,difZ P z x) := by
    refine h.ext_trial (by simp [x]) ?_
    rw [h.hol_trial.difZ_dir_add, h.hol_trial.difZ_dir_smul,
      h.dnormal, h.tangent, difZ_trial h.holS h.holR]
    change (a,x.2) = _
    simp
  suffices difZ (dx S) (z.1,P z) v 0 + difZ (graph S P) z x =
      ratio S R (z.1,P z) * a from this
  have hd := holAt_dx h.holS
  rw [ev, hd.difZ_dir_add, hd.difZ_dir_smul, h.dgraph, Pi.add_apply, add_neg_cancel_right]
  exact mul_comm a _

private theorem dual (u : Z)
    (h₁ : u.1 = (Plate.charVec (graph S P) z).1)
    (h₂ : u.2 = ratio S R (z.1,P z) • -dx R (map S P z))
    (v : Z) :
    difZ (dx S) (z.1,P z) u ⬝ᵥ v.1 + difZ (dp S) (z.1,P z) u ⬝ᵥ v.2 =
    ratio S R (z.1,P z) * (dp R (map S P z) ⬝ᵥ v.2) -
      difZ (graph S P) z (v.1, 0) := by
  have e := h.pull v
  rw [shell_dot h.hol_graph, difZ_eq_dot h.holR, difZ_dst h.holS] at e
  rw [← hess h.holS, h.holS.difZ_comm, hess h.holS, h₁, h₂, dotProduct_smul, dotProduct_neg,
    smul_eq_mul, dotProduct_comm _ (dx R _)]
  dsimp only at e
  linear_combination e

omit h in
private theorem d_flow {x : Z} (r : HolAt R x) (k : K) : difZ R x (k • X R x) = 0 := by
  rw [r.difZ_dir_smul, difZ_eq_dot r, X]
  dsimp only
  rw [dotProduct_neg, dotProduct_comm, add_neg_cancel, smul_zero]

/-- The spatial characteristic lifts to a characteristic. -/
theorem char :
    difZ (map S P) z (Plate.charVec (graph S P) z) =
      ratio S R (z.1,P z) • X R (map S P z) := by
  let k := ratio S R (z.1,P z)
  let x := Plate.charVec (graph S P) z
  let u : Z := (x.1, k • -dx R (map S P z))
  have f := h.dual u rfl rfl
  have hs : spat (difZ (dx S) (z.1,P z) u) = x.2 := by
    funext i
    have e := f (Pi.single i.succ 1, 0)
    dsimp only at e
    rw [dotProduct_single, mul_one, dotProduct_zero, add_zero, dotProduct_zero, mul_zero,
      zero_sub] at e
    exact e
  have hd : difZ (dst S) (z.1,P z) u = k • X R (map S P z) := by
    rw [difZ_dst h.holS]
    refine Prod.ext ?_ rfl
    funext i
    have e := f (0, Pi.single i 1)
    dsimp only at e
    rw [dotProduct_zero, zero_add, dotProduct_single, mul_one, dotProduct_single, mul_one,
      show ((0,0) : Pt) = 0 from rfl, difZ_dir_zero, sub_zero] at e
    exact e
  have eu : (x.1, difZ P z x) = u := h.ext_trial rfl (by
    rw [h.tangent, difZ_trial h.holS h.holR, hs, hd]
    exact Prod.ext (d_flow h.holR _).symm rfl)
  change difZ _ _ x = _
  rw [h.dmap, eu]
  exact hd

theorem drift {Y : Z → K} (hy : HolAt Y (map S P z)) :
    Plate.drift (graph S P) (fun y => Y (map S P y)) z =
      ratio S R (z.1,P z) * br R Y (map S P z) := by
  rw [Plate.drift, hy.difZ_comp h.hol_map, h.char, hy.difZ_dir_smul]
  rfl

end Regular

/-- Deform `R` at fixed mixed function. -/
theorem deform {r : K → Z → K} {P : K → Pt → V} {t : K} {z : Pt}
    (h : Regular S (r t) (P t) z)
    (hr : HolAt (Function.uncurry r) (t,map S (P t) z))
    (hp : HolAt (fun s => P s z) t)
    (e : ∀ᶠ s in nhdsZ t, test S (r s) z.1 (P s z) = (0,z.2)) :
    difZ (fun s => graph S (P s) z) t 1 =
      ratio S (r t) (z.1,P t z) * difZ (fun s => r s (map S (P t) z)) t 1 := by
  let m : Z := (z.1, P t z)
  let v : Z := (0, difZ (fun s => P s z) t 1)
  let y := map S (P t) z
  let w := difZ (dst S) m v
  have hv : HasDifZ (fun s => (z.1,P s z)) t 1 v :=
    (HasDifZ.const _).pair (hp.hasDifZ 1)
  have hd := hv.comp (g:=dx S) (holAt_dx h.holS)
  have hsp : spat (difZ (dx S) m v) = 0 := by
    funext i
    have ha := (hd.apply i.succ).congr (g:=fun _ => z.2 i) (e.mono fun _ he =>
      congrFun (congrArg Prod.snd he) i)
    exact ha.uniq (.const _)
  let D := difZ (Function.uncurry r) (t,y)
  have ht : D (1,w) = 0 := by
    have hw := hv.comp (g:=dst S) h.hol_dst
    have ha := (HasDifZ.id.pair hw).comp (g:=Function.uncurry r) hr
    have hb := ha.congr (g:=fun _ => 0) (e.mono fun _ he => congrArg Prod.fst he)
    exact hb.uniq (.const _)
  have hx : difZ (r t) y w = D (0,w) := by
    have ha := (HasDifZ.const t).pair (HasDifZ.id (x:=y) (v:=w))
    exact (ha.comp (g:=Function.uncurry r) hr).difZ
  have hy : difZ (fun s => r s y) t 1 = D (1,0) := by
    have ha := (HasDifZ.id (x:=t) (v:=1)).pair (HasDifZ.const y)
    exact (ha.comp (g:=Function.uncurry r) hr).difZ
  have hz : D (1,0) + D (0,w) = 0 := by
    calc
      _ = D ((1,0)+(0,w)) := (hr.difZ_dir_add _ _).symm
      _ = 0 := by simpa using ht
  have e' := h.pull v
  change difZ (dx S) m v 0 + difZ _ _ (0, spat (difZ (dx S) m v)) =
    _ * difZ (r t) y w at e'
  rw [hsp, show ((0,0) : Pt) = 0 from rfl, difZ_dir_zero, add_zero, hx] at e'
  calc
    _ = -difZ (dx S) m v 0 := (hd.apply 0).neg.difZ
    _ = _ := by
      change _ = _ * difZ (fun s => r s y) t 1
      rw [e', hy, eq_neg_of_add_eq_zero_left hz, mul_neg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Shell
