module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Slide
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Weight

/-! Weights and pair calculus on a skeleton. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop Moves

variable {κ : Type*} [Deck κ]

lemma Face.diag_self (e : Face) (r : ℝ) : e.diag r r = r • HMat.diagId e.supp := by
  have s : e.supp = {e.a} ∪ {e.b} := by simp [supp]
  rw [s,HMat.diagId_union (by simp [e.ne]), smul_add]
  rfl

namespace Skeleton

variable {P : Page κ} (h : Skeleton P)
include h

lemma weight_head {e : Tile κ} {l} (p : Pattern (e::l)) :
    (P (e::l)).Weight e.supp 2 := by
  have shell := h.shell p
  rw [foot_cons,Finset.union_comm] at shell
  apply (h.sunny p).weight_diag (k:=1) shell (HMat.on_zero _) (pattern_cons.mp p).1.symm
  intro u _
  refine ⟨2 * P l (u • HMat.diagId (foot l)), fun v _ => le_of_eq ?_⟩
  rw [zero_add, add_comm]
  have s := h.split (l:=[e]) (m:=l) p (U := v • HMat.diagId e.supp)
    (by simpa using (HMat.on_diagId e.supp).rat_smul v)
    ((HMat.on_diagId (foot l)).rat_smul u)
  rw [← List.singleton_append, s, ← Rat.cast_smul_eq_qsmul ℝ v, ← Face.diag_self,
      h.diag, pow_one]
  ring

lemma weight {l} (p : Pattern l) {e} (he : e ∈ l) :
    (P l).Weight e.supp 2 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem he
  rw [h.perm p List.perm_middle]
  exact h.weight_head (p.perm List.perm_middle)

lemma weight_many {l} (p : Pattern l) {m} (q : Pattern m) (sub : m ⊆ l) :
    (P l).Weight (foot m) (2*m.length) := by
  induction m with
  | nil => exact (h.shell p).pins.weight_disjoint (by simp)
  | cons e m ih =>
    obtain ⟨dj,q⟩ := pattern_cons.mp q
    obtain ⟨he,s⟩ := List.cons_subset.mp sub
    rw [foot_cons,List.length_cons,mul_add,mul_one,add_comm]
    exact (h.weight p he).union (ih q s) dj

lemma homog {l} (p : Pattern l) :
    (P l).Homog l.length :=
  (h.weight_many p p (List.Subset.refl _)).homog (h.shell p).pins

abbrev clear (x y : Mark κ) := Disjoint x.edge.supp y.edge.supp

omit h in
lemma on_pair {x y : Mark κ} (d : clear x y) : Pattern [x.edge,y.edge] := by simp [d]

variable {x y : Mark κ}

lemma mixed_pure (d : clear x y) :
    ((((ux x.inRow + ux y.inRow)*(ux x.outRow + ux y.outRow)) •
      P [x.edge,y.edge]) 0) = 2 := by
  have p := on_pair d
  have same (z : Mark κ) (hz : z.edge ∈ [x.edge,y.edge]) :
      ((ux z.inRow * ux z.outRow) • P [x.edge,y.edge]) 0 = 0 :=
    (h.weight p hz).op_at_zero
      (.mul (.ux_in (z.pin.cols z.edge.face)) (.ux_in (z.pout.cols z.edge.face))) (by decide)
  have cross (i j : Pick) :
      ((ux (i.row x.edge.face) * ux (j.row y.edge.face)) •
        P [x.edge,y.edge]) 0 = 1 := by
    have t := h.split_eval (x:=[x.edge]) (y:=[y.edge]) p
      (ux_on (by simpa using i.cols x.edge.face)) (ux_on (by simpa using j.cols y.edge.face))
    rw [h.ux_pick,h.ux_pick,one_mul] at t
    exact t
  simp only [add_mul,mul_add,add_smul,Poly.add_apply]
  rw [same x (by simp),same y (by simp),mul_comm (ux y.inRow)]
  simp only [Move.inRow,Move.outRow,cross]
  norm_num

lemma mixed_bra (d : clear x y) :
    (((bra x.inRow y.inRow * bra x.outRow y.outRow) • P [x.edge,y.edge]) 0) =
      -trace P [rv y.blue, x.blue] := by
  change _ = -trace P ([rv y.blue] ++ [x.blue])
  rw [h.trace_cyc [rv y.blue] [x.blue], ← Move.blue_rv]
  change _ = -trace P [x.blue,(rv y).blue]
  rw [h.trace_two x (rv y) d, neg_neg, mul_comm, bra_comm x.outRow]
  rfl

omit h in
private lemma mixed_op (i j k l : QRow ℕ) :
    ux (i+j) * ux (k+l) + ux (j-i) * ux (l-k) =
      2 * ((ux i + ux j)*(ux k + ux l) + bra i j * bra k l) := by
  rw [ux_add,ux_add,ux_sub,ux_sub,bra_comm j i,bra_comm l k]
  ring

def mixed (f : Poly (HMat ℕ)) (i j : QRow ℕ) : ℝ :=
  ((ux i * ux j) • f) 0

lemma mixed_sum (d : clear x y) :
    mixed (P [x.edge,y.edge]) (x.inRow+y.inRow) (x.outRow+y.outRow) +
    mixed (P [x.edge,y.edge]) (y.inRow-x.inRow) (y.outRow-x.outRow) =
      2 * (2 - trace P [rv y.blue, x.blue]) := by
  rw [mixed,mixed,← Poly.add_apply,← add_smul,mixed_op,
      two_mul,two_mul,add_smul,Poly.add_apply,add_smul,Poly.add_apply,
      h.mixed_pure d,h.mixed_bra d,sub_eq_add_neg]

lemma mixed_nonneg {l} (p : Pattern l) (i j) : 0 ≤ mixed (P l) i j := by
  rw [mixed,mul_smul]
  have s := h.shell p
  exact (((h.sunny p).ux s j).ux (s.op _) i) le_rfl

omit h in
lemma mixed_const {f : Poly (HMat ℕ)} (g : f.Homog 2) (i j) (W : HMat ℕ) :
    (ux i • ux j • f) W = mixed f i j := by
  rw [mixed,mul_smul]
  exact ((g.d _).d _).const W

omit h in
lemma mixed_box {s} {f : Poly (HMat ℕ)} (g : f.Homog 2) (hs : f.Shell s)
    {i j : QRow ℕ} {c c'} (hi : i.TintRay c) (hj : j.TintRay c')
    (r t : ℝ) :
    f (r • i.sq + t • j.sq) = r*t*mixed f i j := by
  rw [← zero_add (r • _),hs.eval_add_smul_sq hj,hs.eval_add_smul_sq hi,
      (hs.op _).eval_add_smul_sq hi, mixed_const g, g.at_zero (by decide)]
  have z (k) : (ux k • f) 0 = 0 := (g.d _).at_zero (by decide)
  rw [z,z]; ring

omit h in
lemma mixed_diff {s} {f : Poly (HMat ℕ)} (g : f.Homog 2) (hs : f.Shell s)
    {i j : QRow ℕ} {c c'} (hi : i.TintRay c) (hj : j.TintRay c')
    (W : HMat ℕ) :
    f (W + (i.sq + j.sq)) + f W - f (W+i.sq) - f (W+j.sq) = mixed f i j := by
  rw [← add_assoc, hs.eval_add_sq hj, (hs.op _).eval_add_sq hi,
      mixed_const g, hs.eval_add_sq hj W]
  ring

omit h in
lemma in_tint (x : Mark κ) : x.inRow.TintRay (src x) := lower_ray (.one x)

omit h in
lemma out_tint (x : Mark κ) : x.outRow.TintRay (tgt x) := upper_ray (.one x)

/-- Spike vanishing needed for boundary extension. -/
lemma spike (d : clear x y) (s : src x = src y) (t : tgt x = tgt y)
    (e : trace P [rv y.blue, x.blue] = 2) (r u : ℝ) :
    P [x.edge,y.edge]
      (r • (y.inRow - x.inRow).sq + u • (y.outRow - x.outRow).sq) = 0 := by
  have p := on_pair d
  have z := h.mixed_sum d
  rw [e,sub_self,mul_zero] at z
  rw [mixed_box (h.homog p) (h.shell p)
        ((in_tint y).sub (s ▸ in_tint x)) ((out_tint y).sub (t ▸ out_tint x)),
      ((add_eq_zero_iff_of_nonneg (h.mixed_nonneg p _ _) (h.mixed_nonneg p _ _)).mp z).2,
      mul_zero]

lemma pair_bound_mark (d : clear x y) :
    trace P [rv y.blue, x.blue] ≤ 2 := by
  have p := on_pair d
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [← h.mixed_sum d]
  exact add_nonneg (h.mixed_nonneg p _ _) (h.mixed_nonneg p _ _)

lemma pair_bound (u v : Move κ) : trace P [rv v, u] ≤ 2 := by
  rcases u with ⟨k,i,j⟩
  rcases v with ⟨l,o,p⟩
  obtain ⟨y,rfl,_⟩ := Tile.fresh l ∅
  obtain ⟨x,rfl,d⟩ := Tile.fresh k y.supp
  exact h.pair_bound_mark (x:=⟨x,i,j⟩) (y:=⟨y,o,p⟩) d

lemma norm_bound {S : Token (Move κ)} (live : S.Live (trace P))
    (u : Move κ) : ‖S.val (trace P) u‖ ≤ 1 := by
  nlinarith [live.val_norm_sq u,h.pair_bound u u]

end Skeleton
end OAI.NumberTheory.BSD.RADCOM.Ori
