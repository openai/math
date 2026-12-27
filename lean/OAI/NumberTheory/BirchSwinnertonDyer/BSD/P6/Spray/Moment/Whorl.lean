module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Det
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer

/-!
# Evaluating the transferred class

Pure topology. Evaluate the transfer of a product on a flag cycle. This
is the Betti part of the geometric moment calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open BSD.Plate BSD.Plate.Sing
open scoped unitInterval

variable {X V G R : Type}
variable [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace G] [CommRing R]
variable {p : V → X} {u : V → G} {t : ℕ}

abbrev cups (β : Fin t → Betti V R) :=
  (List.ofFn β).foldr (fun a b => bCup V R a b) (bOne V R)

/-- The transferred product. The sign is for the arithmetic Kummer convention. -/
abbrev castCup (hp : IsFiniteCover p) (hu : Continuous u)
    (ω : Betti G ℤ) (β : Fin t → Betti V R) : Betti X R :=
  hp.bTransfer R (bCup V R
    (- (bCoeff V (Int.castRingHom R).toAddMonoidHom (bPull hu ℤ ω))) (cups β))

/-- A lift of the cube, with horizontal unit function
extended to all real arguments. -/
structure Whorl (u : V → G) (t : ℕ) where
  lift : Box (t+1) → V
  cont : Continuous lift
  strand : ℝ → G
  strand_cont : Continuous strand
  pull (v) : u (lift v) = strand (v 0)
  roll : Rolled (lift ∘ Box.ins 0 1)

namespace Whorl
variable (r : Whorl u t)

def strandEdge : Ch G := edge (r.strand_cont.comp continuous_subtype_val)

abbrev arm (j : Fin t) : (Ch V).H :=
  r.roll.edge (r.cont.comp (Blends.ins 0 1).continuous) j

def Marked (β : Fin t → Betti V R) (d : ℕ) : Prop :=
  ∀ i j, bEval V R (β i) (r.arm j) = if i = j then d else 0

/-- After N steps strand closed with winding q. -/
def Spins (ω : Betti G ℤ) (N : ℕ) (q : ℚ) : Prop :=
  ∃ h : (Ch G).Cycle (edge (span_cont r.strand_cont 0 N)),
    (bEval G ℤ ω ((Ch G).cl _ h) : ℚ) = q

private lemma edge_zero (hu : Continuous u) :
    push hu (edge (r.cont.comp (Box.continuous_single 0))) = r.strandEdge := by
  rw [push_edge, strandEdge]
  exact edge_congr _ _ (by simp [r.pull])

private lemma edge_succ (hu : Continuous u) (j : Fin t) :
    push hu (edge (r.cont.comp (Box.continuous_single j.succ))) = 0 := by
  rw [push_edge, ← edge_const (r.strand 0)]
  exact edge_congr _ _ (by simp [r.pull])

private lemma face_eval {β : Fin t → Betti V R}
    (hβ : ∀ i, (Betti V R).Deg 1 (β i)) {d : ℕ} (h : r.Marked β d)
    (b : Raw V R) (cb : (Raw V R).Cycle b)
    (hb : bQ V R ((Raw V R).cl b cb) = cups β) :
    b (cube (r.cont.comp (Blends.ins 0 1).continuous)) = (d:R)^t := by
  have diag : (Matrix.of fun i j => bEval V R (β i) (r.arm j)) =
      Matrix.diagonal (fun _ => (d:R)) := by
    ext i j; simp [h i j, Matrix.diagonal_apply]
  rw [← bEval_bQ_cl b cb _ (r.roll.cycle _), hb, cups,
    r.roll.bEval (r.cont.comp (Blends.ins 0 1).continuous) hβ, diag, Matrix.det_diagonal]
  simp

private lemma eval (hu : Continuous u) {β : Fin t → Betti V R}
    (hβ : ∀ i, (Betti V R).Deg 1 (β i)) {d : ℕ} (h : r.Marked β d)
    (a : Raw G ℤ) (ha : (Raw G ℤ).Deg 1 a)
    (b : Raw V R) (cb : (Raw V R).Cycle b)
    (hb : bQ V R ((Raw V R).cl b cb) = cups β) :
    (space V).rCupWith .mul
        ((space V).rCoeff (Int.castRingHom R).toAddMonoidHom
          (Shape.rPull (space_map hu) ℤ a))
        b (cube r.cont) =
      ↑(a r.strandEdge) * (d:R)^t := by
  rw [rCup_cube _ _ _ ((DG.Hom.deg₀ _) ((DG.Hom.deg₀ _) ha))]
  change (∑ i : Fin (t+1), tw i.val
      (↑(a (push hu (edge (r.cont.comp (Box.continuous_single i))))) *
        b (cube (r.cont.comp (Blends.ins i 1).continuous)))) = _
  rw [Fin.sum_univ_succ, r.face_eval hβ h b cb hb]
  simp only [r.edge_zero, r.edge_succ, map_zero, Int.cast_zero, zero_mul, tw_zero]
  simp

end Whorl

lemma transfer_bQ (hp : IsFiniteCover p)
    {M : Type} [AddCommGroup M] (a : (Raw V M).H) :
    hp.bTransfer M (bQ V M a) =
      bQ X M ((hp.rTransfer M).H a) := by
  obtain ⟨_,_,rfl⟩ := (Raw V M).exists_cl a
  simp only [DG.Hom.H_cl, hp.transfer_q]

private lemma castCup_aux (hp : IsFiniteCover p) (hu : Continuous u)
    {c : Box (t+1) → X} (hc : Continuous c) (cc : (Ch X).Cycle (cube hc))
    {β : Fin t → Betti V R} (hβ : ∀ i, (Betti V R).Deg 1 (β i))
    {ι : Type} [Fintype ι] (r : ι → Whorl u t)
    (hl : ∀ i v, p ((r i).lift v) = c v)
    (hb : Set.BijOn (fun i => (r i).lift 0) Set.univ (p ⁻¹' {c 0}))
    (d : ι → ℕ) (hd : ∀ i, (r i).Marked β (d i))
    (a : Raw G ℤ) (ca : (Raw G ℤ).Cycle a) (ha : (Raw G ℤ).Deg 1 a) :
    bEval X R (castCup hp hu (bQ G ℤ ((Raw G ℤ).cl a ca)) β) ((Ch X).cl _ cc) =
      -∑ i, ↑(a (r i).strandEdge) * (d i:R)^t := by
  obtain ⟨b,cb,h⟩ := exists_bQ_cl (cups β)
  rw [castCup, ← h, map_neg]
  rw [AddMonoidHom.neg_apply,map_neg,map_neg,DG.dualOver.neg_apply,neg_inj,
    bPull_bQ, bCoeff_bQ]
  change bEval X R (hp.bTransfer R (bCupWith V .mul _ _)) _ = _
  rw [bCupWith_bQ, DG.Hom.H_cl, DG.Hom.H_cl, DG.Pair.H_cl,
      transfer_bQ, DG.Hom.H_cl, bEval_bQ_cl, hp.rTransfer_cube hc (fun i => (r i).cont) hl hb]
  exact Finset.sum_congr rfl fun i _ => (r i).eval hu hβ (hd i) a ha b cb h

variable {W Y : Type} [Fintype W] [Fintype Y]

private lemma branch_sum (r : Y → Whorl u t) {N : ℕ} (hN : 0 < N)
    (hc : Fintype.card Y = N) (a : Raw G ℤ) (ca : (Raw G ℤ).Cycle a)
    (q : ℚ) (h : ∀ i, (r i).Spins (bQ G ℤ ((Raw G ℤ).cl a ca)) N q)
    (hs : ∃ τ : Equiv.Perm Y, ∀ i s, (r i).strand (s + 1) = (r (τ i)).strand s) :
    ((∑ i, a (r i).strandEdge : ℤ) : ℚ) = q := by
  apply mul_left_cancel₀ (show (N:ℚ) ≠ 0 by positivity)
  obtain ⟨τ,hτ⟩ := hs
  have e := congrArg (fun x : ℤ => (x:ℚ)) (rEval_span_sum
    (fun i => (r i).strand_cont) τ hτ ca N)
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at e
  unfold Whorl.strandEdge
  rw [← e, Int.cast_sum]
  trans ∑ _ : Y, q
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨_,h⟩ := h i
    rwa [bEval_bQ_cl] at h
  · simp [hc]

/-- The transfer evaluation. Winding of each full loop is known
as a rational number `q`. We exhibit an integer reducing to the
evaluation (in a possibly torsion ring), and express *it* by the
winding numbers — the cancellation of `N` is in characteristic zero. -/
theorem castCup_eval (hp : IsFiniteCover p) (hu : Continuous u)
    {c : Box (t+1) → X} (hc : Continuous c) (cc : (Ch X).Cycle (cube hc))
    {ω : Betti G ℤ} (hω : (Betti G ℤ).Deg 1 ω)
    {β : Fin t → Betti V R} (hβ : ∀ i, (Betti V R).Deg 1 (β i))
    {N : ℕ} (hN : 0 < N) (hY : Fintype.card Y = N)
    (d : W → ℕ) (q : W → ℚ)
    (r : W × Y → Whorl u t)
    (lift : ∀ i v, p ((r i).lift v) = c v)
    (bij : Set.BijOn (fun i => (r i).lift 0) Set.univ (p ⁻¹' {c 0}))
    (mark : ∀ i, (r i).Marked β (d i.1))
    (shift : ∀ w, ∃ τ : Equiv.Perm Y, ∀ y s,
      (r (w,y)).strand (s + 1) = (r (w,τ y)).strand s)
    (wind : ∀ i, (r i).Spins ω N (q i.1)) :
    ∃ k : ℤ,
      bEval X R (castCup hp hu ω β) ((Ch X).cl _ cc) = ↑k ∧
      (k:ℚ) = -∑ w : W, (d w:ℚ)^t * q w := by
  obtain ⟨a,ca,ha,rfl⟩ := exists_bQ_cl_deg hω
  rw [castCup_aux hp hu hc cc hβ r lift bij (fun i => d i.1) mark a ca ha]
  refine ⟨-∑ i, a (r i).strandEdge * (d i.1:ℤ)^t, by push_cast; rfl, ?_⟩
  rw [Int.cast_neg, neg_inj, Fintype.sum_prod_type, Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only
  rw [← Finset.sum_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      branch_sum (fun y => r (w,y)) hN hY a ca (q w) (fun y => wind (w,y)) (shift w),
      mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment
