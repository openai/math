module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cup evaluation on cubes

Combinatorics used for the vertical trace on Kuga–Sato fibers, and for
horizontal periods of the moment. We give a face formula on raw
cochains, and for periodic cubes pass to Betti cohomology to obtain the
determinant formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
open scoped unitInterval

variable {X : Type} {n : ℕ} {R : Type} [CommRing R]

namespace Shape

variable {S : Shape X}

namespace Cube

private def startDot (c : S.Cube n) : S.Cube 0 := c.pre (.const 0)

private def startEdge (c : S.Cube n) (i : Fin n) : S.Cube 1 :=
  c.pre (p := fun x => Pi.single i (x 0)) (by
    intro j
    by_cases h : j = i
    · subst j; simpa using (Blend.proj (0 : Fin 1))
    · simpa [Pi.single_eq_of_ne h] using (Blend.const (n:=1) 0))

private lemma startDot_prism (c : S.path.Cube n) :
    c.prism.startDot = c.startDot.map (.eval 0) := by
  ext x; simp [startDot]; rfl

private lemma startEdge_zero_prism (c : S.path.Cube n) :
    c.prism.startEdge 0 = c.startDot.prism := by
  ext x; simp [startDot, startEdge]
  apply congrArg (fun y => c y _)
  funext j
  simp [Box.tail, Fin.tail]

private lemma startEdge_succ_prism (c : S.path.Cube n) (i : Fin n) :
    c.prism.startEdge i.succ = (c.startEdge i).map (.eval 0) := by
  ext x; simp [startEdge]
  apply congrArg (fun y => c y _)
  funext j
  simp [Box.tail, Fin.tail, Pi.single_apply]

variable {M : Type} [AddCommGroup M]

private def ShortTest (b : S.Bi M) : Prop :=
  ∀ (m : ℕ), 1 < m → ∀ (c : S.Cube m) (y), b c.gen y = 0

private lemma ShortTest.step {b : S.Bi M} (hb : ShortTest b) :
    ShortTest (Serre.step b) := by
  intro m hm c y
  rw [Serre.step, biHom_apply, P_gen, hb _ (by omega)]
  rw [odd_gen, map_tw, mapCh_gen, map_tw, tw_hom_apply, hb _ hm, tw_zero, add_zero]

private lemma step_dot (c : S.path.Cube n) (b : S.Bi M) :
    Serre.step b c.startDot.gen c.gen =
      b c.prism.startDot.gen c.prism.gen +
      b (c.prism.startEdge 0).gen (c.prism.face 0 1).gen := by
  rw [Serre.step, biHom_apply, odd_gen, startDot_prism, startEdge_zero_prism,
    face_zero_prism]
  simp [P_gen, add_comm]

private lemma ShortTest.step_edge {b : S.Bi M} (hb : ShortTest b)
    (c : S.path.Cube (n+1)) (i : Fin (n+1)) :
    Serre.step b (c.startEdge i).gen (c.face i 1).gen =
      -b (c.prism.startEdge i.succ).gen (c.prism.face i.succ 1).gen := by
  rw [Serre.step, biHom_apply, P_gen, hb _ (by decide), odd_gen,
    startEdge_succ_prism, face_succ_prism]
  simp [P_gen]

private lemma diagonal_edge (c : S.Cube (n+1)) (b : S.Bi M) (hb : ShortTest b) :
    Δ c.gen b = b c.startDot.gen c.gen +
      ∑ i : Fin (n+1), tw i.val (b (c.startEdge i).gen (c.face i 1).gen) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨c,rfl⟩ : ∃ d, prism d = c := ⟨_,c.prism_curry⟩
    have hc : c.startDot = c :=
      Cube.ext fun x => congrArg c (Subsingleton.elim 0 x)
    rw [← P_gen, Δ_P, Δ_point]
    simpa [P_gen,hc] using step_dot c b
  | succ n ih =>
    obtain ⟨c,rfl⟩ : ∃ d, prism d = c := ⟨_,c.prism_curry⟩
    rw [← P_gen, Δ_P, ih _ _ hb.step]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [step_dot, hb.step_edge, P_gen, add_assoc]

private lemma rCup_edge (c : S.Cube (n+1)) (a b : S.raw R) (ha : (S.raw R).Deg 1 a) :
    S.rCupWith .mul a b c.gen =
      ∑ i : Fin (n+1), tw i.val (a (c.startEdge i).gen * b (c.face i 1).gen) := by
  rw [rCupWith_apply, diagonal_edge]
  · simp [Cup.pair_apply, ha.dual_zero c.startDot.deg_gen (by simp)]
  · intro m hm d y
    simp [Cup.pair_apply, ha.dual_zero d.deg_gen (by omega)]

end Cube
end Shape

/-- Cube has matching opposite faces. -/
def Rolled (c : Box n → X) : Prop :=
  ∀ i v, c (Function.update v i 1) = c (Function.update v i 0)

lemma Box.update_ins (i : Fin (n+1)) (v : Box n) (t u : I) :
    Function.update (Box.ins i t v) i u = v.ins i u := by
  funext j
  induction j using Fin.succAboveCases i <;> simp

lemma Box.ins_update (i : Fin (n+1)) (j : Fin n) (v : Box n) (t u : I) :
    Box.ins i t (Function.update v j u) =
      Function.update (Box.ins i t v) (i.succAbove j) u := by
  funext k
  induction k using Fin.succAboveCases i <;> simp [Function.update_apply]

lemma Box.ins_single_zero (i : Fin (n+1)) (j : Fin n) (t : I) :
    Box.ins i 0 (Pi.single j t) = Pi.single (i.succAbove j) t := by
  funext k
  induction k using Fin.succAboveCases i <;> simp [Pi.single_apply]

lemma Rolled.ins {c : Box (n+1) → X} (h : Rolled c) (i) (x : Box n) :
    c (x.ins i 1) = c (x.ins i 0) := by
  simpa [Box.update_ins] using h i (x.ins i 0)

lemma Rolled.face {c : Box (n+1) → X} (h : Rolled c) (i) (t : I) :
    Rolled (c ∘ Box.ins i t) := by
  intro j v
  simpa [Box.ins_update] using h (i.succAbove j) (Box.ins i t v)

lemma Rolled.single {c : Box n → X} (h : Rolled c) (i : Fin n) :
    c (Pi.single i 1) = c (Pi.single i 0) :=
  h i 0

variable [TopologicalSpace X]

lemma Box.continuous_single (i : Fin n) :
    Continuous (fun t : I => (Pi.single i t : Box n)) :=
  _root_.continuous_single (A:=fun _ => I) i

theorem rCup_cube {c : Box (n+1) → X} (hc : Continuous c)
    (a b : Raw X R) (ha : (Raw X R).Deg 1 a) :
    (space X).rCupWith .mul a b (cube hc) =
      ∑ i : Fin (n+1), tw i.val
        (a (edge (hc.comp (Box.continuous_single i))) *
         b (cube (hc.comp (Blends.ins i 1).continuous))) :=
  Shape.Cube.rCup_edge ⟨c,hc⟩ a b ha

namespace Rolled

section
variable {c : Box n → X}

theorem cycle (h : Rolled c) (hc : Continuous c) : (Ch X).Cycle (cube hc) := by
  cases n with
  | zero => rw [DG.Cycle, cube_eq_point, d_point]
  | succ _ =>
    rw [DG.Cycle, d_cube]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tw_eq_zero, sub_eq_zero]
    exact cube_congr _ _ (h.ins i)

theorem cycle_edge (h : Rolled c) (hc : Continuous c) (i : Fin n) :
    (Ch X).Cycle (edge (hc.comp (Box.continuous_single i))) := by
  rw [DG.Cycle, d_edge, sub_eq_zero]
  exact congrArg point (h.single i)

/-- Loop of a rolled cube, in homology. -/
def edge (h : Rolled c) (hc : Continuous c) (i : Fin n) : (Ch X).H :=
  (Ch X).cl _ (h.cycle_edge hc i)

end
section
variable {c : Box (n+1) → X}

theorem edge_face (h : Rolled c) (hc : Continuous c) (i) (j : Fin n) :
    (h.face i 1).edge (hc.comp (Blends.ins i 1).continuous) j =
      h.edge hc (i.succAbove j) := by
  apply DG.cl_congr
  apply edge_congr
  intro t
  change c (Box.ins _ _ _) = _
  rw [h.ins, Box.ins_single_zero]
  rfl

theorem bEval_bCup (h : Rolled c) (hc : Continuous c)
    (a b : Betti X R) (ha : (Betti X R).Deg 1 a) :
    bEval X R (bCup X R a b) ((Ch X).cl _ (h.cycle hc)) =
      ∑ i : Fin (n+1), tw i.val
        (bEval X R a (h.edge hc i) *
          bEval X R b ((Ch X).cl _ ((h.face i 1).cycle (hc.comp (Blends.ins i 1).continuous)))) := by
  obtain ⟨_, _, ha', rfl⟩ := exists_bQ_cl_deg ha
  obtain ⟨_, _, rfl⟩ := exists_bQ_cl b
  change bEval X R (bCupWith X .mul _ _) _ = _
  rw [bCupWith_bQ, DG.Pair.H_cl, bEval_bQ_cl, rCup_cube _ _ _ ha']
  simp only [edge, bEval_bQ_cl]

end

private lemma eval_unit {c : Box 0 → X} (h : Rolled c) (hc : Continuous c) :
    bEval X R (bOne X R) ((Ch X).cl _ (h.cycle hc)) = 1 := by
  change bEval X R (bCnst X R 1) _ = _
  rw [bCnst_eq_bQ, bEval_bQ_cl]
  simp [cube, Shape.rCnst_apply]

private lemma tw_pow (k : ℕ) (x : R) : tw k x = (-1)^k * x := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih,pow_succ]

/-- A cup product of degree-one classes, evaluated on a periodic cube,
is the determinant of edge pairings. -/
theorem bEval {c : Box n → X} (h : Rolled c) (hc : Continuous c)
    {a : Fin n → Betti X R} (ha : ∀ i, (Betti X R).Deg 1 (a i)) :
    bEval X R ((List.ofFn a).foldr (fun x y => bCup X R x y) (bOne X R))
        ((Ch X).cl _ (h.cycle hc)) =
      (Matrix.of fun i j => bEval X R (a i) (h.edge hc j)).det := by
  induction n with
  | zero => simp [h.eval_unit]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, h.bEval_bCup hc _ _ (ha 0),
      Matrix.det_succ_row _ 0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (h.face j 1) (ha := fun i => ha i.succ), tw_pow, ← mul_assoc,
      Fin.val_zero, zero_add, Matrix.of_apply]
    congr 2
    ext k l
    simp [h.edge_face hc]

end Rolled

/-! Subdivision of edges (to evaluate a cocycle by monodromy). -/

section Edge

variable {γ : ℝ → X}

theorem span_cont (hγ : Continuous γ) (a d : ℝ) :
    Continuous (fun t : I => γ (a + d*t)) := by fun_prop

theorem rEval_span_add {M : Type} [AddCommGroup M]
    (hγ : Continuous γ) {x : Raw X M} (hx : (Raw X M).Cycle x)
    (a d e : ℝ) :
    x (edge (span_cont hγ a (d+e))) =
      x (edge (span_cont hγ a d)) +
      x (edge (span_cont hγ (a+d) e)) := by
  let c (v : Box 2) := γ (a + (d + e*v 1) * v 0)
  have hc : Continuous c := by unfold c; fun_prop
  have h : x ((Ch X).d (cube hc)) = 0 := DFunLike.congr_fun hx.eq (cube hc)
  let f i t := cube (hc.comp (Blends.ins i t).continuous)
  have f01 : f 0 1 = edge (span_cont hγ (a+d) e) := by
    refine cube_congr _ _ fun v => ?_
    have h' : Box.ins 0 1 v 1 = v 0 := Box.ins_succAbove 0 _ _ 0
    simp [c, h', add_assoc]
  have f00 : f 0 0 = 0 := by
    rw [← edge_const (γ a)]
    refine cube_congr _ _ fun v => ?_
    simp [c]
  have f10 : f 1 0 = edge (span_cont hγ a d) := by
    refine cube_congr _ _ fun v => ?_
    have h' : Box.ins 1 0 v 0 = v 0 := Box.ins_succAbove 1 _ _ 0
    simp [c, h']
  have f11 : f 1 1 = edge (span_cont hγ a (d+e)) := by
    refine cube_congr _ _ fun v => ?_
    have h' : Box.ins 1 1 v 0 = v 0 := Box.ins_succAbove 1 _ _ 0
    simp [c, h']
  rw [d_cube, Fin.sum_univ_two] at h
  change x (tw 0 (f 0 1 - f 0 0) + tw 1 (f 1 1 - f 1 0)) = 0 at h
  rw [f01,f00,f10,f11,tw_zero_apply,tw_one,sub_zero,map_add,map_neg,map_sub,
      ← sub_eq_add_neg, sub_eq_zero] at h
  rw [h, add_sub_cancel]


theorem rEval_span_sum {M : Type} [AddCommGroup M] {ι : Type} [Fintype ι]
    {g : ι → ℝ → X} (hg : ∀ i, Continuous (g i)) (p : Equiv.Perm ι)
    (h : ∀ i s, g i (s + 1) = g (p i) s) {x : Raw X M} (hx : (Raw X M).Cycle x)
    (N : ℕ) :
    ∑ i, x (edge (span_cont (hg i) 0 N)) =
      N • ∑ i, x (edge ((hg i).comp continuous_subtype_val)) := by
  induction N with
  | zero =>
    rw [zero_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [edge_congr _ (continuous_const (y:=g i 0)) (by simp), edge_const, map_zero]
  | succ N ih =>
    rw [add_smul, one_smul, ← ih, add_comm (∑ i, x (edge (span_cont (hg i) 0 N))),
      ← Equiv.sum_comp p (fun i => x (edge (span_cont (hg i) 0 N))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hN : (N.succ : ℝ) = 1 + N := by simp [add_comm]
    rw [edge_congr (span_cont (hg i) 0 N.succ) (span_cont (hg i) 0 (1+N)) (by rw [hN]; simp)]
    rw [rEval_span_add (hg i) hx]
    refine congrArg₂ (· + ·) (congrArg x (edge_congr _ _ (by simp))) ?_
    refine congrArg x (edge_congr _ _ fun t => ?_)
    simpa [add_comm] using h i (N*t)

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
