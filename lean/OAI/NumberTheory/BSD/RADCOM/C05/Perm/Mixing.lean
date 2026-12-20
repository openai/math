module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackBox
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMix
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import OAI.NumberTheory.BSD.RADCOM.C02.SepGrid

/-!
# Mixer displacement on repeats of flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.Sep Sheet

variable {D k : ℕ}

abbrev Gate (D : ℕ) := (Fin D → ℚ) ≃ₗ[ℚ] (Fin D → ℚ)

def localGates (b : Fin k → Gate D) : Mixer k D where
  toFun v := fun (i,a) => b i (fun j => v (i,j)) a
  invFun v := fun (i,a) => (b i).symm (fun j => v (i,j)) a
  map_add' x _ := funext fun (i,a) => congrFun ((b i).map_add (fun j => x (i,j)) _) a
  map_smul' c x := funext fun (i,a) => congrFun ((b i).map_smul c (fun j => x (i,j))) a
  left_inv x := funext fun (i,a) => congrFun ((b i).symm_apply_apply (fun j => x (i,j))) a
  right_inv x := funext fun (i,a) => congrFun ((b i).apply_symm_apply (fun j => x (i,j))) a

def copyGate (b : Gate D) : Mixer D D :=
  (transpose D).trans ((localGates fun _ => b).trans (transpose D))

def phase (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

def signGate (a : Fin D → ZMod 2) : Gate D where
  toFun v i := phase (a i) * v i
  invFun v i := phase (a i) * v i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
  left_inv v := funext fun i => by dsimp [phase]; split <;> simp
  right_inv v := funext fun i => by dsimp [phase]; split <;> simp

variable {C : Sheet} [C.Linear ℚ] (A : C.Ob)

def matrix (b : Gate D) : Matrix (Fin D) (Fin D) ℚ :=
  LinearMap.toMatrix' b.toLinearMap

theorem matrix_apply (b : Gate D) (i j) :
    matrix b i j = b (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply ..

theorem matrix_unit (b : Gate D) : IsUnit (matrix b) := by
  refine ⟨⟨_, matrix b.symm, ?_, ?_⟩, rfl⟩ <;>
    simp only [matrix, ← LinearMap.toMatrix'_comp] <;> simp

theorem rowMix_trans (f g : Mixer k D) :
    rowMix A (f.trans g) = rowMix A g ⊚ rowMix A f := by
  apply (A.iso_colsJoin (Fin k) (Fin D)).mono.cancel
  · rw [(rowMix_on ..).tgt, (A.colsJoin_on ..).src]; rfl
  · rw [Arr.tgt_comp, (rowMix_on ..).tgt, (A.colsJoin_on ..).src]; rfl
  rw [colsJoin_rowMix, show (f.trans g).toLinearMap = g.toLinearMap.comp f.toLinearMap from rfl,
    LinearMap.toMatrix'_comp, Ob.mtrx_mul, Arr.comp_assoc, ← colsJoin_rowMix,
    ← Arr.comp_assoc, ← colsJoin_rowMix, Arr.comp_assoc]

def blockMatrix (f : Mixer k D) (i j : Fin k) : Matrix (Fin D) (Fin D) ℚ :=
  Matrix.of fun a b => f (Pi.single (j,b) 1) (i,a)

theorem rowMix_eq (f : Mixer k D) :
    rowMix A f = (rows A k D).mat (rows A k D) fun i j => A.mtrx (blockMatrix f i j) := by
  unfold rowMix
  simp only [Arr.qsmul_rat, Arr.smul_id]
  rfl

theorem rowMix_local (b : Fin k → Gate D) :
    rowMix A (localGates b) = (rows A k D).diag (rows A k D) fun i => A.mtrx (matrix (b i)) := by
  rw [rowMix_eq, Stack.diag_eq_mat _ _ (fun i => A.mtrx_on _)]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  by_cases e : i = j
  · rw [ite_eq_left e, ← e]
    apply congrArg
    ext a c
    change b i (fun t => Pi.single (M := fun _ => ℚ) (i,c) 1 (i,t)) a = _
    rw [matrix_apply]
    apply congrArg (fun v => b i v a)
    ext; simp [Pi.single_apply]
  · have z : blockMatrix (localGates b) i j = 0 := by
      ext a c
      change b i (fun t => Pi.single (M := fun _ => ℚ) (j,c) 1 (i,t)) a = 0
      simp [e, show (fun _ : Fin D => (0:ℚ)) = 0 by rfl]
    rw [ite_eq_right e, z, Ob.mtrx_zero]
    rfl

theorem rowMix_copy (b : Gate D) :
    rowMix A (copyGate b) = (row A D).total.mtrx (matrix b) := by
  rw [rowMix_eq]
  change _ = (rows A D D).mat (rows A D D) fun i j => (row A D).total.sca (matrix b i j)
  refine congrArg _ (funext fun i => funext fun j => ?_)
  have e : blockMatrix (copyGate b) i j = matrix b i j • 1 := by
    ext a c
    change b (fun t => Pi.single (M := fun _ => ℚ) (j,c) 1 (t,a)) i = _
    by_cases h : a = c <;> simp [Pi.single_apply, h, matrix_apply,
      show (fun _ : Fin D => (0:ℚ)) = 0 by rfl]
    apply congrArg (fun v => b v i)
    ext; simp [Pi.single_apply]
  rw [e, Ob.mtrx_smul, Ob.mtrx_one, Arr.smul_id]
  rfl

theorem mtrx_signGate (a : Fin D → ZMod 2) :
    A.mtrx (matrix (signGate a)) = (row A D).diagSign a := by
  have e : matrix (signGate a) = Matrix.diagonal (phase ∘ a) := by
    ext i j
    rw [matrix_apply]
    change phase _ * _ = _
    simp [Matrix.diagonal_apply, Pi.single_apply, mul_ite]
  rw [e, Ob.mtrx_diagonal]
  unfold Stack.diagSign
  refine congrArg _ (funext fun i => ?_)
  by_cases t : a i = 0 <;> simp [phase,t,row]

variable [C.Length] [C.Complete]

def onRows (f : Mixer k D) : (rows A k D).total.Flag → (rows A k D).total.Flag :=
  (rowMix A f).pushFlag _

theorem via_onRows (f : Mixer k D) :
    ViaEmbed 1 (rowMix A f).map (onRows A f) :=
  (rowMix_iso A f).via (rowMix_on ..)

theorem onRows_trans (f g : Mixer k D) (y) :
    onRows A (f.trans g) y = onRows A g (onRows A f y) := by
  rw [onRows, rowMix_trans, Arr.pushFlag_comp (rowMix_on ..) (rowMix_iso ..).epi]
  rfl

def rep (k : ℕ) (x : (row A D).total.Flag) : (rows A k D).total.Flag :=
  (rows A k D).boxFlag (fun _ => x)

variable (x : (row A D).total.Flag)

/-- Normalized mixer displacement on repeats. -/
def cost (f : Mixer k D) : ℝ :=
  dist (rep A k x) (onRows A f (rep A k x)) / √(k * D)

omit [C.Linear ℚ] in
theorem cost_nonneg (f : Mixer k D) : 0 ≤ cost A x f := by
  unfold cost; positivity

theorem cost_trans_le (f g : Mixer k D) :
    cost A x (f.trans g) ≤ cost A x f + cost A x g := by
  rw [add_comm, cost, cost, cost, ← add_div, onRows_trans]
  gcongr
  rw [← (via_onRows A g).dist_map _ (onRows A f _)]
  exact dist_triangle ..

theorem cost_conj_le (f g h : Mixer k D) (e : f.trans g = g.trans h) :
    cost A x h ≤ cost A x f + 2 * cost A x g := by
  have : cost A x h ≤ cost A x (g.trans h) + cost A x g := by
    rw [cost, cost, cost, ← add_div, onRows_trans]
    gcongr
    rw [dist_comm _ (onRows A g _), ← (via_onRows A h).dist_map (onRows A g _) _]
    exact dist_triangle ..
  rw [← e] at this
  linarith [cost_trans_le A x f g]

theorem cost_dil (f : Mixer k D) {t} (ht : 0 ≤ t) :
    cost A (dil t x) f = t * cost A x f := by
  have e : rep A k (dil t x) = dil t (rep A k x) :=
    (rows A k D).boxFlag_dil (fun _ => x) t
  rw [cost, cost, e, (via_onRows A f).map_dil, dist_dil ht, mul_div_assoc]

omit [C.Linear ℚ] in
theorem atCut_rep (k : ℕ) (t) : (rep A k x).atCut t = rowRepeat A k D (x.atCut t) :=
  (rows A k D).atCut_boxFlag _ t

theorem cost_copy (b : Gate D) :
    cost A x (copyGate b) = 0 := by
  let f := copyGate b
  have e : onRows A f (rep A D x) = rep A D x := by
    refine atCut_ext fun t => ?_
    rw [(via_onRows A f).cut]
    apply eq_of_len_eq
    · rw [rowMix_copy, atCut_rep]
      exact (row A D).total.map_mtrx_box_le (matrix b) (x.atCut_le t)
    · simpa only [one_mul] using (via_onRows A f).len_f ((rep A D x).atCut_le t)
  rw [cost,e,dist_self,zero_div]

def onRow (b : Gate D) (y : (row A D).total.Flag) : (row A D).total.Flag :=
  (A.mtrx (matrix b)).pushFlag _ y

theorem via_onRow (b : Gate D) :
    ViaEmbed 1 (A.mtrx (matrix b)).map (onRow A b) :=
  (A.iso_mtrx (matrix_unit b)).via (A.mtrx_on _)

theorem cost_local_sq (b : Fin k → Gate D) :
    cost A x (localGates b) ^ 2 =
      (𝔼 i, dist x (onRow A (b i) x) ^ 2) / D := by
  have e : onRows A (localGates b) (rep A k x) =
      (rows A k D).boxFlag (fun i => onRow A (b i) x) := by
    refine atCut_ext fun t => ?_
    rw [(via_onRows A (localGates b)).cut, rowMix_local, rep, Stack.atCut_boxFlag,
      Stack.map_diag_box _ _ (fun i => A.mtrx_on _), Stack.atCut_boxFlag]
    refine congrArg _ (funext fun i => ?_)
    exact ((via_onRow A (b i)).cut x t).symm
  rw [cost, e, rep, div_pow, Stack.dist_boxFlag_sq, sq_sqrt (by positivity),
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, div_div]


theorem cost_repeat [NeZero k] (b : Gate D) :
    cost A x (localGates (fun _ : Fin k => b)) =
      cost A x (localGates (fun _ : Fin 1 => b)) := by
  apply (sq_eq_sq₀ (cost_nonneg ..) (cost_nonneg ..)).mp
  rw [cost_local_sq, cost_local_sq, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_const Finset.univ_nonempty]

def signsMixer (a : Fin k → Fin D → ZMod 2) : Mixer k D :=
  localGates (signGate ∘ a)

theorem cost_signs (a : Fin k → Fin D → ZMod 2) :
    cost A x (signsMixer a) ^ 2 =
      (𝔼 i, (row A D).dispSign x (a i) ^ 2) / D := by
  rw [signsMixer, cost_local_sq]
  simp only [onRow, Function.comp_apply, mtrx_signGate]
  rfl

omit [C.Linear ℚ] in
theorem distSq_atCut {p : ℕ} {Y : C.Ob} {y z : Y.Flag}
    (hy : (grid p).Supports y) (hz : (grid p).Supports z) :
    distSq (mesh p)
      (fun i : Fin (grid p).n => y.atCut (grid p i.succ))
      (fun i => z.atCut (grid p i.succ)) = dist y z ^ 2 := by
  rw [← distSq_sample (grid_jump _) hy hz]
  unfold distSq
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rfl

theorem catDispl_cost (r : Request) {x : (row A r.D).total.Flag}
    (h : (grid r.p).Supports x) (f : Mixer k r.D) :
    catDispl r A (fun i => x.atCut (grid r.p i.succ)) k f = cost A x f := by
  have h₁ : (grid r.p).Supports (rep A k x) := by
    intro s t e
    have l : x.atCut s = x.atCut t := congrArg Subtype.val (h e)
    apply Subtype.ext
    change (rep ..).atCut s = (rep ..).atCut t
    rw [atCut_rep, atCut_rep,l]
  have h₂ : (grid r.p).Supports (onRows A f (rep A k x)) := by
    intro s t e
    have l : (rep A k x).atCut s = (rep A k x).atCut t := congrArg Subtype.val (h₁ e)
    apply Subtype.ext
    change (onRows ..).atCut s = (onRows ..).atCut t
    rw [(via_onRows A f).cut, (via_onRows A f).cut,l]
  have q := distSq_atCut h₁ h₂
  simp only [(via_onRows A f).cut, atCut_rep] at q
  refine Eq.trans (congrArg (fun t : ℝ => √(t / (k * r.D))) q) ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg]
  rfl

theorem response {D₀} (sep : CatSep D₀ C) (r : Request) (big : D₀ r.p ≤ r.D) :
    ∃ (A : C.Ob) (x : (row A r.D).total.Flag),
      A.rk = 1 ∧ Simple x ∧ InCap (-0.5) 0.5 x ∧
      0.00025 ≤ cost A x (transpose r.D) ∧
      ∀ i, cost A x (r.tests i).g ≤ (2 * eps r.p + fee r.D (r.tests i).k) / 40 := by
  obtain ⟨A,U,h⟩ := sep r big
  let V (i : Fin (grid r.p).n) : Set.Iic (row A r.D).total.full := ⟨U i,h.onRow i⟩
  have v : Antitone V := fun _ _ e => h.anti e
  let x : (row A r.D).total.Flag := (grid r.p).flag V
  have hx : (grid r.p).Supports x := (grid r.p).supports_flag _
  have uv : (fun i : r.ix => x.atCut (grid r.p i.succ)) = U := funext fun i =>
    congrArg Subtype.val (show cut x (grid r.p i.succ) = V i from (grid r.p).cut_flag v i)
  have t : (0 : ℝ) ≤ 1/40 := by norm_num
  refine ⟨A, dil (1/40) x, h.one, hx.simple.dil _, ?_, ?_, fun i => ?_⟩
  · convert hx.cap.dil t using 1 <;> norm_num [grid_lo, grid_hi]
  · rw [cost_dil _ _ _ t, ← catDispl_cost _ r hx, uv]
    linarith [h.lower]
  · rw [cost_dil _ _ _ t, ← catDispl_cost _ r hx, uv]
    linarith [h.upper i]

end OAI.NumberTheory.BSD.RADCOM.Permutations
