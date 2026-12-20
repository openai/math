module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Probe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

section Frame

/-- Pointwise pencil pair with complement. -/
structure BitFrame (k : Type*) [Field k] where
  p : k
  q : k
  u : k
  v : k
  pv : p * u + q * v = 1

namespace BitFrame
variable {k : Type*} [Field k] (f : BitFrame k)

/-- Kernel projection. -/
def proj : M₂ k :=
  bmat (f.q * f.v) (-f.q * f.u) (-f.p * f.v) (f.p * f.u)

/-- Extraction row. -/
def row (b a : Bool) : M₂ k :=
  Matrix.single a false (cond b f.p (-f.v)) + Matrix.single a true (cond b f.q f.u)

/-- Insertion column. -/
def col (b a : Bool) : M₂ k :=
  Matrix.single false a (cond b f.u (-f.q)) + Matrix.single true a (cond b f.v f.p)

lemma col_row (b a a') :
    f.col b a * f.row b a' =
      if a = a' then cond b (1 - f.proj) f.proj else 0 := by
  split
  next h =>
    cases h
    simp only [col, row, add_mul, mul_add, Matrix.single_mul_single_same]
    ext (_|_) (_|_) <;> cases b <;> simp [proj, bmat, mul_comm]
    all_goals linear_combination f.pv
  next h =>
    simp only [col, row, add_mul, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ h,
      add_zero]

lemma row_col (b a) :
    f.row b a * f.col b a = Matrix.single a a 1 := by
  cases b <;> simp [row, col, add_mul, mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, ← Matrix.single_add]
  · rw [add_comm, mul_comm f.u, mul_comm f.v, f.pv]
  · rw [f.pv]

lemma total (b) :
    f.row b false * f.col b false + f.row b true * f.col b true = 1 := by
  rw [row_col, row_col, add_comm]
  exact (Fintype.sum_bool _).symm.trans Matrix.sum_single_one

lemma proj_col (a) :
    f.proj * f.col false a = f.col false a := by
  rw [← show f.col false a * f.row false a = f.proj by simp [f.col_row],
    mul_assoc, row_col]
  simp [col, add_mul, Matrix.single_mul_single_same]

lemma row_proj (a) :
    f.row true a * f.proj = 0 := by
  have h := f.col_row true a a
  simp only [ite_true, Bool.cond_true] at h
  have : f.row true a * (1 - f.proj) = f.row true a := by
    rw [← h, ← mul_assoc, row_col]
    simp [row, mul_add, Matrix.single_mul_single_same]
  simpa [mul_sub] using this

lemma proj_sq : f.proj * f.proj = f.proj := by
  calc
    _ = f.proj * (f.col false false * f.row false false) := by simp [col_row]
    _ = _ := by rw [← mul_assoc, proj_col]; simp [col_row]

end BitFrame
end Frame

open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {C : Sheet} {V : C.Ob} {I Λ Ξ k : Type} [Fintype I] [DecidableEq I]
  [Field k] [Algebra k V.End]

namespace Probe

variable (P : Probe V I Λ Ξ k)

/-- Constant (parameter-independent) matrices on one left wire. -/
def wireConst (i : I) : M₂ k →ₐ[k] V.End :=
  P.lift.comp (AlgHom.pi fun _ => wire i)

def wireUnits (i : I) : MatrixUnits Bool V.End :=
  (MatrixUnits.std Bool k).map (P.wireConst i)

lemma wireUnits_e (i a b) :
    (P.wireUnits i).e a b = P.lift (fun _ => wire i (Matrix.single a b 1)) := rfl

lemma scalar_wireUnits (f : Λ × Ξ → k) (i a b) :
    P.lift (fun w => wire i (Matrix.single a b (f w))) =
      P.B f * (P.wireUnits i).e a b := by
  rw [wireUnits_e, ← P.lift_scalar, ← map_mul]
  refine congrArg P.lift (funext fun w => ?_)
  rw [Pi.mul_apply, ← Algebra.smul_def, ← map_smul]
  simp

end Probe

/-- One pencil frame for each left wire, at each grid parameter. -/
structure Beam (P : Probe V I Λ Ξ k) (_π : Λ → Equiv.Perm I) where
  f : I → Λ × Ξ → BitFrame k

namespace Beam

variable {P : Probe V I Λ Ξ k} {π : Λ → Equiv.Perm I}
variable (D : Beam P π)

def proj (i : I) (w : Λ × Ξ) := wire i (D.f i w).proj
def row (i : I) (b a) (w : Λ × Ξ) := wire i ((D.f i w).row b a)
def col (i : I) (b a) (w : Λ × Ξ) := wire i ((D.f i w).col b a)

def mask (i : I) : Mask V where
  p := P.lift (D.proj i)
  idem := by
    rw [IsIdempotentElem, ← map_mul]
    refine congrArg P.lift (funext fun w => ?_)
    rw [Pi.mul_apply, proj, ← map_mul, BitFrame.proj_sq]

def double (i : I) (b : Bool) : Double (cond b (D.mask i)ᶜ (D.mask i)) where
  i a := P.lift (D.row i b a)
  r a := P.lift (D.col i b a)
  ri a a' := by
    rw [← map_mul]
    split
    next h =>
      subst a'
      cases b
      · change _ = P.lift _
        refine congrArg P.lift (funext fun w => ?_)
        simp [col, row, ← map_mul, BitFrame.col_row, proj]
      · change _ = 1 - P.lift _
        rw [← map_one P.lift, ← map_sub]
        refine congrArg P.lift (funext fun w => ?_)
        simp [col, row, ← map_mul, BitFrame.col_row, proj]
    next h =>
      rw [← map_zero P.lift]
      refine congrArg P.lift (funext fun w => ?_)
      simp [col, row, ← map_mul, BitFrame.col_row, h]
  total := by
    rw [← map_mul, ← map_mul, ← map_add, ← map_one P.lift]
    refine congrArg P.lift (funext fun w => ?_)
    simp [row, col, ← map_mul, ← map_add, BitFrame.total]

def fork (i : I) : Fork V := ⟨D.mask i, D.double i false, D.double i true⟩

lemma mask_p (i) : (D.mask i).p = P.lift (D.proj i) := rfl

lemma fork_m (i) : (D.fork i).m = D.mask i := rfl

lemma fork_lo_r (i a) : (D.fork i).lo.r a = P.lift (D.col i false a) := rfl

lemma fork_hi_i (i a) : (D.fork i).hi.i a = P.lift (D.row i true a) := rfl

lemma fork_lo_arrow (i a) :
    (D.fork i).lo.r a =
      -P.B (fun w => (D.f i w).q) * (P.wireUnits i).e false a +
       P.B (fun w => (D.f i w).p) * (P.wireUnits i).e true a := by
  rw [fork_lo_r, ← map_neg, ← P.scalar_wireUnits, ← P.scalar_wireUnits, ← map_add]
  refine congrArg P.lift (funext fun w => ?_)
  rw [Pi.add_apply, ← map_add]; rfl

lemma fork_hi_arrow (i a) :
    (D.fork i).hi.i a =
      P.B (fun w => (D.f i w).p) * (P.wireUnits i).e a false +
      P.B (fun w => (D.f i w).q) * (P.wireUnits i).e a true := by
  rw [fork_hi_i, ← P.scalar_wireUnits, ← P.scalar_wireUnits, ← map_add]
  refine congrArg P.lift (funext fun w => ?_)
  rw [Pi.add_apply, ← map_add]; rfl

lemma keeps_B (i b) : (D.fork i).Keeps (P.B b) :=
  ⟨P.commute_B .., fun _ => (P.commute_B ..).symm, fun _ => (P.commute_B ..).symm⟩

lemma keeps_mask {i j} (hij : i ≠ j) : (D.fork i).Keeps (D.mask j).p := by
  have hp : Commute (D.proj i) (D.proj j) := funext fun _ => wire_commute hij _ _
  have hr (b a) : Commute (D.proj j) (D.row i b a) := funext fun _ => wire_commute hij.symm _ _
  exact ⟨hp.map P.lift, fun a => (hr false a).map P.lift, fun a => (hr true a).map P.lift⟩

variable (s : Finset I) (t : I → Bool)

/-- Left index j' matching right j determines:
the kernel projector if j' is not yet processed, and otherwise a constant
depending on the choice made already (kernel ↔ low ↔ false). -/
def rightMask (j : I) (w : Λ × Ξ) : BitMat I k :=
  let i := (π w.1).symm j
  if i ∈ s then D.proj i w else cond (t i) 0 1

lemma rightMask_empty (j : I) :
    P.lift (D.rightMask ∅ t j) = P.B (fun w => cond (t ((π w.1).symm j)) 0 1) := by
  rw [← P.lift_scalar]
  refine congrArg P.lift (funext fun w => ?_)
  simp only [rightMask, Finset.notMem_empty, ↓reduceIte]
  cases t _ <;> simp

lemma rightMask_univ (j : I) (w : Λ × Ξ) :
    D.rightMask Finset.univ t j w = D.proj ((π w.1).symm j) w := by
  simp [rightMask]

open Function

private lemma low {i} (hi : i ∈ s) (j a) :
    D.rightMask s t j * D.col i false a =
      D.col i false a * D.rightMask (s.erase i) (update t i false) j := by
  funext w
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : (π w.1).symm j = i
  · simp [rightMask, h, hi, proj, col, ← map_mul, BitFrame.proj_col]
  simp only [rightMask, Finset.mem_erase, h, ne_eq, not_false_eq_true, true_and, update_of_ne h]
  split
  · exact wire_commute h _ _
  · cases t _ <;> simp

private lemma high {i} (hi : i ∈ s) (j a) :
    D.rightMask (s.erase i) (update t i true) j * D.row i true a =
      D.row i true a * D.rightMask s t j := by
  funext w
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : (π w.1).symm j = i
  · simp [rightMask, h, hi, proj, row, ← map_mul, BitFrame.row_proj]
  simp only [rightMask, Finset.mem_erase, h, ne_eq, not_false_eq_true, true_and, update_of_ne h]
  split
  · exact wire_commute h _ _
  · cases t _ <;> simp

variable [C.Length] [C.Complete]

structure Sync (x : V.Flag) : Prop where
  left (i) : i ∈ s → StableF (D.mask i).p x
  right (j) : StableF (P.lift (D.rightMask s t j)) x

variable {s t}

lemma sync_out {x : V.Flag} (hx : D.Sync s t x) {i} (hi : i ∈ s) (b) :
    D.Sync (s.erase i) (update t i b) ((D.fork i).outF b x) := by
  constructor
  · intro j hj
    obtain ⟨h, hj'⟩ := Finset.mem_erase.mp hj
    exact (D.fork i).stable_outF (D.keeps_mask h.symm) (hx.left j hj') _
  · intro j
    cases b
    · refine (D.fork i).stable_outF_false (hx.right j) fun a => ?_
      rw [fork_lo_r, ← map_mul, ← map_mul, D.low s t hi]
    · refine (D.fork i).stable_outF_true (hx.right j) fun a => ?_
      rw [fork_hi_i, ← map_mul, ← map_mul, D.high s t hi]

end Beam
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
