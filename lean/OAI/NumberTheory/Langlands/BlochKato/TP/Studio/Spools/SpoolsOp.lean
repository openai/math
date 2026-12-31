module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes

/-!
# Functoriality of Spools as operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Spools

open DC Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (S : Spools R D) {M N P : Coef} {K L : Set D}

def op (f : M →+ N) (K : Set D) : (S.F M).Op (S.F N) K 0 :=
  (S.goes f).carries.op K

theorem restrict_op (f : M →+ N) (i : (S.F N).Covers K L) :
    (S.op f K).restrict i = S.op f L :=
  Carries.restrict_op ..

theorem op_diag (f : M →+ N) (K d) :
    (S.op f K).diag d = S.slot f K d := rfl

theorem op_comp (g : N →+ P) (f : M →+ N) (K) :
    S.op (g.comp f) K = (S.op g K).putL (S.op f K) :=
  Op.ext_diag fun d ↦ by rw [Op.putL_diag, op_diag, op_diag, op_diag, slot_comp]

theorem op_id (M : Coef) (K) :
    S.op (AddMonoidHom.id M) K = Op.id (S.F M) K :=
  Op.ext_diag fun d ↦ by rw [Op.id_diag, op_diag, slot_id]

theorem op_add (f g : M →+ N) (K) :
    S.op (f+g) K = S.op f K + S.op g K :=
  Op.ext_diag fun d ↦ by rw [Op.add_diag, op_diag, op_diag, op_diag, slot_add]

def opAdd (M N : Coef) (K) : (M →+ N) →+ (S.F M).Op (S.F N) K 0 :=
  .mk' (S.op · K) (fun f g ↦ S.op_add f g K)

theorem op_zero (M N : Coef) (K) : S.op (0 : M →+ N) K = 0 :=
  _root_.map_zero (S.opAdd M N K)

theorem op_nsmul (f : M →+ N) (n : ℕ) (K) :
    S.op (n • f) K = n • S.op f K :=
  _root_.map_nsmul (S.opAdd M N K) n f

theorem op_zsmul (f : M →+ N) (n : ℤ) (K) :
    S.op (n • f) K = n • S.op f K :=
  _root_.map_zsmul (S.opAdd M N K) n f

theorem op_sum {ι : Type*} (u : Finset ι) (f : ι → (M →+ N)) (K) :
    S.op (∑ i ∈ u, f i) K = ∑ i ∈ u, S.op (f i) K :=
  _root_.map_sum (S.opAdd M N K) f u

abbrev copies (M : Coef) (I : Type) [Finite I] : Coef := Coef.of (I → M)

variable (M) (I : Type) [Fintype I]

def projection (i : I) : copies M I →+ M where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

variable [DecidableEq I]

def injection (i : I) : M →+ copies M I where
  toFun x := Pi.single i x
  map_zero' := Pi.single_zero _
  map_add' _ _ := Pi.single_add ..

private theorem sum_inj_proj :
    ∑ i : I, (injection M I i).comp (projection M I i) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same _ _
  · intro j _ h
    exact Pi.single_eq_of_ne h.symm _
  · simp

def spokes : (S.F M).Spokes (S.F (copies M I)) I where
  incl i := S.op (injection M I i) ∅
  proj i := S.op (projection M I i) ∅
  diag i := by
    have h : (projection M I i).comp (injection M I i) = AddMonoidHom.id M :=
      AddMonoidHom.ext fun _ ↦ Pi.single_eq_same _ _
    rw [← S.op_comp, h, S.op_id]
  cross {i j} ne := by
    have h : (projection M I i).comp (injection M I j) = 0 :=
      AddMonoidHom.ext fun _ ↦ Pi.single_eq_of_ne ne _
    rw [← S.op_comp, h, S.op_zero]
  sum := by
    simp only [← S.op_comp]
    rw [← S.op_sum, sum_inj_proj, S.op_id]

theorem spokes_inl (K i) :
    (S.spokes M I).inl K i = S.op (injection M I i) K :=
  S.restrict_op _ _

theorem spokes_pr (K i) :
    (S.spokes M I).pr K i = S.op (projection M I i) K :=
  S.restrict_op _ _

variable {M I}

theorem spokes_entry {J : Type} [Fintype J] [DecidableEq J]
    (f : copies M I →+ copies N J) (K j i) :
    (S.spokes N J).entry (S.spokes M I) (S.op f K) j i =
      S.op ((projection N J j).comp (f.comp (injection M I i))) K := by
  rw [Fabric.Spokes.entry_apply, S.spokes_pr, S.spokes_inl, Op.put_assoc,
    Op.putR_zeroFee, S.op_comp, S.op_comp]

theorem spokes_repeat (f : copies M I →+ copies N I) (g : M →+ N)
    (h : ∀ v i, f v i = g (v i)) (K) :
    S.op f K = (S.spokes N I).repeatOp (S.spokes M I) (S.op g K) := by
  apply (S.spokes N I).ext_pr
  intro i
  have hh : (projection N I i).comp f = g.comp (projection M I i) :=
    AddMonoidHom.ext fun v ↦ h v i
  rw [Fabric.Spokes.pr_repeatOp, S.spokes_pr, S.spokes_pr, Op.putR_zeroFee,
    ← S.op_comp, ← S.op_comp, hh]

end Studio.Spools
end OAI.NumberTheory.Langlands.BlochKato.TP
