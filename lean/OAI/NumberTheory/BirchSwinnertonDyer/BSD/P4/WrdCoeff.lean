module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.WrdAct
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# The coefficient of a word

`x.coeff` is the ordinary multiplicity with its Galois action.
Its shape is definitionally `x.ι`. Thus e.g. replacing `x` by
`x.bare`, `x.reaxis f` etc leaves its shape definitionally unchanged;
`x.coeff_act_map` etc express that the action is also unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open scoped Kronecker _root_.Matrix

namespace Letter

@[instance_reducible] def coeff (a : Letter) : Coeff :=
  .ofRep a.ι
    (if a.neg then a.prim.obj.dual.conj else a.prim.obj.conj)
    (fun ℓ => if a.neg then a.prim.obj.dual.matRep ℓ else a.prim.obj.matRep ℓ)
    (fun ℓ => by
      split
      · exact a.prim.obj.dual.act_conj ℓ
      · exact a.prim.obj.act_conj ℓ)

variable (A : Primary) (a : Letter) (p : Nat.Primes) (g : GalAbs ℚ)

theorem coeff_ι : a.coeff.ι = a.ι := rfl

@[simp] theorem coeff_plus : (plus A).coeff = A.obj := rfl
@[simp] theorem coeff_minus : (minus A).coeff = A.obj.dual := rfl

theorem coeff_act_dual : a.dual.coeff.act p g = (a.coeff.act p g⁻¹)ᵀ := by
  rcases a with ⟨B, _|_⟩
  · exact Coeff.dual_act ..
  · change B.obj.act p g = (B.obj.dual.act p g⁻¹)ᵀ
    rw [Coeff.dual_act, Matrix.transpose_transpose, inv_inv]

theorem coeff_conj_dual : a.dual.coeff.conj = a.coeff.conjᵀ := by
  rcases a with ⟨B, _|_⟩ <;> rfl

end Letter

namespace WW

variable {L M I J : Type}

@[instance_reducible]
def coeff (x : WW L) : Coeff where
  ι := x.ι
  conj := x.act fun a _ => a.coeff.conj
  act ℓ := {
    toFun := fun g => x.act fun a _ => a.coeff.act ℓ g
    map_one' := by simp
    map_mul' := by intros; rw [← act_muls]; simp
  }
  continuous_act ℓ := by
    change Continuous fun g => x.act fun a _ => a.coeff.act ℓ g
    induction x with
    | base => exact continuous_const
    | atom => exact Coeff.continuous_act ..
    | mul x y hx hy =>
      exact continuous_matrix fun i j => (hx.matrix_elem i.1 j.1).mul (hy.matrix_elem i.2 j.2)
  act_conj ℓ := by
    change x.act (fun a _ => a.coeff.act ℓ qbarConj) = _
    rw [Matrix.castInt, map_act]
    simp [Matrix.castInt]

variable (x y : WW L) (p : Nat.Primes) (g : GalAbs ℚ)
variable (f : L → M) (i : I) (c : ℝ)

theorem coeff_ι : x.coeff.ι = x.ι := rfl

theorem coeff_act : x.coeff.act p g = x.act (fun a _ => a.coeff.act p g) := rfl
theorem coeff_conj : x.coeff.conj = x.act (fun a _ => a.coeff.conj) := rfl

@[simp] theorem coeff_base (s : Shape) : (base s : WW L).coeff = Coeff.triv s := rfl
@[simp] theorem coeff_one : (1 : WW L).coeff = Coeff.unit := rfl
@[simp] theorem coeff_atom (a : Letter) (l : L) : (atom a l).coeff = a.coeff := rfl
@[simp] theorem coeff_mul : (x * y).coeff = x.coeff.tensor y.coeff := rfl
@[simp] theorem coeff_ins (a : Letter) : (Wrd.ins a i c).coeff = a.coeff := rfl

@[simp] theorem coeff_act_dual : x.dual.coeff.act p g = (x.coeff.act p g⁻¹)ᵀ := by
  simp -index only [coeff_act, act_dual, transpose_act, Letter.coeff_act_dual]

@[simp] theorem coeff_conj_dual : x.dual.coeff.conj = x.coeff.conjᵀ := by
  simp -index only [coeff_conj, act_dual, transpose_act, Letter.coeff_conj_dual]

theorem coeff_dual : x.dual.coeff = x.coeff.dual := by
  refine Coeff.ext rfl (heq_of_eq ?_)
  funext p
  exact MonoidHom.ext fun g => (coeff_act_dual x p g).trans (Coeff.dual_act ..).symm

@[simp] theorem coeff_act_map : (x.map f).coeff.act p g = x.coeff.act p g :=
  act_map ..

@[simp] theorem coeff_conj_map : (x.map f).coeff.conj = x.coeff.conj :=
  act_map ..

theorem coeff_map : (x.map f).coeff = x.coeff :=
  Coeff.ext rfl (heq_of_eq (funext fun _ => MonoidHom.ext fun _ => coeff_act_map ..))

@[simp] theorem coeff_act_bare : x.bare.coeff.act p g = x.coeff.act p g :=
  coeff_act_map ..

@[simp] theorem coeff_conj_bare : x.bare.coeff.conj = x.coeff.conj :=
  coeff_conj_map ..

theorem coeff_bare : x.bare.coeff = x.coeff :=
  coeff_map ..

@[simp] theorem coeff_act_focus : (x.focus i c).coeff.act p g = x.coeff.act p g :=
  coeff_act_map ..

@[simp] theorem coeff_conj_focus : (x.focus i c).coeff.conj = x.coeff.conj :=
  coeff_conj_map ..

theorem coeff_focus : (x.focus i c).coeff = x.coeff :=
  coeff_map ..

variable (x : Wrd I) (e : I → J)

@[simp] theorem coeff_act_reaxis : (x.reaxis e).coeff.act p g = x.coeff.act p g :=
  coeff_act_map ..

@[simp] theorem coeff_conj_reaxis : (x.reaxis e).coeff.conj = x.coeff.conj :=
  coeff_conj_map ..

theorem coeff_reaxis : (x.reaxis e).coeff = x.coeff :=
  coeff_map ..

end WW

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
