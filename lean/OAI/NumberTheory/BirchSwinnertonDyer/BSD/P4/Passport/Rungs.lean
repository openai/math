module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Height

/-!
# A triangular system for right multiplication

Use explicitly the Magnus-type basis from TruncPath.Free; height function is
word length.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common TruncPath Module
open scoped Analytic
variable {X : Type} [TopologicalSpace X] {a : X} {d : ℕ}

public structure Rungs (a : X) (d : ℕ) where
  ι : Shape
  h : Height ι
  basis : Basis ι ℤ (P ℤ d a a)
  small : h.depth = d
  root : basis h.base = 1
  augment (x) : basis.repr x h.base = aug x
  tri (g : Arc a a) (i j) (le : h.wt j ≤ h.wt i) :
    basis.repr (append g (basis i)) j = if i = j then 1 else 0

namespace Rungs

lemma tri_aug {I : Type} [DecidableEq I] {b : Basis I ℤ (P ℤ d a a)} {j}
    (h : ∀ x, b.repr x j = aug x) (g : Arc a a) (i) :
    b.repr (append g (b i)) j = if i = j then 1 else 0 := by
  rw [h, append_apply, aug_comp, aug_cls, mul_one, ← h, b.repr_self, Finsupp.single_apply]

lemma first : Nonempty (Rungs a 0) := by
  let h : Height .one := ⟨fun _ => 0, (), rfl, 0, fun _ => le_rfl⟩
  let e := augZeroEquiv ℤ (.refl a)
  let b := (Basis.singleton Unit ℤ).map e.symm
  have hh (x) (i) : b.repr x i = aug x := by
    simp only [b, Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
      Basis.singleton_repr]
    rfl
  refine ⟨⟨_, h, b, rfl, ?_, fun x => hh x _, fun g i j _ => tri_aug (fun x => hh x j) g i⟩⟩
  change b () = 1
  apply b.repr.injective
  ext
  rw [hh 1, b.repr_self]
  simp [← cls_refl]

lemma step_aug (f : Loop a) (x : P ℤ d a a) : aug (step ℤ _ f x) = 0 := by
  induction x <;> simp_all [-zsmul_eq_mul]

lemma step_append (g : Arc a a) (f : Loop a) (x : P ℤ d a a) :
    append g (step ℤ _ f x) = step ℤ _ f (append g x) := by
  induction x <;>
    simp_all [-zsmul_eq_mul, -smul_eq_mul, smul_def, Path.Homotopic.Quotient.trans_assoc]

variable {n : ℕ} (r : Rungs a d) (e : FreeGroup (Fin n) ≃* Loop a)

def gen (i : Fin n) := e (.of i)

def glue (d : ℕ) : (ℤ × (Fin n →₀ P ℤ d a a)) ≃ₗ[ℤ] P ℤ (d+1) a a :=
  .ofBijective _ (stepFamily_bijective ℤ d (.refl a) e)

lemma glue_one : glue e d (1,0) = 1 := by
  simp [glue, stepFamily, cls_refl]

lemma glue_single (i : Fin n) (x : P ℤ d a a) :
    glue e d (0,Finsupp.single i x) = step ℤ d (gen e i) x := by
  simp [glue, stepFamily, gen]

def nextBasis : Basis (Unit ⊕ (Fin n × r.ι)) ℤ (P ℤ (d+1) a a) :=
  ((Basis.singleton _ _).prod
    ((Finsupp.basis fun _ => r.basis).reindex (Equiv.sigmaEquivProd _ _))).map (glue e d)

lemma next_one : r.nextBasis e (.inl ()) = 1 := by
  simp [nextBasis, glue_one]

lemma next_step (i j) :
    r.nextBasis e (.inr (i,j)) = step ℤ d (gen e i) (r.basis j) := by
  simp [nextBasis, glue_single]

lemma next_aug (x) : (r.nextBasis e).repr x (.inl ()) = aug x := by
  have : (r.nextBasis e).coord (.inl ()) = aug := by
    apply (r.nextBasis e).ext
    rintro (⟨⟩ | ⟨i,j⟩)
    · simp only [Basis.coord_apply, Basis.repr_self]
      rw [next_one, ← cls_refl, aug_cls]
      simp
    · simp only [Basis.coord_apply, Basis.repr_self]
      simp [next_step, step_aug]
  exact LinearMap.congr_fun this x

lemma next_coord (i j k) (x) :
    (r.nextBasis e).repr (step ℤ d (gen e i) x) (.inr (j,k)) =
    if i = j then r.basis.repr x k else 0 := by
  rw [← glue_single, nextBasis, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Basis.prod_repr_inr, Basis.repr_reindex_apply,
    Finsupp.basis_repr]
  change r.basis.repr ((Finsupp.single i x) j) k = _
  rw [Finsupp.single_apply]
  split
  · rfl
  · simp

def nextRungs : Rungs a (d+1) where
  ι := .sum .one (.prod (.fin n) r.ι)
  h := {
    wt := Sum.elim (fun _ => 0) (fun j => r.h.wt j.2 + 1)
    base := .inl ()
    base_wt := rfl
    depth := r.h.depth + 1
    wt_le := by
      rintro (_ | ⟨_,_⟩)
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (r.h.wt_le _) }
  basis := r.nextBasis e
  small := congrArg (·+1) r.small
  root := r.next_one e
  augment := r.next_aug e
  tri g i := by
    rintro (⟨⟩ | ⟨k,l⟩) le
    · exact tri_aug (r.next_aug e) g i
    rcases i with _ | ⟨i,j⟩
    · exact False.elim (Nat.not_succ_le_zero _ le)
    erw [next_step, step_append, next_coord, r.tri _ _ _ (Nat.le_of_succ_le_succ le)]
    rw [← ite_and]
    congr 1
    rw [Sum.inr.injEq, Prod.mk.injEq]

include e in
lemma all (d : ℕ) : Nonempty (Rungs a d) := by
  induction d with
  | zero => exact first
  | succ d ih =>
    obtain ⟨r⟩ := ih
    exact ⟨r.nextRungs e⟩

end Rungs

namespace Desk
variable (D : Desk)

public def rungs : Rungs D.src D.d := Classical.choice <| by
  obtain ⟨_,⟨e⟩⟩ := curve_exists_loop_iso D.X D.inc D.src
  exact Rungs.all e _

public section

abbrev ι := D.rungs.ι
abbrev height := D.rungs.h

variable (R : Type) [CommRing R]

abbrev L := P R D.d D.src D.src

def basis : Basis D.ι R (D.L R) :=
  (D.rungs.basis.baseChange R).map (isBaseChange ℤ _ R _ _).equiv

lemma basis_apply (i) : D.basis R i = extend R (D.rungs.basis i) := by
  rw [basis, Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]

lemma basis_int : D.basis ℤ = D.rungs.basis := by
  ext; rw [basis_apply, extend_id]

lemma basis_base : D.basis R D.height.base = 1 := by
  rw [basis_apply, D.rungs.root, extend_one]

lemma repr_extend (x : D.L ℤ) (i) :
    (D.basis R).repr (extend R x) i = (D.rungs.basis.repr x i : R) := by
  conv_lhs => rw [← D.rungs.basis.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, ← D.basis_apply]
  simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

variable {R}

@[expose] def display (f : D.L R →ₗ[R] D.L R) : Matrix D.ι D.ι R :=
  Matrix.of fun i j => (D.basis R).repr (f (D.basis R i)) j

lemma display_apply (f : D.L R →ₗ[R] D.L R) (i j) :
    D.display f i j = (D.basis R).repr (f (D.basis R i)) j := rfl

lemma sum_display (f : D.L R →ₗ[R] D.L R) {M : Type} [AddCommGroup M] [Module R M]
    (i) (u : D.L R →ₗ[R] M) :
    ∑ j, D.display f i j • u (D.basis R j) = u (f (D.basis R i)) := by
  simp_rw [display_apply, ← map_smul]
  rw [← map_sum, Basis.sum_repr]

lemma display_mul (f g : D.L R →ₗ[R] D.L R) :
    D.display f * D.display g = D.display (g.comp f) := by
  ext i j; rw [Matrix.mul_apply]
  exact D.sum_display f i (((D.basis R).coord j).comp g)

lemma display_id : D.display (R := R) .id = 1 := by
  ext i j; simp [display_apply, Matrix.one_apply, Finsupp.single_apply]

lemma display_cast (f : D.L ℤ →ₗ[ℤ] D.L ℤ) (g : D.L R →ₗ[R] D.L R)
    (h : ∀ x, extend R (f x) = g (extend R x)) :
    (D.display f).castInt R = D.display g := by
  ext i j
  rw [Matrix.castInt_apply, display_apply, display_apply, D.basis_apply R, ← h, repr_extend,
    D.basis_int]

private def sway : Loop D.src →* Matrix D.ι D.ι ℤ where
  toFun g := D.display (append (Loop.arc g)).toLinearMap
  map_one' := by
    rw [← D.display_id]
    congr 1
    ext; simp
  map_mul' f g := by
    rw [display_mul]
    congr 1
    ext; simp [Path.Homotopic.Quotient.trans_assoc]

/-- Right action on the path algebra. -/
def frame : Loop D.src →* D.height.Frame :=
  Height.lift D.sway fun g i j le => by
    change (D.basis ℤ).repr (append _ (D.basis ℤ i)) j = _
    rw [D.basis_int]
    exact D.rungs.tri _ _ _ le

lemma frame_display (g) :
    (D.frame g).mat = D.display (append (Loop.arc g)).toLinearMap := by
  rfl

lemma frame_cast (R : Type) [CommRing R] (g) :
    (D.frame g).mat.castInt R = D.display (append (Loop.arc g)).toLinearMap := by
  rw [frame_display]
  apply display_cast
  intro
  simp [append_apply, extend_comp]

end
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
