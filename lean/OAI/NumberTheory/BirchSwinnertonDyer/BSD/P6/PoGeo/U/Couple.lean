module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Series.Series

/-!
# Algebraic padding calculus

Combine two principal opens. Control partial derivatives in the
coordinate algebra. Thus one can combine spanning sets for volume
classes mod total derivatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
open CategoryTheory Common Plate
open MvPolynomial hiding eval
variable {K : Type} [Field K] {d e : ℕ}
variable (f : Poly (Fin d) K) (g : Poly (Fin e) K)

/-- Separated variables. -/
def couple := Poly.of (rename (Fin.castAdd e) f.val * rename (Fin.natAdd d) g.val)

lemma couple_degree : (couple f g).degree ≤ f.degree + g.degree := by
  rw [couple, Poly.degree, Poly.val_of]
  exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_rename_le ..) (totalDegree_rename_le ..))

private lemma unit_iff {S : Type} [CommRing S] (a : K →+* S) (p : Fin (d+e) → S) :
    IsUnit (((couple f g).bc a).eval p) ↔
      IsUnit ((f.bc a).eval (p ∘ Fin.castAdd e)) ∧ IsUnit ((g.bc a).eval (p ∘ Fin.natAdd d)) := by
  rw [Poly.eval_bc, Poly.eval_bc, Poly.eval_bc, couple, Poly.val_of,
    eval₂_mul, eval₂_rename, eval₂_rename]
  exact IsUnit.mul_iff

private def toPair : U (couple f g) ⟶ (U f).prod (U g) where
  hom :=
    { app := fun a p =>
        (⟨_, ((unit_iff _ _ _ _).mp p.2).1⟩, ⟨_, ((unit_iff _ _ _ _).mp p.2).2⟩)
      naturality := by intros; rfl }

lemma couple_iso : Nonempty (U (couple f g) ≅ (U f).prod (U g)) := by
  suffices IsIso (toPair f g) from ⟨asIso (toPair f g)⟩
  rw [QP.isIso_iff, Sch.isIso_iff_app]
  intro S _ a
  constructor
  · intro x y e
    refine Subtype.ext (funext fun i => ?_)
    cases i using Fin.addCases with
    | left i => exact congr($(e).1.val i)
    | right j => exact congr($(e).2.val j)
  · rintro ⟨x,y⟩
    let z := Fin.append x.val y.val
    have hx : z ∘ Fin.castAdd e = x.val := by ext; simp [z]
    have hy : z ∘ Fin.natAdd d = y.val := by ext; simp [z]
    refine ⟨⟨z, ?_⟩, Prod.ext (Subtype.ext hx) (Subtype.ext hy)⟩
    rw [unit_iff,hx,hy]
    exact ⟨x.2,y.2⟩

private def left : Reg f →ₐ[K] Reg (couple f g) :=
  (U f).space.evalPts ((toPair f g).hom.app _ (U (couple f g)).space.gpt).1

private def right : Reg g →ₐ[K] Reg (couple f g) :=
  (U g).space.evalPts ((toPair f g).hom.app _ (U (couple f g)).space.gpt).2

lemma gpt_x (i) : (U f).space.gpt.val i = x f i := by
  rw [← eval_x, Sch.eval_gpt]; rfl

private lemma left_x (i) : left f g (x f i) = x (couple f g) (Fin.castAdd e i) := by
  erw [left, eval_x]
  exact gpt_x ..

private lemma right_x (i) : right f g (x g i) = x (couple f g) (Fin.natAdd d i) := by
  erw [right, eval_x]
  exact gpt_x ..

lemma map_eval (k : Fin d → Fin e) (a : Reg f →ₐ[K] Reg g)
    (h : ∀ i, a (x f i) = x g (k i)) (P) :
    a (eval f P) = eval g (rename k P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]

lemma deriv_map (a : Reg f →ₐ[K] Reg g)
    (D : Derivation K (Reg f) (Reg f)) (E : Derivation K (Reg g) (Reg g))
    (h : ∀ i, E (a (x f i)) = a (D (x f i))) (z) :
    E (a z) = a (D z) := by
  have on (P) : E (a (eval f P)) = a (D (eval f P)) := by
    induction P using MvPolynomial.induction_on <;> simp [*,Derivation.leibniz]
  obtain ⟨n,P,e⟩ := fraction _ z
  have w : eval f P = z * eval f (f.val ^ n) := by
    rw [e, map_pow]
    rw [← den, mul_assoc, ← mul_pow, inv_den, one_pow, mul_one]
  have eqn := on P
  rw [w, map_mul, E.leibniz, on, D.leibniz] at eqn
  simp only [smul_eq_mul, map_add, map_mul, add_right_inj] at eqn
  have unit : IsUnit (a (eval f (f.val ^ n))) := by
    rw [map_pow]
    exact ((isUnit_den f).pow _).map a
  exact unit.mul_left_cancel eqn

lemma diff_map (k : Fin d → Fin e) (a : Reg f →ₐ[K] Reg g)
    (h : ∀ i, a (x f i) = x g (k i)) (inj : Function.Injective k) (i y) :
    diff g (k i) (a y) = a (diff f i y) := by
  apply deriv_map
  intro j
  rw [h, diff_x, diff_x]
  by_cases hij : i = j <;> simp [inj.eq_iff, hij]

lemma diff_map_zero (k : Fin d → Fin e) (a : Reg f →ₐ[K] Reg g)
    (h : ∀ i, a (x f i) = x g (k i)) (j) (hne : ∀ i, j ≠ k i) (y) :
    diff g j (a y) = 0 := by
  have h' : ∀ i, diff g j (a (x f i)) = a ((0 : Derivation K (Reg f) (Reg f)) (x f i)) := by
    simp [h,hne]
  simpa using deriv_map f g a _ _ h' y

private lemma disjoint (i : Fin d) (j : Fin e) : Fin.castAdd e i ≠ Fin.natAdd d j := by
  intro h
  have : i.val = d + j.val := congrArg Fin.val h
  omega

private def both : Reg f →ₗ[K] Reg g →ₗ[K] Reg (couple f g) :=
  (LinearMap.mul K _).compl₁₂ (left f g).toLinearMap (right f g).toLinearMap

private lemma both_eq (y z) : both f g y z = left f g y * right f g z := rfl

private lemma diff_both_cast (i y z) :
    diff (couple f g) (Fin.castAdd e i) (both f g y z) = both f g (diff f i y) z := by
  rw [both_eq, both_eq, Derivation.leibniz, diff_map _ _ _ _ (left_x f g) (Fin.castAdd_injective _ _),
    diff_map_zero _ _ _ _ (right_x f g) _ (disjoint _), smul_zero, zero_add, smul_eq_mul, mul_comm]

private lemma diff_both_add (j y z) :
    diff (couple f g) (Fin.natAdd d j) (both f g y z) = both f g y (diff g j z) := by
  rw [both_eq, both_eq, Derivation.leibniz, diff_map _ _ _ _ (right_x f g)
    (Fin.natAdd_injective _ _),
    diff_map_zero _ _ _ _ (left_x f g) _ (fun _ => (disjoint _ _).symm),
    smul_zero, add_zero, smul_eq_mul]

private lemma both_mul (x y x' y') : both f g (x*x') (y*y') =
    both f g x y * both f g x' y' := by
  simp only [both_eq, map_mul]; ring

private lemma both_pow (x y n) : both f g (x ^ (n : ℕ)) (y^n) = both f g x y ^ n := by
  simp [both_eq, mul_pow]

private lemma both_eval (P Q) : both f g (eval f P) (eval g Q) =
    eval (couple f g) (rename (Fin.castAdd e) P * rename (Fin.natAdd d) Q) := by
  rw [both_eq, map_mul, map_eval _ _ _ _ (left_x f g), map_eval _ _ _ _ (right_x f g)]

private lemma both_den : both f g (den f) (den g) = den (couple f g) := by
  rw [den,den,both_eval, den,
    show (couple f g).val = _ from Poly.val_of _]

private lemma both_inv : both f g (inv f) (inv g) = inv (couple f g) := by
  apply (isUnit_den _).mul_left_cancel
  rw [den_inv, ← both_den, ← both_mul, den_inv, den_inv, both_eq]
  simp

private lemma span_both (M : Submodule K (Reg (couple f g))) (h : ∀ y z, both f g y z ∈ M) :
    M = ⊤ := by
  have aux (P y z) : eval (couple f g) P * both f g y z ∈ M := by
    induction P using MvPolynomial.induction_on generalizing y z with
    | C a =>
      rw [eval_C, ← Algebra.smul_def]
      exact M.smul_mem _ (h ..)
    | add _ _ a b => rw [map_add, add_mul]; exact M.add_mem (a ..) (b ..)
    | mul_X _ k ih =>
      rw [map_mul, eval_X, mul_assoc]
      cases k using Fin.addCases with
      | left i =>
        convert ih (x f i * y) z using 2
        rw [both_eq, both_eq, map_mul, left_x, mul_assoc]
      | right j =>
        convert ih y (x g j * z) using 2
        rw [both_eq, both_eq, map_mul, right_x, mul_left_comm]
  refine top_unique ?_
  intro y _
  obtain ⟨n,P,rfl⟩ := fraction _ y
  rw [← both_inv, ← both_pow]
  exact aux ..

/-- Spanning modulo total derivatives. -/
def Generates (s : Set (Reg f)) : Prop :=
  ∀ M : Submodule K (Reg f), (∀ i z, diff f i z ∈ M) → s ⊆ M → M = ⊤

/-- Zero modulo total derivatives. -/
def ExactD (x : Reg f) : Prop :=
  ∀ M : Submodule K (Reg f), (∀ i z, diff f i z ∈ M) → x ∈ M

lemma couple_exact (h : ExactD g (inv g)) : ExactD (couple f g) (inv _) := by
  intro M ex
  rw [← both_inv]
  exact h (M.comap (both f g (inv f))) (fun j z =>
    (show both _ _ _ _ ∈ M from by rw [← diff_both_add]; exact ex ..))

private lemma generate_couple {s : Set (Reg f)} {t : Set (Reg g)} {u : Set (Reg (couple f g))}
    (hs : Generates _ s) (ht : Generates _ t) (h : ∀ y ∈ s, ∀ z ∈ t, both f g y z ∈ u) :
    Generates _ u := by
  intro M ex hu
  apply span_both
  intro y z
  change z ∈ M.comap (both f g y)
  rw [ht (M.comap (both f g y))]
  · trivial
  · intro i z
    rw [Submodule.mem_comap, ← diff_both_add]
    exact ex ..
  · intro z hz
    change y ∈ M.comap ((both f g).flip z)
    rw [hs (M.comap ((both f g).flip z))]
    · trivial
    · intro i y
      rw [Submodule.mem_comap, LinearMap.flip_apply, ← diff_both_cast]
      exact ex ..
    · exact fun y hy => hu (h _ hy _ hz)

/-- Generated by the pole form alone. -/
def Simple : Prop := Generates f {inv f}

lemma simple_couple (hs : Simple f) (ht : Simple g) : Simple (couple f g) :=
  generate_couple _ _ hs ht (by simpa using both_inv f g)

/-- Generated by polynomials of degree ≤ b times the cube of the inverse. -/
def Score (b : ℕ) : Prop :=
  Generates f {z | ∃ P, P.totalDegree ≤ b ∧ eval f P * inv f ^ 3 = z}

lemma score_couple (b c : ℕ) (hs : Score f b) (ht : Score g c) :
    Score (couple f g) (b+c) := by
  apply generate_couple _ _ hs ht
  rintro _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩
  rw [both_mul, both_pow, both_inv, both_eval]
  exact ⟨_, (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_rename_le ..).trans hP) ((totalDegree_rename_le ..).trans hQ)), rfl⟩

/-- Same open, new pole. -/
def thicken (n : ℕ) := Poly.of (f.val ^ (n+1))

variable (n : ℕ)

private lemma unit_thicken {S : Type} [CommRing S] (a : K →+* S) (p : Fin d → S) :
    IsUnit (((thicken f n).bc a).eval p) ↔ IsUnit ((f.bc a).eval p) := by
  rw [Poly.eval_bc, Poly.eval_bc, thicken, Poly.val_of, eval₂_pow]
  exact isUnit_pow_iff (Nat.succ_ne_zero n)

private def thin : U (thicken f n) ⟶ U f :=
  ⟨{ app := fun a p => ⟨p.1, (unit_thicken ..).mp p.2⟩, naturality := by intros; rfl }⟩

lemma thicken_iso : Nonempty (U (thicken f n) ≅ U f) := by
  suffices IsIso (thin f n) from ⟨asIso (thin f n)⟩
  rw [QP.isIso_iff, Sch.isIso_iff_app]
  intro S _ a
  exact ⟨fun _ _ e => Subtype.ext (congr($(e).val)),
    fun p => ⟨⟨p.1, (unit_thicken ..).mpr p.2⟩, rfl⟩⟩

private def fat : Reg f →ₐ[K] Reg (thicken f n) :=
  (U f).space.evalPts ((thin f n).hom.app _ (U _).space.gpt)

private lemma fat_x (i) : fat f n (x f i) = x (thicken f n) i := by
  erw [fat, eval_x]
  exact gpt_x ..

private lemma fat_eval (P) : fat f n (eval f P) = eval (thicken f n) P := by
  rw [map_eval _ _ id _ (fat_x f n), rename_id]; rfl

private lemma fat_inv_pow :
    fat f n (inv f ^ (n+1)) = inv (thicken f n) := by
  apply (isUnit_den _).mul_left_cancel
  rw [den_inv, den, ← fat_eval,
    show (thicken f n).val = _ from Poly.val_of _, map_pow, ← den,
    ← map_mul, ← mul_pow, den_inv, one_pow, map_one]

lemma score_thicken (b : ℕ)
    (h : Generates f {z | ∃ P, P.totalDegree ≤ b ∧ eval f P * inv f ^ ((n+1)*3) = z}) :
    Score (thicken f n) b := by
  intro M ex hu
  have e : M.comap (fat f n).toLinearMap = ⊤ := by
    apply h
    · intro i y
      change fat f n _ ∈ M
      rw [← diff_map _ _ id _ (fat_x f n) Function.injective_id]
      exact ex ..
    · rintro _ ⟨P,hP,rfl⟩
      change fat f n _ ∈ M
      rw [map_mul, pow_mul, map_pow, fat_inv_pow, fat_eval]
      exact hu ⟨P,hP,rfl⟩
  refine top_unique ?_
  intro z _
  obtain ⟨k,P,rfl⟩ := fraction _ z
  rw [← fat_eval, ← fat_inv_pow, ← map_pow, ← map_mul]
  change _ ∈ M.comap (fat f n).toLinearMap
  rw [e]
  trivial

lemma raise_fraction (P) {m k : ℕ} (h : m ≤ k) :
    eval f (P * f.val ^ (k-m)) * inv f ^ k = eval f P * inv f ^ m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, map_mul, map_pow, ← den, mul_assoc, add_comm m, pow_add,
    ← mul_assoc _ _ (inv f ^ m), ← mul_pow, den_inv, one_pow, one_mul]

private lemma finite_derivatives [CharZero K] (M : Submodule K (Reg f))
    (ex : ∀ i z, diff f i z ∈ M) :
    Module.Finite K (Reg f ⧸ M) := by
  have ad (P) : eval f P ∈ Algebra.adjoin K (Set.range (x f)) := by
    induction P using MvPolynomial.induction_on with
    | C => rw [eval_C]; exact Subalgebra.algebraMap_mem ..
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul_X _ i a =>
      rw [map_mul, eval_X]
      exact mul_mem a (Algebra.subset_adjoin ⟨_,rfl⟩)
  refine Root.Series.finite_quotient (x f) (diff f) (diff_x f) M.mkQ M.mkQ_surjective
    (fun i z => (Submodule.Quotient.mk_eq_zero _).mpr (ex i z))
    (q := den f ^ 2) (F := inv f) (pow_mem (ad f.val) 2) (by rw [← mul_pow,den_inv,one_pow]) ?_
  intro y
  obtain ⟨k,P,rfl⟩ := fraction _ y
  exact ⟨k, _, ad _, (mul_comm ..).trans (raise_fraction f P (by omega))⟩

theorem exists_score [CharZero K] : ∃ n b, Score (thicken f n) b := by
  classical
  let M : Submodule K (Reg f) :=
    Submodule.span K {y | ∃ i z, diff f i z = y}
  have := finite_derivatives f M (fun i z => Submodule.subset_span ⟨_,_,rfl⟩)
  let B := Module.Free.chooseBasis K (Reg f ⧸ M)
  choose y hy using fun i => M.mkQ_surjective (B i)
  choose k P e using fun i => fraction f (y i)
  let n := Finset.univ.sup k
  let Q i := P i * f.val ^ ((n+1)*3 - k i)
  refine ⟨n, Finset.univ.sup (fun i => (Q i).totalDegree), score_thicken _ _ _ ?_⟩
  intro L ex hu
  have h : M ≤ LinearMap.ker L.mkQ := by
    rw [Submodule.ker_mkQ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,z,rfl⟩
    exact ex i z
  have v : M.liftQ L.mkQ h = 0 := by
    refine B.ext fun i => ?_
    rw [← hy]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    apply hu
    refine ⟨Q i, Finset.le_sup (f := fun i => (Q i).totalDegree) (Finset.mem_univ i), ?_⟩
    rw [e]
    exact raise_fraction f _ ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans (by unfold n; omega))
  exact top_unique fun y _ => (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun v (M.mkQ y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
