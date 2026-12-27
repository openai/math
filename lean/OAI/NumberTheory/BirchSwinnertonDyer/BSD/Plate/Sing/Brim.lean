module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Two elementary dévissage lemmas for Betti groups

* Finite coefficient maps are jointly detected on cyclic
  prime-power coefficients.
* For finite coefficients, vanishing reduces to prime coefficients;
  and if vanishing is known, one degree lower lift to compatible systems.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

variable {X M : Type} [TopologicalSpace X] [AddCommGroup M]

private lemma sum_bCoeff_apply {N : Type} [AddCommGroup N] {I : Type}
    (s : Finset I) (f : I → M →+ N) (a : Betti X M) :
    bCoeff X (∑ i ∈ s, f i) a = ∑ i ∈ s, bCoeff X (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, bCoeff_add, ← ih]; rfl

/-- Joint detection on cyclic coefficients. -/
theorem bCoeff_joint_primePow [Finite M] (a b : Betti X M)
    (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (u : M →+ ZMod (p^n)),
      bCoeff X u a = bCoeff X u b) : a = b := by
  classical
  obtain ⟨I,_,p,hp,e,⟨v⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite M
  let A (i) := ZMod (p i ^ e i)
  let g : M ≃+ (∀ i, A i) := v.trans (DirectSum.addEquivProd A)
  let t (i) := (Pi.evalAddMonoidHom A i).comp g.toAddMonoidHom
  let s (i) := g.symm.toAddMonoidHom.comp (AddMonoidHom.single A i)
  have id : ∑ i, (s i).comp (t i) = AddMonoidHom.id M := by
    ext x
    rw [AddMonoidHom.finsetSum_apply]
    change ∑ i, g.symm (Pi.single i (g x i)) = x
    rw [← map_sum, Finset.univ_sum_single, g.symm_apply_apply]
  rw [← (Betti X M).id_apply a, ← (Betti X M).id_apply b, ← bCoeff_id,
    ← id,sum_bCoeff_apply,sum_bCoeff_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : Fact (p i).Prime := ⟨hp i⟩
  rw [← bCoeff_bCoeff, ← bCoeff_bCoeff (s i), h (p i) (e i)]

private lemma zmod_ses (m n : ℕ) (hm : 0 < m) :
    ∃ f : ZMod n →+ ZMod (m*n),
      Function.Injective f ∧
      Function.Exact f (ZMod.castHom (dvd_mul_right m n) (ZMod m)) := by
  let u : ℤ →+ ZMod (m*n) :=
    (Int.castAddHom _).comp (AddMonoidHom.mulLeft (m : ℤ))
  have hu : u n = 0 := by
    change (Int.cast ((m:ℤ)*n) : ZMod (m*n)) = 0
    rw [← Nat.cast_mul, Int.cast_natCast, ZMod.natCast_self]
  refine ⟨ZMod.lift n ⟨u,hu⟩, (ZMod.lift_injective _).mpr ?_,?_⟩
  · intro i hi
    change (Int.cast ((m:ℤ) * i) : ZMod (m*n)) = 0 at hi
    rw [CharP.intCast_eq_zero_iff _ (m*n),Nat.cast_mul] at hi
    exact (CharP.intCast_eq_zero_iff _ n _).mpr ((mul_dvd_mul_iff_left (by positivity)).mp hi)
  · intro x
    constructor
    · obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast, CharP.intCast_eq_zero_iff _ m]
      rintro ⟨j,rfl⟩
      exact ⟨j,ZMod.lift_coe _ _ _⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
      rw [ZMod.lift_coe]
      dsimp [u]
      simp

variable {p : ℕ} [Fact p.Prime] {i : ℤ}

private lemma co_ses (n : ℕ) :
    ∃ f : ZMod p →+ ZMod (p^(n+1)),
      Function.Injective f ∧ DG.SES (coeff X f) (coeff X
        (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p^n))).toAddMonoidHom) := by
  obtain ⟨f,h,k⟩ := zmod_ses (p^n) p (pow_pos (Fact.out (p := p.Prime)).pos n)
  exact ⟨f,h,coeff_injective _ _ h,coeff_exact _ _ _ k,
    coeff_surjective _ _ (ZMod.castHom_surjective (pow_dvd_pow p n.le_succ))⟩

theorem vanishes_primePow (h : (Betti X (ZMod p)).Vanishes i)
    (n : ℕ) : (Betti X (ZMod (p^n))).Vanishes i := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro a _
    rw [← (Betti X (ZMod 1)).id_apply a, ← bCoeff_id,
      show AddMonoidHom.id (ZMod 1) = 0 from Subsingleton.elim .., bCoeff_zero]
    rfl
  | succ n ih =>
    obtain ⟨_,_,s⟩ := co_ses (X := X) (p := p) n
    exact DG.Vanishes.of_exact₀ s.les.middle h ih

theorem vanishes_finite [Finite M]
    (h : ∀ p : ℕ, [Fact p.Prime] → (Betti X (ZMod p)).Vanishes i) :
    (Betti X M).Vanishes i :=
  fun _ ha => bCoeff_joint_primePow _ _ (fun p _ n u => by
    rw [map_zero]
    exact vanishes_primePow (h p) n ((bCoeff X u).deg₀ ha))

private lemma extend_sequence {A : ℕ → Type}
    (f : ∀ n, A (n+1) → A n) (h : ∀ n, Function.Surjective (f n))
    (n) (a : A n) :
    ∃ b : ∀ m, A m, b n = a ∧ ∀ m, f m (b (m+1)) = b m := by
  induction n generalizing A with
  | zero =>
    choose g hg using h
    exact ⟨Nat.rec a g,rfl,fun m => hg m _⟩
  | succ n ih =>
    obtain ⟨b,h₁,h₂⟩ := ih (A := fun m => A (m+1)) (fun m => f _) (fun _ => h _) a
    exact ⟨(fun m => Nat.casesOn m (f 0 (b 0)) b),h₁,
      fun m => by cases m; rfl; exact h₂ _⟩

theorem compatible_lift_of_inj
    (h : ∀ {Y : Type} [AddCommGroup Y] {f : ZMod p →+ Y},
      Function.Injective f → ∀ {x}, (Betti X (ZMod p)).Deg (i+1) x →
        bCoeff X f x = 0 → x = 0)
    {n} {a : Betti X (ZMod (p^n))}
    (ha : (Betti X (ZMod (p^n))).Deg i a) :
    ∃ b : ∀ m : ℕ, Betti X (ZMod (p^m)), b n = a ∧
      ∀ m, bCoeff X (ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p^m))).toAddMonoidHom
        (b (m+1)) = b m := by
  let f (m) := bCoeff X (ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p^m))).toAddMonoidHom
  have k (m) : Function.Surjective ((f m).slice i) := by
    obtain ⟨_,hf,s⟩ := co_ses (X := X) (p := p) m
    intro y
    apply (DG.exact_sliceMap s.les.right i i (i+1) (add_zero _) rfl y).mp
    exact Subtype.ext (h hf (s.δ.deg (DG.mem_slice.mp y.prop)) (s.les.left.apply_apply_eq_zero _))
  obtain ⟨b,h₁,h₂⟩ := extend_sequence (A := fun m => (Betti X (ZMod (p^m))).slice i)
    (fun m => (f m).slice i) k n ⟨a,ha⟩
  exact ⟨fun m => b m, congrArg Subtype.val h₁, fun m => congrArg Subtype.val (h₂ m)⟩

theorem compatible_lift (h : (Betti X (ZMod p)).Vanishes (i+1))
    {n} {a : Betti X (ZMod (p^n))}
    (ha : (Betti X (ZMod (p^n))).Deg i a) :
    ∃ b : ∀ m : ℕ, Betti X (ZMod (p^m)), b n = a ∧
      ∀ m, bCoeff X (ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p^m))).toAddMonoidHom
        (b (m+1)) = b m :=
  compatible_lift_of_inj (by intro _ _ _ _ _ d _; exact h d) ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
