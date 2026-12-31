module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.SkyMap
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.Products.UltraPack
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-! # Integral comparison -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space RAdic T.Products

variable {X Y : Over (spec ℂ)} [IsScheme X.left] [IsScheme Y.left]
    [Concrete] [LocalAn]
    {ℓ : ℕ} [Fact ℓ.Prime]
    {i j k : ℕ}

variable (p : T.Products (An X))

def raw (ℓ : ℕ) [Fact ℓ.Prime] (p : T.Products (An X)) (i) :
    (co etale ℓ X.left i).lim →+ (T (An X) (Ints ℓ)).H i :=
  p.assemble.comp (.pi fun n => (cmp X (Res ℓ n) i).comp ((co etale ℓ X.left i).π n))

lemma raw_eval (x) :
    raw ℓ p i x = p.assemble (fun n => cmp X (Res ℓ n) i (x.val n)) := rfl

lemma raw_pull (q : T.Products (An Y)) (f : Y ⟶ X) (i x) :
    (T.pull _ (An.continuous f)).H i (raw ℓ p i x) =
      raw ℓ q i ((intPull etale ℓ f.left i).lim x) := by
  rw [raw_eval,raw_eval,← p.assemble_pull q]
  exact congrArg _ (funext fun n => pull_cmp f _ i (x.val n))

lemma raw_anti (q : T.Products (An Y)) {f : Y.left ⟶ X.left}
    (w : f ≫ X.hom = Y.hom ≫ sp (starRingEnd ℂ)) (i x) :
    (T.pull _ (An.continuous_anti f w)).H i (raw ℓ p i x) =
      raw ℓ q i ((intPull etale ℓ f i).lim x) := by
  rw [raw_eval,raw_eval,← p.assemble_pull q]
  exact congrArg _ (funext fun n => anti_cmp w _ i (x.val n))

lemma raw_cup (e : i+j=k) (x y) :
    raw ℓ p k ((intCup etale ℓ X.left e).lim x y) =
    (T.pair _ (intsMul ℓ)).H e (raw ℓ p i x) (raw ℓ p j y) := by
  rw [raw_eval,raw_eval,raw_eval,← p.assemble_pair]
  exact congrArg _ (funext fun n => cmp_pair X (resMul ℓ n) e (x.val n) (y.val n))

lemma raw_one (a : ℤ_[ℓ]) :
    raw ℓ p 0 (a • intOne etale ℓ X.left) =
    T.unit (An X) (Ints ℓ) ⟨a⟩ := by
  let m := ((Adic.unit ℓ etale X.left).enter).comp
    (Adic.gammaConst etale X.left (Tower.scalar ℓ))
  change raw ℓ p 0 (a • m.lim (Tower.scalarOne ℓ)) = _
  rw [← map_smul,raw_eval,← p.assemble_unit]
  refine congrArg _ (funext fun n => ?_)
  change cmp X _ _ (m.app n ((a • Tower.scalarOne ℓ).val n)) = _
  rw [Tower.scalar_val]
  exact cmp_unit X (Res ℓ n) _

lemma raw_mod (i x) :
    (T.coeff _ (Ultra.modPow 0).toAddMonoidHom).H i (raw ℓ p i x) =
    cmp X (Res ℓ 0) i (x.val 0) := by
  refine p.assemble_mod (fun n => cmp X (Res ℓ n) i (x.val n)) ?_
  intro n
  induction n with
  | zero =>
    have m : (Ultra.reduce (ℓ := ℓ) 0).toAddMonoidHom = .id _ :=
      Ab.residue_ext (map_one (Ultra.reduce (ℓ := ℓ) 0))
    rw [m,T.coeff_id,Cx.Hom.id_H]
    rfl
  | succ n ih =>
    let a := EtaleTheory.Ab.residueCast (pow_dvd_pow ℓ (Nat.le_succ (n+1)))
    have m : (Ultra.reduce (ℓ := ℓ) (n+1)).toAddMonoidHom =
        (Ultra.reduce n).toAddMonoidHom.comp a.toAddMonoidHom :=
      Ab.residue_ext ((map_one (Ultra.reduce (ℓ := ℓ) (n+1))).trans (map_one ((Ultra.reduce n).comp a)).symm)
    rw [m, ← T.coeff_coeff (B := Res ℓ n), coeff_cmp]
    have b : (Sh.constMap etale X.left a.toAddMonoidHom).H i (x.val (n+1)) = x.val n :=
      x.compat n
    rw [b]
    exact ih

abbrev CAb := EtaleTheory.Ab.of (ULift.{1} ℂ)

def mulC : CAb →+ CAb →+ CAb := bi (· * ·) add_mul mul_add

variable (ℓ) [Algebra ℚ_[ℓ] ℂ]

def embed : (Ints ℓ).carrier →+* CAb :=
  ULift.ringEquiv.symm.toRingHom.comp <|
    (algebraMap ℚ_[ℓ] ℂ).comp ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).comp ULift.ringEquiv.toRingHom)

omit [Concrete] [LocalAn] in
lemma embed_injective : Function.Injective (embed ℓ) := by
  intro _ _ h
  apply ULift.ext
  exact PadicInt.ext ((algebraMap ℚ_[ℓ] ℂ).injective (congrArg ULift.down h))

/-- Integral comparison with complex coefficients. -/
def complexCmp (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ] (p : T.Products (An X)) (i) :
    (co etale ℓ X.left i).lim →+ (T (An X) CAb).H i :=
  ((T.coeff _ (embed ℓ).toAddMonoidHom).H i).comp (raw ℓ p i)

lemma complexCmp_pull (q : T.Products (An Y)) (f : Y ⟶ X) (i x) :
    (T.pull _ (An.continuous f)).H i (complexCmp ℓ p i x) =
    complexCmp ℓ q i ((intPull etale ℓ f.left i).lim x) := by
  simp only [complexCmp,AddMonoidHom.comp_apply,T.pull_coeff_H,raw_pull p q]

lemma complexCmp_anti (q : T.Products (An Y)) {f : Y.left ⟶ X.left}
    (w : f ≫ X.hom = Y.hom ≫ sp (starRingEnd ℂ)) (i x) :
    (T.pull _ (An.continuous_anti f w)).H i (complexCmp ℓ p i x) =
    complexCmp ℓ q i ((intPull etale ℓ f i).lim x) := by
  simp only [complexCmp,AddMonoidHom.comp_apply,T.pull_coeff_H,raw_anti p q]

lemma complexCmp_cup (e : i+j=k) (x y) :
    complexCmp ℓ p k ((intCup etale ℓ X.left e).lim x y) =
    (T.pair _ mulC).H e (complexCmp ℓ p i x) (complexCmp ℓ p j y) := by
  simp only [complexCmp,AddMonoidHom.comp_apply,raw_cup]
  exact (T.coeff_pair (An X) (intsMul ℓ) mulC _ _ _ (map_mul (embed ℓ))).H ..

lemma complexCmp_one (a : ℤ_[ℓ]) :
    complexCmp ℓ p 0 (a • intOne etale ℓ X.left) =
    T.unit (An X) CAb ⟨algebraMap ℚ_[ℓ] ℂ a⟩ := by
  rw [complexCmp,AddMonoidHom.comp_apply,raw_one,T.coeff_unit]
  rfl

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
