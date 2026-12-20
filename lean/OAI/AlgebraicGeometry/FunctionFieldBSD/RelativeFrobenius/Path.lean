module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Relative
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# A path lemma in an infinitesimal Frobenius fiber

To prove points indistinguishable by a derivative-zero function,
join them through one point over an infinitesimal algebra with enough
derivations. Use a group algebra of exponent p, whose grading
provides derivations. This avoids needing a global formula for
functions in the kernel of the de Rham differential.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FrobPath

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R]

section
open MonoidAlgebra


variable {M : Type} [CommGroup M]

private lemma velocity (d : Additive M →+ R) :
    ∃ φ : MonoidAlgebra R M →ₐ[R] DualNumber (MonoidAlgebra R M),
      ∀ b, (φ b).fst = b ∧ ∀ m, (φ b).snd.coeff m = d (.ofMul m) * b.coeff m := by
  classical
  let g : M →* DualNumber (MonoidAlgebra R M) :=
    { toFun := fun m => ⟨of R M m, d (.ofMul m) • of R M m⟩
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one _
        · simp
      map_mul' := by
        intro i j
        apply TrivSqZeroExt.ext
        · exact map_mul ..
        · change d (.ofMul (i * j)) • of R M (i * j) =
            of R M i * (d (.ofMul j) • of R M j) +
              (d (.ofMul i) • of R M i) * of R M j
          simp [add_smul, add_comm] }
  refine ⟨MonoidAlgebra.lift R _ _ g, fun b => ?_⟩
  induction b using MonoidAlgebra.induction_on with
  | of i =>
    rw [MonoidAlgebra.lift_of]
    refine ⟨rfl, fun m => ?_⟩
    change (d (.ofMul i) • of R M i).coeff m = d (.ofMul m) * (of R M i).coeff m
    by_cases hi : i = m <;> simp [MonoidAlgebra.of, hi]
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul r x hx => simp [hx, mul_left_comm]


private def ConstOver (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B] (b : B) : Prop :=
  ∀ φ ψ : B →ₐ[R] DualNumber B, (∀ x, (φ x).fst = x) → (∀ x, (ψ x).fst = x) → φ b = ψ b

private lemma comes_from [CharP R p] (hm : ∀ x : M, x ^ p = 1)
    (b : MonoidAlgebra R M) (hb : ConstOver R b) :
    ∃ r, algebraMap R _ r = b := by
  classical
  refine ⟨b.coeff 1, ?_⟩
  ext m
  change (Finsupp.single 1 (b.coeff 1)) m = _
  by_cases h : m = 1
  · subst m; simp
  rw [Finsupp.single_eq_of_ne h]
  let inst : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (n := p) (G := Additive M) (fun x => hm x.toMul)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p)
    (show Additive.ofMul m ≠ 0 from h)
  let c := ZMod.castHom (dvd_refl p) R
  obtain ⟨φ, hφ⟩ := velocity (c.toAddMonoidHom.comp l.toAddMonoidHom)
  obtain ⟨ψ, hψ⟩ := velocity (0 : Additive M →+ R)
  have := congrArg (fun z => z.snd.coeff m) (hb φ ψ (fun x => (hφ x).1) (fun x => (hψ x).1))
  rw [(hφ b).2, (hψ b).2] at this
  simpa [hl] using this.symm


private lemma path_algebra [CharP R p] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (e₀ e₁ : B →ₐ[R] R),
      (∀ b : B, ∃ r, algebraMap R B r = b^p) ∧
      (∀ x y : R, x^p = y^p → ∃ b, e₀ b = x ∧ e₁ b = y) ∧
      (∀ b, ConstOver R b → e₀ b = e₁ b) := by
  let M := rootsOfUnity p R
  have hm (m : M) : m ^ p = 1 := Subtype.ext m.property
  let B := MonoidAlgebra R M
  let e₀ : B →ₐ[R] R := MonoidAlgebra.lift R R M 1
  let e₁ : B →ₐ[R] R := MonoidAlgebra.lift R R M ((Units.coeHom R).comp M.subtype)
  have hi : Function.Injective (algebraMap R B) := fun x y h => by simpa using congrArg e₀ h
  have : CharP B p := charP_of_injective_ringHom hi _
  refine ⟨B, inferInstance, inferInstance, e₀, e₁, ?_, ?_, ?_⟩
  · intro b
    induction b using MonoidAlgebra.induction_on with
    | of m => exact ⟨1, by rw [← map_pow, hm, map_one, map_one]⟩
    | add x y hx hy =>
      exact ⟨hx.choose + hy.choose,
        by rw [map_add, hx.choose_spec, hy.choose_spec, add_pow_char]⟩
    | smul r x hx =>
      exact ⟨r^p * hx.choose,
        by rw [map_mul, map_pow, hx.choose_spec, Algebra.smul_def, mul_pow]⟩

  · intro x y h
    let z := 1 + (y - x)
    have hz : z ^ p = 1 := by rw [add_pow_char, sub_pow_char, one_pow, h, sub_self, add_zero]
    have hu : IsUnit z := (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (hz.symm ▸ isUnit_one)
    let m : M := ⟨hu.unit, show hu.unit ^ p = 1 from Units.ext hz⟩
    refine ⟨algebraMap R B (x - 1) + of R M m, ?_, ?_⟩
    · rw [map_add, e₀.commutes, MonoidAlgebra.lift_of]
      exact sub_add_cancel ..
    · rw [map_add, e₁.commutes, MonoidAlgebra.lift_of]
      change (x - 1) + (1 + (y - x)) = y
      abel
  · intro b hb
    obtain ⟨r, rfl⟩ := comes_from hm b hb
    exact (e₀.commutes r).trans (e₁.commutes r).symm

end


variable {X S Y : Scheme.{0}} {f : X ⟶ S}

/-- Relative differential of `g` vanishes in characteristic `p`. -/
@[expose] public def ConstantDual (p : ℕ) (f : X ⟶ S) (g : X ⟶ Y) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [CharP A p] (s : S.pt A)
    (x y : X.pt A[ε]),
    f.pt x = s.map (algebraMap _ _) →
    f.pt x = f.pt y →
    x.map (red A) = y.map (red A) →
    g.pt x = g.pt y

omit [Fact p.Prime] in
private lemma constant_eval (g : X ⟶ Y) (hg : ConstantDual p f g)
    {B : Type} [CommRing B] [Algebra R B] [IsLocalRing B] [CharP B p]
    (s : S.pt R) (x : X.pt B) (hx : f.pt x = s.map (algebraMap R B)) (z : Y.Raw) :
    ConstOver R ((g.pt x).eval z) := by
  intro φ ψ hφ hψ
  let t := s.map (algebraMap R B)
  have hbase (θ : B →ₐ[R] B[ε]) :
      f.pt (x.map θ.toRingHom) = t.map (algebraMap _ _) := by
    unfold t
    rw [Scheme.pt.pt_map, hx, Scheme.pt.map_map, Scheme.pt.map_map]
    apply congrArg s.map
    exact RingHom.ext θ.commutes
  have : IsLocalHom φ.toRingHom := ⟨fun b hb => by rw [← hφ b]; exact hb.map (red B)⟩
  have : IsLocalHom ψ.toRingHom := ⟨fun b hb => by rw [← hψ b]; exact hb.map (red B)⟩
  change φ.toRingHom _ = ψ.toRingHom _
  rw [← Scheme.pt.eval_map, ← Scheme.pt.eval_map, ← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
  refine congrArg (fun x => x.eval z) (hg t _ _ (hbase φ) ((hbase φ).trans (hbase ψ).symm) ?_)
  rw [Scheme.pt.map_map, Scheme.pt.map_map]
  exact congrArg x.map (RingHom.ext fun b => (hφ b).trans (hψ b).symm)


public lemma on_path (f : X ⟶ S) [Smooth f] (g : X ⟶ Y) (hg : ConstantDual p f g)
    [IsLocalRing R] [CharP R p]
    (x y : X.pt R) (hs : f.pt x = f.pt y)
    (h : x.map (frobenius R p) = y.map (frobenius R p)) :
    g.pt x = g.pt y := by
  obtain ⟨B, _, _, e₀, e₁, hb, hpair, hconst⟩ := path_algebra (R := R) (p := p)
  have hp (b : B) : algebraMap R B (e₀ b ^ p) = b ^ p := by
    obtain ⟨r, hr⟩ := hb b
    rw [← map_pow e₀, ← hr, e₀.commutes]
    rfl
  have hp0 := (Fact.out : p.Prime).ne_zero
  have he (e : B →ₐ[R] R) (r : R) : e.toRingHom (algebraMap R B r) = r := e.commutes r
  have surj (e : B →ₐ[R] R) : Function.Surjective e.toRingHom := fun r => ⟨_, he e r⟩
  have unit (b : B) (hu : IsUnit (e₀ b)) : IsUnit b :=
    (isUnit_pow_iff hp0).mp (hp b ▸ (hu.pow p).map (algebraMap R B))
  have := e₀.toRingHom.domain_nontrivial
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun b =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (e₀ b)).imp (unit b)
      (fun hu => unit (1 - b) (by rwa [map_sub, map_one]))

  have := IsLocalHom.of_surjective _ (surj e₀)
  have := IsLocalHom.of_surjective _ (surj e₁)
  have : IsLocalHom (frobenius R p) := ⟨fun _ => (isUnit_pow_iff hp0).mp⟩
  have : CharP B p := charP_of_injective_ringHom (Function.LeftInverse.injective (he e₀)) _
  have nil : RingHom.ker e₀.toRingHom ≤ nilradical B := by
    intro b (h : e₀ b = 0)
    exact (show IsNilpotent b from ⟨p, by rw [← hp, h, zero_pow hp0, map_zero]⟩)
  obtain ⟨z, _, hz⟩ := (f.smoothAt x.support).exists_chart_raw
  choose v hv₀ hv₁ using (fun i => hpair (x.eval (z i)) (y.eval (z i)) (by
    change frobenius R p _ = frobenius R p _
    rw [← Scheme.pt.eval_map, ← Scheme.pt.eval_map, h]))
  let s := (f.pt x).map (algebraMap R B)
  have hs' (e : B →ₐ[R] R) : s.map e.toRingHom = f.pt x := by
    unfold s
    rw [Scheme.pt.map_map, show e.toRingHom.comp _ = RingHom.id R from
      RingHom.ext (he e), Scheme.pt.map_id]
  obtain ⟨u, hx, hf, hv⟩ := hz.coord.lift_nil z (surj e₀) nil rfl (hs' e₀) v hv₀

  have hy : u.map e₁.toRingHom = y := by
    refine hz.ext_local z (p := frobenius R p) ?_ ?_ ?_ ?_
    · rw [Scheme.pt.support_map]
      exact (u.support_map e₀.toRingHom).symm.trans (congrArg Scheme.pt.support hx)
    · rw [← h, ← hx, Scheme.pt.map_map, Scheme.pt.map_map]
      apply congrArg u.map
      ext b
      change e₁ b ^ p = e₀ b ^ p
      rw [← map_pow e₁, ← hp, e₁.commutes]
      rfl
    · rw [Scheme.pt.pt_map, hf, hs', hs]
    · intro i
      rw [Scheme.pt.eval_map, hv]
      exact hv₁ i
  rw [← hx, ← hy, Scheme.pt.pt_map, Scheme.pt.pt_map]
  refine Scheme.pt.eq_of_eval _ _ (by rw [Scheme.pt.support_map, Scheme.pt.support_map]) fun z => ?_
  rw [Scheme.pt.eval_map, Scheme.pt.eval_map]
  exact hconst _ (constant_eval g hg (f.pt x) u hf z)

end OAI.AlgebraicGeometry.FunctionFieldBSD.FrobPath
