module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Mackey restriction for induction

We use a group-theoretic condition not requiring injectivity of the
homomorphisms involved. Includes two common special cases: transitive
action on cosets, and completely split restriction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H B : Type*} [Group G] [Group H] [Group B]
variable (X : FRep k H) {f : H →* G} [f.range.FiniteIndex] {g : B →* G}

section

variable {ι : Type} {A : ι → Type*} [∀ i, Group (A i)]
variable {a : ∀ i, A i →* H} {b : ∀ i, A i →* B} {r : ι → G}
variable (mc : MackeyCondition f g a b r)

include mc

omit [f.range.FiniteIndex] in
private theorem cover (z : G) : ∃ i t h, f h * ((r i)⁻¹ * g t) = z := by
  obtain ⟨i, t, h, e⟩ := mc.surj z⁻¹
  exact ⟨i, t⁻¹, h, by rw [map_inv, ← mul_inv_rev, e, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

variable [∀ i, (b i).range.FiniteIndex]
variable (y : ∀ i, (X.comp (a i)).ind (b i))

omit [f.range.FiniteIndex] in
private theorem compatible {i j : ι} {t u : B} {h k : H}
    (e : f h * ((r i)⁻¹ * g t) = f k * ((r j)⁻¹ * g u)) :
    X.ρ h ((X.comp (a i)).indEval (b i) t (y i)) =
      X.ρ k ((X.comp (a j)).indEval (b j) u (y j)) := by
  have e' : g (t * u⁻¹) * r j = r i * f (h⁻¹ * k) := by
    rw [map_mul, map_inv, map_mul, map_inv, ← inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, e, mul_assoc,
      mul_assoc, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
  obtain rfl := mc.distinct e'
  obtain ⟨x, hx, hx'⟩ := mc.stabilizer e'
  rw [show t = b j x * u by rw [hx, inv_mul_cancel_right], indEval_mul, ρ_comp,
    ← Module.End.mul_apply, ← map_mul, hx', mul_inv_cancel_left]

private theorem liftEval : ∃ x : X.ind f, ∀ i t,
    X.indEval f ((r i)⁻¹ * g t) x = (X.comp (a i)).indEval (b i) t (y i) := by
  have H (z : G) : ∃ w : X, ∀ i t h, f h * ((r i)⁻¹ * g t) = z →
      X.ρ h ((X.comp (a i)).indEval (b i) t (y i)) = w := by
    obtain ⟨j, u, k, rfl⟩ := cover mc z
    exact ⟨_, fun i t h e => compatible X mc y e⟩
  choose w hw using H
  refine ⟨indMk w ?_, fun i t => ?_⟩
  · intro h z
    obtain ⟨i, t, k, rfl⟩ := cover mc z
    rw [← hw _ i t k rfl, ← mul_assoc, ← map_mul, ← hw _ i t _ rfl, map_mul,
      Module.End.mul_apply]
  · rw [indEval_mk, ← hw _ i t 1 (by rw [map_one, one_mul]), map_one, Module.End.one_apply]

private def part (mc : MackeyCondition f g a b r) (i : ι) :
    ((X.ind f).comp g).Hom ((X.comp (a i)).ind (b i)) :=
  (X.comp (a i)).indAdj _ _ ⟨X.indEval f (r i)⁻¹, fun z => LinearMap.ext fun x => by
    change X.indEval f (r i)⁻¹ ((X.ind f).ρ _ x) = X.ρ (a i z) (X.indEval f (r i)⁻¹ x)
    rw [indEval_ρ, ← indEval_mul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mc.comm, mul_inv_cancel_right]⟩

private theorem eval_part (i : ι) (x : X.ind f) (t : B) :
    (X.comp (a i)).indEval (b i) t (part X mc i x) =
      X.indEval f ((r i)⁻¹ * g t) x := by
  rw [part, indEval_adj]
  exact X.indEval_ρ ..

variable [Finite ι]

/-- Mackey restriction equivalence. -/
def indMackey (mc : MackeyCondition f g a b r) :
    ((X.ind f).comp g).Equiv (pi fun i => (X.comp (a i)).ind (b i)) :=
  let m : ((X.ind f).comp g).Hom _ :=
    ⟨LinearMap.pi fun i => (part X mc i).toLinearMap, fun z => LinearMap.ext fun x =>
      funext fun i => LinearMap.congr_fun ((part X mc i).isIntertwining' z) x⟩
  m.ofBijective <| by
    constructor
    · intro x y e
      apply ind_ext
      intro z
      obtain ⟨i, t, h, rfl⟩ := cover mc z
      have hi : part X mc i x = part X mc i y := congrFun e i
      rw [indEval_mul, indEval_mul, ← eval_part X mc i, ← eval_part X mc i, hi]
    · intro y
      obtain ⟨x, hx⟩ := liftEval X mc y
      refine ⟨x, funext fun i => ind_ext fun t => ?_⟩
      exact (eval_part X mc i x t).trans (hx i t)

@[simp]
theorem indEval_mackey (i : ι) (x : X.ind f) (t : B) :
    (X.comp (a i)).indEval (b i) t (X.indMackey mc x i) =
      X.indEval f ((r i)⁻¹ * g t) x :=
  eval_part X mc i x t

theorem ind_mackey :
    ((X.ind f).comp g).Iso (pi fun i => (X.comp (a i)).ind (b i)) :=
  ⟨X.indMackey mc⟩

end

/-- Mackey restriction when the action on cosets is transitive. -/
theorem ind_restrict {A : Type*} [Group A] {a : A →* H} {b : A →* B}
    [b.range.FiniteIndex] (r : G) (comm : ∀ x, g (b x) * r = r * f (a x))
    (cover : ∀ z, ∃ t h, g t * r = z * f h)
    (stab : ∀ t h, g t * r = r * f h → ∃ x, b x = t ∧ a x = h) :
    ((X.ind f).comp g).Iso ((X.comp a).ind b) := by
  let mc : MackeyCondition f g (fun _ : Unit => a) (fun _ => b) (fun _ => r) := {
    comm _ := comm
    surj z := ⟨(), cover z⟩
    distinct _ := Subsingleton.elim _ _
    stabilizer := stab _ _
  }
  refine (X.ind_mackey mc).trans ⟨?_⟩
  exact {
    toLinearMap := LinearMap.proj ()
    isIntertwining' _ := rfl
    invFun y _ := y
    left_inv _ := rfl
    right_inv _ := rfl }

/-- Conjugacy invariance. -/
theorem ind_conj {f' : H →* G} [f'.range.FiniteIndex] (r : G)
    (h : ∀ z, f' z * r = r * f z) : (X.ind f).Iso (X.ind f') := by
  refine X.ind_restrict (a := MonoidHom.id H) (b := f') (g := MonoidHom.id G) r h ?_ ?_
  · exact fun z => ⟨z * r⁻¹, 1, by simp⟩
  · intro t z e
    exact ⟨z, mul_right_cancel ((h z).trans e.symm), rfl⟩

/-- Mackey restriction when every coset is fixed. -/
theorem ind_split (hf : Function.Injective f) {ι : Type} [Finite ι] (a : ι → B →* H)
    (r : ι → G) (hr : Function.Bijective (fun i => (r i : G ⧸ f.range)))
    (comm : ∀ i x, g x * r i = r i * f (a i x)) :
    ((X.ind f).comp g).Iso (pi fun i => X.comp (a i)) := by
  let mc : MackeyCondition f g a (fun _ => MonoidHom.id B) r := {
    comm := comm
    surj z := by
      obtain ⟨i, hi⟩ := hr.surjective ↑z
      obtain ⟨h, hh⟩ := (coset_eq_iff f).mp hi.symm
      exact ⟨i, 1, h, by rw [map_one, one_mul, hh]⟩
    distinct := by
      intro i j t h e
      rw [comm] at e
      apply hr.injective
      simpa only [coset_mul_apply] using congrArg (QuotientGroup.mk (s := f.range)) e
    stabilizer := by
      intro i t h e
      exact ⟨t, rfl, hf (mul_left_cancel ((comm i t).symm.trans e))⟩
  }
  exact (X.ind_mackey mc).trans (Iso.pi fun _ => ind_id _)

end OAI.NumberTheory.Langlands.FRep
