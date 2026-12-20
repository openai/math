module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Spec

/-!
Nondegeneracy property needed from a trace: reach the standard
n-th fraction already on n-torsion.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

variable {p : ℕ} [Fact p.Prime]

def Rich (tr : Trace p) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ x, n • x = 0 ∧ tr x = Circ.frac n 1

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {n : ℕ} [NeZero n]

theorem cyclic_of_primitive {f : X →+ Circ}
    (h : Nat.card X = n) (hit : ∃ x, f x = Circ.frac n 1) :
    ∃ e : X ≃+ ZMod n, ∀ x, Circ.frac n (e x) = f x := by
  obtain ⟨g,hg⟩ := Circ.exists_fact_frac n f (fun x => by
    rw [← map_nsmul,← h, card_nsmul_eq_zero', map_zero])
  obtain ⟨x,hx⟩ := hit
  rw [← hg] at hx
  have hs : Surjective g := by
    intro y
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨a • x, by rw [map_zsmul,Circ.frac_injective n hx,zsmul_eq_mul,mul_one]⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [h]; exact NeZero.ne n)
  refine ⟨.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hs,?_⟩),hg⟩
  rw [h,Nat.card_zmod]


theorem bijective_post {f : X →+ Circ}
    (h : Nat.card X = n) (hit : ∃ x, f x = Circ.frac n 1)
    (k : ∀ y : Y, n • y = 0) :
    Bijective (fun u : Y →+ X => f.comp u) := by
  obtain ⟨e,he⟩ := cyclic_of_primitive h hit
  constructor
  · intro a b hab
    refine AddMonoidHom.ext fun y => e.injective (Circ.frac_injective n ?_)
    rw [he,he]; exact DFunLike.congr_fun hab y
  · intro u
    obtain ⟨g,hg⟩ := Circ.exists_fact_frac n u (fun y => by rw [← map_nsmul,k,map_zero])
    exact ⟨e.symm.toAddMonoidHom.comp g, AddMonoidHom.ext fun y =>
      show f (e.symm (g y)) = u y from by rw [← he,e.apply_symm_apply,hg]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
