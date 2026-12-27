module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Internal
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Thin groups, subgroups and internal homs

Thinness for finite abelian groups says that there are generating lists of
sublinear size. In particular it descends to quotients and passes to subgroups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology CategoryTheory

namespace BSD.P2

namespace Count

variable {σ : Scale} {G H : ℕ → Type}
variable [∀ n, AddCommGroup (G n)] [∀ n, AddCommGroup (H n)]

theorem thin_iff_gens [∀ n, Finite (G n)] : Thin σ G ↔
    ∃ (I : Index), Tendsto (fun n => (I.card n : ℝ) / σ.s n) σ.f (𝓝 0) ∧
    ∀ n, ∃ f : (I n → ℤ) →+ G n, Function.Surjective f := by
  classical
  constructor
  · rintro ⟨I,m,hI,_,h⟩
    refine ⟨I,hI,fun n => ?_⟩
    obtain ⟨e⟩ := h n
    let f : (I n → ℤ) →+ (∀ i, ZMod (m n i)) :=
      ⟨⟨fun x i => x i, funext fun _ => Int.cast_zero⟩, fun _ _ => funext fun _ => Int.cast_add ..⟩
    refine ⟨e.symm.toAddMonoidHom.comp f, e.symm.surjective.comp (show Function.Surjective f from ?_)⟩
    intro y
    choose x hx using fun i => ZMod.intCast_surjective (y i)
    exact ⟨x,funext hx⟩
  · rintro ⟨I,hI,h⟩
    have : ∀ n, ∃ m : I n → ℕ, (∀ i, m i ≠ 0) ∧ Nonempty (G n ≃+ (∀ i, ZMod (m i))) := by
      intro n
      obtain ⟨f,hf⟩ := h n
      let g := f.toIntLinearMap
      let e := g.quotKerEquivOfSurjective hf
      have hk := g.ker.finiteQuotient_iff.mp (Finite.of_equiv _ e.symm.toEquiv)
      let b := Pi.basisFun ℤ (I n)
      refine ⟨_, ?_, ⟨e.symm.toAddEquiv.trans (g.ker.quotientEquivPiZMod b hk)⟩⟩
      exact fun i => Int.natAbs_ne_zero.mpr (Submodule.smithNormalFormCoeffs_ne_zero b hk i)
    choose m h₀ e using this
    exact ⟨I,m,hI,h₀,e⟩

variable [∀ n, Finite (G n)]

theorem Thin.of_surj (hG : Thin σ G) (f : ∀ n, G n →+ H n) (hf : ∀ n, Function.Surjective (f n)) :
    Thin σ H := by
  have : ∀ n, Finite (H n) := fun n => Finite.of_surjective _ (hf n)
  obtain ⟨I,hI,h⟩ := thin_iff_gens.mp hG
  refine thin_iff_gens.mpr ⟨I,hI,fun n => ?_⟩
  obtain ⟨g,hg⟩ := h n
  exact ⟨(f n).comp g, (hf n).comp hg⟩

theorem Thin.of_inj (hG : Thin σ G) (f : ∀ n, H n →+ G n) (hf : ∀ n, Function.Injective (f n)) :
    Thin σ H := by
  have : ∀ n, Finite (H n) := fun n => Finite.of_injective _ (hf n)
  obtain ⟨I,hI,h⟩ := thin_iff_gens.mp hG
  refine thin_iff_gens.mpr ⟨I,hI,fun n => ?_⟩
  obtain ⟨g₀,hg₀⟩ := h n
  let g := g₀.toIntLinearMap
  have hg : Function.Surjective g := hg₀
  let j := (f n).toIntLinearMap
  let S := j.range.comap g
  have hk := g.ker.finiteQuotient_iff.mp
    (Finite.of_equiv _ (g.quotKerEquivOfSurjective hg).symm.toEquiv)
  have hS : g.ker ≤ S := fun x hx => show g x ∈ j.range from (LinearMap.mem_ker.mp hx).symm ▸ Submodule.zero_mem j.range
  let a := LinearEquiv.ofFinrankEq _ _
    (le_antisymm (hk.ge.trans (Submodule.finrank_mono hS)) S.finrank_le)
  let b := LinearEquiv.ofInjective j (hf n)
  let r : S →ₗ[ℤ] j.range := g.restrict (fun _ hx => hx)
  have hr : Function.Surjective r := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hg x
    exact ⟨⟨y,hx⟩,rfl⟩
  exact ⟨(b.symm.toLinearMap.comp (r.comp a.toLinearMap)).toAddMonoidHom,
    b.symm.surjective.comp (hr.comp a.surjective)⟩

end Count

namespace CountCat

open Count

variable {σ : Scale} (X Y Z : CountCat σ)

/-- Termwise subgroup as an object. -/
def subgroup (S : ∀ n, AddSubgroup (X n)) : CountCat σ where
  val n := S n
  thin := X.thin.of_inj (fun n => (S n).subtype) (fun _ => Subtype.val_injective)
  bounded := ne_top_of_le_ne_top X.bounded <| rate_mono (.of_forall fun _ =>
    Nat.card_le_card_of_injective _ Subtype.val_injective)


variable {X Y Z} {I : Index} (f : ∀ n, X n →+ Y n)

theorem ofAdd_test (x : ∀ n, I n → X n) :
    app I (ofAdd X Y f) (X.test I x) = Y.test I (fun n i => f n (x n i)) :=
  (rep_ofAdd f).app_test _

theorem ofAdd_mono (hf : ∀ n, Function.Injective (f n)) : Mono (ofAdd X Y f) := by
  have hi (I : Index) : Function.Injective (app I (ofAdd X Y f)) := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := Reduced.mk_surj x
    change app I (ofAdd X Y f) (X.test I x) = 0 → X.test I x = 0
    rw [ofAdd_test, ← map_zero (Y.test I), ← map_zero (X.test I),
      Reduced.mk_eq_mk, Reduced.mk_eq_mk, sub_zero, sub_zero]
    intro hx
    choose g hg using fun n => (hf n).hasLeftInverse
    have := (cost_map_le σ _ g).trans hx.le
    simp_rw [show (fun n i => g n (f n (x n i))) = x from
      funext fun n => funext fun i => hg n (x n i)] at this
    exact le_antisymm this zero_le
  exact ⟨fun _ _ e => hom_ext fun I x => hi I (by rw [←app_comp, ←app_comp, e])⟩

theorem ofAdd_epi (hf : ∀ n, Function.Surjective (f n)) : Epi (ofAdd X Y f) where
  left_cancellation _ _ e := hom_ext fun I y => by
    obtain ⟨y,rfl⟩ := Reduced.mk_surj y
    choose x hx using fun n i => hf n (y n i)
    have h : app I (ofAdd X Y f) (X.test I x) = Reduced.mk _ _ _ y := by
      rw [ofAdd_test, show (fun n i => f n (x n i)) = y from funext fun n => funext (hx n)]
    rw [← h, ← app_comp, ← app_comp, e]

variable (X) (S : ∀ n, AddSubgroup (X n))

/-- Subgroup inclusion as an arrow. -/
def subgroupι : X.subgroup S ⟶ X := ofAdd _ X (fun n => (S n).subtype)

instance : Mono (X.subgroupι S) :=
  ofAdd_mono (X := X.subgroup S) (Y := X) _ (fun _ => Subtype.val_injective)

theorem subgroupι_test (x : ∀ n, I n → S n) :
    app I (X.subgroupι S) ((X.subgroup S).test I x) = X.test I (fun n i => x n i) :=
  ofAdd_test (X := X.subgroup S) (Y := X) (fun n => (S n).subtype) _

end BSD.P2.CountCat

end OAI.NumberTheory.BirchSwinnertonDyer
