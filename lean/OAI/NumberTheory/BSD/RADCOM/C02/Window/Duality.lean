module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Contragredient action on window cells

`Slots.dual`, `Cell.Win.of_dual`.
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Slots

variable (I : Slots)

open scoped Classical in
@[expose] public def tr (f : (I → ℚ) →ₗ[ℚ] (I → ℚ)) :=
  LinearMap.toMatrix'.symm (LinearMap.toMatrix' f).transpose

public theorem toMatrix'_tr [d : DecidableEq I] (f : (I → ℚ) →ₗ[ℚ] I → ℚ) :
    LinearMap.toMatrix' (I.tr f) = (LinearMap.toMatrix' f).transpose := by
  cases Subsingleton.elim d (Classical.typeDecidableEq I)
  classical
  exact LinearMap.toMatrix'.apply_symm_apply _

public theorem tr_comp (f g : (I → ℚ) →ₗ[ℚ] I → ℚ) :
    I.tr (f.comp g) = (I.tr g).comp (I.tr f) := by
  classical
  apply LinearMap.toMatrix'.injective
  rw [toMatrix'_tr, LinearMap.toMatrix'_comp, Matrix.transpose_mul,
    LinearMap.toMatrix'_comp, toMatrix'_tr, toMatrix'_tr]

public theorem tr_id : I.tr LinearMap.id = LinearMap.id := by
  classical
  apply LinearMap.toMatrix'.injective
  rw [toMatrix'_tr, LinearMap.toMatrix'_id, Matrix.transpose_one]

/-- Contragredient automorphism (inverse transpose). -/
@[expose] public def dual (g : I.GLQ) : I.GLQ :=
  LinearEquiv.ofLinearMap (I.tr g.symm.toLinearMap) (I.tr g.toLinearMap)
    (by
      rw [← tr_comp, ← tr_id I]
      congr 1
      exact LinearMap.ext fun x => g.apply_symm_apply x)
    (by
      rw [← tr_comp, ← tr_id I]
      congr 1
      exact LinearMap.ext fun x => g.symm_apply_apply x)

public theorem toMatrix'_dual [DecidableEq I] (g : I.GLQ) :
    LinearMap.toMatrix' (I.dual g).toLinearMap =
      (LinearMap.toMatrix' g.symm.toLinearMap).transpose :=
  toMatrix'_tr ..

public theorem symm_dual (g : I.GLQ) : (I.dual g).symm = I.dual g.symm := rfl

@[simp] public theorem dual_dual (g : I.GLQ) : I.dual (I.dual g) = g := by
  classical
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  rw [toMatrix'_dual, symm_dual, toMatrix'_dual, Matrix.transpose_transpose]
  rfl

public theorem dual_refl : I.dual (.refl ..) = .refl .. := by
  apply LinearEquiv.toLinearMap_injective
  exact tr_id I

public theorem dual_trans (g h : I.GLQ) :
    I.dual (g.trans h) = (I.dual g).trans (I.dual h) := by
  apply LinearEquiv.toLinearMap_injective
  exact tr_comp I g.symm.toLinearMap h.symm.toLinearMap

end OAI.NumberTheory.HeckeWeil.G.Slots

namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA

section Annihilator

variable {V : Type 1} [AddCommGroup V] [Module ℚ V]
local notation "D" => Module.Dual ℚ

open scoped Classical in
private def along (I : Slots) : (I → D V) ≃ₗ[ℚ] D (I → V) where
  toFun φ := ∑ i : I, (φ i).comp (LinearMap.proj i)
  invFun ψ i := ψ.comp (LinearMap.single ℚ (fun _ => V) i)
  map_add' φ ψ := LinearMap.ext fun _ => by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := LinearMap.ext fun _ => by
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, Pi.smul_apply, Finset.smul_sum]
  left_inv φ := by
    ext i x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ h; rw [Pi.single_eq_of_ne h, map_zero]
    · simp
  right_inv ψ := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [← map_sum, Finset.univ_sum_single]

private theorem along_apply (I : Slots) (φ : I → D V) (x : I → V) :
    along I φ x = ∑ i, φ i (x i) :=
  LinearMap.sum_apply Finset.univ (fun i => (φ i).comp (LinearMap.proj i)) x

private def perp (I : Slots) (B : Submodule ℚ (I → V)) :
    Submodule ℚ (I → D V) :=
  (Submodule.orderIsoMapComap (along I)).symm B.dualAnnihilator

private theorem perp_inj (I : Slots) : Function.Injective (perp (V := V) I) :=
  fun _ _ h => Subspace.dualAnnihilator_inj.mp
    ((Submodule.orderIsoMapComap (along I)).symm.injective h)

private theorem mem_perp (I : Slots) (B : Submodule ℚ (I → V)) (φ : I → D V) :
    φ ∈ perp I B ↔ ∀ x ∈ B, along I φ x = 0 :=
  Submodule.mem_dualAnnihilator ..

private theorem perp_striped (K I : Slots) (B : K → Submodule ℚ (I → V)) :
    perp (K.prod I) (striped _ B) = striped _ (fun k => perp I (B k)) := by
  classical
  ext φ
  rw [mem_perp, mem_striped]
  have eq (x : (K.prod I) → V) :
      along (K.prod I) φ x =
        ∑ k : K, along I (fun i => φ (k,i)) (fun i => x (k,i)) := by
    rw [along_apply (K.prod I) φ x]
    simp only [along_apply]
    exact Fintype.sum_prod_type (fun i : K × I => φ i (x i))
  constructor
  · intro h k
    rw [mem_perp]
    intro x hx
    let r : K → I → V := Pi.single k x
    let y : K × I → V := fun p => r p.1 p.2
    have hy : y ∈ striped _ B := by
      rw [mem_striped]
      intro j
      change (Pi.single k x : K → I → V) j ∈ B j
      by_cases hj : j = k
      · subst j; simpa using hx
      · rw [Pi.single_eq_of_ne hj]; exact (B j).zero_mem
    have ht := h y hy
    rw [eq] at ht
    change ∑ j, along I (fun i => φ (j,i)) ((Pi.single k x : K → I → V) j) = 0 at ht
    rw [Finset.sum_eq_single k] at ht
    · rwa [Pi.single_eq_same] at ht
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
  · intro h x hx
    rw [eq]
    exact Finset.sum_eq_zero fun j _ =>
      (mem_perp ..).mp (h j) _ ((mem_striped ..).mp hx j)

private theorem perp_map (I J : Slots)
    (f : (I → V) →ₗ[ℚ] J → V) (g : (I → D V) →ₗ[ℚ] J → D V)
    (surj : Function.Surjective g)
    (pair : ∀ φ x, along J (g φ) (f x) = along I φ x)
    (B : Submodule ℚ (I → V)) :
    perp J (B.map f) = (perp I B).map g := by
  ext ψ
  rw [mem_perp, Submodule.mem_map]
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := surj ψ
    refine ⟨φ, (mem_perp ..).mpr (fun x hx => ?_), rfl⟩
    rw [← pair]
    exact h _ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  · rintro ⟨φ, h, rfl⟩ _ hx
    obtain ⟨x, hx0, rfl⟩ := Submodule.mem_map.mp hx
    rw [pair]
    exact (mem_perp ..).mp h _ hx0

private theorem perp_relabel (I J : Slots) (p : I ≃ J) (B : Submodule ℚ (I → V)) :
    perp J (B.map (relabel V p).toLinearMap) =
    (perp I B).map (relabel (D V) p).toLinearMap := by
  apply perp_map _ _ _ _ (relabel _ p).surjective
  intro φ x
  rw [along_apply, along_apply]
  exact p.symm.sum_comp (fun i => φ i (x i))

private theorem along_tr (I : Slots) (f : (I → ℚ) →ₗ[ℚ] I → ℚ)
    (φ : I → D V) (x : I → V) :
    along I φ (expand V (I.tr f) x) = along I (expand (D V) f φ) x := by
  classical
  simp only [along_apply, expand_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [← LinearMap.toMatrix'_apply, Slots.toMatrix'_tr, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem perp_expand (I : Slots) (g : I.GLQ) (B : Submodule ℚ (I → V)) :
    perp I (B.map (expand V (I.dual g).toLinearMap)) =
      (perp I B).map (expand (D V) g.toLinearMap) := by
  apply perp_map _ _ _ _ (expand_bijective g).2
  intro φ x
  change along I _ (expand V (I.tr g.symm.toLinearMap) x) = _
  rw [along_tr, expand_symm_apply]

end Annihilator

variable {Pt : Slots → Type*} {c : Cell Pt} [∀ I, Lattice (Pt I)]
  {lo hi : ∀ I, Pt I}
  {Q : Slots → Type*} {d : Cell Q} [∀ I, Lattice (Q I)]

/-- Transfer through a dualizing map. -/
public theorem Win.of_dual
    (f : ∀ I, Pt I → Q I)
    (win : d.Win (fun I => f I (hi I)) (fun I => f I (lo I)))
    (inj : ∀ I, Function.Injective (f I))
    (inf : ∀ I x y, f I (x ⊓ y) = f I x ⊔ f I y)
    (sup : ∀ I x y, f I (x ⊔ y) = f I x ⊓ f I y)
    (stack : ∀ K I x, f _ (c.stack K I x) = d.stack K I fun i => f I (x i))
    (perm : ∀ I J p x, f J (c.perm I J p x) = d.perm I J p (f I x))
    (mix : ∀ I g x, f I (c.mix I g x) = d.mix I (I.dual g) (f I x)) :
    c.Win lo hi := by
  obtain ⟨V, add, mod, ⟨D⟩⟩ := win
  have anti (I) : Antitone (f I) := by
    intro x y h
    have t := inf I x y
    rw [inf_eq_left.mpr h] at t
    exact sup_eq_left.mp t.symm
  apply win_of_cover _ _ _ (Module.Dual ℚ V)
  refine {
    rel := fun {I} x U => ∃ B, D.rel (f I x) B ∧ perp I B = U
    total := ?_
    uniq := ?_
    bot := fun I => ⟨_, D.top I, by rw [perp, Submodule.dualAnnihilator_top, map_bot]⟩
    top := fun I => ⟨_, D.bot I, by rw [perp, Submodule.dualAnnihilator_bot, map_top]⟩
    inf := ?_
    sup := ?_
    stack := ?_
    perm := ?_
    mix := ?_
  }
  · intro I x hx hx'
    obtain ⟨B, hB⟩ := D.total (f I x) (anti I hx') (anti I hx)
    exact ⟨_, _, hB, rfl⟩
  · rintro I x y _ ⟨B, hx, rfl⟩ ⟨C, hy, eq⟩
    cases perp_inj I eq
    exact inj _ (D.uniq hx hy)
  · rintro I x y _ _ ⟨B, hx, rfl⟩ ⟨C, hy, rfl⟩
    rw [inf]
    refine ⟨_, D.sup hx hy, ?_⟩
    rw [perp, Submodule.dualAnnihilator_sup_eq, map_inf]
    rfl
  · rintro I x y _ _ ⟨B, hx, rfl⟩ ⟨C, hy, rfl⟩
    rw [sup]
    refine ⟨_, D.inf hx hy, ?_⟩
    rw [perp, Subspace.dualAnnihilator_inf_eq, map_sup]
    rfl
  · intro K I x U hx
    choose B h eq using hx
    rw [stack, ← funext eq]
    exact ⟨_, D.stack _ _ h, perp_striped K I B⟩
  · rintro I J p x _ ⟨B, hx, rfl⟩
    rw [perm]
    exact ⟨_, D.perm I J p hx, perp_relabel I J p B⟩
  · rintro I g x _ ⟨B, hx, rfl⟩
    rw [mix]
    exact ⟨_, D.mix _ _ hx, perp_expand I g B⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Cell
