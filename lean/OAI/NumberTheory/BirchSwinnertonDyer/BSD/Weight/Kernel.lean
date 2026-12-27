module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GraphTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Joint kernel cover

For a bundle Y over B detected mod ℓ by D→B, the joint kernel cover
for coefficients ℤ/ℓ and ℤ/ℓⁿ factors through D by an ℓ-group coat.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
open Plate Sing Function CategoryTheory Common
open scoped Analytic

public noncomputable section

variable {Y B D : QP K}

/-- Cover d detects fiber monodromy mod ℓ at x. -/
@[expose] def Detects (ℓ : ℕ) {u : Y ⟶ B} (hu : IsBundle (u.hom.app cx))
    {d : D ⟶ B} (hd : d.hom.IsEtCover) (x : B.space.pt cx) : Prop :=
  ∃ e : d.hom.app cx ⁻¹' {x}, ∀ γ : PathQ x x,
    (hd.top cx).isCoveringMap.monodromy γ e = e ↔
      ∀ a, (hu.hSys (ZMod ℓ)).along γ a = a

namespace Graph

variable {ℓ : ℕ} [Fact ℓ.Prime]


private lemma betti_ann (X : Type) [TopologicalSpace X] (m : ℕ)
    (x : Betti X (ZMod m)) : m • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self,zero_smul]

private lemma coeff_exact_step (X : Type) [TopologicalSpace X] (n : ℕ) :
    ∃ (f : ZMod ℓ →+ ZMod (ℓ^(n+1))) (g : ZMod (ℓ^(n+1)) →+ ZMod (ℓ^n)),
      Exact (bCoeff X f) (bCoeff X g) := by
  let g := (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n))).toAddMonoidHom
  have hg : Surjective g := ZMod.castHom_surjective (pow_dvd_pow ℓ (Nat.le_succ n))
  have card (m : ℕ) [NeZero m] : Nat.card (ZMod m) = m :=
    Nat.card_eq_fintype_card.trans (ZMod.card _)
  have hker : Nat.card g.ker = ℓ := by
    have hi : g.ker.index = ℓ^n :=
      (AddSubgroup.index_ker g).trans
        ((Nat.card_congr (Equiv.subtypeUnivEquiv (fun y ↦ hg y))).trans (card _))
    have h := g.ker.card_mul_index
    rw [hi,card] at h
    exact mul_right_cancel₀ (NeZero.ne _) (h.trans (pow_succ' ..))
  let e := addEquivOfPrimeCardEq (card ℓ) hker
  let f := g.ker.subtype.comp e.toAddMonoidHom
  have h : Exact f g := by
    intro y
    constructor
    · intro hy; exact ⟨_,congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)⟩
    · rintro ⟨x,rfl⟩; exact (e x).property
  have ses : DG.SES (coeff X f) (coeff X g) :=
    ⟨coeff_injective _ _ (Subtype.val_injective.comp e.injective),
      coeff_exact _ _ _ h, coeff_surjective _ _ hg⟩
  exact ⟨f,g,ses.les.middle⟩

variable {u : Y ⟶ B} (hu : IsBundle (u.hom.app cx)) {x : B.space.pt cx}


private lemma kernel_pow {γ : FundamentalGroup _ x} (h : γ ∈ hu.kernel (ZMod ℓ) x)
    (n : ℕ) :
    γ ^ (ℓ^n) ∈ hu.kernel (ZMod (ℓ^n)) x := by
  induction n with
  | zero =>
    rw [pow_zero,hu.mem_kernel]
    have e : ∀ a : Betti (u.hom.app cx ⁻¹' {x}) (ZMod 1), a = 0 := by
      intro a; exact (one_smul ℕ a).symm.trans (betti_ann _ 1 a)
    exact fun a ↦ (e _).trans (e a).symm
  | succ n ih =>
    obtain ⟨f,g,ex⟩ := coeff_exact_step (ℓ := ℓ) (u.hom.app cx ⁻¹' {x}) n
    have h' := hu.pow_mem_kernel f g ex ℓ (betti_ann _ ℓ) (pow_mem h (ℓ^n)) ih
    rw [← pow_mul,← pow_succ] at h'
    exact h'

abbrev jointKernel (ℓ n : ℕ) (x : B.space.pt cx) :=
  hu.kernel (ZMod ℓ) x ⊓ hu.kernel (ZMod (ℓ^n)) x


/-- Joint kernel cover. -/
structure IsKernelCover (ℓ n : ℕ) (x : B.space.pt cx)
    {E : QP K} (p : E ⟶ B) : Prop where
  cover : p.hom.IsEtCover
  connected : ConnectedSpace (E.space.pt cx)
  eq : ∃ e : E.space.pt cx, ∃ he : p.hom.app cx e = x,
    p.sheetGroup he = jointKernel hu ℓ n x

lemma exists_kernel_cover [ConnectedSpace (B.space.pt cx)] (n : ℕ)
    (fin : ∀ m, Finite (Betti (u.hom.app cx ⁻¹' {x}) (ZMod (ℓ^m))))
    {d : D ⟶ B} (hd : d.hom.IsEtCover) (h : Detects ℓ hu hd x) :
    ∃ (E : QP K) (v : E ⟶ D), IsCoat ℓ v ∧ IsKernelCover hu ℓ n x (v ≫ d) := by
  obtain ⟨⟨z,hz⟩,hm⟩ := h
  have eq : d.sheetGroup hz = hu.kernel (ZMod ℓ) x := by
    ext γ
    rw [QP.mem_sheetGroup_iff hd,hu.mem_kernel]
    exact hm γ
  have := fin n
  have h₁ := fin 1
  rw [pow_one] at h₁
  have := hu.kernel_finiteIndex (ZMod ℓ) x
  have := hu.kernel_finiteIndex (ZMod (ℓ^n)) x
  obtain ⟨E,p,hp,ce,e,he,hk⟩ := QP.realizeSheet (jointKernel hu ℓ n x)
  obtain ⟨v,vp,ve⟩ := QP.lift_of_sheetGroup_le hd he hz (by rw [hk,eq]; exact inf_le_left)
  refine ⟨E,v,⟨QP.etCover_of_comp hp hd vp, ce, z,e,ve,n,?_⟩, ?_⟩
  · intro γ
    have hx : d.sheetMap hz γ ∈ hu.kernel (ZMod ℓ) x := by rw [← eq]; exact ⟨_,rfl⟩
    rw [← QP.comap_sheetGroup hd vp ve he hz,hk,Subgroup.mem_comap,map_pow]
    exact ⟨pow_mem hx _,kernel_pow hu hx n⟩
  · rw [vp]
    exact ⟨hp,ce,e,he,hk⟩


variable {hu} {n : ℕ} {E X : QP K} {p : E ⟶ B}
omit [Fact ℓ.Prime] in

private lemma IsKernelCover.surj_core
    {M : Type} [AddCommGroup M] (h : IsKernelCover hu ℓ n x p)
    (le : jointKernel hu ℓ n x ≤ hu.kernel M x)
    (hB : PlaneLike (B.space.pt cx))
    {a : X ⟶ Y} {g : X ⟶ E} (sq : QP.PB a g u p)
    {F : Type} [TopologicalSpace F]
    {z} {j : F → X.space.pt cx} (hj : IsFiber (g.hom.app cx) z j) :
    Surjective (bPull hj.continuous M) := by
  obtain ⟨e,he,hk⟩ := h.eq
  have := h.connected
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := E.space.pt cx)
  have hb := hB.isBouquet.of_cover (h.cover.top cx)
  have e₀ := IsFiber.val (g.hom.app cx) e
  exact (hu.pull (sq.topPB cx)).surjective_bPull_of_joined e₀ hj (PathConnectedSpace.joined ..)
    ((hu.surjective_pull_iff hb (sq.topPB cx) e₀ he M).mpr
      (show p.sheetGroup he ≤ _ from hk.le.trans le))


lemma IsKernelCover.surj (h : IsKernelCover hu ℓ n x p)
    (hB : PlaneLike (B.space.pt cx))
    {a : X ⟶ Y} {g : X ⟶ E} (sq : QP.PB a g u p)
    {F : Type} [TopologicalSpace F]
    {z} {j : F → X.space.pt cx} (hj : IsFiber (g.hom.app cx) z j) :
    Surjective (bPull hj.continuous (ZMod ℓ)) ∧
    Surjective (bPull hj.continuous (ZMod (ℓ^n))) :=
  ⟨h.surj_core inf_le_left hB sq hj, h.surj_core inf_le_right hB sq hj⟩

lemma kernel_from_surj
    (hB : PlaneLike (B.space.pt cx)) (hp : p.hom.IsEtCover)
    (card : Nat.card (p.hom.app cx ⁻¹' {x}) ≤ (jointKernel hu ℓ n x).index)
    {a : X ⟶ Y} {g : X ⟶ E} (sq : QP.PB a g u p)
    {F : Type} [TopologicalSpace F]
    {z} (hz : p.hom.app cx z = x)
    {j : F → X.space.pt cx} (hj : IsFiber (g.hom.app cx) z j)
    (h : Surjective (bPull hj.continuous (ZMod ℓ)) ∧
      Surjective (bPull hj.continuous (ZMod (ℓ^n)))) :
    ConnectedSpace (E.space.pt cx) ∧ p.sheetGroup hz = jointKernel hu ℓ n x := by
  have := hB.pathConnectedSpace
  have hb := hB.isBouquet.of_cover (hp.top cx)
  refine QP.sheetGroup_eq_of_index hp hz _
    (le_inf ((hu.surjective_pull_iff hb (sq.topPB cx) hj hz _).mp h.1)
      ((hu.surjective_pull_iff hb (sq.topPB cx) hj hz _).mp h.2)) card


omit [Fact ℓ.Prime] in
lemma IsKernelCover.card (h : IsKernelCover hu ℓ n x p) :
    Nat.card (p.hom.app cx ⁻¹' {x}) = (jointKernel hu ℓ n x).index := by
  obtain ⟨e,he,hk⟩ := h.eq
  have := h.connected
  rw [← hk, QP.sheetGroup_index h.cover]

lemma IsKernelCover.sheet (h : IsKernelCover hu ℓ n x p)
    (hB : PlaneLike (B.space.pt cx))
    {a : X ⟶ Y} {g : X ⟶ E} (sq : QP.PB a g u p)
    {z} (hz : p.hom.app cx z = x) :
    p.sheetGroup hz = jointKernel hu ℓ n x :=
  (kernel_from_surj hB h.cover h.card.le sq hz (.val ..)
    (h.surj hB sq (.val ..))).2

end Graph
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
