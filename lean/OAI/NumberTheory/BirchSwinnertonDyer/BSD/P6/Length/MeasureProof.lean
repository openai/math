module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Swivel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight

/-!
# Computing the arch-relative magnitude via screens

We unwind the product/restriction of scalars through a chosen basis;
the lifted columns have index given by adding per-screen indices.
Subtract H² to obtain credit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Patch Common Function
open Nat (Primes)
open Fintype (linearCombination)
open Module (finrank)

/-- Assembling coefficients through a chosen basis. -/
theorem assemble {R O J L A I : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [DecidableEq L] [Finite A] [DecidableEq I]
    (B : Module.Basis A R (J → O)) (r : L × A ≃ I) :
    ∃ E : (I → R) ≃ₗ[R] (J → L → O),
      ∀ l a j, E (Pi.single (r (l,a)) 1) j = B a j • Pi.single l 1 := by
  classical
  let T : (L → J → O) ≃ₗ[R] (J → L → O) :=
    { toFun := fun x j l => x l j, invFun := fun x l j => x j l
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨(LinearEquiv.funCongrLeft _ _ r) ≪≫ₗ LinearEquiv.curry .. ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => B.equivFun.symm) ≪≫ₗ T,
    fun l a j => funext fun k => ?_⟩
  change B.equivFun.symm (fun b => (Pi.single (r (l,a)) 1 : I → R) (r (k,b))) j = _
  rw [show (fun b => (Pi.single (r (l,a)) 1 : I → R) (r (k,b))) =
      if k = l then Pi.single a 1 else 0 from
      funext fun b => by by_cases h : k = l <;> simp [Pi.single_apply, h],
    Pi.smul_apply, Pi.single_apply]
  split <;> simp

section columns
variable {p : Primes} {I : Type} [Fintype I] [DecidableEq I]
    {N : Type} [AddCommGroup N] [Module ℤ_[p] N]
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (f : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    (t : (I → ℤ_[p]) →ₗ[ℤ_[p]] N)
    {w : I → V}
    (hw : ∀ i, f (t (Pi.single i 1)) = w i)

local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]

theorem lc_one : linearCombination Z (fun i => t (Pi.single i 1)) = t :=
  free_ext (fun i => lc_single _ i)

include hw

theorem li_columns (hf : Injective f) :
    LinearIndependent K w ↔ Injective t := by
  let := Module.compHom V (algebraMap Z K)
  have : IsScalarTower Z K V := ⟨fun r a v => by
    rw [Algebra.smul_def]
    exact mul_smul _ _ _⟩
  let g : N →ₗ[Z] V := { f with map_smul' := f.map_smul' }
  have h : LinearIndependent K w ↔ LinearIndependent Z w :=
    ⟨LinearIndependent.restrict_scalars (by
        simp only [Algebra.smul_def, mul_one]
        exact IsFractionRing.injective Z K),
     LinearIndependent.localization K (nonZeroDivisors Z)⟩
  rw [h, show w = g ∘ (fun i => t (Pi.single i 1)) from (funext hw).symm,
    g.linearIndependent_iff (LinearMap.ker_eq_bot.mpr hf),
    linearIndependent_iff_injective_fintypeLinearCombination, lc_one]

theorem weight_columns [Module.Finite ℤ_[p] N] (hc : finrank Z N = Fintype.card I)
    (hi : LinearIndependent K w) {d : ℕ} (hd : idx t = d) :
    ZWeight.Based p f w ∧ ZWeight.weight p f w = d := by
  have h : ZWeight.Based p f w :=
    ⟨inferInstance, by rw [hc, Nat.card_eq_fintype_card], hi, fun i =>
      Submodule.subset_span ⟨_, hw i⟩⟩
  refine ⟨h,?_⟩
  rw [h.weight_of_lifts_one (x := fun i => t (Pi.single i 1)) hw]
  have h' : Module.length Z (N ⧸ Submodule.span Z
      (Set.range (fun i => t (Pi.single i 1)))) = d := by rw [← idx_lc, lc_one, hd]
  have := (finite_length_z p _).mpr (h'.symm ▸ _root_.ENat.natCast_ne_top d)
  rw [length_alog, _root_.ENat.natCast_inj] at h'
  rw [h']

end columns

variable {p : Primes} {S : Finset Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (f : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    {L : Type} [Fintype L]

local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "π" => GalS.proj ℚ S

omit [IsModuleTopology ℤ_[p] M] in
theorem injLift (hf : Injective f) : Injective (M.prLift f) := by
  intro x y h
  refine Subtype.ext (funext fun σ => ?_)
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
  exact hf (congrFun h g)

set_option maxHeartbeats 400000 in
theorem mag_collect (hp : p ∈ S) (hf : Injective f)
    {O : Type} [CommRing O] [TopologicalSpace O] [Tight O]
      [IsDomain O] [IsDiscreteValuationRing O]
      [Algebra Z O] [Module.Finite Z O] [Module.Free Z O]
    {J A I : Type} [Fintype J] [Finite A]
    (hL : Fintype.card L = Fintype.card ι)
    (ρ : J → RepMat Γ ι O)
    (P : J → Screen O (Γ × ι))
    (model : ∀ j, Model S (ρ j) (P j))
    (z : J → L → Γ → ι → O)
    (rel : ∀ j l, Relative S (ρ j) (z j l))
    (h : J → O)
    (hc : ∀ j, (P j).Credit (fun l => uncurry (z j l)) (h j))
    (e : M ≃ₗ[Z] (J → ι → O))
    (eqv : ∀ g x j, e (M.ρ (π g) x) j = act (ρ j g) (e x j))
    (B : Module.Basis A Z (J → O))
    (r : L × A ≃ I)
    (w : I → Γ → V)
    (hw : ∀ l a g, w (r (l,a)) g = f (e.symm (fun j => B a j • z j l g))) :
    (LinearIndependent K w ↔ M.PrOK ∧ ∀ j, h j ≠ 0) ∧
    (LinearIndependent K w →
      ZWeight.Based p (M.prLift f) w ∧
      M.mag f w = ∑ j, ((Algebra.norm Z (h j)).valuation : ℤ)) := by
  classical
  have := Finite.of_equiv _ r
  let := Fintype.ofFinite I
  have := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have : ContinuousSMul Z O := Tight.continuousSMul
  have := Tight.isModuleTopology Z O
  -- lift via products of spaces
  obtain ⟨F,hF⟩ := swivel M e model eqv
  obtain ⟨E,hE⟩ := assemble B r
  let y j l : (P j).space O := ⟨_, ((model j).rel _).mpr (rel j l)⟩
  have hc' (j) : (P j).Credit (fun l => (y j l).val) (h j) := hc j
  let Y j := linearCombination O (y j)
  let T := LinearMap.piMap (fun j => (Y j).restrictScalars Z)
  let t := F.symm.toLinearMap.comp (T.comp E.toLinearMap)
  have sq (x) : F (t x) = T (E x) := F.apply_symm_apply _
  have ht (i) : M.prLift f (t (Pi.single i 1)) = w i := by
    obtain ⟨⟨l,a⟩,rfl⟩ := r.surjective i
    funext g
    rw [hw, CRep.prLift_apply]
    apply congrArg f
    apply e.injective
    rw [e.apply_symm_apply]
    funext j k
    rw [← hF, sq]
    change (linearCombination O (y j) (E _ j)).val _ = _
    rw [hE, map_smul, lc_single]
    rfl
  -- independence via per-screen test
  have hs (j) : (P j).Size (Fintype.card L) := hL.symm ▸ (model j).size
  have li : LinearIndependent K w ↔ ∀ j, Injective (Y j) := by
    rw [li_columns _ _ ht (injLift M f hf)]
    refine Iff.trans (b := Injective T) ?_ (injective_piMap _)
    constructor
    · intro hi x x' h
      obtain ⟨u,rfl⟩ := E.surjective x
      obtain ⟨v,rfl⟩ := E.surjective x'
      rw [← sq, ← sq] at h
      exact congrArg E (hi (F.injective h))
    · exact fun hi => F.symm.injective.comp (hi.comp E.injective)
  have li' : LinearIndependent K w ↔ M.PrOK ∧ ∀ j, h j ≠ 0 := by
    rw [li, ok_swivel M model e eqv, ← forall_and, ← hL]
    exact forall_congr' fun j => Screen.credit_li (hc' j) (hs j)
  refine ⟨li', fun hi => ?_⟩
  have ok := (li'.mp hi).1
  -- add the indices
  let d := ∑ j, (Algebra.norm Z (h j)).valuation
  have hd : idx t = ((d + M.shortfall : ℕ) : ℕ∞) := by
    rw [idx_square _ T E.toLinearMap F E.surjective sq, idx_pi, shortfall M model e eqv hp ok,
      ← Finset.sum_add_distrib, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => credit_alog p _ (hs j) (hc' j) (li.mp hi j))
  have hdim : finrank Z M.Pr = Fintype.card I := by
    rw [show finrank Z M.Pr = finrank Z M from ok,
      e.finrank_eq, ← Module.finrank_pi Z, E.finrank_eq]
    let g := Fintype.equivOfCardEq hL
    exact (LinearEquiv.piCongrRight (fun _ => LinearEquiv.funCongrLeft Z O g)).finrank_eq
  have : Module.Finite Z (∀ j, (P j).space O) := Module.Finite.trans O _
  have := Module.Finite.of_surjective F.symm.toLinearMap F.symm.surjective
  obtain ⟨hb,hw'⟩ := weight_columns _ _ ht hdim hi hd
  refine ⟨hb,?_⟩
  rw [CRep.mag, hw', Nat.cast_add, add_sub_cancel_right, Nat.cast_sum]

theorem mag_single (hp : p ∈ S) (hf : Injective f)
    (hL : Fintype.card L = Fintype.card ι)
    (ρ : RepMat Γ ι Z)
    (P : Screen Z (Γ × ι))
    (model : Model S ρ P)
    (z : L → Γ → ι → Z)
    (rel : ∀ l, Relative S ρ (z l))
    (h : Z)
    (hc : P.Credit (fun l => uncurry (z l)) h)
    (e : M ≃ₗ[Z] (ι → Z))
    (eqv : ∀ g x, e (M.ρ (π g) x) = act (ρ g) (e x))
    (w : L → Γ → V)
    (hw : ∀ l g, w l g = f (e.symm (z l g))) :
    (LinearIndependent K w ↔ M.PrOK ∧ h ≠ 0) ∧
    (LinearIndependent K w →
      ZWeight.Based p (M.prLift f) w ∧
      M.mag f w = (h.valuation : ℤ)) := by
  let B := (Module.Basis.singleton Unit Z).map (LinearEquiv.funUnique Unit _ _).symm
  obtain ⟨li,wt⟩ := mag_collect M f hp hf hL (fun _ : Unit => ρ) (fun _ => P) (fun _ => model)
    (fun _ => z) (fun _ => rel) (fun _ => h) (fun _ => hc)
    (e.trans (LinearEquiv.funUnique Unit _ _).symm) (fun g x _ => eqv g x)
    B (Equiv.prodUnique _ _) w (by
      intro l a g
      change w l g = f (e.symm (B a () • z l g))
      have : B a () = 1 := by simp [B]
      rw [this, one_smul, hw])
  rw [forall_const] at li
  refine ⟨li, fun hi => ?_⟩
  simpa [Algebra.norm_self] using wt hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
