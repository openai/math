module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Amp
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.ProZero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Amplification preserves finite-type exact sequences

The mod-power tower has only a pro-zero defect on the left whenever
the third term is finite type. The wire is exact, and the Milnor criterion
then applies to all the relevant exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits

open Opposite SharedCat Common
open SharedCat.Tower

variable {C : Type*} [Category* C] [Abelian C] [HasCountableLimits C]


private lemma ses_lim [CountableAB4Star C]
    {I X Y Z : ℕᵒᵖ ⥤ C} {i : I ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hi : Mono i) (h : ExactPair i f) (e : ExactPair f g) (hg : Epi g)
    (htriv : ProZero I) (hx : Acyclic X) : IsSES (lim.map f) (lim.map g) := by
  let a := kernel.lift g f e.zero
  have ha : Epi a := (ShortComplex.exact_iff_epi_kernel_lift _).mp e.exact
  have hs : IsSES i a := by
    refine ⟨(exactPair_comp_mono_iff (kernel.ι g)).mp ?_, hi, ha⟩
    simpa [a]
  have h₁ : IsSES (lim.map i) (lim.map a) :=
    (shortExact_lim hs.shortExact htriv.acyclic).ses
  have : IsIso (lim.map a) := h₁.isIso_g_iff.mpr htriv.isZero
  have h₂ : IsSES (lim.map (kernel.ι g)) (lim.map g) :=
    (shortExact_lim (IsSES.kernel g).shortExact (hx.of_epi a)).ses
  refine h₂.of_iso (asIso (lim.map a)).symm (.refl _) (.refl _) ?_ (by simp)
  rw [Iso.refl_hom, Iso.symm_hom, Iso.inv_comp_eq,Category.comp_id,
    asIso_hom, ← lim.map_comp]; rw [kernel.lift_ι]

universe u
variable {p : Nat.Primes}
local notation "T" => modPowTower p

open modPowTower

variable {X Y Z : ModuleCat.{u} ℤ_[p]} {f : X ⟶ Y} {g : Y ⟶ Z}

private lemma lift (e : IsSES f g) (y : Y) (h : g y = 0) : ∃ x, f x = y :=
  (ShortComplex.moduleCat_exact_iff _).mp e.exact y h

private lemma π_surj (X : ModuleCat.{u} ℤ_[p]) (n : ℕ) : Function.Surjective (π X n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private lemma red (f : X ⟶ Y) (n : ℕ) (x : X) :
    ((T).map f).app (op n) (π X n x) = π Y n (f x) :=
  ConcreteCategory.congr_hom (π_map (n:=n) f) x

private lemma exact_t (e : IsSES f g) : ExactPair ((T).map f) ((T).map g) := by
  have h : (T).map f ≫ (T).map g = 0 := by
    rw [← Functor.map_comp,e.zero,Functor.map_zero]
  apply ExactPair.of_app
  rintro ⟨n⟩
  refine ⟨(NatTrans.congr_app h (op n)), (ShortComplex.moduleCat_exact_iff _).mpr ?_⟩
  change ∀ y, ((T).map g).app (op n) y = 0 → ∃ x, ((T).map f).app (op n) x = y
  intro y
  obtain ⟨y,rfl⟩ := π_surj Y n y
  rw [red,π_zero]
  rintro ⟨z,hz⟩
  obtain ⟨y',rfl⟩ := (ModuleCat.epi_iff_surjective _).mp e.epi z
  obtain ⟨x,hx⟩ := lift e (y - p.val ^ n • y') (by rw [map_sub,map_nsmul,hz,sub_self])
  exact ⟨π X n x, by rw [red,hx,map_sub, (π_zero _).mpr ⟨_,rfl⟩,sub_zero]⟩

private lemma epi_t (g : Y ⟶ Z) [Epi g] : Epi ((T).map g) := by
  rw [NatTrans.epi_iff_epi_app]
  rintro ⟨n⟩
  exact epi_of_epi_fac (π_map (n:=n) g)


private lemma tors_bound (Z : ModuleCat.{u} ℤ_[p]) (hz : Module.Finite ℤ_[p] Z) :
    ∃ t : ℕ, ∀ (n : ℕ) (z : Z), p.val ^ (n+t) • z = 0 → p.val ^ t • z = 0 := by
  let S (t : ℕ) : Submodule ℤ_[p] Z :=
    LinearMap.ker (p.val ^ t • LinearMap.id)
  have mono : Monotone S := monotone_nat_of_le_succ (by
    intro t z
    change p.val ^ t • z = 0 → p.val ^ (t+1) • z = 0
    intro h; rw [pow_succ',mul_smul,h,smul_zero])
  obtain ⟨t,ht⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstanceAs (IsNoetherian ℤ_[p] Z)) ⟨S,mono⟩
  refine ⟨t, fun n z => ?_⟩
  exact (ht (n+t) (Nat.le_add_left ..)).ge (x := z)


private lemma defect (e : IsSES f g) (hz : Module.Finite ℤ_[p] Z) :
    ∃ t : ℕ, ∀ (n : ℕ) (x : X), π Y (n+t) (f x) = 0 → π X n x = 0 := by
  obtain ⟨t,ht⟩ := tors_bound Z hz
  refine ⟨t, fun n x => ?_⟩
  rw [π_zero,π_zero]
  rintro ⟨y,hy⟩
  have : g (p.val ^ t • y) = 0 := by
    rw [map_nsmul]
    apply ht n
    rw [← map_nsmul,hy]
    exact ConcreteCategory.congr_hom e.zero x
  obtain ⟨x',hx'⟩ := lift e _ this
  refine ⟨x', (ModuleCat.mono_iff_injective _).mp e.mono ?_⟩
  rw [map_nsmul,hx',← mul_smul,← pow_add,hy]


private lemma pro_zero (e : IsSES f g) (hz : Module.Finite ℤ_[p] Z) :
    ProZero (kernel ((T).map f)) := by
  obtain ⟨t,ht⟩ := defect e hz
  intro n
  let u := (homOfLE (Nat.le_add_right n t)).op
  let k := kernel.ι ((T).map f)
  have : Mono (k.app (op n)) := (NatTrans.mono_iff_mono_app k).mp inferInstance _
  refine ⟨n+t,u, ?_⟩
  rw [← cancel_mono (k.app (op n)), k.naturality, zero_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  change ((T).obj X).map u (k.app (op (n+t)) y) = 0
  obtain ⟨x,hx⟩ := π_surj X (n+t) (k.app (op (n+t)) y)
  rw [← hx,← ConcreteCategory.comp_apply,π_transition]
  apply ht
  rw [← red,hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition _) (op (n+t))) y


variable (W : ModuleCat.{u} ℤ ⥤ C) [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  [CountableAB4Star C] [Replete C]

lemma amp_ses (e : IsSES f g) (hz : Module.Finite ℤ_[p] Z) :
    IsSES ((amp p W).map f) ((amp p W).map g) := by
  let F := forgetAb ℤ_[p] ⋙ W
  let G := (Functor.whiskeringRight (ℕᵒᵖ) _ _).obj F
  have := e.epi
  have := epi_t g
  have : PreservesFiniteLimits G := ⟨fun _ _ _ => by infer_instance⟩
  have : PreservesFiniteColimits G := ⟨fun _ _ _ => by infer_instance⟩
  change IsSES (lim.map (G.map ((T).map f))) (lim.map (G.map ((T).map g)))
  refine ses_lim ?_ ((ExactPair.kernel ((T).map f)).map G) ((exact_t e).map G) ?_ ?_ ?_
  · infer_instance
  · infer_instance
  · intro n
    obtain ⟨m,u,h⟩ := pro_zero e hz n
    refine ⟨m,u,?_⟩
    change F.map _ = 0
    rw [h,Functor.map_zero]
  · apply acyclic_of_epi
    intro n
    change Epi (F.map (((T).obj X).map _))
    infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb
