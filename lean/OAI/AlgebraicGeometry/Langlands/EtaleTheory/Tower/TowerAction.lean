module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Realization of continuous representations by tower actions -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower

open Function Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (G : Type*) [Monoid G] [TopologicalSpace G]

/-- An action on a tower through locally constant actions on the levels. -/
structure Motion (T : Tower ℓ) where
  act : G → T.Hom T
  one : act 1 = T.id
  mul (g h) : act (g*h) = (act g).comp (act h)
  locally (g n) : ∀ᶠ h in 𝓝 g, (act h).app n = (act g).app n

variable {G}

section

variable {V : Type 1} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ_[ℓ] V)
  (ρ : G →* Module.End ℚ_[ℓ] V)
  (h : ∀ x (f : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => f (ρ g x)))

include b h

private lemma small (x : V) (g : G) (a : ℚ_[ℓ]) :
    ∀ᶠ g' in 𝓝 g, a • (ρ g' x - ρ g x) ∈ Submodule.span ℤ_[ℓ] (Set.range b) := by
  have : ∀ᶠ g' in 𝓝 g, ∀ i, ‖b.coord i (a • (ρ g' x - ρ g x))‖ < 1 := by
    rw [eventually_all]
    intro i
    simp only [map_smul,map_sub]
    have hc : Continuous (fun j => ‖a • (b.coord i (ρ j x) - b.coord i (ρ g x))‖) :=
      (Continuous.const_smul ((h x (b.coord i)).sub (continuous_const (y := b.coord i (ρ g x)))) a).norm
    exact (hc.tendsto g).eventually (gt_mem_nhds (by simp))
  filter_upwards [this] with g' hg'
  rw [← b.sum_repr (a • _)]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  let z : ℤ_[ℓ] := ⟨_,(hg' i).le⟩
  change algebraMap ℤ_[ℓ] ℚ_[ℓ] z • b i ∈ _
  rw [IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

private lemma stable [CompactSpace G] :
    ∃ L : Submodule ℤ_[ℓ] V, L.FG ∧ Submodule.span ℤ_[ℓ] (Set.range b) ≤ L ∧
      ∀ g, ∀ x ∈ L, ρ g x ∈ L := by
  let B := Submodule.span ℤ_[ℓ] (Set.range b)
  let U g := {g' | ∀ i, ρ g' (b i) - ρ g (b i) ∈ B}
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun g _ =>
    eventually_all.mpr (fun i => by
      simpa only [one_smul] using small b ρ h (b i) g 1))
  let d (p : (↥t) × ι) := ρ p.1.val (b p.2)
  let L := Submodule.span ℤ_[ℓ] (Set.range b ∪ Set.range d)
  have le : B ≤ L := Submodule.span_mono Set.subset_union_left
  have mem g i : ρ g (b i) ∈ L := by
    obtain ⟨k,hk,hg⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
    exact (L.sub_mem_iff_left (Submodule.subset_span (Or.inr ⟨(⟨k,hk⟩,i),rfl⟩))).mp (le (hg i))
  refine ⟨L,Submodule.fg_span ((Set.finite_range b).union (Set.finite_range d)),le,?_⟩
  intro g
  change L ≤ L.comap ((ρ g).restrictScalars ℤ_[ℓ])
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩ | ⟨⟨k,i⟩,rfl⟩)
  · exact mem g i
  · have v := mem (g * k.val) i
    rw [map_mul] at v
    exact v

private lemma construct [CompactSpace G] :
    ∃ (T : Tower ℓ) (_ : T.Sound) (m : Motion G T) (e : T.Q ≃ₗ[ℚ_[ℓ]] V),
      ∀ g x, e ((m.act g).Q x) = ρ g (e x) := by
  obtain ⟨L,fin,le,cl⟩ := stable b ρ h
  have := Module.Finite.iff_fg.mpr fin
  have : Module.IsTorsionFree ℤ_[ℓ] V := Module.IsTorsionFree.trans ℚ_[ℓ]
  let σ g := ((ρ g).restrictScalars ℤ_[ℓ]).restrict (show ∀ x ∈ L, _ from cl g)
  let a g := latticeMap ℓ (σ g).toAddMonoidHom
  let T := lattice ℓ L
  have loc (g n) : ∀ᶠ j in 𝓝 g, (a j).app n = (a g).app n := by
    simp_rw [AddMonoidHom.ext_iff]
    have := lattice_finiteLevels ℓ L n
    rw [eventually_all]
    intro x
    obtain ⟨x,rfl⟩ := mod_surjective ℓ L (n+1) x
    let c := ((ℓ ^ (n+1) : ℕ) : ℚ_[ℓ])
    filter_upwards [small b ρ h x g (c⁻¹)] with j hj
    rw [latticeMap_mod,latticeMap_mod, ← sub_eq_zero,← map_sub,mod_zero]
    refine ⟨⟨_,le hj⟩,Subtype.ext ?_⟩
    have hz : c ≠ 0 :=
      by unfold c;  exact_mod_cast pow_ne_zero (n+1) (Fact.out (p := ℓ.Prime)).ne_zero
    change (ℓ ^ (n+1) : ℕ) • (c⁻¹ • (_ - _)) = _
    rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_inv_smul₀ hz]
    rfl
  have one : a 1 = T.id :=
    lattice_ext (fun n x => congrArg (mod ℓ L _) (show σ 1 x = x from
      Subtype.ext (show ρ 1 _ = _ from by rw [map_one]; rfl)))
  have mul g j : a (g*j) = (a g).comp (a j) :=
    lattice_ext (fun n x => congrArg (mod ℓ L _) (show σ (g*j) x = σ g (σ j x) from
      Subtype.ext (show ρ (g*j) _ = _ from by rw [map_mul]; rfl)))
  let i := latticeEquiv ℓ L
  let f : T.Q →ₗ[ℚ_[ℓ]] V := extend (L.subtype.comp i.symm.toLinearMap)
  have eq x : f (T.of (i x)) = x := (extend_of ..).trans <|
    congrArg Subtype.val (i.symm_apply_apply x)
  have hf : Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨k,y,e⟩ := clear x
      obtain ⟨y,rfl⟩ := i.surjective y
      have : y = 0 := Subtype.ext <| (eq y).symm.trans <| by
        rw [← e,map_nsmul,hx,smul_zero]; rfl
      apply (pow_smul_bijective ℓ _ k).1
      beta_reduce
      rw [e,this,map_zero,map_zero,smul_zero]
    · rw [← LinearMap.range_eq_top,eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      exact ⟨_,eq ⟨b k,le (Submodule.subset_span ⟨k,rfl⟩)⟩⟩
  refine ⟨T,lattice_sound ℓ L,⟨a,one,mul,loc⟩,.ofBijective f hf,fun g => ?_⟩
  have : f.comp (a g).Q = (ρ g).comp f := by
    refine Q_ext (fun x => ?_)
    obtain ⟨x,rfl⟩ := i.surjective x
    rw [LinearMap.comp_apply,LinearMap.comp_apply, eq,Hom.Q_of]
    exact eq (σ g x)
  exact DFunLike.congr_fun this

end

/-- A continuous representation of a compact monoid admits a stable lattice,
exhibited here as a motion on the tower of reductions. -/
lemma exists_motion [CompactSpace G] {V : Type*} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (ρ : G →* Module.End ℚ_[ℓ] V)
    (h : ∀ x (f : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => f (ρ g x))) :
    ∃ (T : Tower ℓ) (_ : T.Sound) (m : Motion G T) (e : T.Q ≃ₗ[ℚ_[ℓ]] V),
      ∀ g x, e ((m.act g).Q x) = ρ g (e x) := by
  let W := ULift.{1} (Fin (Module.finrank ℚ_[ℓ] V) → ℚ_[ℓ])
  let j : V ≃ₗ[ℚ_[ℓ]] W := (Module.finBasis ℚ_[ℓ] V).equivFun.trans ULift.moduleEquiv.symm
  have := Module.Finite.equiv j
  let σ := (j.conjAlgEquiv ℚ_[ℓ]).toAlgHom.toMonoidHom.comp ρ
  have r (w : W) (f : W →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
      Continuous (fun g => f (σ g w)) :=
    h (j.symm w) (f.comp j.toLinearMap)
  obtain ⟨T,t,m,e,a⟩ := construct (Module.finBasis ℚ_[ℓ] W) σ r
  refine ⟨T,t,m,e.trans j.symm,fun g x => ?_⟩
  rw [LinearEquiv.trans_apply,a]
  exact j.symm_apply_apply _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
