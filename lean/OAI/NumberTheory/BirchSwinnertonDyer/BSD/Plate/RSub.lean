module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RExact

/-!
# Subcomplexes and Godement resolutions

Resolutions send subsheaves to subsheaves, preserving finite lattice operations
and images and preimages. This works both on stalks (`s.R`) and globals (`s.RΓ`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

namespace Sub

variable {s t : A.Sub} {v : D.Sub}

/-- The resolved subsheaf. -/
def R (s : A.Sub) : A.R.Sub := s.ι.R.range

theorem mem_R {a} : a ∈ s.R x ↔ ∃ b, s.ι.R x b = a := Iff.rfl

theorem R_eq_ker (s : A.Sub) : s.R = s.mkQ.R.ker :=
  s.ses.R.range

def RComparison (s : A.Sub) : s.sheaf.R.Hom s.R.sheaf :=
  s.ι.R.rangeRestrict

@[simp] theorem coe_RComparison (a) :
    (s.RComparison.here x a : A.R.stalk x) = s.ι.R x a := rfl

theorem RComparison_bijective (s : A.Sub) : s.RComparison.Bijective :=
  fun x => ⟨fun _ _ e => s.injective_ι.R x (congrArg Subtype.val e),
    s.ι.R.rangeRestrict_surjective x⟩

/-- Global sections of the resolved subsheaf, as subcomplex of global hypersections. -/
abbrev RΓ (s : A.Sub) : A.RΓ.Sub := s.R.Γ

abbrev RΓOn (s : A.Sub) (U : Set X) : (A.RΓOn U).Sub := s.R.ΓOn U

theorem mem_RΓ {w} : w ∈ s.RΓ ↔ ∀ z, w z ∈ s.R z := Iff.rfl

theorem RΓ_eq_ker (s : A.Sub) : s.RΓ = s.mkQ.RΓ.ker := by
  rw [RΓ,R_eq_ker]
  refine DG.Sub.ext fun w => ?_
  change _ ↔ s.mkQ.RΓ w = 0
  rw [DFunLike.ext_iff]; rfl

theorem RΓ_eq (s : A.Sub) : s.RΓ = s.ι.RΓ.range :=
  s.RΓ_eq_ker.trans (DG.exact_iff_range.mp s.ses.RΓ.exact).symm

theorem RΓOn_eq_ker (s : A.Sub) (U) : s.RΓOn U = (s.mkQ.Ron U).ker := by
  rw [RΓOn,R_eq_ker]
  refine DG.Sub.ext fun w => ?_
  change _ ↔ s.mkQ.Ron U w = 0
  rw [DFunLike.ext_iff]; rfl

theorem RΓOn_eq (s : A.Sub) (U) : s.RΓOn U = (s.ι.Ron U).range :=
  (s.RΓOn_eq_ker U).trans (DG.exact_iff_range.mp (s.ses.R.exact_on U)).symm

def RΓComparison (s : A.Sub) : s.sheaf.RΓ.Hom s.RΓ.dg :=
  s.R.ΓComparison.comp s.RComparison.Γ

@[simp] theorem coe_RΓComparison (w) :
    (s.RΓComparison w : A.RΓ) = s.ι.RΓ w := rfl

theorem RΓComparison_bijective (s : A.Sub) : Function.Bijective s.RΓComparison :=
  s.R.ΓComparison_bijective.comp s.RComparison_bijective.Γ

section
variable [∀ x, Module K (A.stalk x)] [A.Linear K] [s.Linear K]

instance : s.R.Linear K :=
  Map.Linear.linear_range (s.ι_linear K).R

variable (s K)
theorem RComparison_linear : s.RComparison.Linear K :=
  fun x k a => Subtype.ext ((s.ι_linear K).R x k a)

theorem RΓComparison_linear : s.RΓComparison.Linear K :=
  fun k w => Subtype.ext ((s.ι_linear K).RΓ k w)

end

theorem projR_mem {a} (h : a ∈ s.R x) : A.projR x a ∈ s x := by
  obtain ⟨b,rfl⟩ := h
  rw [s.ι.projR_R]
  exact (s.sheaf.projR x b).prop

theorem hR_mem {a} (h : a ∈ s.R x) : A.hR x a ∈ s.R x := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨_,(s.ι.hR_R x b).symm⟩

@[simp] theorem η_mem_R {a} : A.η.here x a ∈ s.R x ↔ a ∈ s x := by
  constructor
  · intro h
    have := projR_mem h
    rwa [A.projR_η] at this
  · intro h
    exact ⟨_,s.ι.R_η x ⟨a,h⟩⟩

@[simp] theorem comap_η : s.R.comap A.η = s :=
  ext fun _ => DG.Sub.ext fun _ => η_mem_R

@[simp] theorem comap_η_Γ : s.RΓ.comap A.η.Γ = s.Γ := by
  rw [RΓ, ← Γ_comap, comap_η]

@[simp] theorem map_eval_RΓ : s.RΓ.map (A.R.eval x) = s.R x := by
  refine DG.Sub.ext fun _ => ⟨?_,?_⟩
  · rintro ⟨w,h,rfl⟩; exact h x
  · rintro ⟨b,rfl⟩
    obtain ⟨w,rfl⟩ := s.sheaf.R_eval_surjective x b
    exact ⟨s.ι.RΓ w, fun _ => ⟨_,rfl⟩,rfl⟩

@[simp] theorem map_projR : (s.R x).map (A.projR x) = s x :=
  DG.Sub.ext fun _ => ⟨by rintro ⟨_,h,rfl⟩; exact projR_mem h,
    fun h => ⟨_,η_mem_R.mpr h,A.projR_η ..⟩⟩

@[simp] theorem map_evR : s.RΓ.map (A.evR x) = s x :=
  (DG.Sub.map_compose _).trans (by rw [map_eval_RΓ,map_projR])

end Sub

namespace Map
variable {u : A.Map f B i} {s : A.Sub} {t : B.Sub}

theorem Maps.R_subMap (h : u.Maps s t) (y a) :
    t.ι.R y ((u.subMap s t h).R y a) = u.R y (s.ι.R (f y) a) :=
  R_square (u:=u.subMap s t h) (v:=t.ι) (u':=s.ι) (v':=u) (fun _ _ => rfl) y a

theorem Maps.R (h : u.Maps s t) : u.R.Maps s.R t.R := by
  rintro y _ ⟨a,rfl⟩
  exact ⟨_,h.R_subMap y a⟩

theorem Maps.RΓ (h : u.Maps s t) : ∀ w ∈ s.RΓ, u.RΓ w ∈ t.RΓ :=
  fun _ m y => h.R y _ (m _)

@[simp] theorem maps_R : u.R.Maps s.R t.R ↔ u.Maps s t := by
  refine ⟨fun h y a ha => Sub.η_mem_R.mp ?_, Maps.R⟩
  rw [← u.R_η]
  exact h y _ (Sub.η_mem_R.mpr ha)

theorem maps_RΓ : (∀ w ∈ s.RΓ, u.RΓ w ∈ t.RΓ) ↔ u.Maps s t := by
  refine ⟨fun h => maps_R.mp (fun y a ha => ?_),Maps.RΓ⟩
  rw [← Sub.map_eval_RΓ] at ha
  obtain ⟨w,hw,rfl⟩ := ha
  exact h w hw y

end Map

namespace Sub
variable {s t : A.Sub} {v : D.Sub} {u : A.Hom D i}

theorem R_mono (h : s ≤ t) : s.R ≤ t.R := by
  have := (show A.id.Maps s t from fun x _ a => h x a).R
  rw [Map.R_id] at this
  exact fun x _ => this x _

theorem RΓ_mono (h : s ≤ t) : s.RΓ ≤ t.RΓ := Γ_mono (R_mono h)

@[simp] theorem R_le : s.R ≤ t.R ↔ s ≤ t := by
  refine ⟨fun h => ?_,R_mono⟩
  simpa only [comap_η] using comap_mono (u:=A.η) h

@[simp] theorem RΓ_le : s.RΓ ≤ t.RΓ ↔ s ≤ t := by
  refine ⟨fun h x => ?_,RΓ_mono⟩
  rw [← map_evR, ← map_evR]
  exact DG.Sub.map_mono h

@[simp] theorem R_inj : s.R = t.R ↔ s = t := by simp only [le_antisymm_iff,R_le]

@[simp] theorem RΓ_inj : s.RΓ = t.RΓ ↔ s = t := by simp only [le_antisymm_iff,RΓ_le]

@[simp] theorem R_ker : u.ker.R = u.R.ker :=
  u.exact_ker.R.range

@[simp] theorem RΓ_ker : u.ker.RΓ = u.RΓ.ker :=
  (RΓ_eq _).trans (DG.exact_iff_range.mp u.exact_ker.RΓ)

theorem comap_eq_ker : v.comap u = (v.mkQ.compose u).ker := by
  rw [← comap_bot, comap_compose, comap_bot, ker_mkQ]

@[simp] theorem R_comap : (v.comap u).R = v.R.comap u.R := by
  rw [comap_eq_ker,R_ker,Map.R_compose,R_eq_ker]
  rfl

@[simp] theorem RΓ_comap : (v.comap u).RΓ = v.RΓ.comap u.RΓ := by
  rw [RΓ,R_comap]; rfl

section
variable {u : A.Map f B i}

theorem exact_map (s : A.Sub) (u : A.Map f B i) (y) :
    Function.Exact (u.compose s.ι y) ((s.map u).mkQ y) := by
  have e : (u.compose s.ι).range = (s.map u).mkQ.ker := by
    rw [← map_top,map_compose,map_top,range_ι,ker_mkQ]
  exact DG.exact_iff_range.mpr (DFunLike.congr_fun e y)

theorem R_map_of_local (h : ∀ y, ∃ V, IsOpen V ∧ y ∈ V ∧ Set.InjOn f V) :
    (s.map u).R = s.R.map u.R := by
  rw [R_eq_ker,R, ← map_top, ← map_compose, ← Map.R_compose,map_top]
  refine (ext fun y => ?_).symm
  obtain ⟨V,o,m,inj⟩ := h y
  exact DG.exact_iff_range.mp
    ((u.compose s.ι).exact_R_local _ o inj (fun z _ => exact_map s u z) y m)

theorem RΓ_map_of_injective (h : Function.Injective f) :
    (s.map u).RΓ = s.RΓ.map u.RΓ := by
  rw [RΓ_eq_ker,RΓ_eq, ← DG.Sub.map_top, ← DG.Sub.map_compose,
    ← Map.RΓ_compose,DG.Sub.map_top]
  exact (DG.exact_iff_range.mp ((u.compose s.ι).exact_RΓ _ h (exact_map s u))).symm

end

@[simp] theorem R_map : (s.map u).R = s.R.map u.R :=
  R_map_of_local fun _ => ⟨_,isOpen_univ,trivial,Function.injective_id.injOn⟩

@[simp] theorem RΓ_map : (s.map u).RΓ = s.RΓ.map u.RΓ :=
  RΓ_map_of_injective Function.injective_id

@[simp] theorem R_top : (⊤ : A.Sub).R = ⊤ :=
  Map.range_eq_top.mpr (Map.Surjective.R (fun _ a => ⟨⟨a,trivial⟩,rfl⟩))

@[simp] theorem R_bot : (⊥ : A.Sub).R = ⊥ := by
  rw [R_eq_ker,Map.ker_eq_bot]
  apply Map.Injective.R
  rw [← Map.ker_eq_bot, ker_mkQ]

@[simp] theorem RΓ_top : (⊤ : A.Sub).RΓ = ⊤ := by rw [RΓ,R_top,Γ_top]
@[simp] theorem RΓ_bot : (⊥ : A.Sub).RΓ = ⊥ := by rw [RΓ,R_bot,Γ_bot]

@[simp] theorem R_range : u.range.R = u.R.range := by
  rw [← map_top,R_map,R_top,map_top]

@[simp] theorem RΓ_range : u.range.RΓ = u.RΓ.range := by
  rw [← map_top,RΓ_map,RΓ_top,DG.Sub.map_top]

theorem inf_eq_map : s ⊓ t = (t.comap s.ι).map s.ι := by
  rw [map_comap,range_ι]

theorem sup_eq_comap : s ⊔ t = (t.map s.mkQ).comap s.mkQ := by
  rw [comap_map,ker_mkQ]

@[simp] theorem R_inf : (s ⊓ t).R = s.R ⊓ t.R := by
  rw [inf_eq_map,R_map,R_comap,map_comap,← R_range,range_ι]

@[simp] theorem R_sup : (s ⊔ t).R = s.R ⊔ t.R := by
  rw [sup_eq_comap,R_comap,R_map,comap_map,← R_ker,ker_mkQ]

@[simp] theorem RΓ_inf : (s ⊓ t).RΓ = s.RΓ ⊓ t.RΓ := by
  rw [RΓ,R_inf,Γ_inf]

@[simp] theorem RΓ_sup : (s ⊔ t).RΓ = s.RΓ ⊔ t.RΓ := by
  rw [sup_eq_comap,RΓ_comap,RΓ_map,DG.Sub.comap_map,← RΓ_ker,ker_mkQ]

def RLattice (A : Sheaf X) : BoundedLatticeHom A.Sub A.R.Sub where
  toFun := R
  map_top' := R_top
  map_bot' := R_bot
  map_inf' _ _ := R_inf
  map_sup' _ _ := R_sup

def RΓLattice (A : Sheaf X) : BoundedLatticeHom A.Sub A.RΓ.Sub where
  toFun := RΓ
  map_top' := RΓ_top
  map_bot' := RΓ_bot
  map_inf' _ _ := RΓ_inf
  map_sup' _ _ := RΓ_sup

end Sub

end Sheaf

lemma boundedLattice_iSup {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (p : BoundedLatticeHom M N) {I : Sort*} {v : I → M}
    (h : (Set.range v).Finite) :
    p (⨆ i, v i) = ⨆ i, p (v i) := by
  simpa only [Finset.sup_eq_iSup, Set.Finite.mem_toFinset, iSup_range]
    using! map_finset_sup p h.toFinset _root_.id

lemma boundedLattice_iInf {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (p : BoundedLatticeHom M N) {I : Sort*} {v : I → M}
    (h : (Set.range v).Finite) :
    p (⨅ i, v i) = ⨅ i, p (v i) :=
  boundedLattice_iSup (v:=v) (BoundedLatticeHom.dual p) h

namespace Sheaf.Sub
variable {X : Type} [TopologicalSpace X] {A : Sheaf X}
  {I : Sort*} [Finite I] (v : I → A.Sub)

theorem R_iSup : (⨆ i, v i).R = ⨆ i, (v i).R :=
  boundedLattice_iSup (RLattice A) (Set.finite_range v)

theorem R_iInf : (⨅ i, v i).R = ⨅ i, (v i).R :=
  boundedLattice_iInf (RLattice A) (Set.finite_range v)

theorem RΓ_iSup : (⨆ i, v i).RΓ = ⨆ i, (v i).RΓ :=
  boundedLattice_iSup (RΓLattice A) (Set.finite_range v)

theorem RΓ_iInf : (⨅ i, v i).RΓ = ⨅ i, (v i).RΓ :=
  boundedLattice_iInf (RΓLattice A) (Set.finite_range v)

end Sheaf.Sub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
