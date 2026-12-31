module

public import OAI.GroupTheory.Langlands.GC.Brauer
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower
public import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.LocalFieldFinite

/-!
# Absolute local invariant
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter CFT Function

variable {K L E : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField E] [LocalFld E]

theorem exists_local (U : OpenSubgroup (AbsGal K)) :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : LocalFld E) (r : ClosureHom K E),
      Continuous r.base ∧ r.range = U := by
  obtain ⟨E,r,_,h,k⟩ := exists_subfield U
  exact ⟨E,_,inferInstance,r,h.symm ▸ (isometry_algebraMap _ _).continuous,k⟩

namespace Layer

theorem exists_local_layer (U : OpenNormalSubgroup (AbsGal K)) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (f : Layer K L),
      Continuous f.base ∧ f.kernel = U := by
  obtain ⟨L,_,_,r,hr,h⟩ := exists_local U.toOpenSubgroup
  exact ⟨L,_,inferInstance,ofRange U r (r.base.finite_of_continuous_local hr) h,hr,
    SetLike.ext (fun x ↦ show x ∈ r.range ↔ x ∈ U by rw [h]; rfl)⟩

theorem local_small {S : Set (AbsGal K)} (h : S ∈ 𝓝 1) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (f : Layer K L),
      Continuous f.base ∧ (f.kernel : Set (AbsGal K)) ⊆ S := by
  obtain ⟨U,hU⟩ := exists_small h
  obtain ⟨L,_,_,f,hf,rfl⟩ := exists_local_layer U
  exact ⟨L,_,inferInstance,f,hf,hU⟩

variable (f : Layer K L) (hf : Continuous f.base)
include hf

theorem isometry_emb : Isometry f.emb := by
  intro x y
  rw [← f.r.isometry_bar hf (f.emb x) (f.emb y),
    f.r.bar_emb,f.r.bar_emb,isometry_algebraMap _ _ x y]

variable [LocalFormation]

theorem inv_grow (e : Layer K E) (he : Continuous e.base) (h : e.kernel ≤ f.kernel) (x) :
    localInv e.base (f.grow e h x) = localInv f.base x := by
  have u : Isometry (f.up e h) := by
    intro x y
    rw [← e.isometry_emb he _ _,up_emb,up_emb,f.isometry_emb hf x y]
  rw [LocalFormation.laws.res f.gal hf e.gal he
    (show Continuous (RingHom.id _) from continuous_id) u.continuous (f.up_sq e h) x,
    RingHom.degree_id,pow_one]

theorem inflate_injective_local : Injective f.inflate := by
  intro x y h
  obtain ⟨S,hS,k⟩ := f.zero_grow (x/y) (by rw [inflate_div,h,sub_self])
  obtain ⟨E,_,_,e,he,le⟩ := local_small (inter_mem hS f.nhds)
  have le₁ : (e.kernel : Set (AbsGal K)) ⊆ S := fun _ h ↦ (le h).1
  have le₂ : e.kernel ≤ f.kernel := fun _ h ↦ (le h).2
  apply div_eq_one.mp
  apply (LocalFormation.laws.isInvariant f.gal hf).injective
  rw [← f.inv_grow hf e he le₂ (x/y),k e le₁,map_one,map_one]

end Layer

variable [LocalFormation]
open Layer

private theorem exists_value (x : Br K) :
    ∃ u : QZ, ∀ {L : Type} [NontriviallyNormedField L] [LocalFld L] (f : Layer K L),
      Continuous f.base → ∀ y, f.inflate y = x → u = (localInv f.base y).toAdd := by
  obtain ⟨S,hS,k⟩ := descend x
  obtain ⟨E,_,_,e,he,le⟩ := local_small hS
  obtain ⟨a,ha⟩ := k e le
  refine ⟨(localInv e.base a).toAdd,fun f hf y hy ↦ ?_⟩
  obtain ⟨N,_,_,d,hd,le⟩ := local_small (inter_mem e.nhds f.nhds)
  rw [← e.inv_grow he d hd (fun _ h ↦ (le h).1),← f.inv_grow hf d hd (fun _ h ↦ (le h).2)]
  congr 2
  apply d.inflate_injective_local hd
  rw [inflate_grow,inflate_grow,ha,hy]

variable (K) in
/-- Invariant on absolute continuous Brauer. -/
def invariant : Br K →+ QZ :=
  AddMonoidHom.mk' (fun x ↦ (exists_value x).choose) fun x y ↦ by
    obtain ⟨S,hS,k⟩ := descend x
    obtain ⟨T,hT,d⟩ := descend y
    obtain ⟨E,_,_,e,he,le⟩ := local_small (inter_mem hS hT)
    obtain ⟨a,ha⟩ := k e fun _ h ↦ (le h).1
    obtain ⟨b,hb⟩ := d e fun _ h ↦ (le h).2
    rw [(exists_value (x+y)).choose_spec e he (a*b) (by rw [inflate_mul,ha,hb]),
        (exists_value x).choose_spec e he a ha,(exists_value y).choose_spec e he b hb,map_mul]
    rfl

theorem Layer.invariant_inflate (f : Layer K L) (hf : Continuous f.base) (x) :
    invariant K (f.inflate x) = (localInv f.base x).toAdd :=
  (exists_value _).choose_spec f hf x rfl

theorem invariant_injective : Injective (invariant K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨S,hS,k⟩ := descend x
  obtain ⟨E,_,_,e,he,le⟩ := local_small hS
  obtain ⟨a,rfl⟩ := k e le
  rw [e.invariant_inflate he] at h
  have : a = 1 := (LocalFormation.laws.isInvariant e.gal he).injective
    (by rw [map_one]; exact Multiplicative.toAdd.injective h)
  rw [this,inflate_one]

omit [LocalFld E] in
/-- Any degree of finite extension contributes its full torsion. -/
theorem invariant_range (r : ClosureHom K E) (fin : r.base.Finite)
    {x : QZ} (hx : r.base.degree • x = 0) : x ∈ (invariant K).range := by
  obtain ⟨L,_,_,f,hf,le⟩ := local_small ((r.isOpen_range fin).mem_nhds r.range.one_mem)
  obtain ⟨n,hn⟩ : r.base.degree ∣ f.base.degree := by
    rw [← r.index_range fin, ← f.r.index_range f.fin]
    exact Subgroup.index_dvd_of_le le
  have h : f.base.degree • x = 0 := by rw [hn,mul_comm,mul_smul,hx,smul_zero]
  obtain ⟨a,ha⟩ := ((LocalFormation.laws.isInvariant f.gal hf).mem_range _).mpr
    (show (Multiplicative.ofAdd x) ^ f.base.degree = 1 from congrArg Multiplicative.ofAdd h)
  exact ⟨f.inflate a,(f.invariant_inflate hf a).trans (congrArg Multiplicative.toAdd ha)⟩

theorem invariant_range_extension (r : ClosureHom K E) (fin : r.base.Finite) :
    (invariant E).range ≤ (invariant K).range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨S,hS,k⟩ := descend x
  obtain ⟨L,_,_,f,hf,le⟩ := local_small hS
  obtain ⟨a,rfl⟩ := k f le
  rw [f.invariant_inflate hf]
  apply invariant_range (f.r.comp r) (f.fin.comp fin)
  rw [ClosureHom.comp_base,RingHom.degree_comp,mul_smul]
  exact (congrArg (_ • ·) (congrArg Multiplicative.toAdd
    ((LocalFormation.laws.isInvariant f.gal hf).map_pow_eq_one a))).trans (smul_zero _)

end OAI.GroupTheory.Langlands.GC
