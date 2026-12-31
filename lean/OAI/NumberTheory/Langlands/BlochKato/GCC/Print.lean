module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Playbook
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.BlochKato.GCC.WallProps
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-! # Faithful quotient -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

lemma knockdown {H L : Type} [Group H] [Group L] (f : H →* L) (hf : Surjective f)
    (X : FRep ℂ H) (x : f.ker ≤ X.ρ.ker) : ∃ Y, FRep.comp Y f = X := by
  obtain ⟨r,h⟩ := hf.hasRightInverse
  let u := (Units.coeHom _).comp (f.liftOfRightInverse r h
    ⟨X.ρ.toHomUnits, fun _ k => Units.ext (x k)⟩)
  have hu : u.comp f = X.ρ := by
    unfold u
    rw [MonoidHom.comp_assoc,MonoidHom.liftOfRightInverse_comp]
    rfl
  exact ⟨.of u, congrArg (fun t => FRep.of (k := ℂ) t) hu⟩

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {A : Label p K} {B : Label p G}
variable (d : Cover K G)

def Cover.Drop (A : Label p K) (B : Label p G) :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) {X}, Eligible X →
    (B.row e X).comp (d.map e).toMonoidHom = A.row e X

lemma Cover.Drop.atQ {d : Cover K G} (b : d.Drop A B) {X} (x : Eligible X) :
    (B.atQ X).comp d.π.toMonoidHom = A.atQ X := by
  unfold Label.atQ
  rw [← b _ x]
  rfl


lemma Accurate.drop [GeoAPI] (h : Accurate ι A) (b : d.Drop A B) : Accurate ι B := by
  have refl {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) (X Y : FRep ℂ (KF G e)) :=
    iso_comp_iff X Y (f := (d.map e).toMonoidHom) (d.map_surj e)
  constructor
  · intro _ _ _ e X x
    rw [← dim_comp _ (d.map e).toMonoidHom,b _ x,h.dim _ x]
  · intro _ _ _ e X x
    have hc := h.continuous e x
    rw [← b _ x] at hc
    intro v f
    have q := (d.map e).continuous.isClosedMap.isQuotientMap
      (d.map e).continuous (d.map_surj e)
    exact q.continuous_iff.mpr (hc v f)
  · intro _ _ _ e X x sx
    apply simple_of_comp (f := (d.map e).toMonoidHom)
    rw [b _ x]
    exact h.simple _ x sx
  · intro _ _ _ e X Y x y
    rw [← refl,b _ x,b _ y,h.iso_iff e x y]
  · intro _ _ _ e X Y x y
    rw [← refl,b _ (x.prod y),comp_prod,b _ x,b _ y]
    exact h.prod e x y
  · intro _ _ _ e X Y x y
    rw [← refl,b _ (x.tensor y),comp_tensor,b _ x,b _ y]
    exact h.tensor e x y
  · intro _ _ _ e X x
    rw [← refl,b _ x.dual,comp_dual,b _ x]
    exact h.dual e x
  · intro _ _ _ e X x n
    rw [← refl,b _ (x.exterior n),← exterior_comp,b _ x]
    exact h.exterior e x n
  · intro _ _ _ e X x o
    have eq : (KF.gal G e).toMonoidHom.comp (d.map e).toMonoidHom =
        (KF.gal K e).toMonoidHom := by
      ext k : 1
      apply e.injective_galMap e.finite
      change e.galMap (KF.gal G e (d.map e k)) = e.galMap (KF.gal K e k)
      rw [KF.galMap_gal,KF.galMap_gal,d.coe_map,d.gal]
    rw [← refl,b _ x,FRep.comp_comp,eq]
    exact h.mark e x o
  · intro _ _ _ e X x _ _ _ e' a
    obtain ⟨k,hk⟩ := d.surj a.k
    let l : MotionArc K e e' := ⟨a.f,k,by rw [← d.gal,hk,a.eq]⟩
    have eq : a.mapK.toMonoidHom.comp (d.map e').toMonoidHom =
        (d.map e).toMonoidHom.comp l.mapK.toMonoidHom := by
      apply MonoidHom.ext; intro y; apply Subtype.ext
      change (a.mapK (d.map e' y) : G) = (d.map e (l.mapK y) : G)
      simp [l,hk]
    rw [← refl,b _ (x.galRes a.f),FRep.comp_comp,eq,← FRep.comp_comp,b _ x]
    exact h.arc x l

namespace Label

def nullGroup (A : Label p K) : Subgroup K :=
  ⨅ X, ⨅ (_ : Eligible X), (A.atQ X).ρ.ker

lemma mem_nullGroup (k : K) : k ∈ A.nullGroup ↔ ∀ X, Eligible X → (A.atQ X).ρ k = 1 := by
  simp [nullGroup,Subgroup.mem_iInf]

instance : A.nullGroup.Normal := by
  constructor; intro k hk g
  rw [mem_nullGroup] at hk ⊢
  intro X x
  rw [map_mul,map_mul,hk _ x,mul_one,← map_mul,mul_inv_cancel,map_one]

end Label

namespace Accurate

variable (h : Accurate ι A)
include h

lemma closed_null : IsClosed (A.nullGroup : Set K) := by
  rw [Label.nullGroup,Subgroup.coe_iInf]
  apply isClosed_iInter; intro X; rw [Subgroup.coe_iInf]; apply isClosed_iInter; intro x
  let Y := A.atQ X
  have c : Y.IsContinuous :=
    (h.continuous (.id ℚ) x).comp _ (KF.rational K (.id ℚ)).symm.continuous
  have e : (Y.ρ.ker : Set K) = ⋂ (v : Y) (f : Module.Dual ℂ Y), {k | f (Y.ρ k v) = f v} := by
    ext k
    simp only [Set.mem_iInter, Set.mem_ofPred]
    exact ⟨fun i v f => by rw [show Y.ρ k = 1 from i]; rfl,
      fun i => LinearMap.ext fun v =>
        (Module.finBasis ℂ Y).ext_elem_iff.mpr fun j => i v ((Module.finBasis ℂ Y).coord j)⟩
  rw [e]
  exact isClosed_iInter fun v => isClosed_iInter fun f => isClosed_eq (c v f) continuous_const


variable [GeoAPI]

lemma null_le : A.nullGroup ≤ (GalCompact.gal K).toMonoidHom.ker := by
  intro k hk
  let z := (KF.rational K (.id ℚ)).symm k
  change GalCompact.gal K z.val = 1
  rw [← KF.galMap_gal]
  suffices q : KF.gal K (.id ℚ) z = 1 from by rw [q,map_one]
  apply artin_separate (QpBar p); intro X o; rw [map_one]
  have x := Eligible.of_openKer o
  have ez : (A.row (.id ℚ) X).ρ z = 1 := (Label.mem_nullGroup _).mp hk _ x
  change _ ∈ X.ρ.ker
  rw [← ker_map ι.toRingHom]
  exact trivial_on (h.mark (.id ℚ) x o).symm.embeds ez


variable [IndGeomAPI]

lemma dropPlay (ker : d.π.toMonoidHom.ker = A.nullGroup) :
    ∃ B : Label p G, Play ι B ∧ d.Drop A B := by
  have t {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) (X : FRep (QpBar p) (AbsGal F)) :
      ∃ Y : FRep ℂ (KF G e), Eligible X →
        Y.comp (d.map e).toMonoidHom = A.row e X := by
    by_cases x : Eligible X; swap
    · exact ⟨0,fun y => False.elim (x y)⟩
    simp only [x,true_implies]
    apply knockdown _ (d.map_surj e)
    intro k hk
    have u : k.val ∈ A.nullGroup := by
      rw [← ker]; exact congrArg Subtype.val (show d.map e k = 1 from hk)
    have y := x.galInd e
    have i : X.Embeds ((X.galInd e).galRes e) :=
      X.embeds_ind_comp (e.injective_galMap e.finite)
    exact trivial_on ((h.embeds e (y.galRes e) i).trans (h.at_number e _ y).embeds)
      ((Label.mem_nullGroup _).mp u _ y)
  choose f hf using @t
  let B : Label p G := ⟨@f⟩
  have b : d.Drop A B := fun _ _ => hf _ _
  refine ⟨B,⟨h.drop d b,⟨?_⟩⟩,b⟩
  intro g hg
  obtain ⟨k,rfl⟩ := d.surj g
  change k ∈ d.π.toMonoidHom.ker
  rw [ker,Label.mem_nullGroup]
  intro X x
  rw [← b.atQ x]
  exact hg _ x


open QuotientGroup

lemma printed [SecondCountableTopology K] :
    ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : GalCompact L),
      SecondCountableTopology L ∧ ∃ (B : Label p L) (c : Cover K L),
        Play ι B ∧ c.Drop A B := by
  let N := A.nullGroup
  have : IsClosed (N : Set K) := h.closed_null
  let q : K →ₜ* K ⧸ N := ⟨mk' N,(isQuotientMap_mk N).continuous⟩
  let : GalCompact (K ⧸ N) :=
    { projection := ⟨lift N _ h.null_le,
        (isQuotientMap_mk N).continuous_iff.mpr (GalCompact.gal K).continuous⟩
      projection_surjective := fun σ => by
        obtain ⟨k,rfl⟩ := GalCompact.gal_surjective K σ
        exact ⟨q k, rfl⟩ }
  let c : Cover K (K ⧸ N) := ⟨q,fun _ => rfl,mk'_surjective N⟩
  obtain ⟨B,b,t⟩ := h.dropPlay c (ker_mk' N)
  exact ⟨_,_,_,_,inferInstance,B,c,b,t⟩

end Accurate


omit [PeriodRings]
open QuotientGroup

lemma component_le_ker (G : Type) [Group G] [TopologicalSpace G] [GalCompact G] :
    Subgroup.connectedComponentOfOne G ≤ (GalCompact.gal G).toMonoidHom.ker := by
  have h := (map_continuous (GalCompact.gal G)).image_connectedComponent_subset 1
  rw [map_one,connectedComponent_eq_singleton (1 : AbsGal ℚ)] at h
  exact fun x g => h ⟨x,g,rfl⟩

include d in
lemma Cover.component [ComponentArtin K] : ComponentArtin G := by
  refine ⟨le_antisymm ?_ (component_le_ker _)⟩
  intro g hg
  obtain ⟨k,rfl⟩ := d.surj g
  have hk : k ∈ Subgroup.connectedComponentOfOne K := by
    rw [← ComponentArtin.ker_eq]
    change GalCompact.gal K k = 1
    rw [← d.gal]
    exact hg
  have h := (map_continuous d.π).image_connectedComponent_subset 1
  rw [map_one] at h
  exact h ⟨_,hk,rfl⟩

lemma Cover.quotient :
    ∃ f : (K ⧸ d.π.toMonoidHom.ker) ≃ₜ* G, ∀ k : K, f k = d.π k := by
  let e := quotientKerEquivOfSurjective d.π.toMonoidHom d.surj
  have h : Continuous e.toEquiv :=
    (isQuotientMap_mk _).continuous_iff.mpr d.π.continuous
  exact ⟨⟨e,h,h.homeoOfEquivCompactToT2.symm.continuous⟩,fun _ => rfl⟩
