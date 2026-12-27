module
public import OAI.NumberTheory.BirchSwinnertonDyer.Gears

/-!
# Perfection of ordinary compact cochains

Free model via generators of cohomology over the DVR and relations (also
free). We use that compact cohomology on a lattice is bounded and finite
type, **including at two**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

variable {R : Type} [CommRing R]

/-- A bounded finite-free model. -/
def Perfect (X : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  ∃ (Y : CochainComplex (ModuleCat.{0} R) ℤ) (f : Y ⟶ X) (a b : ℤ),
    QuasiIso f ∧ (∀ i, i < a ∨ b < i → Subsingleton (Y.X i)) ∧
    (∀ i, Module.Finite R (Y.X i)) ∧ ∀ i, Module.Free R (Y.X i)

namespace Perfect

variable {X : CochainComplex (ModuleCat.{0} R) ℤ}

lemma lift {P Q F : ModuleCat.{0} R} [Module.Free R F] (f : P ⟶ Q) [Epi f] (g : F ⟶ Q) :
    ∃ t, t ≫ f = g := by
  obtain ⟨t,ht⟩ := Module.projective_lifting_property f.hom g.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact ⟨ModuleCat.ofHom t, ModuleCat.hom_ext ht⟩

lemma liftCycle {F : ModuleCat.{0} R} [Module.Free R F]
    (i : ℤ) (g : F ⟶ X.homology i) :
    ∃ (z : F ⟶ X.X i) (hz : z ≫ X.d i (i+1) = 0), X.clsHom i z hz = g := by
  obtain ⟨t,ht⟩ := lift (X.homologyπ i) g
  refine ⟨t ≫ X.iCycles i, by simp, ?_⟩
  rw [← ht, ← clsHom_iCycles, comp_clsHom]

lemma liftBd {F : ModuleCat.{0} R} [Module.Free R F] (i : ℤ) (z : F ⟶ X.X (i+1)) (hz)
    (h : X.clsHom _ z hz = 0) : ∃ t, t ≫ X.d i _ = z := by
  obtain ⟨_,π,hπ,b,hb⟩ := (clsHom_eq_zero_iff _ _ _ rfl z hz).mp h
  obtain ⟨a,ha⟩ := lift π (𝟙 F)
  exact ⟨a ≫ b, by rw [Category.assoc, ← hb, ← Category.assoc, ha, Category.id_comp]⟩

section model
variable {F : ℤ → ModuleCat.{0} R} (g : ∀ i, F i ⟶ X.homology i)

abbrev N (i : ℤ) := ModuleCat.of R (LinearMap.ker (g i).hom)
abbrev inc (i : ℤ) : N g i ⟶ F i := ModuleCat.ofHom (Submodule.subtype _)

/-- Sum of the (one-step) resolutions. -/
abbrev model : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (F i × N g (i+1)))
    (fun i => ModuleCat.ofHom
      ((LinearMap.inl R _ _).comp ((inc g (i+1)).hom.comp (LinearMap.snd R _ _))))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

lemma d (i : ℤ) (x : (model g).X i) :
    (model g).d i (i+1) x = ((x.2.val,0) : F (i+1) × N g (i+1+1)) := by
  simp only [model, CochainComplex.of, CochainComplex.of_d]
  rfl

lemma cycle (i : ℤ) (x : F i) : (model g).d i (i+1) (x,0) = 0 := by rw [d]; rfl

lemma quasi (hg : ∀ i, Function.Surjective (g i).hom) (f : model g ⟶ X)
    (h : ∀ i x, homologyMap f i ((model g).cls i _ (cycle g i x)) = g i x) :
    QuasiIso f := by
  constructor
  rintro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap f i) := (ModuleCat.epi_iff_surjective _).mpr (fun y => by
    obtain ⟨x,rfl⟩ := hg i y
    exact ⟨_, h i x⟩)
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 := ⟨_, (sub_add_cancel ..).symm⟩
  have : Mono (homologyMap f (j+1)) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro c
    obtain ⟨⟨x,y⟩,hz,rfl⟩ := exists_cls _ _ c
    have : y = 0 := by
      rw [d] at hz
      exact Subtype.ext (congrArg Prod.fst hz)
    subst y
    rw [h, cls_eq_zero_iff' _ _ j rfl]
    exact fun hx => ⟨(0,⟨x,hx⟩), d ..⟩
  exact isIso_of_mono_of_epi _

lemma free [IsDomain R] [IsPrincipalIdealRing R] [∀ i, Module.Free R (F i)]
    [∀ i, Module.Finite R (F i)]
    (i) : Module.Free R (N g i) := by
  change Module.Free R (LinearMap.ker _)
  infer_instance

lemma build [IsDomain R] [IsPrincipalIdealRing R] [∀ i, Module.Free R (F i)]
    [∀ i, Module.Finite R (F i)]
    (hg : ∀ i, Function.Surjective (g i).hom) :
    ∃ f : model g ⟶ X, QuasiIso f := by
  have := free g
  choose z hz zg using fun i => liftCycle i (g i)
  have liftable (i) : ∃ b : N g (i+1) ⟶ X.X i, b ≫ X.d i (i+1) = inc g (i+1) ≫ z (i+1) := by
    apply liftBd i _ (by rw [Category.assoc, hz, comp_zero])
    rw [← comp_clsHom _ _ _ (hz _), zg]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => x.prop)
  choose b hb using liftable
  let r (i) : (model g).X i ⟶ X.X i := ModuleCat.ofHom ((z i).hom.coprod (b i).hom)
  have val i x : r i (x,0) = z i x := by
    change z i x + b i 0 = _
    rw [map_zero, add_zero]
  let f := CochainComplex.ofHom r (fun i => by
    refine ModuleCat.hom_ext (LinearMap.ext ?_)
    rintro ⟨x,y⟩
    change X.d i (i+1) (z i x + b i y) = r (i+1) ((model g).d i _ (x,y))
    rw [d, val, map_add, ← ModuleCat.comp_apply, hz]
    change 0 + _ = _
    rw [zero_add]
    exact ConcreteCategory.congr_hom (hb i) y)
  refine ⟨f, quasi g hg f (fun i x => ?_)⟩
  rw [homologyMap_cls, ← zg i, clsHom_apply]
  exact cls_congr _ _ (val i x)

end model

lemma of_pid [IsDomain R] [IsPrincipalIdealRing R]
    (a b : ℤ) (fg : ∀ i, Module.Finite R (X.homology i))
    (supp : ∀ i, i < a ∨ b < i → Subsingleton (X.homology i)) :
    Perfect X := by
  have this (i) : ∃ (F : ModuleCat R) (g : F ⟶ X.homology i),
      Function.Surjective g.hom ∧ Module.Finite R F ∧ Module.Free R F ∧
      (i < a ∨ b < i → Subsingleton F) := by
    by_cases h : i < a ∨ b < i
    · have := supp i h
      exact ⟨_, 𝟙 _, fun y => ⟨_,rfl⟩, fg i, inferInstance, fun _ => this⟩
    · obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R (X.homology i)
      exact ⟨ModuleCat.of R (Fin n → R), ModuleCat.ofHom g, hg,
        (inferInstance : Module.Finite R (Fin n → R)), (inferInstance : Module.Free R (Fin n → R)),
        fun hi => (h hi).elim⟩
  choose F g hg hfg hfree hzero using this
  obtain ⟨f,hf⟩ := build g hg
  refine ⟨_, f, a-1, b, hf, ?_, ?_, ?_⟩
  · intro i hi
    have := hzero i (by omega)
    have := hzero (i+1) (by omega)
    change Subsingleton (F i × (LinearMap.ker (g (i+1)).hom))
    infer_instance
  · intro i
    change Module.Finite R (F i × (LinearMap.ker (g (i+1)).hom))
    infer_instance
  · intro i
    change Module.Free R (F i × (LinearMap.ker (g (i+1)).hom))
    infer_instance

lemma of_quasi {Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Perfect X) (f : X ⟶ Y) [QuasiIso f] : Perfect Y := by
  obtain ⟨_,g,a,b,q,t⟩ := h
  exact ⟨_, g ≫ f, a, b, inferInstance, t⟩

end Perfect

variable {p : Nat.Primes} {S : Finset Nat.Primes} (r : Ref ℚ)
  (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
  [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

/-- Perfection before amplification. For derived reduction see
`Plumb.reduction_gal` and `CRep.compact_reduction`. -/
lemma perfect (hp : p ∈ S) : Perfect (M.compact r) :=
  .of_pid 1 3 (M.fg_Hc r hp) (M.Hc_support r hp)

lemma perfect_C (hp : p ∈ S) : Perfect ((Plumb.gal S _ r).obj M).C :=
  (perfect r M hp).of_quasi ((Plumb.galRegroup S _ r).app M).hom

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
