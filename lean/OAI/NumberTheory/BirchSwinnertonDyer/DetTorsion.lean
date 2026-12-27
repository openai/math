module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DetBasic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology
import Mathlib.Tactic.LinearCombination


@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory.ObjectProperty

variable (P : ObjectProperty C)
  {ι : Type*} {c : ComplexShape ι}

structure StrictAcyclic (K : HomologicalComplex C c) : Prop where
  acyclic : K.Acyclic
  term : ∀ i, P (K.X i)
  cycles : ∀ i, P (K.cycles i)

variable {P} {K L : HomologicalComplex C c}

lemma StrictAcyclic.of_acyclic [P.IsClosedUnderKernels]
    (h : K.Acyclic) (t : ∀ i, P (K.X i)) :
    P.StrictAcyclic K :=
  ⟨h, t, fun i => P.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) (t _) (t _)⟩

lemma StrictAcyclic.of_iso [P.IsClosedUnderIsomorphisms]
    (h : P.StrictAcyclic K) (e : K ≅ L) : P.StrictAcyclic L :=
  ⟨fun i => (h.acyclic i).of_iso e,
    fun i => P.prop_of_iso (asIso (e.hom.f i)) (h.term i),
    fun i => P.prop_of_iso (cyclesMapIso e i) (h.cycles i)⟩

open BSD.SharedCat.FM

lemma StrictAcyclic.ses (h : P.StrictAcyclic K)
    (i j : ι) (r : c.Rel i j) : P.SES (K.iCycles i) (K.toCycles i j) := by
  refine ⟨h.cycles _, h.term _, h.cycles _, by apply ap_ext; simp, ?_⟩
  rw [shortExact_mk_iff]
  refine ⟨injective_ap _, fun x hx => ?_, fun y => ?_⟩
  · apply (isCycle_iff_exists ..).mp
    rw [isCycle_iff K i j (c.next_eq' r), ← ap_iCycles_toCycles, hx, map_zero]
  · have hy := (exactAt_iff_boundary ..).mp (h.acyclic j) _ (isCycle_iCycles _ _ y)
    obtain ⟨x, hx⟩ := (isBoundary_iff _ _ _ (c.prev_eq' r) _).mp hy
    refine ⟨x, injective_ap (K.iCycles j) ?_⟩
    rwa [ap_iCycles_toCycles]

lemma SES.isoCycles (K : HomologicalComplex C c)
    {i j : ι} {A B : C} {a : A ⟶ K.X i} {b : K.X i ⟶ B}
    (s : P.SES a b) (r : c.Rel i j) (u : B ⟶ K.X j) [mono_u : Mono u]
    (f : b ≫ u = K.d i j) :
    ∃ e : A ≅ K.cycles i, e.hom ≫ K.iCycles i = a := by
  let p := K.liftCycles a j (c.next_eq' r) (by rw [← f, s.zero_assoc, zero_comp])
  have hp : p ≫ K.iCycles i = a := K.liftCycles_i ..
  have : IsIso p := by
    rw [BSD.SharedCat.FM.isIso_iff_bijective]
    constructor
    · have := s.mono
      exact fun x y h => injective_ap a (by rw [← hp, ap_comp, h, ap_comp])
    · intro y
      have eq : ap b (ap (K.iCycles i) y) = 0 := by
        apply injective_ap u
        rw [map_zero, ← ap_comp, f, ap_d_iCycles]
      obtain ⟨x, hx⟩ := (exact_mk_iff ..).mp s.exact _ eq
      exact ⟨x, injective_ap (K.iCycles i) (by rw [← ap_comp, hp, hx])⟩
  exact ⟨asIso p, hp⟩

lemma exactAt_of_ses (K : HomologicalComplex C c) {i j k : ι}
    (r : c.Rel i j) (r' : c.Rel j k)
    {A B M : C} {a : A ⟶ K.X i} {b : K.X i ⟶ B}
    {u : B ⟶ K.X j} {v : K.X j ⟶ M}
    (s : P.SES a b) (t : P.SES u v)
    (w : M ⟶ K.X k) [mono_w : Mono w]
    (f : b ≫ u = K.d i j) (g : v ≫ w = K.d j k) :
    K.ExactAt j := by
  rw [exactAt_iff_el K i j k (c.prev_eq' r) (c.next_eq' r')]
  intro x hx
  have e : ap v x = 0 := injective_ap w (by rwa [map_zero, ← ap_comp, g])
  obtain ⟨y, rfl⟩ := (exact_mk_iff ..).mp t.exact x e
  have := s.epi
  obtain ⟨z, rfl⟩ := surjective_ap b y
  exact ⟨z, by rw [← f, ap_comp]⟩

private lemma cases₂ (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

lemma StrictAcyclic.of_ses₂ [P.IsClosedUnderIsomorphisms] (K : CochainComplex C (ZMod 2))
    {A B : C} {a : A ⟶ K.X 0} {b : K.X 0 ⟶ B} {u : B ⟶ K.X 1} {v : K.X 1 ⟶ A}
    (s : P.SES a b) (t : P.SES u v)
    (f : b ≫ u = K.d 0 1) (g : v ≫ a = K.d 1 0) :
    P.StrictAcyclic K := by
  have := s.mono
  have := t.mono
  constructor <;> intro i <;> rcases cases₂ i with rfl | rfl
  · exact exactAt_of_ses K (by rfl) (by rfl) t s u g f
  · exact exactAt_of_ses K (by rfl) (by rfl) s t a f g
  · exact s.mid
  · exact t.mid
  · exact P.prop_of_iso (s.isoCycles K (by rfl) _ f).choose s.left
  · exact P.prop_of_iso (t.isoCycles K (by rfl) _ g).choose t.left

end CategoryTheory.ObjectProperty

namespace BSD.SharedCat.Det

variable {P : ObjectProperty C}

def torsion (D : Det P) (K : CochainComplex C (ZMod 2)) : ℝ :=
  D.ses (K.iCycles 0) (K.toCycles 0 1) -
  D.ses (K.iCycles 1) (K.toCycles 1 0)

variable (D : Det P) {K L : CochainComplex C (ZMod 2)}

lemma shift_torsion (w : C → ℝ) (K : CochainComplex C (ZMod 2)) :
    (D.shift w).torsion K = D.torsion K + w (K.X 0) - w (K.X 1) := by
  rw [torsion, torsion, shift_ses, shift_ses]
  linear_combination

variable [P.IsClosedUnderIsomorphisms]

lemma torsion_eq (K : CochainComplex C (ZMod 2))
    {A B : C} {a : A ⟶ K.X 0} {b : K.X 0 ⟶ B} {u : B ⟶ K.X 1} {v : K.X 1 ⟶ A}
    (s : P.SES a b) (t : P.SES u v)
    (f : b ≫ u = K.d 0 1) (g : v ≫ a = K.d 1 0) :
    D.torsion K = D.ses a b - D.ses u v := by
  have h := ObjectProperty.StrictAcyclic.of_ses₂ K s t f g
  have := s.mono
  have := t.mono
  obtain ⟨e, he⟩ := s.isoCycles K (by rfl) _ f
  obtain ⟨w, hw⟩ := t.isoCycles K (by rfl) _ g
  have e₀ := D.naturality s (h.ses 0 1 (by rfl)) e.hom (𝟙 _) w.hom
    (by rw [he, Category.comp_id])
    (by rw [Category.id_comp, ← cancel_mono (K.iCycles 1), toCycles_i, Category.assoc, hw, f])
  have e₁ := D.naturality t (h.ses 1 0 (by rfl)) w.hom (𝟙 _) e.hom
    (by rw [hw, Category.comp_id])
    (by rw [Category.id_comp, ← cancel_mono (K.iCycles 0), toCycles_i, Category.assoc, he, g])
  rw [D.toPreDet.iso_id s.mid] at e₀
  rw [D.toPreDet.iso_id t.mid] at e₁
  unfold torsion
  linear_combination e₀ - e₁

lemma torsion_iso (e : K ≅ L) (h : P.StrictAcyclic K) :
    D.torsion L - D.torsion K = D.iso (e.hom.f 0) - D.iso (e.hom.f 1) := by
  have k := h.of_iso e
  have hnat (i j : ZMod 2) (r : (ComplexShape.up _).Rel i j) :=
    D.naturality (h.ses i j r) (k.ses i j r)
      (cyclesMapIso e i).hom (e.hom.f i) (cyclesMapIso e j).hom
      (cyclesMap_i e.hom i)
      (by
        change _ = _ ≫ cyclesMap e.hom j
        rw [← cancel_mono (L.iCycles j), Category.assoc, Category.assoc, toCycles_i,
          cyclesMap_i, ← Category.assoc (K.toCycles i j), toCycles_i, e.hom.comm])
  unfold torsion
  linear_combination hnat 0 1 (by rfl) - hnat 1 0 (by rfl)

end BSD.SharedCat.Det

variable {C' : Type*} [Category* C'] [Abelian C']
  {P : ObjectProperty C} {Q : ObjectProperty C'}
  [Q.IsClosedUnderIsomorphisms]
  {F : C ⥤ C'} [F.PreservesZeroMorphisms]

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory.ObjectProperty

lemma StrictAcyclic.map {ι : Type*} [AddGroup ι] [One ι]
    {K : CochainComplex C ι} (h : P.StrictAcyclic K) (hf : P.ExactInto Q F) :
    Q.StrictAcyclic ((F.mapHomologicalComplex _).obj K) := by
  let L : CochainComplex C' ι := (F.mapHomologicalComplex _).obj K
  have s (i j : ι) (r : (ComplexShape.up _).Rel i j) := hf.ses (h.ses i j r)
  have m (i : ι) : Mono (F.map (K.iCycles i)) := (s i (i+1) (by rfl)).mono
  have f (i j : ι) : F.map (K.toCycles i j) ≫ F.map (K.iCycles j) = L.d i j := by
    rw [← F.map_comp, toCycles_i]; rfl
  refine ⟨fun i ↦ ?_, fun i ↦ hf.obj (h.term i), fun i ↦ ?_⟩
  · have r : (ComplexShape.up _).Rel (i-1) i := sub_add_cancel ..
    exact exactAt_of_ses L (mono_w := m (i+1)) r (by rfl) (s _ _ r) (s _ _ (by rfl)) _ (f _ _) (f i (i+1))
  · exact Q.prop_of_iso ((s i (i+1) (by rfl)).isoCycles L
      (mono_u := m (i+1)) (by rfl) _ (f i (i+1))).choose
      (hf.obj (h.cycles i))

end CategoryTheory.ObjectProperty

namespace BSD.SharedCat.Det

lemma torsion_map (D : Det Q) {K : CochainComplex C (ZMod 2)}
    (h : P.StrictAcyclic K) (hf : P.ExactInto Q F) :
    D.torsion ((F.mapHomologicalComplex _).obj K) = (D.pullback hf).torsion K := by
  have f (i j : ZMod 2) : F.map (K.toCycles i j) ≫ F.map (K.iCycles j) = F.map (K.d i j) := by
    rw [← F.map_comp, toCycles_i]
  exact D.torsion_eq _ (hf.ses (h.ses 0 1 (by rfl))) (hf.ses (h.ses 1 0 (by rfl)))
    (f 0 1) (f 1 0)

end BSD.SharedCat.Det

end OAI.NumberTheory.BirchSwinnertonDyer
