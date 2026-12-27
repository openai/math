module

public import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Elements of complexes

* `IsCycle K i x` for `x : El (K.X i)`.
* `IsClass K i x y`: `x` represents `y : El (K.homology i)`.
* `IsBoundary K i x` abbreviates `IsClass K i x 0`.

Use `isCycle_iff`, `isBoundary_iff` for differential characterizations,
`IsCycle.exists_class` and `exists_repr` to get classes and representatives,
`IsClass.unique` for uniqueness, `IsClass.eq_iff` for equality modulo boundaries.
-/

@[expose] public section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c) {L : HomologicalComplex C c}

def IsCycle (i : ι) (x : El (K.X i)) : Prop :=
  ∀ j, ap (K.d i j) x = 0

def IsClass (i : ι) (x : El (K.X i)) (y : El (K.homology i)) : Prop :=
  ap (K.pOpcycles i) x = ap (K.homologyι i) y

abbrev IsBoundary (i : ι) (x : El (K.X i)) : Prop := IsClass K i x 0

lemma isCycle_iff (i j : ι) (h : c.next i = j) (x : El (K.X i)) :
    IsCycle K i x ↔ ap (K.d i j) x = 0 := by
  refine ⟨fun hx ↦ hx j, fun hx k ↦ ?_⟩
  by_cases hk : c.Rel i k
  · rwa [← c.next_eq' hk, h]
  · rw [K.shape _ _ hk, ap_zero]

@[simp] lemma isCycle_iCycles (i : ι) (x : El (K.cycles i)) :
    IsCycle K i (ap (K.iCycles i) x) :=
  fun j ↦ by rw [← ap_comp, K.iCycles_d, ap_zero]

lemma isCycle_iff_exists (i : ι) (x : El (K.X i)) :
    IsCycle K i x ↔ ∃ z, ap (K.iCycles i) z = x := by
  rw [isCycle_iff K i _ rfl]
  let s := ShortComplex.mk _ _ (K.iCycles_d i (c.next i))
  exact (exact_iff_function_exact s).mp (s.exact_of_f_is_kernel (K.cyclesIsKernel _ _ rfl)) x

lemma isClass_iCycles (i : ι) (x : El (K.cycles i)) :
    IsClass K i (ap (K.iCycles i) x) (ap (K.homologyπ i) x) := by
  rw [IsClass, ← ap_comp, ← ap_comp, homology_π_ι]

lemma exists_repr (i : ι) (y : El (K.homology i)) : ∃ x, IsClass K i x y := by
  obtain ⟨z, rfl⟩ := surjective_ap (K.homologyπ i) y
  exact ⟨_, isClass_iCycles K i z⟩

@[simp] lemma isClass_zero (i : ι) : IsClass K i 0 0 := by simp [IsClass]

lemma isBoundary_iff (i j : ι) (h : c.prev j = i) (x : El (K.X j)) :
    IsBoundary K j x ↔ ∃ w, ap (K.d i j) w = x := by
  rw [IsBoundary, IsClass, map_zero]
  let s := ShortComplex.mk _ _ (K.d_pOpcycles i j)
  exact (exact_iff_function_exact s).mp (s.exact_of_g_is_cokernel (K.opcyclesIsCokernel _ _ h)) x

@[simp] lemma isBoundary_d (i j : ι) (x : El (K.X i)) :
    IsBoundary K j (ap (K.d i j) x) := by
  rw [IsBoundary, IsClass, ← ap_comp, K.d_pOpcycles, ap_zero, map_zero]

section
variable {K} {i : ι} {x x' : El (K.X i)} {y y' : El (K.homology i)}

lemma IsCycle.exists_lift (hx : IsCycle K i x) : ∃ z, ap (K.iCycles i) z = x :=
  (isCycle_iff_exists ..).mp hx

lemma IsCycle.exists_class (hx : IsCycle K i x) : ∃ y, IsClass K i x y := by
  obtain ⟨z, rfl⟩ := hx.exists_lift
  exact ⟨_, isClass_iCycles K i z⟩

lemma IsClass.unique (hx : IsClass K i x y) (hx' : IsClass K i x y') : y = y' :=
  injective_ap _ (hx.symm.trans hx')

lemma IsClass.isCycle (hx : IsClass K i x y) : IsCycle K i x := by
  intro j
  rw [← p_fromOpcycles, ap_comp, hx, ← ap_comp, homologyι_comp_fromOpcycles, ap_zero]

lemma IsClass.add (hx : IsClass K i x y) (hx' : IsClass K i x' y') :
    IsClass K i (x + x') (y + y') := by
  rw [IsClass, map_add, map_add, hx, hx']

lemma IsCycle.add (hx : IsCycle K i x) (hx' : IsCycle K i x') :
    IsCycle K i (x + x') := by
  intro j
  simp [hx j, hx' j]

lemma IsBoundary.add (hx : IsBoundary K i x) (hx' : IsBoundary K i x') :
    IsBoundary K i (x + x') := by
  simpa using IsClass.add hx hx'

lemma IsClass.sub (hx : IsClass K i x y) (hx' : IsClass K i x' y') :
    IsClass K i (x - x') (y - y') := by
  rw [IsClass, map_sub, map_sub, hx, hx']

lemma IsCycle.sub (hx : IsCycle K i x) (hx' : IsCycle K i x') :
    IsCycle K i (x - x') := by
  intro j
  simp [hx j, hx' j]

lemma IsBoundary.sub (hx : IsBoundary K i x) (hx' : IsBoundary K i x') :
    IsBoundary K i (x - x') := by
  simpa using IsClass.sub hx hx'

lemma IsClass.neg (hx : IsClass K i x y) :
    IsClass K i (-x) (-y) := by
  rw [IsClass, map_neg, map_neg, hx]

lemma IsCycle.neg (hx : IsCycle K i x) :
    IsCycle K i (-x) := by
  intro j
  simp [hx j]

lemma IsBoundary.neg (hx : IsBoundary K i x) :
    IsBoundary K i (-x) := by
  simpa using IsClass.neg hx

lemma IsClass.smul (r : R C) (hx : IsClass K i x y) :
    IsClass K i (r • x) (r • y) := by
  rw [IsClass, map_smul, map_smul, hx]

lemma IsCycle.smul (r : R C) (hx : IsCycle K i x) :
    IsCycle K i (r • x) := by
  intro j
  simp [hx j]

lemma IsBoundary.smul (r : R C) (hx : IsBoundary K i x) :
    IsBoundary K i (r • x) := by
  simpa using IsClass.smul r hx

lemma IsClass.zero_iff (hx : IsClass K i x y) : y = 0 ↔ IsBoundary K i x :=
  ⟨by rintro rfl; exact hx, hx.unique⟩

lemma IsClass.eq_iff (hx : IsClass K i x y) (hx' : IsClass K i x' y') :
    y = y' ↔ IsBoundary K i (x - x') := by
  rw [← sub_eq_zero, (hx.sub hx').zero_iff]

lemma IsClass.map (hx : IsClass K i x y) (f : K ⟶ L) :
    IsClass L i (ap (f.f i) x) (ap (homologyMap f i) y) := by
  rw [IsClass, ← ap_comp, ← ap_comp, homologyι_naturality, ← p_opcyclesMap,
    ap_comp, hx, ap_comp]

lemma IsCycle.map (hx : IsCycle K i x) (f : K ⟶ L) :
    IsCycle L i (ap (f.f i) x) := by
  obtain ⟨y, h⟩ := hx.exists_class
  exact (h.map f).isCycle

lemma IsBoundary.map (hx : IsBoundary K i x) (f : K ⟶ L) :
    IsBoundary L i (ap (f.f i) x) := by
  simpa using IsClass.map hx f

end

lemma exactAt_iff_boundary (i : ι) :
    K.ExactAt i ↔ ∀ x, IsCycle K i x → IsBoundary K i x := by
  simp only [isCycle_iff K i _ rfl, isBoundary_iff K _ i rfl]
  exact exact_iff (K.sc i)

lemma exactAt_iff_el (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k) :
    K.ExactAt j ↔ ∀ x, ap (K.d j k) x = 0 → ∃ w, ap (K.d i j) w = x := by
  simp only [exactAt_iff_boundary, isCycle_iff K j k hk, isBoundary_iff K i j hi]

variable {K}

lemma mono_homologyMap_iff (f : K ⟶ L) (i : ι) :
    Mono (homologyMap f i) ↔
      ∀ x, IsCycle K i x → IsBoundary L i (ap (f.f i) x) → IsBoundary K i x := by
  rw [mono_iff_injective, (injective_iff_map_eq_zero _)]
  constructor
  · intro h x hx hb
    obtain ⟨y, hy⟩ := hx.exists_class
    exact hy.zero_iff.mp (h y ((hy.map f).zero_iff.mpr hb))
  · intro h y hy
    obtain ⟨x, hx⟩ := exists_repr K i y
    exact hx.zero_iff.mpr (h x hx.isCycle ((hx.map f).zero_iff.mp hy))

lemma epi_homologyMap_iff (f : K ⟶ L) (i : ι) :
    Epi (homologyMap f i) ↔
      ∀ y, IsCycle L i y → ∃ x, IsCycle K i x ∧ IsBoundary L i (ap (f.f i) x - y) := by
  rw [epi_iff_surjective]
  constructor
  · intro h y hy
    obtain ⟨v, hv⟩ := hy.exists_class
    obtain ⟨u, hu⟩ := h v
    obtain ⟨x, hx⟩ := exists_repr K i u
    exact ⟨x, hx.isCycle, ((hx.map f).eq_iff hv).mp hu⟩
  · intro h v
    obtain ⟨y, hv⟩ := exists_repr L i v
    obtain ⟨x, hx, e⟩ := h y hv.isCycle
    obtain ⟨u, hu⟩ := hx.exists_class
    exact ⟨u, ((hu.map f).eq_iff hv).mpr e⟩

lemma quasiIsoAt_iff_el (f : K ⟶ L) (i : ι) :
    QuasiIsoAt f i ↔
      (∀ x, IsCycle K i x → IsBoundary L i (ap (f.f i) x) → IsBoundary K i x) ∧
      (∀ y, IsCycle L i y → ∃ x, IsCycle K i x ∧ IsBoundary L i (ap (f.f i) x - y)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_iff_mono_and_epi, mono_homologyMap_iff,
    epi_homologyMap_iff]

lemma ap_comm (f : K ⟶ L) (i j : ι) (x : El (K.X i)) :
    ap (L.d i j) (ap (f.f i) x) = ap (f.f j) (ap (K.d i j) x) := by
  rw [← ap_comp, ← ap_comp, f.comm]

@[simp] lemma ap_iCycles_cyclesMap (f : K ⟶ L) (i : ι) (x : El (K.cycles i)) :
    ap (L.iCycles i) (ap (cyclesMap f i) x) = ap (f.f i) (ap (K.iCycles i) x) := by
  rw [← ap_comp, cyclesMap_i, ap_comp]

variable (K)

@[simp] lemma ap_d_d (i j k : ι) (x : El (K.X i)) :
    ap (K.d j k) (ap (K.d i j) x) = 0 := by
  rw [← ap_comp, K.d_comp_d, ap_zero]

@[simp] lemma ap_d_iCycles (i j : ι) (x : El (K.cycles i)) :
    ap (K.d i j) (ap (K.iCycles i) x) = 0 :=
  isCycle_iCycles K i x j

@[simp] lemma ap_iCycles_toCycles (i j : ι) (x : El (K.X i)) :
    ap (K.iCycles j) (ap (K.toCycles i j) x) = ap (K.d i j) x := by
  rw [← ap_comp, toCycles_i]

@[simp] lemma ap_toCycles_d (i j k : ι) (x : El (K.X i)) :
    ap (K.toCycles j k) (ap (K.d i j) x) = 0 := by
  rw [← ap_comp, d_toCycles, ap_zero]

@[simp] lemma ap_toCycles_iCycles (i j : ι) (x : El (K.cycles i)) :
    ap (K.toCycles i j) (ap (K.iCycles i) x) = 0 := by
  apply injective_ap (K.iCycles j)
  simp

@[simp] lemma ap_iCycles_liftCycles (i j : ι) {A : C} (k : A ⟶ K.X i)
    (hj : c.next i = j) (hk : k ≫ K.d i j = 0) (x : El A) :
    ap (K.iCycles i) (ap (K.liftCycles k j hj hk) x) = ap k x := by
  rw [← ap_comp, liftCycles_i]

@[simp] lemma isCycle_zero (i : ι) : IsCycle K i 0 := (isClass_zero K i).isCycle

@[simp] lemma isBoundary_zero (i : ι) : IsBoundary K i 0 := isClass_zero K i

@[simp] lemma isCycle_d (i j : ι) (x : El (K.X i)) : IsCycle K j (ap (K.d i j) x) :=
  fun _ ↦ ap_d_d ..

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
