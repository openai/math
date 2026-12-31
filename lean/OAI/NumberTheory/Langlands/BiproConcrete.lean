module

public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.SbFactor
public import Mathlib.Algebra.Group.Pi.Basic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Finite biproducts in abelian categories

* `bipro.tuple`.
* `Sb.prodPi`: direct sum subobject.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {A B : C}
variable {ι : Type*} {κ : Type*}

namespace Mor

@[simp] theorem sum_apply (s : Finset ι) (f : ι → Mor A B) (x : El A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (AddMonoidHom.mk' (fun g : Mor A B => g x) (fun _ _ => add_apply ..)) f s

theorem map_sum (f : Mor A B) (s : Finset ι) (x : ι → El A) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) :=
  _root_.map_sum f.addHom x s

end Mor

theorem Sb.sum_mem (S : Sb A) {s : Finset ι} {x : ι → El A} (h : ∀ i ∈ s, x i ∈ S) :
    ∑ i ∈ s, x i ∈ S := by
  rw [← Sb.proj_eq_zero, Mor.map_sum]
  exact Finset.sum_eq_zero fun i hi => Sb.proj_eq_zero.mpr (h i hi)

namespace bipro

section

variable [Fintype ι] {X : ι → C}

theorem sum_incl_proj (x : El (bipro X)) :
    ∑ i, incl X i (proj X i x) = x := by
  simpa using Mor.congr (total X) x

end

section

variable [Finite ι] {X Y : ι → C}

theorem el_ext {x y : El (bipro X)} (h : ∀ i, proj X i x = proj X i y) : x = y := by
  let := Fintype.ofFinite ι
  rw [← sum_incl_proj x, ← sum_incl_proj y]
  simp [h]

@[simp] theorem proj_incl_apply (X : ι → C) (i) (a : El (X i)) :
    proj X i (incl X i a) = a := by rw [← Mor.seq_apply]; simp

theorem proj_incl_apply_ne (X : ι → C) {i j} (h : i ≠ j) (a : El (X j)) :
    proj X i (incl X j a) = 0 := by
  rw [← Mor.seq_apply, incl_proj_ne _ h.symm, Mor.zero_apply]

theorem incl_monic (X : ι → C) (i) : (incl X i).Monic := by
  intro _ _ h
  simpa using congrArg (proj X i).act h

theorem proj_epic (X : ι → C) (i) : (proj X i).Epic :=
  fun a => ⟨incl X i a, by simp⟩

/-- Pack a tuple into an element of the biproduct. -/
def tuple (x : ∀ i, El (X i)) : El (bipro X) :=
  letI := Fintype.ofFinite ι
  ∑ i, incl X i (x i)

@[simp] theorem proj_tuple (x : ∀ i, El (X i)) (i) :
    proj X i (tuple x) = x i := by
  let := Fintype.ofFinite ι
  change proj X i (∑ j, incl X j (x j)) = _
  rw [Mor.map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; exact proj_incl_apply_ne X h.symm _
  · simp

@[simp] theorem tuple_eta (x : El (bipro X)) :
    tuple (fun i => proj X i x) = x := el_ext (by simp)

/-- Coordinates identify elements with tuples as abelian groups. -/
def elEquiv (X : ι → C) : El (bipro X) ≃+ (∀ i, El (X i)) where
  toFun x i := proj X i x
  invFun := tuple
  left_inv := tuple_eta
  right_inv x := funext (proj_tuple x)
  map_add' _ _ := funext fun _ => Mor.map_add ..

theorem tuple_injective : Function.Injective (tuple (X := X)) :=
  (elEquiv X).symm.injective

@[simp] theorem tuple_inj {x y : ∀ i, El (X i)} : tuple x = tuple y ↔ x = y :=
  tuple_injective.eq_iff

@[simp] theorem tuple_zero (X : ι → C) : tuple (X := X) (fun _ => 0) = 0 :=
  el_ext (by simp)

@[simp] theorem tuple_eq_zero {x : ∀ i, El (X i)} :
    tuple x = 0 ↔ ∀ i, x i = 0 := by rw [← tuple_zero X, tuple_inj, funext_iff]

theorem tuple_add (x y : ∀ i, El (X i)) :
    tuple (fun i => x i + y i) = tuple x + tuple y := el_ext (by simp)

theorem tuple_neg (x : ∀ i, El (X i)) :
    tuple (fun i => -x i) = -tuple x := el_ext (by simp)

theorem tuple_sub (x y : ∀ i, El (X i)) :
    tuple (fun i => x i - y i) = tuple x - tuple y := el_ext (by simp)

@[simp] theorem lift_apply (f : ∀ i, Mor A (X i)) (a : El A) :
    lift f a = tuple (fun i => f i a) := by
  apply el_ext
  intro i
  rw [proj_tuple, ← Mor.seq_apply, lift_proj]

@[simp] theorem desc_incl_apply (f : ∀ i, Mor (X i) A) (i) (x : El (X i)) :
    desc f (incl X i x) = f i x := by rw [← Mor.seq_apply, incl_desc]

theorem map_apply (f : ∀ i, Mor (X i) (Y i)) (x : El (bipro X)) :
    map f x = tuple (fun i => f i (proj X i x)) := by simp [map]

@[simp] theorem proj_map_apply (f : ∀ i, Mor (X i) (Y i)) (x : El (bipro X)) (i) :
    proj Y i (map f x) = f i (proj X i x) := by rw [map_apply, proj_tuple]

@[simp] theorem map_tuple (f : ∀ i, Mor (X i) (Y i)) (x : ∀ i, El (X i)) :
    map f (tuple x) = tuple (fun i => f i (x i)) := el_ext (by simp)

theorem entry_apply [Finite κ] {Z : κ → C} (f : Mor (bipro X) (bipro Z)) (j i)
    (x : El (X i)) :
    entry f j i x = proj Z j (f (incl X i x)) := by simp [entry]

end

section

variable [Fintype ι] {X : ι → C}

theorem tuple_eq_sum (x : ∀ i, El (X i)) :
    tuple x = ∑ i, incl X i (x i) := by
  simpa using (sum_incl_proj (tuple x)).symm

theorem desc_apply (f : ∀ i, Mor (X i) A) (x : El (bipro X)) :
    desc f x = ∑ i, f i (proj X i x) := by simp [desc_eq_sum]

theorem desc_tuple (f : ∀ i, Mor (X i) A) (x : ∀ i, El (X i)) :
    desc f (tuple x) = ∑ i, f i (x i) := by simp [desc_apply]

variable [Finite κ] {Y : κ → C}

theorem matrix_apply (a : ∀ j i, Mor (X i) (Y j)) (x : El (bipro X)) :
    matrix a x = tuple (fun j => ∑ i, a j i (proj X i x)) := by simp [matrix, desc_apply]

theorem matrix_tuple (a : ∀ j i, Mor (X i) (Y j)) (x : ∀ i, El (X i)) :
    matrix a (tuple x) = tuple (fun j => ∑ i, a j i (x i)) := by simp [matrix_apply]

theorem apply_tuple (f : Mor (bipro X) (bipro Y)) (x : ∀ i, El (X i)) :
    f (tuple x) = tuple (fun j => ∑ i, entry f j i (x i)) := by
  rw [← matrix_tuple, matrix_entry]

end

/-! ### Components after canonical reshuffling -/

section

variable [Finite ι] [Finite κ] (X : ι → C) (e : κ ≃ ι)

@[simp] theorem proj_reindex_hom (x : El (bipro (fun k => X (e k)))) (k) :
    proj X (e k) ((reindex X e).hom x) = proj (fun k => X (e k)) k x := by
  rw [← Mor.seq_apply, reindex_hom_proj]

@[simp] theorem proj_reindex_inv (x : El (bipro X)) (k) :
    proj (fun k => X (e k)) k ((reindex X e).inv x) = proj X (e k) x := by
  rw [← Mor.seq_apply, reindex_inv_proj]

end

section

variable [Finite ι] {J : ι → Type*} [∀ i, Finite (J i)] (X : (Σ i, J i) → C)

@[simp] theorem proj_flatten_hom (x : El (bipro (fun i => bipro (fun j => X ⟨i, j⟩)))) (i j) :
    proj X ⟨i, j⟩ ((flatten X).hom x) =
      proj (fun j => X ⟨i, j⟩) j (proj (fun i => bipro (fun j => X ⟨i, j⟩)) i x) := by
  rw [← Mor.seq_apply, flatten_hom_proj, Mor.seq_apply]

@[simp] theorem proj_flatten_inv (x : El (bipro X)) (i j) :
    proj (fun j => X ⟨i, j⟩) j
      (proj (fun i => bipro (fun j => X ⟨i, j⟩)) i ((flatten X).inv x)) =
        proj X ⟨i, j⟩ x := by
  rw [← proj_flatten_hom, IsoA.inv_hom_apply]

end

section

variable [Finite ι] [Finite κ] (X : ι × κ → C)

@[simp] theorem proj_flattenProd_hom (x : El (bipro (fun i => bipro (fun j => X (i, j))))) (i j) :
    proj X (i, j) ((flattenProd X).hom x) =
      proj (fun j => X (i, j)) j (proj (fun i => bipro (fun j => X (i, j))) i x) := by
  rw [← Mor.seq_apply, flattenProd_hom_proj, Mor.seq_apply]

@[simp] theorem proj_flattenProd_inv (x : El (bipro X)) (i j) :
    proj (fun j => X (i, j)) j
      (proj (fun i => bipro (fun j => X (i, j))) i ((flattenProd X).inv x)) =
        proj X (i, j) x := by
  rw [← proj_flattenProd_hom, IsoA.inv_hom_apply]

end

end bipro

open bipro

variable [Finite ι] {X Y Z : ι → C}

namespace Sb

theorem isSb_prodPi (S : ∀ i, Sb (X i)) :
    IsSb (fun x : El (bipro X) => ∀ i, bipro.proj X i x ∈ S i) :=
  (bipro.map (fun i => (S i).proj)).isSb_ker.congr (by simp [bipro.map_apply])

/-- Product subobject. -/
def prodPi (S : ∀ i, Sb (X i)) : Sb (bipro X) := ⟨_, isSb_prodPi S⟩

@[simp] theorem mem_prodPi {S : ∀ i, Sb (X i)} {x} :
    x ∈ prodPi S ↔ ∀ i, bipro.proj X i x ∈ S i := .rfl

theorem tuple_mem_prodPi {S : ∀ i, Sb (X i)} {x : ∀ i, El (X i)} :
    tuple x ∈ prodPi S ↔ ∀ i, x i ∈ S i := by simp

theorem incl_mem_prodPi {S : ∀ i, Sb (X i)} {i} {x : El (X i)} :
    bipro.incl X i x ∈ prodPi S ↔ x ∈ S i := by
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases e : j = i
    · subst j; simpa using h
    · rw [proj_incl_apply_ne _ e]; exact zero_mem _

@[simp] theorem pull_incl_prodPi (S : ∀ i, Sb (X i)) (i) :
    (bipro.incl X i).pull (prodPi S) = S i :=
  ext fun _ => incl_mem_prodPi

@[simp] theorem push_proj_prodPi (S : ∀ i, Sb (X i)) (i) :
    (bipro.proj X i).push (prodPi S) = S i := by
  refine ext fun x => ⟨?_, fun h => ⟨bipro.incl X i x, incl_mem_prodPi.mpr h, by simp⟩⟩
  rintro ⟨y, h, rfl⟩
  exact h i

theorem prodPi_le_iff {S : ∀ i, Sb (X i)} {T : Sb (bipro X)} :
    prodPi S ≤ T ↔ ∀ i, S i ≤ (bipro.incl X i).pull T := by
  constructor
  · exact fun h i _ hx => h (incl_mem_prodPi.mpr hx)
  · intro h x hx
    let := Fintype.ofFinite ι
    rw [← sum_incl_proj x]
    exact T.sum_mem fun i _ => h i (hx i)

theorem le_prodPi_iff {S : ∀ i, Sb (X i)} {T : Sb (bipro X)} :
    T ≤ prodPi S ↔ ∀ i, (bipro.proj X i).push T ≤ S i := by
  simp_rw [Mor.push_le_iff]
  exact ⟨fun h i _ hx => h hx i, fun h _ hx i => h i hx⟩

theorem prodPi_le_prodPi {S T : ∀ i, Sb (X i)} :
    prodPi S ≤ prodPi T ↔ ∀ i, S i ≤ T i := by simp [prodPi_le_iff]

theorem prodPi_injective : Function.Injective (prodPi (X := X)) := by
  intro S T h
  funext i
  rw [← pull_incl_prodPi S, h, pull_incl_prodPi]

theorem prodPi_inf (S T : ∀ i, Sb (X i)) :
    prodPi (fun i => S i ⊓ T i) = prodPi S ⊓ prodPi T :=
  ext (by simp [forall_and])

theorem prodPi_sup (S T : ∀ i, Sb (X i)) :
    prodPi (fun i => S i ⊔ T i) = prodPi S ⊔ prodPi T := by
  apply le_antisymm
  · rw [prodPi_le_iff]
    intro i
    apply sup_le
    · exact prodPi_le_iff.mp le_sup_left i
    · exact prodPi_le_iff.mp le_sup_right i
  · exact sup_le (prodPi_le_prodPi.mpr fun _ => le_sup_left)
      (prodPi_le_prodPi.mpr fun _ => le_sup_right)

@[simp] theorem prodPi_bot (X : ι → C) : prodPi (X := X) (fun _ => ⊥) = ⊥ :=
  le_antisymm (prodPi_le_iff.mpr fun _ => bot_le) bot_le

@[simp] theorem prodPi_top (X : ι → C) : prodPi (X := X) (fun _ => ⊤) = ⊤ :=
  le_antisymm le_top (le_prodPi_iff.mpr fun _ => le_top)

end Sb

namespace bipro

theorem pull_prodPi (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (Y i)) :
    (map f).pull (Sb.prodPi S) = Sb.prodPi (fun i => (f i).pull (S i)) :=
  Sb.ext (by simp)

theorem push_prodPi (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (X i)) :
    (map f).push (Sb.prodPi S) = Sb.prodPi (fun i => (f i).push (S i)) := by
  refine Sb.ext fun y => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨_, hx i, (proj_map_apply ..).symm⟩
  · have he : ∀ i, ∃ x ∈ S i, f i x = proj Y i y := fun i => h i
    choose x hx hfx using he
    exact ⟨tuple x, Sb.tuple_mem_prodPi.mpr hx, by simp [hfx]⟩

theorem ker_map (f : ∀ i, Mor (X i) (Y i)) :
    (map f).ker = Sb.prodPi (fun i => (f i).ker) := by
  simpa using pull_prodPi f (fun _ => ⊥)

theorem range_map (f : ∀ i, Mor (X i) (Y i)) :
    (map f).range = Sb.prodPi (fun i => (f i).range) := by
  simpa using push_prodPi f (fun _ => ⊤)

theorem monic_map_iff (f : ∀ i, Mor (X i) (Y i)) :
    (map f).Monic ↔ ∀ i, (f i).Monic := by
  simp_rw [Mor.monic_iff_ker]
  rw [ker_map, ← Sb.prodPi_bot, Sb.prodPi_injective.eq_iff, funext_iff]

theorem epic_map_iff (f : ∀ i, Mor (X i) (Y i)) :
    (map f).Epic ↔ ∀ i, (f i).Epic := by
  simp_rw [Mor.epic_iff_range]
  rw [range_map, ← Sb.prodPi_top, Sb.prodPi_injective.eq_iff, funext_iff]

theorem exact_map_iff (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    ExactA (map f) (map g) ↔ ∀ i, ExactA (f i) (g i) := by
  simp_rw [ExactA.iff_range]
  rw [range_map, ker_map, Sb.prodPi_injective.eq_iff, funext_iff]

theorem sends_iff_entry [Finite κ] {W : κ → C} (f : Mor (bipro X) (bipro W))
    (S : ∀ i, Sb (X i)) (T : ∀ j, Sb (W j)) :
    f.Sends (Sb.prodPi S) (Sb.prodPi T) ↔ ∀ j i, (entry f j i).Sends (S i) (T j) := by
  rw [Mor.sends_iff_push, Sb.le_prodPi_iff]
  refine forall_congr' fun j => ?_
  rw [← Mor.seq_push, Mor.push_le_iff, Sb.prodPi_le_iff]
  simp only [entry, Mor.sends_iff_pull, Mor.seq_pull]

end bipro

namespace AF

variable {D : Ac} [Abel D]

omit [Abel C] in
@[simp] theorem proj_biproIso_hom (F : AF C D) (x : El (F (bipro X))) (i) :
    proj (fun i => F (X i)) i ((F.biproIso X).hom x) = F.map (proj X i) x := by
  rw [← Mor.seq_apply, biproIso_hom_proj]

omit [Abel C] in
@[simp] theorem proj_biproIso_inv (F : AF C D) (x : El (bipro (fun i => F (X i)))) (i) :
    F.map (proj X i) ((F.biproIso X).inv x) = proj (fun i => F (X i)) i x := by
  rw [← Mor.seq_apply, biproIso_inv_proj]

theorem sub_prodPi (F : AF C D) (S : ∀ i, Sb (X i)) :
    (F.biproIso X).hom.push (F.sub (Sb.prodPi S)) =
      Sb.prodPi (fun i => F.sub (S i)) := by
  let f := fun i => (S i).incl
  have hr : (bipro.map f).range = Sb.prodPi S := by simp [f, range_map]
  have hm : (bipro.map f).Monic := (monic_map_iff _).mpr fun _ => Sb.incl_monic _
  rw [← hr, F.sub_range_of_monic hm, ← Mor.range_seq, F.biproIso_natural,
    (F.biproIso _).hom_epic.range_seq, range_map]
  rfl

end AF

end OAI.NumberTheory.Langlands
