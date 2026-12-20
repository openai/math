module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Edge
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}



/-- Admissible family of kernels. -/
class Mode (L : Weaver W G) (b : Bool) : Prop where
  shaded : b = true → L.Shaded

instance : L.Mode false where
  shaded h := by cases h

instance (priority := low) [L.Shaded] (b : Bool) : L.Mode b where
  shaded _ := inferInstance

theorem batch_mono {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
    [Finite ι] {u v : ι → M} (h : ∀ i, u i ≤ v i) : batch u ≤ batch v :=
  Finset.ten_le_ten (fun i _ => h i)

namespace Cloth
variable [Finite ι] (c : L.Cloth ι)

def cyl (i : ι) (U : W.G.Cut) : W.G.Cut :=
  U * (c.erase i).full

theorem cyl_peel [Finite J] {i} (d : Removes i f) (U) :
    c.cyl i U = U * (c.pull f).full := by
  rw [cyl, c.full_rest d]

theorem cyl_mono (i) : Monotone (c.cyl i) :=
  fun _ _ h => mul_le_mul' h le_rfl

theorem cyl_full (i) : c.cyl i (c.fiber i).full = c.full :=
  (c.full_peel (removesSubtype i)).symm

section Cylinders
variable {u v : ι → W.G.Cut} {X : W.G.Cut}

theorem cyl_le {i U} (h : U ≤ (c.fiber i).full) : c.cyl i U ≤ c.full :=
  (c.cyl_mono i h).trans_eq (c.cyl_full i)

theorem cyl_inf {i U V} (h : U ≤ (c.fiber i).full) (hv : V ≤ (c.fiber i).full) :
    c.cyl i (U ⊓ V) = c.cyl i U ⊓ c.cyl i V :=
  inf_mul_cut h hv (le_refl (c.erase i).baseOb.full)

theorem batch_le_cyl (h : ∀ i, u i ≤ (c.fiber i).full) (i) :
    batch u ≤ c.cyl i (u i) := by
  rw [batch_peel (c.pairwise_cut h) (removesSubtype i)]
  exact mul_le_mul' le_rfl ((c.erase i).batch_le (fun j => h j))

theorem le_batch (h : ∀ i, u i ≤ (c.fiber i).full) :
    X ≤ batch u ↔ X ≤ c.full ∧ ∀ i, X ≤ c.cyl i (u i) := by
  refine ⟨fun a => ⟨a.trans (c.batch_le h), fun i => a.trans (c.batch_le_cyl h i)⟩,?_⟩
  rintro ⟨hall,hX⟩
  let t (s : Finset ι) (i : ι) := if i ∈ s then u i else (c.fiber i).full
  have ht (s i) : t s i ≤ (c.fiber i).full := by unfold t; split; exact h i; exact le_rfl
  have claim (s : Finset ι) : X ≤ batch (t s) := by
    induction s using Finset.induction with
    | empty => simpa [t, c.full_batch] using hall
    | @insert i s hi ih =>
      let r := Function.Embedding.subtype (· ≠ i)
      have eq : t (insert i s) ∘ r = t s ∘ r := by
        funext j
        simp [t,r,j.2]
      have hi₁ : t (insert i s) i = u i := by simp [t]
      have hi₂ : t s i = (c.fiber i).full := by simp [t,hi]
      have hub : batch (t s ∘ r) ≤ (c.erase i).full :=
        (c.erase i).batch_le fun j => ht s j
      rw [batch_peel (c.pairwise_cut (ht _)) (removesSubtype i), eq, hi₁, ← exchange (h i) hub]
      rw [batch_peel (c.pairwise_cut (ht _)) (removesSubtype i), hi₂] at ih
      exact le_inf (hX i) ih
  simpa [t] using claim (indices ι)

theorem batch_inf (h : ∀ i, u i ≤ (c.fiber i).full) (hv : ∀ i, v i ≤ (c.fiber i).full) :
    batch (fun i => u i ⊓ v i) = batch u ⊓ batch v := by
  refine le_antisymm (le_inf (batch_mono fun _ => inf_le_left)
    (batch_mono fun _ => inf_le_right)) <|
    (c.le_batch fun i => inf_le_left.trans (h i)).mpr
      ⟨inf_le_left.trans (c.batch_le h), fun i => ?_⟩
  rw [c.cyl_inf (h i) (hv i)]
  exact inf_le_inf (c.batch_le_cyl h i) (c.batch_le_cyl hv i)

end Cylinders

theorem obj_two_diag (i) : (c.erase₂ i i).obj = (c.erase i).obj := by
  apply batch_range (f := .subtype _) (g := .subtype _) c.pairwise_obj
  ext
  simp

theorem cyl_split [Finite J] [Finite K] (d : Divides f g) (i U) :
    c.cyl (f i) U = (c.pull f).cyl i U * (c.pull g).full := by
  rw [cyl, full, ← c.obj_two_diag, c.obj_two_split d, (c.pull f).obj_two_diag,
    W.η.ob_mulT, full_mul, ← mul_assoc]; rfl

omit [Finite ι] in
/-- Ordinary kernels or second-generation shades. -/
def needle (b : Bool) (i : ι) : Profile G → W.G.Cut :=
  bif b then (c.shade i).ker else (c.slot i).ker

def kAt (b : Bool) (i : ι) (P : Profile G) : W.G.Cut := c.cyl i (c.needle b i P)
def kAll (b : Bool) (F : ι → Profile G) : W.G.Cut := batch fun i => c.needle b i (F i)

omit [Finite ι] in
theorem needle_slot (i) : c.needle false i = (c.slot i).ker := rfl
omit [Finite ι] in
theorem needle_shade (i) : c.needle true i = (c.shade i).ker := rfl
omit [Finite ι] in
@[simp] theorem needle_pull (b : Bool) (f : J ↪ ι) (i) :
    (c.pull f).needle b i = c.needle b (f i) := rfl

theorem kAll_false : c.kAll false = c.kernels := rfl
theorem kAll_true : c.kAll true = c.shades := rfl

theorem kAt_peel [Finite J] (b : Bool) {i} (d : Removes i f) (P) :
    c.kAt b i P = c.needle b i P * (c.pull f).full := c.cyl_peel d _

theorem kAt_split [Finite J] [Finite K] (b : Bool) (d : Divides f g) (i P) :
    c.kAt b (f i) P = (c.pull f).kAt b i P * (c.pull g).full :=
  c.cyl_split d i _

omit [Finite ι] in
def needleTape (b : Bool) (i : ι) : Kernel W G :=
  { c.slot i with ker := c.needle b i }

variable [L.Ready] (b : Bool) [L.Mode b]

section
omit [Finite ι]

theorem basic_needle (i) : (c.needleTape b i).Basic := by
  cases b with
  | false => exact c.basic i
  | true =>
    have : L.Shaded := Mode.shaded (b := true) rfl
    exact Shaded.basic_shade ..

theorem needle_le (i P) : c.needle b i P ≤ (c.fiber i).full :=
  (c.basic_needle b i).ker_le _

theorem needle_zero (i) : c.needle b i 0 = (c.fiber i).full :=
  (c.basic_needle b i).ker_zero

theorem needle_sup (i P Q) : c.needle b i (P ⊔ Q) = c.needle b i P ⊓ c.needle b i Q :=
  (c.basic_needle b i).ker_sup ..

theorem needle_anti (i) : Antitone (c.needle b i) := (c.basic_needle b i).ker_anti
theorem continuous_needle (i) : Continuous (c.needle b i) :=
  (c.basic_needle b i).continuous_ker

end

theorem kAt_le (i P) : c.kAt b i P ≤ c.full := c.cyl_le (c.needle_le b i P)

theorem kAt_zero (i) : c.kAt b i 0 = c.full := by rw [kAt, c.needle_zero, c.cyl_full]

theorem kAt_anti (i) : Antitone (c.kAt b i) :=
  fun _ _ h => c.cyl_mono i (c.needle_anti b i h)

theorem kAt_sup (i P Q) : c.kAt b i (P ⊔ Q) = c.kAt b i P ⊓ c.kAt b i Q := by
  unfold kAt
  rw [c.needle_sup, c.cyl_inf (c.needle_le ..) (c.needle_le ..)]

theorem continuous_kAt (i) : Continuous (c.kAt b i) :=
  (c.continuous_needle b i).mul continuous_const

theorem kAll_le (F) : c.kAll b F ≤ c.full :=
  c.batch_le fun _ => c.needle_le ..

theorem kAll_zero : c.kAll b 0 = c.full := by simp [kAll, c.full_batch, c.needle_zero]

theorem kAll_anti : Antitone (c.kAll b) :=
  fun _ _ h => batch_mono fun i => c.needle_anti b i (h i)

theorem kAll_sup (F H) : c.kAll b (F ⊔ H) = c.kAll b F ⊓ c.kAll b H := by
  unfold kAll
  rw [← c.batch_inf (fun _ => c.needle_le ..) (fun _ => c.needle_le ..)]
  exact congrArg _ (funext fun _ => c.needle_sup ..)

theorem kAll_le_kAt (F i) : c.kAll b F ≤ c.kAt b i (F i) :=
  c.batch_le_cyl (fun _ => c.needle_le ..) i

theorem le_kAll {F X} : X ≤ c.kAll b F ↔ X ≤ c.full ∧ ∀ i, X ≤ c.kAt b i (F i) :=
  c.le_batch fun _ => c.needle_le ..

theorem kAll_meets [W.Metric] (F) :
    c.kAll b F = meets c.full (fun i => c.kAt b i (F i)) :=
  eq_of_forall_le_iff fun _ => (c.le_kAll b).trans le_meets_iff.symm

theorem continuous_kAll [W.Metric] : Continuous (c.kAll b) := by
  rw [show c.kAll b = _ from funext (c.kAll_meets b)]
  exact continuous_const.meets fun i => (c.continuous_kAt b i).comp (continuous_apply i)

theorem kAll_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.kAll b F = (c.pull f).kAll b (F ∘ f) :=
  batch_reindex (c.pairwise_cut (fun _ => c.needle_le ..)) h

theorem kAll_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.kAll b F = (c.pull f).kAll b (F ∘ f) * (c.pull g).kAll b (F ∘ g) :=
  batch_split (c.pairwise_cut (fun _ => c.needle_le ..)) d

theorem kAll_peel [Finite J] {i} (d : Removes i f) (F) :
    c.kAll b F = c.needle b i (F i) * (c.pull f).kAll b (F ∘ f) :=
  batch_peel (c.pairwise_cut (fun _ => c.needle_le ..)) d

theorem kAll_atOne (i P) : c.kAll b (atOne i P) = c.kAt b i P := by
  apply le_antisymm
  · simpa only [atOne_self] using c.kAll_le_kAt b (atOne i P) i
  · refine (c.le_kAll b).mpr ⟨c.kAt_le .., fun j => ?_⟩
    by_cases e : j = i
    · rw [e, atOne_self]
    rw [atOne_other e, c.kAt_zero]
    exact c.kAt_le ..

theorem le_kAt_finset_sup {α : Type*} (i) (s : Finset α) (P : α → Profile G)
    {X} (hx : X ≤ c.full) :
    X ≤ c.kAt b i (s.sup P) ↔ ∀ j ∈ s, X ≤ c.kAt b i (P j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change X ≤ c.kAt b i 0 ↔ _
    simp [c.kAt_zero, hx]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, c.kAt_sup, le_inf_iff, ih, Finset.forall_mem_insert]

theorem le_kAll_finset_sup {α : Type*} (s : Finset α) (P : α → ι → Profile G)
    {X} (hx : X ≤ c.full) :
    X ≤ c.kAll b (s.sup P) ↔ ∀ j ∈ s, X ≤ c.kAll b (P j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change X ≤ c.kAll b 0 ↔ _
    simp [c.kAll_zero, hx]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, c.kAll_sup, le_inf_iff, ih, Finset.forall_mem_insert]

theorem kernels_le (F) : c.kernels F ≤ c.full := c.kAll_le false F

@[simp] theorem kernels_zero : c.kernels 0 = c.full := c.kAll_zero false

theorem kernels_anti : Antitone c.kernels := c.kAll_anti false

theorem kernels_sup (F H) : c.kernels (F ⊔ H) = c.kernels F ⊓ c.kernels H :=
  c.kAll_sup false F H

theorem kernels_atOne (i P) : c.kernels (atOne i P) = c.kAt false i P :=
  c.kAll_atOne false i P

theorem continuous_kernels [W.Metric] : Continuous c.kernels := c.continuous_kAll false

theorem kernels_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.kernels F = (c.pull f).kernels (F ∘ f) := c.kAll_reindex false h F

theorem kernels_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.kernels F = (c.pull f).kernels (F ∘ f) * (c.pull g).kernels (F ∘ g) :=
  c.kAll_split false d F

theorem kernels_peel [Finite J] {i} (d : Removes i f) (F) :
    c.kernels F = (c.slot i).ker (F i) * (c.pull f).kernels (F ∘ f) :=
  c.kAll_peel false d F

variable [L.Shaded]

theorem shades_le (F) : c.shades F ≤ c.full := c.kAll_le true F

@[simp] theorem shades_zero : c.shades 0 = c.full := c.kAll_zero true

theorem shades_anti : Antitone c.shades := c.kAll_anti true

theorem shades_sup (F H) : c.shades (F ⊔ H) = c.shades F ⊓ c.shades H :=
  c.kAll_sup true F H

theorem shades_atOne (i P) : c.shades (atOne i P) = c.kAt true i P :=
  c.kAll_atOne true i P

theorem continuous_shades [W.Metric] : Continuous c.shades := c.continuous_kAll true

theorem shades_reindex [Finite J] (h : Function.Surjective f) (F) :
    c.shades F = (c.pull f).shades (F ∘ f) := c.kAll_reindex true h F

theorem shades_split [Finite J] [Finite K] (d : Divides f g) (F) :
    c.shades F = (c.pull f).shades (F ∘ f) * (c.pull g).shades (F ∘ g) :=
  c.kAll_split true d F

theorem shades_peel [Finite J] {i} (d : Removes i f) (F) :
    c.shades F = (c.shade i).ker (F i) * (c.pull f).shades (F ∘ f) :=
  c.kAll_peel true d F

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
