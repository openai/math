module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Loc
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Support API

A screen gives projections to space regions. We use this for Laurent
exponents. Finite Boolean combinations of closed regions suffice.
Intersections are exact even for arbitrary sets (so one can say "on"
without measurability hypotheses).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

/-- Support screen in `Ω`. -/
structure Screen (E : Point) (X : Type) [AddCommGroup X] [Module E.R X]
    (Ω : Type) [TopologicalSpace Ω] where
  cut : Set Ω → Module.End E.R X
  bottom : cut ∅ = 0
  top : cut Set.univ = 1
  inter (s t) : cut (s ∩ t) = cut s * cut t
  open_compl {s} (h : IsOpen s) : cut sᶜ = 1 - cut s
  closed {ι : Type} (s : ι → Set Ω) : (∀ i, IsClosed (s i)) →
    (cut (⋂ i, s i)).range = ⨅ i, (cut (s i)).range

namespace Screen

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {Ω : Type} [TopologicalSpace Ω]
  (D : Screen E X Ω) {s t : Set Ω} {x y : X}

theorem cut_inter (s t) (x) : D.cut (s ∩ t) x = D.cut s (D.cut t x) := by
  rw [D.inter]; rfl

theorem cut_cut (s t) (x) : D.cut s (D.cut t x) = D.cut t (D.cut s x) := by
  rw [← cut_inter, Set.inter_comm, cut_inter]

/-- Support condition. -/
def On (x : X) (s : Set Ω) : Prop := D.cut s x = x

theorem on_cut (s x) : D.On (D.cut s x) s := by
  rw [On, ← cut_inter, Set.inter_self]

@[simp] theorem on_zero (s) : D.On 0 s := map_zero _

@[simp] theorem on_univ (x) : D.On x Set.univ := by rw [On, D.top]; rfl

@[simp] theorem on_empty : D.On x ∅ ↔ x = 0 := by rw [On, D.bottom]; exact eq_comm

/-- Summand on a region. -/
def part (s : Set Ω) : Submodule E.R X := LinearMap.ker (1 - D.cut s)

theorem mem_part : x ∈ D.part s ↔ D.On x s :=
  (sub_eq_zero (G := X)).trans eq_comm

theorem part_eq_range (s) : D.part s = (D.cut s).range :=
  Submodule.ext fun x => D.mem_part.trans
    ⟨fun h => ⟨x,h⟩, by rintro ⟨y, rfl⟩; exact D.on_cut _ _⟩

theorem shut_part [Loc E X] (s) : Shut (D.part s) := shut_ker _

@[simp] theorem part_univ : D.part Set.univ = ⊤ := top_unique fun x _ => D.mem_part.mpr (D.on_univ x)

@[simp] theorem part_empty : D.part ∅ = ⊥ := Submodule.ext fun _ => D.mem_part.trans D.on_empty

namespace On

variable {D}

theorem mem (h : D.On x s) : x ∈ D.part s := D.mem_part.mpr h

theorem eq (h : D.On x s) : D.cut s x = x := h

theorem mono (h : D.On x s) (hst : s ⊆ t) : D.On x t := by
  have H := (D.cut_inter t s x)
  rw [Set.inter_eq_self_of_subset_right hst, h.eq] at H
  exact H.symm

theorem cut (h : D.On x s) (t) : D.On (D.cut t x) s := by rw [On, cut_cut, h.eq]

theorem inter (hs : D.On x s) (ht : D.On x t) : D.On x (s ∩ t) := by
  rw [On, cut_inter, ht.eq, hs.eq]

theorem add (hx : D.On x s) (hy : D.On y s) : D.On (x+y) s := by
  rw [On, map_add, hx.eq, hy.eq]

theorem sub (hx : D.On x s) (hy : D.On y s) : D.On (x-y) s := by
  rw [On, map_sub, hx.eq, hy.eq]

theorem neg (h : D.On x s) : D.On (-x) s := by rw [On, map_neg, h.eq]

theorem zero (h : D.On x s) (hs : ∀ a, a ∈ s → False) : x = 0 :=
  D.on_empty.mp (h.mono (fun _ ha => (hs _ ha).elim))

theorem nonempty (h : D.On x s) (hn : x ≠ 0) : s.Nonempty := by
  by_contra hs
  exact hn (h.zero fun a ha => hs ⟨a, ha⟩)

theorem cut_zero (h : D.On x s) {t} (hs : s ⊆ tᶜ) : D.cut t x = 0 :=
  ((h.cut t).inter (D.on_cut ..)).zero (fun _ ha => hs ha.1 ha.2)

theorem cut_compl (h : D.On x s) : D.cut sᶜ x = 0 := h.cut_zero (by simp)

theorem congr (h : D.On x s) {t u : Set Ω}
    (he : ∀ a ∈ s, (a ∈ t ↔ a ∈ u)) : D.cut t x = D.cut u x := by
  have eq : t ∩ s = u ∩ s := Set.ext (fun a => and_congr_left (he a))
  rw [← h.eq, ← cut_inter, eq, cut_inter]

end On

theorem part_mono : Monotone D.part :=
  fun _ _ h _ hx => ((D.mem_part.mp hx).mono h).mem

theorem part_inter (s t) : D.part (s ∩ t) = D.part s ⊓ D.part t :=
  le_antisymm (le_inf (D.part_mono Set.inter_subset_left) (D.part_mono Set.inter_subset_right))
    (fun _ h => ((D.mem_part.mp h.1).inter (D.mem_part.mp h.2)).mem)

theorem disjoint_part (h : s ∩ t = ∅) : Disjoint (D.part s) (D.part t) := by
  rw [disjoint_iff, ← part_inter, h, D.part_empty]

theorem part_iInter {ι : Type} {s : ι → Set Ω} (hs : ∀ i, IsClosed (s i)) :
    D.part (⋂ i, s i) = ⨅ i, D.part (s i) := by
  simp only [D.part_eq_range, D.closed _ hs]

theorem on_iInter {ι : Type} {s : ι → Set Ω} (hs : ∀ i, IsClosed (s i)) :
    D.On x (⋂ i, s i) ↔ ∀ i, D.On x (s i) := by
  simp only [← D.mem_part, D.part_iInter hs, Submodule.mem_iInf]

@[simp] theorem on_inter : D.On x (s ∩ t) ↔ D.On x s ∧ D.On x t := by
  rw [← D.mem_part, ← D.mem_part, ← D.mem_part, D.part_inter]
  rfl

theorem part_fin_all {ι : Type*} (r : Finset ι) (P : ι → Ω → Prop) :
    D.part {a | ∀ i ∈ r, P i a} = ⨅ i ∈ r, D.part {a | P i a} := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r _ ih =>
    simp only [Finset.forall_mem_insert, Set.ofPred_and, part_inter, ih, Finset.iInf_insert]

theorem on_fin_all {ι : Type*} {r : Finset ι} {P : ι → Ω → Prop} :
    D.On x {a | ∀ i ∈ r, P i a} ↔ ∀ i ∈ r, D.On x {a | P i a} := by
  simp only [← D.mem_part, D.part_fin_all, Submodule.mem_iInf]

theorem on_all {ι : Type*} [Finite ι] {P : ι → Ω → Prop} :
    D.On x {a | ∀ i, P i a} ↔ ∀ i, D.On x {a | P i a} := by
  let := Fintype.ofFinite ι
  simpa using D.on_fin_all (x := x) (r := Finset.univ) (P := P)

/-- Regions with splitting. -/
def Mask (s : Set Ω) : Prop := D.cut sᶜ = 1 - D.cut s

theorem mask_open (hs : IsOpen s) : D.Mask s := D.open_compl hs

namespace Mask

variable {D}

theorem compl (hs : D.Mask s) : D.Mask sᶜ := by
  unfold Mask at *
  rw [compl_compl, hs, sub_sub_cancel]

theorem cut_compl (hs : D.Mask s) (x) : D.cut sᶜ x = x - D.cut s x :=
  DFunLike.congr_fun hs x

theorem split (hs : D.Mask s) (x) : D.cut s x + D.cut sᶜ x = x := by
  rw [hs.cut_compl, add_sub_cancel]

theorem part_union (hs : D.Mask s) (t) :
    D.part (s ∪ t) = D.part s ⊔ D.part t := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (D.part_mono Set.subset_union_left) (D.part_mono Set.subset_union_right))
  rw [← hs.split x]
  apply Submodule.add_mem_sup
  · exact (D.on_cut ..).mem
  · exact (((D.mem_part.mp hx).cut sᶜ).inter (D.on_cut ..)).mono
      (fun _ ha => ha.1.resolve_left ha.2) |>.mem

end Mask

theorem mask_of_compl (h : D.Mask sᶜ) : D.Mask s := (compl_compl s) ▸ h.compl

theorem mask_closed (h : IsClosed s) : D.Mask s := D.mask_of_compl (D.mask_open h.isOpen_compl)

namespace Mask

variable {D}

theorem inter (hs : D.Mask s) (ht : D.Mask t) : D.Mask (s ∩ t) := by
  unfold Mask
  ext x
  change D.cut _ x = x - D.cut _ x
  have good : D.On (x - D.cut (s ∩ t) x) (s ∩ t)ᶜ := by
    rw [cut_inter, ← sub_add_sub_cancel x (D.cut t x), ← ht.cut_compl, ← hs.cut_compl]
    exact ((D.on_cut ..).mono (Set.compl_subset_compl.mpr Set.inter_subset_right)).add
      ((D.on_cut ..).mono (Set.compl_subset_compl.mpr Set.inter_subset_left))
  simpa [On, (D.on_cut ..).cut_compl] using good

theorem union (hs : D.Mask s) (ht : D.Mask t) : D.Mask (s ∪ t) :=
  D.mask_of_compl (by rw [Set.compl_union]; exact hs.compl.inter ht.compl)

end Mask

theorem mask_fin_all {ι : Type*} {r : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ r, D.Mask {a | P i a}) :
    D.Mask {a | ∀ i ∈ r, P i a} := by
  classical
  induction r using Finset.induction_on with
  | empty =>
    simpa using D.mask_open isOpen_univ
  | @insert i r _ ih =>
    simp only [Finset.forall_mem_insert, Set.ofPred_and] at *
    exact h.1.inter (ih h.2)

theorem mask_all {ι : Type*} [Finite ι] {P : ι → Ω → Prop}
    (h : ∀ i, D.Mask {a | P i a}) :
    D.Mask {a | ∀ i, P i a} := by
  let := Fintype.ofFinite ι
  simpa using D.mask_fin_all (P := P) (r := Finset.univ) (fun i _ => h i)

theorem mask_ge {f : Ω → ℝ} (hf : Continuous f) (b : ℝ) : D.Mask {a | b ≤ f a} :=
  D.mask_closed (isClosed_le continuous_const hf)

theorem mask_lt {f : Ω → ℝ} (hf : Continuous f) (b : ℝ) : D.Mask {a | f a < b} :=
  D.mask_open (isOpen_lt hf continuous_const)

theorem mask_Ico {f : Ω → ℝ} (hf : Continuous f) (a b : ℝ) :
    D.Mask {x | f x ∈ Set.Ico a b} :=
  (D.mask_ge hf a).inter (D.mask_lt hf b)

theorem on_ge {f : Ω → ℝ} (hf : Continuous f) (b : ℝ)
    (h : ∀ a < b, D.On x {p | a ≤ f p}) :
    D.On x {p | b ≤ f p} := by
  let u (a : Set.Iio b) := {p | a.val ≤ f p}
  have hu : D.On x (⋂ a, u a) :=
    (D.on_iInter (s := u) (fun _ => isClosed_le continuous_const hf)).mpr
      (fun a => h a.1 a.2)
  exact hu.mono (fun p hp => le_of_forall_lt_imp_le_of_dense
    (fun a ha => Set.mem_iInter.mp hp ⟨a,ha⟩))

/-- Bounded in one real observable. -/
def Boxed (x : X) (f : Ω → ℝ) : Prop := ∃ a b, D.On x {p | f p ∈ Set.Ico a b}

/-- Cumulative cut on `f`. -/
def below (f : Ω → ℝ) (a : ℝ) := D.cut {p | f p < a}

/-- Interval cut, start `a`, width `w`. -/
def slice (f : Ω → ℝ) (a w : ℝ) := D.cut {p | f p ∈ Set.Ico a (a+w)}

theorem slice_eq {f : Ω → ℝ} (hf : Continuous f) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) (x : X) :
    D.slice f a w x = D.below f (a+w) x - D.below f a x := by
  let s := {p | f p < a}
  let t := {p | f p < a + w}
  unfold slice
  rw [show {p | f p ∈ Set.Ico a (a+w)} = sᶜ ∩ t by ext; simp [s,t],
    D.cut_inter, (D.mask_lt hf a).cut_compl, ← D.cut_inter,
    Set.inter_eq_self_of_subset_left (show s ⊆ t from fun _ h => LT.lt.trans_le h (le_add_of_nonneg_right hw))]
  rfl

namespace Boxed

variable {D} {f : Ω → ℝ}

theorem cut (h : D.Boxed x f) (s) : D.Boxed (D.cut s x) f := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,h.cut s⟩

theorem induction (h : D.Boxed x f) (hf : Continuous f)
    {w : ℝ} (hw : 0 < w) (P : X → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (leaf : ∀ a, P (D.slice f a w x)) : P x := by
  obtain ⟨a, b, h⟩ := h
  have bot : D.below f a x = 0 := h.cut_zero (fun _ hp => not_lt.mpr hp.1)
  obtain ⟨n, hn⟩ := Archimedean.arch (b - a) hw
  have hbn : b ≤ a + n.succ • w :=
    (sub_le_iff_le_add'.mp hn).trans (by rw [succ_nsmul]; gcongr; exact le_add_of_nonneg_right hw.le)
  have eq : D.below f (a + n.succ • w) x = x :=
    (h.mono (t := {p | f p < _}) (fun _ hp => hp.2.trans_le hbn)).eq
  rw [← eq]
  clear hn hbn eq
  induction n with
  | zero => simpa [D.slice_eq hf _ hw.le, bot] using leaf a
  | succ n ih =>
    have := add _ _ (leaf (a + n.succ • w)) ih
    rw [D.slice_eq hf _ hw.le, sub_add_cancel] at this
    rwa [succ_nsmul, ← add_assoc]

theorem exists_slice (h : D.Boxed x f) (hf : Continuous f)
    {w : ℝ} (hw : 0 < w) (hx : x ≠ 0) : ∃ a, D.slice f a w x ≠ 0 := by
  by_contra! hg
  exact hx (h.induction hf hw (· = 0) (fun _ _ => by simp +contextual) hg)

end Boxed

variable {Λ : Type} [TopologicalSpace Λ]

/-- Change coordinates by a continuous map. -/
def push (f : Ω → Λ) (hf : Continuous f) : Screen E X Λ where
  cut s := D.cut (f ⁻¹' s)
  bottom := D.bottom
  top := D.top
  inter s t := D.inter (f ⁻¹' s) (f ⁻¹' t)
  open_compl h := D.open_compl (h.preimage hf)
  closed s h := by
    rw [Set.preimage_iInter]
    exact D.closed _ (fun i => (h i).preimage hf)

end Screen
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
