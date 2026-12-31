module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# Structural properties of pads
 -/

public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Oscillator OC
namespace Vertical.Pad

variable {I J : Type} (P : Pad J)

@[simp] theorem tax_zero : P.tax 0 = P := by simp [tax]

theorem tax_tax (x y : ℝ) : (P.tax x).tax y = P.tax (x+y) := by simp [tax, add_assoc]

@[simp] theorem tax_name (x : ℝ) : (P.tax x).name = P.name := rfl
@[simp] theorem tax_time (x : ℝ) : (P.tax x).time = P.time := rfl
@[simp] theorem tax_center (x : ℝ) (j : J) : (P.tax x).center j = P.center j + x := rfl
@[simp] theorem tax_active (x t : ℝ) (j : J) :
    ((P.tax x).port j).Active t ↔ (P.port j).Active t := Iff.rfl

theorem Good.tax {P : Pad J} (h : P.Good) (x : ℝ) : (P.tax x).Good := by
  refine ⟨fun j ↦ ?_, h.active, fun _ ↦ add_lt_add_left (h.row _) _,
    fun _ ↦ add_lt_add_left (h.center _) _⟩
  obtain ⟨ha,hr,hp⟩ := h.portGood j
  exact ⟨ha, by simp only [Pad.tax]; linarith, by simp only [Pad.tax]; linarith⟩

theorem Good.rename {P : Pad J} (h : P.Good) (e) : (P.rename e).Good :=
  ⟨h.portGood, h.active, h.row, h.center⟩

theorem Good.sub {P : Pad J} (h : P.Good) (i : I ↪ J) : (P.sub i).Good :=
  ⟨fun _ ↦ h.portGood _, fun _ ↦ h.active _, fun _ ↦ h.row _, fun _ ↦ h.center _⟩

variable [Finite J]

theorem mem_dom (o : Var) : o ∈ P.dom ↔ ∃ j, P.name j = o := by
  simp [dom]

@[simp] theorem name_mem (j : J) : P.name j ∈ P.dom := (P.mem_dom _).mpr ⟨_,rfl⟩

@[simp] theorem tax_dom (x : ℝ) : (P.tax x).dom = P.dom := rfl

theorem rename_dom (e) : (P.rename e).dom = P.dom.map e.toEmbedding := by
  ext
  simp [mem_dom, rename, ← Equiv.eq_symm_apply]

variable (p : ℕ) [Fact p.Prime] (L : Type)

@[simp] theorem osc_dom : (P.osc p L).dom = P.dom := rfl

@[simp] theorem osc_delta (o : Var) : (P.osc p L).delta o = 0 := by
  simp [osc, Osc.make]

@[simp] theorem osc_port (j : J) : (P.osc p L).port (P.name j) = P.port j := by
  simp [osc, Osc.make, P.name.injective.extend_apply]

variable {p} {L} {N L' : Type} (c : LocalScene p N)

@[simp] theorem kit_osc : (P.kit c L).osc = P.osc p L := rfl

theorem kit_stock : (P.kit c L).stock =
    ⋃ j, full c.frame (0, P.time) (fun _ ↦ .X (P.name j)) (P.center j) := rfl

theorem kit_full (j : J) :
    (P.kit c L).Full c.frame (0,P.time) (fun _ ↦ .X (P.name j)) (P.center j) :=
  fun _ ha ↦ Set.mem_iUnion.mpr ⟨j,ha⟩

@[simp] theorem pull_kit (f : L' → L) : (P.kit c L).pull f = P.kit c L' := by
  apply Kit.ext
  · exact Osc.ext rfl rfl (by funext; simp [Osc.pull])
  · simp [kit_stock, Set.image_iUnion, pull_full, Function.comp_def]

theorem rename_kit (e) : (P.kit c L).rename e = (P.rename e).kit c L := by
  apply Kit.ext
  · symm
    rw [Kit.rename_osc, kit_osc, kit_osc]
    refine Osc.ext_dom (P.rename_dom e) (fun o ho ↦ ?_)
    obtain ⟨j,rfl⟩ := ((P.rename e).mem_dom _).mp ho
    rw [osc_port, osc_delta]
    simp [Osc.rename, rename]; rfl
  · simp [kit_stock, Set.image_iUnion, rename_full, rename]

theorem pull_over (K : Kit c.s p N L) (f : L' → L) :
    (P.over c K).pull f = P.over c (K.pull f) := by simp [over, Kit.pull_union]

theorem rename_over (K : Kit c.s p N L) (e) :
    (P.over c K).rename e = (P.rename e).over c (K.rename e) := by
  simp [over, Kit.rename_union, rename_kit]

theorem over_add (K : Kit c.s p N L) (S) :
    P.over c (K.add S) = (P.over c K).add S :=
  K.add_union _ _

theorem sub_over (K : Kit c.s p N L) : K.Sub (P.over c K) := Kit.sub_union_left

theorem over_full (K : Kit c.s p N L) (j : J) :
    (P.over c K).Full c.frame (0,P.time) (fun _ ↦ .X (P.name j)) (P.center j) :=
  fun _ ha ↦ .inr (P.kit_full c j ha)

variable {P}

private theorem good_osc (h : P.Good) (R) : (P.osc p L).Good R where
  good o ho := by
    obtain ⟨j,rfl⟩ := (P.mem_dom _).mp ho
    rw [osc_port]; exact h.portGood j
  prior o l := by rw [osc_delta]; exact uses_zero
  gauss o l := by rw [osc_delta]; exact gauss_zero
  here o l := by rw [osc_delta]; exact Osc.here_zero
  control := by simp

set_option backward.isDefEq.respectTransparency.types false in
theorem Good.live (h : P.Good) {t : ℝ} (j : J) (ht : (P.port j).Active t) :
    (P.kit c L).Live t (fun _ ↦ .X (P.name j)) := by
  have ha : P.name j ∈ (P.osc p L).active t :=
    ⟨P.name_mem _, by rw [osc_port]; exact ht⟩
  have he : (P.osc p L).coord t false (P.name j) = (fun _ ↦ .X (P.name j)) := by
    funext; simp [Osc.coord, Osc.power, Osc.row]
  rw [← he]
  exact (good_osc h _).live_coord ha false

theorem Good.kit (h : P.Good) : (P.kit c L).Good := by
  refine ⟨good_osc h _, fun a ha ↦ ?_⟩
  rw [kit_stock] at ha
  obtain ⟨j,ha⟩ := Set.mem_iUnion.mp ha
  have hop : (P.kit c L).Open (fun _ ↦ .X (P.name j)) :=
    ⟨_,(h.live c j (h.active j)).here⟩
  exact hop.legal_full a ha

variable {c} {K : Kit c.s p N L}

theorem Fresh.notMem (hf : P.Fresh K) (j : J) : P.name j ∉ K.osc.dom :=
  fun hm ↦ Finset.disjoint_left.mp hf hm (P.name_mem j)

theorem Fresh.compat (hf : P.Fresh K) : K.Compat (P.kit c L) :=
  fun _ h₁ h₂ ↦ (Finset.disjoint_left.mp hf h₁ h₂).elim

theorem Fresh.sub_over (hf : P.Fresh K) : (P.kit c L).Sub (P.over c K) :=
  hf.compat.sub_union_right

theorem Fresh.tax (hf : P.Fresh K) (x : ℝ) : (P.tax x).Fresh K := hf

theorem Good.over (h : P.Good) (hk : K.Good) (hf : P.Fresh K) :
    (P.over c K).Good :=
  hk.union (h.kit c) hf.compat

theorem Good.live_over (h : P.Good) (hk : K.Good) (hf : P.Fresh K)
    {t : ℝ} (j : J) (ht : (P.port j).Active t) :
    (P.over c K).Live t (fun _ ↦ .X (P.name j)) :=
  (h.live c j ht).extend hf.sub_over (h.kit c) (h.over hk hf)

theorem fresh_iff : P.Fresh K ↔ ∀ j, P.name j ∉ K.osc.dom := by
  refine ⟨fun h ↦ h.notMem, fun h ↦ Finset.disjoint_left.mpr ?_⟩
  intro o ho ho'
  obtain ⟨j,rfl⟩ := (P.mem_dom _).mp ho'
  exact h j ho

variable (J) in
theorem exists_names (D : Finset Var) : ∃ i : J ↪ Var, ∀ j, i j ∉ D := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat J
  let e : J ↪ ℕ := ⟨f,hf⟩
  let i := e.trans (D.finite_toSet.infinite_compl.natEmbedding _)
  exact ⟨i.trans (.subtype _), fun j ↦ (i j).property⟩

theorem Fresh.pull (hf : P.Fresh K) (f : L' → L) : P.Fresh (K.pull f) := hf

theorem Fresh.mono {H : Kit c.s p N L} (hf : P.Fresh K) (hs : H.Sub K) :
    P.Fresh H := Disjoint.mono_left hs.osc.dom hf

theorem Fresh.extend (hf : P.Fresh K) {H : Kit c.s p N L} (ha : K.Apart (P.over c K) H) :
    P.Fresh H :=
  Finset.disjoint_left.mpr fun o ho hm ↦ Finset.disjoint_left.mp hf
    (ha o (hf.sub_over.osc.dom hm) ho) hm

theorem union_over (P : Pad J) {H : Kit c.s p N L} (hs : K.Sub H) :
    H.union (P.over c K) = P.over c H := by
  rw [over, over, ← Kit.union_assoc, hs.union_right]

variable (P c)

theorem sub_dom [Finite I] (i : I ↪ J) : (P.sub i).dom ⊆ P.dom := by
  intro o ho
  obtain ⟨j,rfl⟩ := ((P.sub i).mem_dom _).mp ho
  exact P.name_mem (i j)

theorem sub_kit [Finite I] (i : I ↪ J) : ((P.sub i).kit c L).Sub (P.kit c L) := by
  refine ⟨⟨P.sub_dom i, ?_, by simp⟩, ?_⟩
  · intro o ho
    obtain ⟨j,rfl⟩ := ((P.sub i).mem_dom _).mp ho
    rw [kit_osc, kit_osc, (P.sub i).osc_port]
    exact P.osc_port p L (i j)
  · rw [kit_stock]
    exact Set.iUnion_subset (fun j ↦ P.kit_full c (i j))

@[expose] def atom (j : J) : Pad Unit :=
  P.sub ⟨fun _ ↦ j, fun _ _ _ ↦ rfl⟩

@[expose] def erase (j : J) : Pad {i // i ≠ j} :=
  P.sub (.subtype _)

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite J] in
@[simp] theorem dom_atom (j : J) : (P.atom j).dom = {P.name j} := by
  ext; simp [mem_dom, atom, sub, eq_comm]

@[simp] theorem dom_erase (j : J) : (P.erase j).dom = P.dom.erase (P.name j) := by
  ext o
  rw [mem_dom, Finset.mem_erase, mem_dom]
  constructor
  · rintro ⟨⟨i,hi⟩,rfl⟩
    exact ⟨P.name.injective.ne hi, i, rfl⟩
  · rintro ⟨h,i,rfl⟩
    exact ⟨⟨i, fun e ↦ h (by rw [e])⟩,rfl⟩

theorem fresh_atom_erase (j : J) : (P.atom j).Fresh ((P.erase j).kit c L) := by
  simp [Fresh]

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite J] in
theorem atom_kit (j : J) : (P.atom j).kit c L =
    ⟨Osc.single (P.name j) (P.port j) 0,
      full c.frame (0,P.time) (fun _ ↦ .X (P.name j)) (P.center j)⟩ := by
  refine Kit.ext ?_ ?_
  · rw [kit_osc]
    refine Osc.ext_dom (P.dom_atom j) (fun o ho ↦ ?_)
    obtain ⟨i,rfl⟩ := ((P.atom j).mem_dom _).mp ho
    rw [osc_port, osc_delta]
    simp [atom, sub, Osc.single, Osc.make]
  · ext; simp [kit_stock, atom, sub]

theorem kit_split (j : J) :
    ((P.erase j).kit c L).union ((P.atom j).kit c L) = P.kit c L := by
  have h : (((P.erase j).kit c L).union ((P.atom j).kit c L)).Sub (P.kit c L) :=
    (P.sub_kit c _).union (P.sub_kit c _)
  refine Kit.ext (h.osc.eq ?_) (h.stock.antisymm ?_)
  · simp
  · rw [kit_stock]
    refine Set.iUnion_subset (fun i a ha ↦ ?_)
    by_cases hi : i = j
    · subst i; exact .inr ((P.atom j).kit_full c () ha)
    · exact .inl ((P.erase j).kit_full c ⟨i,hi⟩ ha)

theorem kit_empty [IsEmpty J] : P.kit c L = Kit.empty :=
  Kit.ext (Osc.ext_dom (by simp [dom, Osc.empty]; infer_instance) (by simp [mem_dom]))
    (by simp [kit_stock])

end Vertical.Pad
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
