module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-! Through sections as infinite meets, elementary rules. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)

variable {ι : Type*} (e : ι → T)

attribute [wt] src_ev tgt_ev

section
variable [Finite ι]

@[simp, wt] theorem src_evs : (s.evs e).src = s.obj := rfl
@[simp, wt] theorem tgt_evs : (s.evs e).tgt = V.cols ι := rfl

theorem pr_evs (i : ι) : (V.colsStack ι).pr i ⊚ s.evs e = s.ev (e i) :=
  (V.colsStack ι).pr_lift (f := fun j ↦ s.ev (e j)) (s.on_ev <| e ·) i

@[simp] theorem pr_evs_apply (i : ι) (x : C.El) :
    (V.colsStack ι).pr i (s.evs e x) = s.ev (e i) x :=
  congrArg (fun f : C.Arr ↦ f x) (s.pr_evs e i)

theorem mono_evs_iff : (s.evs e).Mono ↔ s.Detects (Set.range e) := by
  rw [Arr.mono_iff, src_evs]
  constructor
  · intro h x hx hz
    refine h hx ((V.colsStack ι).el_ext ?_ ?_ (fun i ↦ ?_))
    · change _ ∈ (s.evs e).tgt.full
      wt
    · wt
    · rw [pr_evs_apply, hz _ ⟨i, rfl⟩, map_zero]
  · intro h x hx hz
    apply h hx
    rintro _ ⟨i, rfl⟩
    rw [← s.pr_evs_apply e i, hz, map_zero]

end

namespace Detects
variable {s} {S S' : Set T}

theorem mono (h : s.Detects S) (hS : S ⊆ S') : s.Detects S' :=
  fun _ hx hz ↦ h hx (fun t ht ↦ hz t (hS ht))

theorem ext (h : s.Detects S) {x y} (hx : x ∈ s.obj.full) (hy : y ∈ s.obj.full)
    (he : ∀ t ∈ S, s.ev t x = s.ev t y) : x = y := by
  apply sub_eq_zero.mp
  exact h (s.obj.full.sub_mem hx hy) (fun t ht ↦ by rw [map_sub, he t ht, sub_self])

theorem arrow_ext (h : s.Detects S) {X} {f g}
    (hf : f :ₒ X ⟶ s.obj) (hg : g :ₒ X ⟶ s.obj)
    (he : ∀ t ∈ S, s.ev t ⊚ f = s.ev t ⊚ g) : f = g := by
  refine Arr.ext (by wt) (by wt) (fun x ↦ h.ext (by wt) (by wt) (fun t ht ↦ ?_))
  exact congrArg (fun a : C.Arr ↦ a x) (he t ht)

end Detects

variable [C.Length] [C.Complete] (U : ι → C.Cut) (S : Set T) (Y : C.Cut) {A : C.Cut}

theorem le_tests_iff :
    A ≤ s.tests e U ↔ A ≤ s.obj.full ∧ ∀ i, (s.ev (e i)).map A ≤ U i := by
  unfold tests
  rw [le_csInf_iff (OrderBot.bddBelow _) (Set.insert_nonempty ..),
    Set.forall_mem_insert, Set.forall_mem_range]
  exact and_congr_right fun h ↦ forall_congr' fun _ ↦ (Arr.map_le_iff_le_comap (by wt)).symm

theorem le_via_iff :
    A ≤ s.via S Y ↔ A ≤ s.obj.full ∧ ∀ t ∈ S, (s.ev t).map A ≤ Y := by
  rw [via, le_tests_iff]
  exact and_congr Iff.rfl Subtype.forall

theorem le_through_iff :
    A ≤ s.through Y ↔ A ≤ s.obj.full ∧ ∀ t, (s.ev t).map A ≤ Y := by
  simp only [through, le_via_iff, Set.mem_univ, forall_true_left]

@[wt] theorem tests_le_full : s.tests e U ≤ s.obj.full :=
  ((s.le_tests_iff e U).mp le_rfl).1

theorem map_tests (i) : (s.ev (e i)).map (s.tests e U) ≤ U i :=
  ((s.le_tests_iff e U).mp le_rfl).2 i

@[wt] theorem via_le_full : s.via S Y ≤ s.obj.full :=
  ((s.le_via_iff S Y).mp le_rfl).1

theorem map_via {t} (ht : t ∈ S) : (s.ev t).map (s.via S Y) ≤ Y :=
  ((s.le_via_iff S Y).mp le_rfl).2 t ht

@[wt] theorem through_le_full : s.through Y ≤ s.obj.full :=
  ((s.le_through_iff Y).mp le_rfl).1

theorem map_through (t) : (s.ev t).map (s.through Y) ≤ Y :=
  ((s.le_through_iff Y).mp le_rfl).2 t

theorem ev_mem_tests (i) {x} (hx : x ∈ s.tests e U) : s.ev (e i) x ∈ U i :=
  Arr.map_le_iff.mp (s.map_tests e U i) x hx

theorem ev_mem_via {t} (ht : t ∈ S) {x} (hx : x ∈ s.via S Y) : s.ev t x ∈ Y :=
  Arr.map_le_iff.mp (s.map_via S Y ht) x hx

theorem ev_mem_through (t) {x} (hx : x ∈ s.through Y) : s.ev t x ∈ Y :=
  Arr.map_le_iff.mp (s.map_through Y t) x hx

theorem tests_inf (U' : ι → C.Cut) :
    s.tests e (fun i ↦ U i ⊓ U' i) = s.tests e U ⊓ s.tests e U' := by
  refine eq_of_forall_le_iff fun A ↦ ?_
  simp only [le_tests_iff, le_inf_iff, forall_and]
  tauto

theorem via_inf (Z : C.Cut) :
    s.via S (Y ⊓ Z) = s.via S Y ⊓ s.via S Z :=
  s.tests_inf (fun t : S ↦ t.val) (fun _ ↦ Y) (fun _ ↦ Z)

theorem through_inf (Z : C.Cut) :
    s.through (Y ⊓ Z) = s.through Y ⊓ s.through Z :=
  s.via_inf _ Y Z

theorem tests_mono : Monotone (s.tests e) :=
  fun _ _ h ↦ (s.le_tests_iff _ _).mpr ⟨by wt, fun i ↦ (s.map_tests _ _ i).trans (h i)⟩

theorem via_mono : Monotone (s.via S) := fun _ _ h ↦ s.tests_mono _ (fun _ ↦ h)
theorem through_mono : Monotone s.through := s.via_mono _

@[simp] theorem tests_full : s.tests e (fun _ ↦ V.full) = s.obj.full := by
  apply le_antisymm (s.tests_le_full ..)
  exact (s.le_tests_iff _ _).mpr ⟨le_rfl, fun _ ↦ by wt⟩

@[simp] theorem via_full : s.via S V.full = s.obj.full := s.tests_full _
@[simp] theorem through_full : s.through V.full = s.obj.full := s.via_full _

theorem via_anti : Antitone (fun S ↦ s.via S Y) := by
  intro S S' h
  exact (s.le_via_iff _ _).mpr ⟨by wt, fun _ ht ↦ s.map_via _ _ (h ht)⟩

theorem through_le_via : s.through Y ≤ s.via S Y :=
  s.via_anti Y (Set.subset_univ S)

theorem via_range : s.via (Set.range e) Y = s.tests e (fun _ ↦ Y) := by
  refine eq_of_forall_le_iff fun _ ↦ ?_
  rw [le_via_iff, le_tests_iff, Set.forall_mem_range]

omit [C.Length] [C.Complete] in
@[simp] theorem via_univ : s.via Set.univ Y = s.through Y := rfl

@[simp] theorem via_empty : s.via ∅ Y = s.obj.full := by
  refine eq_of_forall_le_iff fun _ ↦ ?_
  simp [le_via_iff]

theorem via_union (S' : Set T) :
    s.via (S ∪ S') Y = s.via S Y ⊓ s.via S' Y := by
  refine eq_of_forall_le_iff fun _ ↦ ?_
  simp only [le_inf_iff, le_via_iff, Set.mem_union, or_imp, forall_and]
  tauto

omit [C.Length] [C.Complete] in
private theorem le_comap_iff (f : C.Arr) :
    A ≤ f.comap Y ↔ A ≤ f.src.full ∧ f.map A ≤ Y := by
  rw [← and_iff_right_of_imp (show A ≤ f.comap Y → A ≤ f.src.full from
    fun h ↦ h.trans (f.comap_le_full _))]
  exact and_congr_right fun h ↦ (Arr.map_le_iff_le_comap h).symm

@[simp] theorem via_singleton (t : T) : s.via {t} Y = (s.ev t).comap Y := by
  refine eq_of_forall_le_iff fun _ ↦ ?_
  simp [le_via_iff, le_comap_iff]

theorem via_insert (t : T) :
    s.via (insert t S) Y = (s.ev t).comap Y ⊓ s.via S Y := by
  rw [← Set.singleton_union, via_union, via_singleton]

theorem tests_eq [Finite ι] :
    s.tests e U = (s.evs e).comap ((V.colsStack ι).box U) := by
  refine eq_of_forall_le_iff fun Z ↦ ?_
  have hZ : (s.evs e).map Z ≤ (V.colsStack ι).total.full := (s.evs e).map_le_full _
  rw [le_tests_iff, le_comap_iff, src_evs, (V.colsStack ι).le_box_iff hZ]
  simp only [← Arr.map_comp, pr_evs]

theorem map_evs_tests [Finite ι] :
    (s.evs e).map (s.tests e U) = (s.evs e).im ⊓ (V.colsStack ι).box U := by
  rw [tests_eq, Arr.map_comap]

theorem tests_bot [Finite ι] : s.tests e (fun _ ↦ ⊥) = (s.evs e).ker := by
  rw [tests_eq, Stack.box_bot, Arr.comap_bot]

theorem mem_tests [Finite ι] (x) :
    x ∈ s.tests e U ↔ x ∈ s.obj.full ∧ ∀ i, s.ev (e i) x ∈ U i := by
  have hx : s.evs e x ∈ (V.colsStack ι).total.full := (s.evs e).apply_mem _
  simp only [tests_eq, Arr.mem_comap, src_evs, Stack.mem_box, hx, pr_evs_apply, true_and]

theorem mem_via (hS : S.Finite) (x) :
    x ∈ s.via S Y ↔ x ∈ s.obj.full ∧ ∀ t ∈ S, s.ev t x ∈ Y := by
  let := hS.fintype
  rw [via, mem_tests]
  exact and_congr Iff.rfl Subtype.forall

variable {s S}

theorem Detects.via_bot (h : s.Detects S) : s.via S ⊥ = ⊥ := by
  refine bot_unique fun x hx ↦ ?_
  rw [Cut.mem_bot]
  exact h (s.via_le_full _ _ hx)
    (fun _ ht ↦ Cut.mem_bot.mp (s.ev_mem_via _ _ ht hx))

theorem Detects.through_bot (h : s.Detects S) : s.through ⊥ = ⊥ :=
  (h.mono (Set.subset_univ _)).via_bot

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
