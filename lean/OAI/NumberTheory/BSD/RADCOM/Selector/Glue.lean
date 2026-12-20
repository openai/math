module
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-! Assemble cuts, using a selector. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Selector
open Sheet

variable {C : Sheet} {X Y : C.Ob} {α : Type*}

/-- Assemble by projecting each bundled summand to its sector. -/
def glue [Finite α] (P : Selector X.End α) (U : α → C.Cut) : C.Cut :=
  let := Fintype.ofFinite α
  Finset.univ.sup fun a => (P {a}).arr.map (U a)

theorem glue_eq [Fintype α] (P : Selector X.End α) (U : α → C.Cut) :
    P.glue U = Finset.univ.sup (fun a => (P {a}).arr.map (U a)) := by
  unfold glue
  rw [Subsingleton.elim (Fintype.ofFinite α) (inferInstance : Fintype α)]

theorem sum_event_apply [Fintype α] (P : Selector X.End α) (x : C.El) :
    ∑ b, (P {b}).arr x = X.id x := by
  let eval : X.End →+ C.El :=
    { toFun := fun f => f.arr x
      map_zero' := rfl
      map_add' := fun f g => Arr.add_apply (f.par g) x }
  have h := map_sum eval (fun b => P {b}) Finset.univ
  rw [P.sum_event] at h
  exact h.symm

section
variable [Finite α] (P : Selector X.End α) (U V : α → C.Cut) (a : α)

theorem glue_le_iff (Z : C.Cut) :
    P.glue U ≤ Z ↔ ∀ b, (P {b}).arr.map (U b) ≤ Z := by
  let := Fintype.ofFinite α
  rw [glue_eq, Finset.sup_le_iff]
  simp

theorem map_le_glue : (P {a}).arr.map (U a) ≤ P.glue U :=
  (P.glue_le_iff ..).mp le_rfl a

theorem stable_glue : P.Stable (P.glue U) := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  exact P.stable_sup (fun _ _ => P.stable_of_le_singleton (P.event_map_le ..))

theorem glue_le_full : P.glue U ≤ X.full :=
  (P.stable_glue U).le_full

theorem glue_inf_cut : P.glue U ⊓ P.cut {a} = (P {a}).arr.map (U a) := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  exact P.direct.sup_inf (fun _ => P.event_map_le ..) a

@[simp] theorem event_map_glue : (P {a}).arr.map (P.glue U) = (P {a}).arr.map (U a) := by
  rw [(P.stable_glue U).map_eq, glue_inf_cut]

theorem glue_le_glue_iff :
    P.glue U ≤ P.glue V ↔ ∀ b, (P {b}).arr.map (U b) ≤ (P {b}).arr.map (V b) := by
  let := Fintype.ofFinite α
  rw [glue_eq, glue_eq]
  exact P.direct.sup_le_iff (fun _ => P.event_map_le ..) (fun _ => P.event_map_le ..)

theorem glue_eq_glue_iff :
    P.glue U = P.glue V ↔ ∀ b, (P {b}).arr.map (U b) = (P {b}).arr.map (V b) := by
  simp only [le_antisymm_iff, glue_le_glue_iff, forall_and]

theorem glue_mono : Monotone P.glue :=
  fun _ _ h => (P.glue_le_glue_iff ..).mpr fun b => Arr.map_mono _ (h b)

variable {Z Z' : C.Cut}

variable {P} in
theorem Stable.glue_const (h : P.Stable Z) : P.glue (fun _ : α => Z) = Z := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  simp_rw [h.map_eq]
  exact h.recompose

theorem mem_glue (x : C.El) :
    x ∈ P.glue U ↔ x ∈ X.full ∧ ∀ b, (P {b}).arr x ∈ (P {b}).arr.map (U b) := by
  constructor
  · intro h
    refine ⟨P.glue_le_full U h, fun b => ?_⟩
    rw [← P.event_map_glue U b]
    exact ⟨_,h,rfl⟩
  · rintro ⟨hx,h⟩
    let := Fintype.ofFinite α
    rw [← Ob.id_apply hx, ← P.sum_event_apply]
    exact Cut.sum_mem _ (fun b _ => P.map_le_glue U b (h b))

theorem le_glue_iff (h : Z ≤ X.full) :
    Z ≤ P.glue U ↔ ∀ b, (P {b}).arr.map Z ≤ (P {b}).arr.map (U b) := by
  constructor
  · intro hl b
    rw [← P.event_map_glue U b]
    exact Arr.map_mono _ hl
  · intro hl x hx
    exact (P.mem_glue U _).mpr ⟨h hx,fun b => hl b ⟨_,hx,rfl⟩⟩

theorem le_glue_const (h : Z ≤ X.full) : Z ≤ P.glue (fun _ => Z) :=
  (P.le_glue_iff _ h).mpr (fun _ => le_rfl)

variable {P} in
theorem Stable.le_iff_map (h : P.Stable Z) (hz : Z' ≤ X.full) :
    Z' ≤ Z ↔ ∀ b, (P {b}).arr.map Z' ≤ (P {b}).arr.map Z := by
  conv => lhs; rhs; rw [← h.glue_const]
  exact P.le_glue_iff _ hz

variable {P} in
theorem Stable.eq_iff_map (h : P.Stable Z) (h' : P.Stable Z') :
    Z = Z' ↔ ∀ b, (P {b}).arr.map Z = (P {b}).arr.map Z' := by
  conv => lhs; lhs; rw [← h.glue_const]
  conv => lhs; rhs; rw [← h'.glue_const]
  exact P.glue_eq_glue_iff _ _

@[simp] theorem glue_bot : P.glue (fun _ => ⊥) = ⊥ :=
  P.stable_bot.glue_const

@[simp] theorem glue_full : P.glue (fun _ => X.full) = X.full :=
  P.stable_full.glue_const

theorem glue_sup : P.glue (fun b => U b ⊔ V b) = P.glue U ⊔ P.glue V := by
  rw [(P.stable_glue _).eq_iff_map ((P.stable_glue U).sup (P.stable_glue V))]
  intro b
  simp [Arr.map_sup]

variable {P} in
omit [Finite α] in
theorem Stable.map_inf (h : P.Stable Z) (h' : P.Stable Z') (s : Set α) :
    (P s).arr.map (Z ⊓ Z') = (P s).arr.map Z ⊓ (P s).arr.map Z' := by
  rw [(h.inf h').map_eq, h.map_eq, h'.map_eq, inf_inf_inf_comm Z (P.cut s), inf_idem]

variable {U V}

theorem glue_inf (h : ∀ b, P.Stable (U b)) (h' : ∀ b, P.Stable (V b)) :
    P.glue (fun b => U b ⊓ V b) = P.glue U ⊓ P.glue V := by
  rw [(P.stable_glue _).eq_iff_map ((P.stable_glue U).inf (P.stable_glue V))]
  intro b
  rw [event_map_glue, (h b).map_inf (h' b),
      (P.stable_glue U).map_inf (P.stable_glue V), event_map_glue, event_map_glue]

theorem mem_glue_of_stable (h : ∀ b, P.Stable (U b)) (x : C.El) :
    x ∈ P.glue U ↔ x ∈ X.full ∧ ∀ b, (P {b}).arr x ∈ U b := by
  rw [mem_glue]
  refine and_congr_right fun _ => forall_congr' fun b => ?_
  rw [(h b).map_eq, Cut.mem_inf]
  exact and_iff_left ((P {b}).arr.apply_mem_im x)

variable {P} {Q : Selector Y.End α} {f : C.Arr}

theorem Intertwines.map_glue (h : P.Intertwines Q f) (V : α → C.Cut) :
    f.map (P.glue V) = Q.glue (fun b => f.map (V b)) := by
  let := Fintype.ofFinite α
  rw [glue_eq, glue_eq, Arr.map_finset_sup]
  refine Finset.sup_congr rfl fun b _ => ?_
  rw [← Arr.map_comp, h.comm, Arr.map_comp]

theorem Intertwines.comap_glue (h : P.Intertwines Q f) (hs : ∀ b, Q.Stable (U b)) :
    f.comap (Q.glue U) = P.glue (fun b => f.comap (U b)) := by
  ext x
  rw [Arr.mem_comap, Q.mem_glue_of_stable hs,
      P.mem_glue_of_stable (fun b => h.stable_comap (hs b)), h.on.src]
  apply and_congr_right
  intro _
  rw [and_iff_right (h.on.apply_mem x)]
  apply forall_congr'
  intro b
  rw [Arr.mem_comap, h.on.src, and_iff_right ((P {b}).on.apply_mem x),
    ← Arr.comp_apply, ← h.comm, Arr.comp_apply]

end

section Length
open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length] [Fintype α] (P : Selector X.End α)

theorem len_glue (U : α → C.Cut) :
    len (P.glue U) = ∑ a, len ((P {a}).arr.map (U a)) := by
  rw [glue_eq]
  exact P.direct.len_sup (fun _ => P.event_map_le ..)

variable {P} {U : C.Cut}

theorem Stable.sum_len_map (h : P.Stable U) :
    ∑ a, len ((P {a}).arr.map U) = len U := by
  conv => rhs; rw [← h.glue_const, len_glue]

theorem le_sum_len_map (P : Selector X.End α) (h : U ≤ X.full) :
    len U ≤ ∑ a, len ((P {a}).arr.map U) :=
  (len_mono (P.le_glue_const h)).trans_eq (P.len_glue _)

theorem stable_of_sum_len_map_le [C.Ranked] (h : U ≤ X.full)
    (h' : ∑ a, len ((P {a}).arr.map U) ≤ len U) : P.Stable U := by
  have he : U = P.glue (fun _ => U) := by
    by_contra hne
    exact (strictMono_len ((P.le_glue_const h).lt_of_ne hne)).not_ge ((P.len_glue _).le.trans h')
  rw [he]
  exact P.stable_glue _

end Length

end OAI.NumberTheory.BSD.RADCOM.Selector
