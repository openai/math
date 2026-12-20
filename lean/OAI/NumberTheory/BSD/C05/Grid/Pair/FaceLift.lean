module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.WallLift
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face
public import OAI.NumberTheory.BSD.C04.Face.Join

/-!
# Lifting and joining faces on rational axes

See also `Pair.WidthLift`, `Pair.WallLift`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

variable {ι κ σ τ : Bool → Type}

namespace DFace

section
variable {f f' : DFace ι} {g g' : DFace κ} (p : DWall ι → DWall κ) (c : DWall ι → ℝ)
variable (hc : ∀ w, 0 < c w)
variable (hf : ∀ w, g.thick (p w) = f.thick w * c w)

include hc hf

private theorem reflect_support (w : DWall ι) : p w ∈ g.support ↔ w ∈ f.support := by
  rw [mem_support, hf w, mul_ne_zero_iff_right (hc w).ne', mem_support]

variable (hf' : ∀ w, g'.thick (p w) = f'.thick w * c w)
include hf'

private theorem reflect_le (h : g ≤ g') : f ≤ f' := by
  refine le_def.mpr ⟨fun w hw => (reflect_support p c hc hf' w).mp
    (support_subset h ((reflect_support p c hc hf w).mpr hw)), fun w hw => ?_⟩
  rw [← mul_le_mul_iff_left₀ (hc w), ← hf' w, ← hf w]
  exact thick_le h ((reflect_support p c hc hf w).mpr hw)

private theorem reflect_subset (h : g.Subset g') : f.Subset f' := by
  intro w hw
  apply mul_right_cancel₀ (hc w).ne'
  rw [← hf' w, ← hf w]
  exact h _ ((reflect_support p c hc hf w).mpr hw)

end

end DFace

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)] [∀ b, Finite (τ b)]

theorem DWall.mk_mem_range_push (e : DEmb ι κ) (b) (u : Wall (κ b)) :
    DWall.mk b u ∈ Set.range (DWall.pushEmb e) ↔ u ∈ Set.range (Wall.pushEmb (e b)) := by
  constructor
  · rintro ⟨⟨c, v⟩, h⟩
    rw [DWall.pushEmb_apply, DWall.push_mk] at h
    cases h; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨⟨b, v⟩, rfl⟩

namespace DFace

def lift (f : DFace ι) (e : DEmb ι κ) : DFace κ :=
  fun b => (f b).lift (e b)

@[simp] theorem lift_apply (f : DFace ι) (e : DEmb ι κ) (b : Bool) :
    lift f e b = (f b).lift (e b) := rfl

variable {f g : DFace ι} {w : DWall ι}

@[simp] theorem lift_bot (e : DEmb ι κ) : (⊥ : DFace ι).lift e = ⊥ :=
  funext fun b => Face.lift_bot (e b)

@[simp] theorem lift_id (f : DFace ι) : f.lift (.id _) = f :=
  funext fun b => Face.lift_id (f b)

theorem lift_lift (f : DFace ι) (d : DEmb ι κ) (e : DEmb κ σ) :
    (f.lift d).lift e = f.lift (e.comp d) :=
  funext fun b => Face.lift_lift (f b) (d b) (e b)

@[simp] theorem lift_symm (f : DFace ι) (e : DIso ι κ) :
    (f.lift e.toEmb).lift e.symm.toEmb = f := by
  rw [lift_lift, ← e.symm.comp_toEmb, e.symm_comp]
  exact lift_id _

@[simp] theorem lift_symm' (f : DFace κ) (e : DIso ι κ) :
    (f.lift e.symm.toEmb).lift e.toEmb = f := by
  rw [lift_lift, ← e.comp_toEmb, e.comp_symm]
  exact lift_id _

theorem lift_injective (e : DEmb ι κ) :
    Function.Injective (fun f : DFace ι => f.lift e) :=
  fun _ _ h => funext fun b => Face.lift_injective (e b) (congrFun h b)

@[simp] theorem dim_lift (f : DFace ι) (e : DIso ι κ) : (f.lift e.toEmb).dim = f.dim := by
  simp [dim]

@[simp] theorem thick_lift (f : DFace ι) (e : DEmb ι κ) (w : DWall ι) :
    (f.lift e).thick (w.push e) = f.thick w * w.ratio e :=
  Face.lift_apply (f w.1) (e w.1) w.2

@[simp] theorem free_lift (f : DFace ι) (e : DEmb ι κ) (w : DWall ι) :
    (f.lift e).Free (w.push e) ↔ f.Free w :=
  Face.free_lift (f w.1) (e w.1) w.2

theorem mem_support_lift {e : DEmb ι κ} {v} :
    v ∈ (f.lift e).support ↔ ∃ w ∈ f.support, w.push e = v := by
  constructor
  · intro hv
    obtain ⟨u, hu, eq⟩ := Face.mem_support_lift.mp (mem_support'.mp hv)
    exact ⟨⟨v.1, u⟩, mk_mem_support.mpr hu, congrArg (DWall.mk v.1) eq⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_support, thick_lift]
    exact mul_ne_zero (mem_support.mp hw) (w.ratio_cast_pos e).ne'

@[simp] theorem push_mem_support_lift (e : DEmb ι κ) (w : DWall ι) :
    w.push e ∈ (f.lift e).support ↔ w ∈ f.support := by simp [mem_support_lift]

theorem support_lift (f : DFace ι) (e : DEmb ι κ) :
    (f.lift e).support = f.support.map (DWall.pushEmb e) := by
  ext; rw [mem_support_lift, Finset.mem_map]; rfl

theorem card_lift (f : DFace ι) (e : DEmb ι κ) :
    (f.lift e).support.card = f.support.card := by rw [support_lift, Finset.card_map]

theorem thick_lift_out (f : DFace ι) {e : DEmb ι κ} {v}
    (h : v ∉ Set.range (DWall.pushEmb e)) : (f.lift e).thick v = 0 := by
  apply thick_zero
  intro hv
  obtain ⟨w, _, rfl⟩ := mem_support_lift.mp hv
  exact h ⟨w, rfl⟩

theorem mem_range_lift (e : DEmb ι κ) (g : DFace κ) :
    (∃ f, lift f e = g) ↔ ∀ v ∈ g.support, v ∈ Set.range (DWall.pushEmb e) := by
  constructor
  · rintro ⟨f, rfl⟩ v hv
    obtain ⟨w, _, rfl⟩ := mem_support_lift.mp hv
    exact ⟨w, rfl⟩
  · intro h
    have this (b) : ∃ F, Face.lift F (e b) = g b :=
      (Face.mem_range_lift ..).mpr fun u hu => (DWall.mk_mem_range_push ..).mp
        (h _ (mk_mem_support.mpr hu))
    choose f hf using this
    exact ⟨f, funext hf⟩

theorem lift_mono (e : DEmb ι κ) (h : f ≤ g) : f.lift e ≤ g.lift e :=
  fun b => Face.lift_mono (e b) (h b)

@[simp] theorem lift_le_lift (e : DEmb ι κ) : f.lift e ≤ g.lift e ↔ f ≤ g :=
  ⟨reflect_le (fun w => w.push e) (fun w => w.ratio e) (fun w => w.ratio_cast_pos e)
    (f.thick_lift e) (g.thick_lift e), lift_mono e⟩

theorem Subset.lift (h : f.Subset g) (e : DEmb ι κ) : (f.lift e).Subset (g.lift e) :=
  subset_iff.mpr fun b => (subset_iff.mp h b).lift (e b)

@[simp] theorem lift_subset_lift (e : DEmb ι κ) :
    (f.lift e).Subset (g.lift e) ↔ f.Subset g :=
  ⟨reflect_subset (fun w => w.push e) (fun w => w.ratio e) (fun w => w.ratio_cast_pos e)
    (f.thick_lift e) (g.thick_lift e), fun h => h.lift e⟩

theorem lift_add (f : DFace ι) (w : DWall ι) (t) (e : DEmb ι κ) :
    (f.add w t).lift e = (f.lift e).add (w.push e) (t * w.ratio e) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk, DWall.ratio_mk]
  funext c
  by_cases h : c = b
  · subst c; rw [add_mk, lift_apply, add_mk]; exact Face.lift_add ..
  · simp only [lift_apply, add, Function.update_of_ne h]

theorem lift_erase (f : DFace ι) (w : DWall ι) (e : DEmb ι κ) :
    (f.erase w).lift e = (f.lift e).erase (w.push e) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk]
  funext c
  by_cases h : c = b
  · subst c; rw [erase_mk, lift_apply, erase_mk]; exact Face.lift_erase ..
  · simp only [lift_apply, erase, Function.update_of_ne h]

theorem Cuts.lift {t} (h : f.Cuts g w t) (e : DEmb ι κ) :
    (f.lift e).Cuts (g.lift e) (w.push e) (t * w.ratio e) :=
  ⟨(free_lift ..).mpr h.free, mul_pos h.pos (w.ratio_cast_pos e),
    by rw [h.eq_add, lift_add]⟩

def pad (f : DFace ι) (i : DInc ι κ) : DFace κ :=
  fun b => (f b).pad (i b)

@[simp] theorem pad_apply (f : DFace ι) (i : DInc ι κ) (b : Bool) :
    pad f i b = (f b).pad (i b) := rfl

theorem lift_pad (f : DFace ι) (i : DInc ι κ) : f.lift i.toEmb = f.pad i := rfl

@[simp] theorem pad_bot (i : DInc ι κ) : (⊥ : DFace ι).pad i = ⊥ := lift_bot _

@[simp] theorem pad_refl (f : DFace ι) : f.pad (.refl _) = f := f.lift_id

theorem pad_pad (f : DFace ι) (i : DInc ι κ) (j : DInc κ σ) :
    (f.pad i).pad j = f.pad (i.trans j) :=
  funext fun b => Face.pad_pad (f b) (i b) (j b)

@[simp] theorem thick_pad (f : DFace ι) (i : DInc ι κ) (w : DWall ι) :
    (f.pad i).thick (w.pad i) = f.thick w :=
  Face.pad_apply (f w.1) (i w.1) w.2

@[simp] theorem free_pad (f : DFace ι) (i : DInc ι κ) (w : DWall ι) :
    (f.pad i).Free (w.pad i) ↔ f.Free w :=
  Face.free_pad (f w.1) (i w.1) w.2

theorem pad_add (f : DFace ι) (w : DWall ι) (t) (i : DInc ι κ) :
    (f.add w t).pad i = (f.pad i).add (w.pad i) t := by
  simp [← lift_pad, lift_add, DWall.push_pad]

theorem Cuts.pad {t} (h : f.Cuts g w t) (i : DInc ι κ) :
    (f.pad i).Cuts (g.pad i) (w.pad i) t := by
  simpa [lift_pad, DWall.push_pad] using h.lift i.toEmb

def block (f : DFace ι) (g : DFace κ) : DFace (DSum ι κ) :=
  fun b => (f b).block (g b)

@[simp] theorem block_apply (f : DFace ι) (g : DFace κ) (b : Bool) :
    block f g b = (f b).block (g b) := rfl

end DFace

namespace DIso

def joinFace (s : DIso (DSum ι κ) σ) (f : DFace ι) (g : DFace κ) : DFace σ :=
  fun b => (s b).joinFace (f b) (g b)

@[simp] theorem joinFace_apply (s : DIso (DSum ι κ) σ) (f : DFace ι) (g : DFace κ) (b : Bool) :
    joinFace s f g b = (s b).joinFace (f b) (g b) := rfl

variable (s : DIso (DSum ι κ) σ)

theorem id_joinFace (f : DFace ι) (g : DFace κ) :
    (id _).joinFace f g = f.block g := rfl

theorem comp_joinFace (e : DIso σ τ) (f : DFace ι) (g : DFace κ) :
    (e.comp s).joinFace f g = (s.joinFace f g).lift e.toEmb :=
  funext fun b => ((s b).lift_joinFace (f b) (g b) (e.toEmb b)).symm

variable (f : DFace ι) (g : DFace κ)

theorem joinFace_eq : s.joinFace f g = (f.block g).lift s.toEmb :=
  funext fun b => (Face.lift_block (f b) (g b) (s b).toQEmb).symm

theorem thick_joinFace (w : DWall σ) :
    (s.joinFace f g).thick w = (f.lift s.left).thick w + (g.lift s.right).thick w := rfl

@[simp] theorem dim_joinFace : (s.joinFace f g).dim = f.dim + g.dim := by
  simp only [DFace.dim, joinFace_apply, QIso.dim_joinFace]
  exact add_add_add_comm ..

theorem card_joinFace :
    (s.joinFace f g).support.card = f.support.card + g.support.card := by
  simp only [DFace.support_card, joinFace_apply, QEmb.card_joinFace]
  exact add_add_add_comm ..

@[simp] theorem joinFace_bot : s.joinFace f ⊥ = f.lift s.left :=
  funext fun b => (s b).joinFace_bot (f b)

@[simp] theorem bot_joinFace : s.joinFace ⊥ g = g.lift s.right :=
  funext fun b => (s b).bot_joinFace (g b)

theorem mem_support_joinFace {v} :
    v ∈ (s.joinFace f g).support ↔
      (∃ w ∈ f.support, w.push s.left = v) ∨ (∃ w ∈ g.support, w.push s.right = v) := by
  rw [← DFace.mem_support_lift, ← DFace.mem_support_lift, DFace.mem_support',
      DFace.mem_support', DFace.mem_support']
  exact Face.mem_support_union ((s v.1).disjoint_span (f v.1) (g v.1))

theorem disjoint_range_push :
    Disjoint (Set.range (DWall.pushEmb s.left)) (Set.range (DWall.pushEmb s.right)) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨b, u⟩ hu hu'
  rw [DWall.mk_mem_range_push, left_apply] at hu
  rw [DWall.mk_mem_range_push, right_apply] at hu'
  exact Set.disjoint_left.mp (s b).disjoint_range_push hu hu'

theorem push_ne (w : DWall ι) (v : DWall κ) : w.push s.left ≠ v.push s.right :=
  fun h => Set.disjoint_left.mp s.disjoint_range_push
    (show w.push s.left ∈ _ from ⟨w, rfl⟩) ⟨v, h.symm⟩

theorem subset_joinFace_left : (f.lift s.left).Subset (s.joinFace f g) :=
  DFace.subset_iff.mpr fun b => (s b).subset_joinFace_left (f b) (g b)

@[simp] theorem thick_joinFace_left (w : DWall ι) :
    (s.joinFace f g).thick (w.push s.left) = f.thick w * w.ratio s.left :=
  (s w.1).joinFace_apply_left (f w.1) (g w.1) w.2

@[simp] theorem free_joinFace_left (w : DWall ι) :
    (s.joinFace f g).Free (w.push s.left) ↔ f.Free w :=
  (s w.1).free_joinFace_left (f w.1) (g w.1) w.2

@[simp] theorem push_mem_support_joinFace_left (w : DWall ι) :
    w.push s.left ∈ (s.joinFace f g).support ↔ w ∈ f.support := by
  rw [DFace.mem_support, thick_joinFace_left,
    mul_ne_zero_iff_right (w.ratio_cast_pos s.left).ne', DFace.mem_support]

theorem subset_joinFace_right : (g.lift s.right).Subset (s.joinFace f g) :=
  DFace.subset_iff.mpr fun b => (s b).subset_joinFace_right (f b) (g b)

@[simp] theorem thick_joinFace_right (w : DWall κ) :
    (s.joinFace f g).thick (w.push s.right) = g.thick w * w.ratio s.right :=
  (s w.1).joinFace_apply_right (f w.1) (g w.1) w.2

@[simp] theorem free_joinFace_right (w : DWall κ) :
    (s.joinFace f g).Free (w.push s.right) ↔ g.Free w :=
  (s w.1).free_joinFace_right (f w.1) (g w.1) w.2

@[simp] theorem push_mem_support_joinFace_right (w : DWall κ) :
    w.push s.right ∈ (s.joinFace f g).support ↔ w ∈ g.support := by
  rw [DFace.mem_support, thick_joinFace_right,
    mul_ne_zero_iff_right (w.ratio_cast_pos s.right).ne', DFace.mem_support]

theorem joinFace_add_left (w : DWall ι) (t) :
    s.joinFace (f.add w t) g =
      (s.joinFace f g).add (w.push s.left) (t * w.ratio s.left) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk, DWall.ratio_mk]
  funext c
  by_cases h : c = b
  · subst c
    rw [DFace.add_mk, joinFace_apply, DFace.add_mk]
    exact (s b).joinFace_add_left (f b) (g b) u t
  · simp only [joinFace_apply, DFace.add, Function.update_of_ne h]

theorem joinFace_erase_left (w : DWall ι) :
    s.joinFace (f.erase w) g = (s.joinFace f g).erase (w.push s.left) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk]
  funext c
  by_cases h : c = b
  · subst c
    rw [DFace.erase_mk, joinFace_apply, DFace.erase_mk]
    exact (s b).joinFace_erase_left (f b) (g b) u
  · simp only [joinFace_apply, DFace.erase, Function.update_of_ne h]

theorem cuts_joinFace_left {f f' : DFace ι} {w t} (h : f.Cuts f' w t) :
    (s.joinFace f g).Cuts (s.joinFace f' g) (w.push s.left) (t * w.ratio s.left) :=
  ⟨(free_joinFace_left ..).mpr h.free, mul_pos h.pos (w.ratio_cast_pos s.left),
    by rw [h.eq_add, joinFace_add_left]⟩

theorem joinFace_add_right (w : DWall κ) (t) :
    s.joinFace f (g.add w t) =
      (s.joinFace f g).add (w.push s.right) (t * w.ratio s.right) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk, DWall.ratio_mk]
  funext c
  by_cases h : c = b
  · subst c
    rw [DFace.add_mk, joinFace_apply, DFace.add_mk]
    exact (s b).joinFace_add_right (f b) (g b) u t
  · simp only [joinFace_apply, DFace.add, Function.update_of_ne h]

theorem joinFace_erase_right (w : DWall κ) :
    s.joinFace f (g.erase w) = (s.joinFace f g).erase (w.push s.right) := by
  rcases w with ⟨b, u⟩
  rw [DWall.push_mk]
  funext c
  by_cases h : c = b
  · subst c
    rw [DFace.erase_mk, joinFace_apply, DFace.erase_mk]
    exact (s b).joinFace_erase_right (f b) (g b) u
  · simp only [joinFace_apply, DFace.erase, Function.update_of_ne h]

theorem cuts_joinFace_right {g g' : DFace κ} {w t} (h : g.Cuts g' w t) :
    (s.joinFace f g).Cuts (s.joinFace f g') (w.push s.right) (t * w.ratio s.right) :=
  ⟨(free_joinFace_right ..).mpr h.free, mul_pos h.pos (w.ratio_cast_pos s.right),
    by rw [h.eq_add, joinFace_add_right]⟩

variable {f g} {f' : DFace ι} {g' : DFace κ}

theorem joinFace_mono (hf : f ≤ f') (hg : g ≤ g') :
    s.joinFace f g ≤ s.joinFace f' g' :=
  fun b => (s b).joinFace_mono (hf b) (hg b)

theorem joinFace_subset (hf : f.Subset f') (hg : g.Subset g') :
    (s.joinFace f g).Subset (s.joinFace f' g') := by
  intro v hv
  rcases (s.mem_support_joinFace ..).mp hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [thick_joinFace_left, thick_joinFace_left, hf w hw]
  · rw [thick_joinFace_right, thick_joinFace_right, hg w hw]

@[simp] theorem joinFace_le_joinFace :
    s.joinFace f g ≤ s.joinFace f' g' ↔ f ≤ f' ∧ g ≤ g' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => s.joinFace_mono h.1 h.2⟩
  · exact DFace.reflect_le (fun w => w.push s.left) (fun w => w.ratio s.left)
      (fun w => w.ratio_cast_pos s.left)
      (s.thick_joinFace_left f g) (s.thick_joinFace_left f' g') h
  · exact DFace.reflect_le (fun w => w.push s.right) (fun w => w.ratio s.right)
      (fun w => w.ratio_cast_pos s.right)
      (s.thick_joinFace_right f g) (s.thick_joinFace_right f' g') h

@[simp] theorem joinFace_subset_joinFace :
    (s.joinFace f g).Subset (s.joinFace f' g') ↔ f.Subset f' ∧ g.Subset g' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => s.joinFace_subset h.1 h.2⟩
  · exact DFace.reflect_subset (fun w => w.push s.left) (fun w => w.ratio s.left)
      (fun w => w.ratio_cast_pos s.left)
      (s.thick_joinFace_left f g) (s.thick_joinFace_left f' g') h
  · exact DFace.reflect_subset (fun w => w.push s.right) (fun w => w.ratio s.right)
      (fun w => w.ratio_cast_pos s.right)
      (s.thick_joinFace_right f g) (s.thick_joinFace_right f' g') h

theorem joinFace_inj : s.joinFace f g = s.joinFace f' g' ↔ f = f' ∧ g = g' := by
  simp only [le_antisymm_iff, s.joinFace_le_joinFace]
  exact and_and_and_comm

@[simp] theorem point_joinFace : (s.joinFace f g).Point ↔ f.Point ∧ g.Point := by
  simp [DFace.Point]

theorem curve_joinFace : (s.joinFace f g).Curve ↔
    f.Curve ∧ g.Point ∨ f.Point ∧ g.Curve := by
  rw [DFace.Curve, dim_joinFace]
  unfold DFace.Point DFace.Curve; omega

theorem tiny_joinFace : (s.joinFace f g).Tiny ↔
    f.Tiny ∧ g.Point ∨ f.Point ∧ g.Tiny := by
  rw [DFace.Tiny, dim_joinFace]
  unfold DFace.Point DFace.Tiny; omega

theorem joinFace_tiny (hf : f.Tiny) (hg : g.Point) : (s.joinFace f g).Tiny :=
  s.tiny_joinFace.mpr (.inl ⟨hf, hg⟩)

end DIso

namespace DFace

variable (f : DFace ι) (g : DFace κ)

theorem lift_block (s : DIso (DSum ι κ) σ) :
    (f.block g).lift s.toEmb = s.joinFace f g := (s.joinFace_eq ..).symm

@[simp] theorem dim_block : (f.block g).dim = f.dim + g.dim :=
  (DIso.id _).dim_joinFace ..

@[simp] theorem block_bot : f.block (⊥ : DFace κ) = f.pad .inl :=
  funext fun b => (f b).block_bot

@[simp] theorem bot_block : (⊥ : DFace ι).block g = g.pad .inr :=
  funext fun b => (g b).bot_block

@[simp] theorem thick_block_left (w : DWall ι) :
    (f.block g).thick (w.pad .inl) = f.thick w :=
  Face.block_apply_left (f w.1) (g w.1) w.2

@[simp] theorem free_block_left (w : DWall ι) :
    (f.block g).Free (w.pad .inl) ↔ f.Free w :=
  Face.free_block_left (f w.1) (g w.1) w.2

@[simp] theorem thick_block_right (w : DWall κ) :
    (f.block g).thick (w.pad .inr) = g.thick w :=
  Face.block_apply_right (f w.1) (g w.1) w.2

@[simp] theorem free_block_right (w : DWall κ) :
    (f.block g).Free (w.pad .inr) ↔ g.Free w :=
  Face.free_block_right (f w.1) (g w.1) w.2

theorem block_mono {f f' : DFace ι} {g g' : DFace κ} (hf : f ≤ f') (hg : g ≤ g') :
    f.block g ≤ f'.block g' :=
  (DIso.id _).joinFace_mono hf hg

theorem Subset.block {f f' : DFace ι} {g g' : DFace κ}
    (hf : f.Subset f') (hg : g.Subset g') : (f.block g).Subset (f'.block g') :=
  (DIso.id _).joinFace_subset hf hg

end DFace

end OAI.NumberTheory.BSD.C05
