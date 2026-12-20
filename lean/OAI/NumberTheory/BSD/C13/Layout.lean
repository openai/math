module

public import OAI.NumberTheory.BSD.C15.Mixed.Slot
public import OAI.NumberTheory.BSD.C13.Frame.Defs
public import OAI.NumberTheory.BSD.FParts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C13
open BSD.Mixed

@[ext] structure Layout (X : Case) (d : ℕ) where
  dir : Fin X.a
  slots : Fin d ↪ ℕ

/-! ## Vertical axes -/

section
variable (X : Case) {d : ℕ}

/-- Vertical unrestricted mark. -/
def lam : Axis := spare X (⟨0, X.pos⟩, 0, 0)

/-- Vertical markers. -/
def y (i : Fin d) : Axis := spare X (⟨0, X.pos⟩, 0, i.val + 2)

def yScope (d : ℕ) : Scope := Finset.univ.image (y X (d := d))

def vScope (d : ℕ) : Scope := yScope X d ∪ {lam X}

theorem lam_color : (lam X).color = .E := color_spare _ _
theorem lam_div : (lam X).div = true := div_spare _ _
theorem y_color (i : Fin d) : (y X i).color = .E := color_spare _ _
theorem y_div (i : Fin d) : (y X i).div = true := div_spare _ _

theorem y_injective : Function.Injective (y X (d := d)) := by
  intro i j h
  unfold y at h
  have g := congrArg (fun t => t.2.2) (spare_injective X h)
  exact Fin.ext (Nat.add_right_cancel g)

theorem y_ne_lam (i : Fin d) : y X i ≠ lam X := by
  unfold y lam
  exact fun h => Nat.succ_ne_zero _ (congrArg (fun t => t.2.2) (spare_injective X h))

theorem mem_yScope {j} : j ∈ yScope X d ↔ ∃ i : Fin d, y X i = j := by simp [yScope]

theorem y_mem (i : Fin d) : y X i ∈ yScope X d := (mem_yScope X).mpr ⟨i, rfl⟩

theorem parts_v (d : ℕ) : FParts₂ (yScope X d) {lam X} (vScope X d) :=
  .of_disjoint <| by simp [mem_yScope, y_ne_lam]

theorem y_uniform (d : ℕ) : Uniform (yScope X d) .E := by
  constructor
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
    exact y_color X i
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
    exact y_div X i

private theorem uniform_join {U V : Scope} (h : Uniform U .E) (g : Uniform V .E) :
    Uniform (U ∪ V) .E :=
  ⟨fun _ hj => (Finset.mem_union.mp hj).elim (fun x => h.1 x) (fun x => g.1 x),
   fun _ hj => (Finset.mem_union.mp hj).elim (fun x => h.2 x) (fun x => g.2 x)⟩

private theorem mate {U V T : Scope} (p : FParts₂ U V T) : T \ U = V :=
  Finset.ext fun j => by
    rw [Finset.mem_sdiff, p.mem]
    constructor
    · exact fun h => h.1.resolve_left h.2
    · exact fun h => ⟨Or.inr h, Finset.disjoint_left.mp p.swap.disj h⟩

theorem lam_uniform : Uniform {lam X} .E := by
  constructor
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact lam_color X
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact lam_div X

theorem v_uniform (d : ℕ) : Uniform (vScope X d) .E :=
  uniform_join (y_uniform X d) (lam_uniform X)

def vSplit (d : ℕ) : Split (vScope X d) where
  m := yScope X d
  m_sub := (parts_v X d).left
  uniform := v_uniform X d

theorem vSplit_m (d : ℕ) : (vSplit X d).m = yScope X d := rfl
theorem vSplit_u (d : ℕ) : (vSplit X d).u = {lam X} := mate (parts_v X d)

def vWidth (a t : Fin d → ℚ) : Width :=
  ∑ i, a i • FMat.outer ((y X i).row - t i • (lam X).row)

/-- Label of a horizontal reference among the four quaternion basis labels. -/
def tag (i : Axis) : Fin 4 := (label X i).2
end

/-! ## Layout -/

namespace Layout

variable {X : Case} {d : ℕ} (L : Layout X d)

def pair (i : Fin d) : BSD.Mixed.Pair := slot X L.dir (L.slots i)
def z (i : Fin d) : Axis := (L.pair i).z
def mu (i : Fin d) : Axis := (L.pair i).u
def extra (q : Fin 4) : Axis := spare X (L.dir, q, 1)

/-- Treat d = 1 separately, for definitional identification with the singleton pair. -/
def focus {M : Type} : {d : ℕ} → (Fin d → M) → M → M
  | 1, a, _ => a 0
  | _, _, x => x

def zScope : Scope :=
  focus (fun i => {L.z i}) (Finset.univ.image L.z)

def muScope : Scope :=
  focus (fun i => {L.mu i}) (Finset.univ.image L.mu)

def hScope : Scope := L.zScope ∪ L.muScope

def extraScope : Scope := Finset.univ.image L.extra

def refs : Scope := L.muScope ∪ L.extraScope

def stage : Scope := vScope X d ∪ L.refs

def markers : Scope := yScope X d ∪ L.zScope

def total : Scope := L.stage ∪ L.zScope

def hWidth (c t : Fin d → ℚ) : Width :=
  let f := fun i => c i • FMat.outer ((L.z i).row - t i • (L.mu i).row)
  focus f (∑ i, f i)

/-- Horizontal mixed shape (no extra axes). -/
def shape (c t : Fin d → ℚ) : BSD.Mixed.Shape :=
  ⟨L.zScope, L.muScope, L.hWidth c t⟩

theorem shape_one (L : Layout X 1) (c t : Fin 1 → ℚ) :
    L.shape c t = (L.pair 0).line (t 0) (c 0) := rfl

theorem hWidth_eq (c t : Fin d → ℚ) :
    L.hWidth c t = ∑ i, c i • FMat.outer ((L.z i).row - t i • (L.mu i).row) := by
  match d with
  | 0 => rfl
  | 1 => rw [Fin.sum_univ_one]; rfl
  | _+2 => rfl

private theorem focus_image (f : Fin d → Axis) :
    focus (fun i => {f i}) (Finset.univ.image f) = Finset.univ.image f := by
  match d with
  | 0 => rfl
  | 1 =>
    change ({f 0} : Finset Axis) = _
    rw [Fin.univ_succ]
    simp
  | _+2 => rfl

theorem zScope_eq : L.zScope = Finset.univ.image L.z := focus_image _
theorem muScope_eq : L.muScope = Finset.univ.image L.mu := focus_image _

theorem mem_zScope {j} : j ∈ L.zScope ↔ ∃ i, L.z i = j := by simp [L.zScope_eq]
theorem mem_muScope {j} : j ∈ L.muScope ↔ ∃ i, L.mu i = j := by simp [L.muScope_eq]
theorem mem_extraScope {j} : j ∈ L.extraScope ↔ ∃ q, L.extra q = j := by simp [extraScope]

theorem z_mem (i) : L.z i ∈ L.zScope := L.mem_zScope.mpr ⟨i, rfl⟩
theorem mu_mem (i) : L.mu i ∈ L.muScope := L.mem_muScope.mpr ⟨i, rfl⟩
theorem extra_mem (q) : L.extra q ∈ L.extraScope := L.mem_extraScope.mpr ⟨q, rfl⟩

theorem pair_valid (i) : (L.pair i).Valid := slot_valid ..
theorem pair_apart {i j} (h : i ≠ j) : (L.pair i).Apart (L.pair j) :=
  slot_apart_n (L.slots.injective.ne h)

theorem z_injective : Function.Injective L.z :=
  fun _ _ h => by_contra fun hn => (L.pair_apart hn).z h

theorem mu_injective : Function.Injective L.mu :=
  fun _ _ h => by_contra fun hn => (L.pair_apart hn).u h

theorem z_ne_mu (i j) : L.z i ≠ L.mu j := by
  rcases eq_or_ne i j with rfl | h
  · exact (L.pair_valid i).ne
  · exact (L.pair_apart h).zu

theorem label_mu (i) : label X (L.mu i) = (L.dir, 0) := label_slot_u ..
theorem label_extra (q) : label X (L.extra q) = (L.dir, q) := label_spare ..
theorem tag_mu (i) : tag X (L.mu i) = 0 := congrArg Prod.snd (L.label_mu i)
theorem tag_extra (q) : tag X (L.extra q) = q := congrArg Prod.snd (L.label_extra q)

theorem label_ref {j} (hj : j ∈ L.refs) : label X j = (L.dir, tag X j) := by
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨i, rfl⟩ := L.mem_muScope.mp hj
    rw [L.label_mu, L.tag_mu]
  · obtain ⟨q, rfl⟩ := L.mem_extraScope.mp hj
    rw [L.label_extra, L.tag_extra]

theorem extra_injective : Function.Injective L.extra :=
  Function.LeftInverse.injective L.tag_extra

theorem parts_h : FParts₂ L.zScope L.muScope L.hScope :=
  .of_disjoint (by
    refine Finset.disjoint_iff_ne.mpr ?_
    intro i hi j hj
    obtain ⟨i, rfl⟩ := L.mem_zScope.mp hi
    obtain ⟨j, rfl⟩ := L.mem_muScope.mp hj
    exact L.z_ne_mu i j)

theorem h_uniform : Uniform L.hScope .E := by
  constructor
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, rfl⟩ := L.mem_zScope.mp hj
      exact (L.pair_valid i).color_z
    · obtain ⟨i, rfl⟩ := L.mem_muScope.mp hj
      exact (L.pair_valid i).color_u
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, rfl⟩ := L.mem_zScope.mp hj
      exact (L.pair_valid i).div_z
    · obtain ⟨i, rfl⟩ := L.mem_muScope.mp hj
      exact (L.pair_valid i).div_u

theorem z_uniform : Uniform L.zScope .E :=
  L.h_uniform.mono L.parts_h.left

theorem mu_uniform : Uniform L.muScope .E :=
  L.h_uniform.mono L.parts_h.right

theorem extra_uniform : Uniform L.extraScope .E := by
  constructor
  · intro j hj
    obtain ⟨q, rfl⟩ := L.mem_extraScope.mp hj
    exact color_spare _ _
  · intro j hj
    obtain ⟨q, rfl⟩ := L.mem_extraScope.mp hj
    exact div_spare _ _

theorem refs_uniform : Uniform L.refs .E :=
  uniform_join L.mu_uniform L.extra_uniform

theorem stage_uniform : Uniform L.stage .E :=
  uniform_join (v_uniform X d) L.refs_uniform

theorem total_uniform : Uniform L.total .E :=
  uniform_join L.stage_uniform L.z_uniform

theorem markers_uniform : Uniform L.markers .E :=
  uniform_join (y_uniform X d) L.z_uniform

theorem spare_notMem_h (k) : spare X k ∉ L.hScope := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, hi⟩ := L.mem_zScope.mp h
    exact spare_notMem_slot X L.dir (L.slots i) k (by rw [← hi]; exact (L.pair i).z_mem)
  · obtain ⟨i, hi⟩ := L.mem_muScope.mp h
    exact spare_notMem_slot X L.dir (L.slots i) k (by rw [← hi]; exact (L.pair i).u_mem)

theorem disjoint_extra_h : Disjoint L.extraScope L.hScope := by
  refine Finset.disjoint_left.mpr ?_
  intro j hj
  obtain ⟨q, rfl⟩ := L.mem_extraScope.mp hj
  exact L.spare_notMem_h _

theorem disjoint_v_h : Disjoint (vScope X d) L.hScope := by
  refine Finset.disjoint_left.mpr ?_
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
    exact L.spare_notMem_h _
  · rw [Finset.mem_singleton.mp hj]
    exact L.spare_notMem_h _

theorem disjoint_v_extra : Disjoint (vScope X d) L.extraScope := by
  refine Finset.disjoint_right.mpr ?_
  intro j hj h
  obtain ⟨q, rfl⟩ := L.mem_extraScope.mp hj
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, hi⟩ := (mem_yScope X).mp h
    have : i.val + 2 = 1 := congrArg (fun t => t.2.2) (spare_injective X hi)
    omega
  · have : (1 : ℕ) = 0 := congrArg (fun t => t.2.2) (spare_injective X (Finset.mem_singleton.mp h))
    exact Nat.noConfusion this

theorem parts_refs : FParts₂ L.muScope L.extraScope L.refs :=
  .of_disjoint (Finset.disjoint_of_subset_left L.parts_h.right L.disjoint_extra_h.symm)

theorem parts_stage : FParts₂ (vScope X d) L.refs L.stage :=
  .of_disjoint (Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_of_subset_right L.parts_h.right L.disjoint_v_h, L.disjoint_v_extra⟩)

theorem parts_markers : FParts₂ (yScope X d) L.zScope L.markers :=
  .of_disjoint (L.disjoint_v_h.mono (parts_v X d).left L.parts_h.left)

theorem parts_total : FParts₂ L.stage L.zScope L.total :=
  .of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_of_subset_right L.parts_h.left L.disjoint_v_h,
     Finset.disjoint_union_left.mpr ⟨L.parts_h.swap.disj,
       Finset.disjoint_of_subset_right L.parts_h.left L.disjoint_extra_h⟩⟩)

def free : Scope := {lam X} ∪ L.refs

theorem parts_free : FParts₂ {lam X} L.refs L.free :=
  .of_disjoint (Finset.disjoint_of_subset_left (parts_v X d).right L.parts_stage.disj)

theorem parts_stage' : FParts₂ (yScope X d) L.free L.stage :=
  ((parts_v X d).assoc L.parts_stage).2

theorem parts_total' : FParts₂ L.markers L.free L.total :=
  (L.parts_stage'.swap.assoc L.parts_total).2.swap

def hSplit : Split L.hScope where
  m := L.zScope
  m_sub := L.parts_h.left
  uniform := L.h_uniform

def stageSplit : Split L.stage where
  m := yScope X d
  m_sub := L.parts_stage'.left
  uniform := L.stage_uniform

def totalSplit : Split L.total where
  m := L.markers
  m_sub := L.parts_total'.left
  uniform := L.total_uniform

theorem hSplit_m : L.hSplit.m = L.zScope := rfl
theorem hSplit_u : L.hSplit.u = L.muScope := mate L.parts_h
theorem stageSplit_m : L.stageSplit.m = yScope X d := rfl
theorem stageSplit_u : L.stageSplit.u = L.free := mate L.parts_stage'
theorem totalSplit_m : L.totalSplit.m = L.markers := rfl
theorem totalSplit_u : L.totalSplit.u = L.free := mate L.parts_total'

def pairs : Pairs L.totalSplit (Fin d) where
  y := y X
  z := L.z
  lam := lam X
  mu := L.mu
  y_inj := y_injective X
  z_inj := L.z_injective
  apart i j :=
    Finset.disjoint_iff_ne.mp L.parts_markers.disj _ (y_mem X i) _ (L.z_mem j)
  y_mem i := L.parts_markers.left (y_mem X i)
  z_mem i := L.parts_markers.right (L.z_mem i)
  cover j hj := by
    show (∃ i : Fin d, y X i = j) ∨ ∃ i, L.z i = j
    rwa [← mem_yScope, ← mem_zScope, ← L.parts_markers.mem]
  lam_mem := by
    rw [L.totalSplit_u]
    exact L.parts_free.left (Finset.mem_singleton_self _)
  mu_mem i := by
    rw [L.totalSplit_u]
    exact L.parts_free.right (L.parts_refs.left (L.mu_mem i))

end Layout
end OAI.NumberTheory.BSD.C13
