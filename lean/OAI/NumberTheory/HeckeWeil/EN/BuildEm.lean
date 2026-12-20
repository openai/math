module
public import OAI.NumberTheory.HeckeWeil.EN.Lattice
public import OAI.NumberTheory.HeckeWeil.EN.Sorter

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A : Reg s}

section Installation

/-- Use the ambient metric. -/
local instance : MetricSpace (Em G A) :=
  MetricSpace.induced Em.val (fun _ _ => Em.ext) inferInstance

lemma val_isometry : Isometry (Em.val : Em G A → G A) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

lemma val_range :
    Set.range (Em.val : Em G A → G A) = closure {x | IsEmitter x} :=
  Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Transfer axial geometry to the closed convex subset. -/
local instance : Axial (Em G A) where
  zero := ⟨0, member_zero⟩
  comparison := OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [val_range]; exact fun _ hx _ hy => member_chord hx hy) val_isometry
  complete := val_isometry.isUniformInducing.completeSpace
    (by rw [val_range]; exact isClosed_closure.isComplete)
  len x := len x.val
  shift x t := ⟨_, member_shift x.mem t⟩
  rate := rate (G A)
  rate_nonneg := rate_nonneg (X := G A)
  shift_zero x := Em.ext (shift_zero x.val)
  shift_shift x _ _ := Em.ext (shift_shift x.val _ _)
  len_zero := Axis.len_zero (X := G A)
  len_shift x _ := len_shift x.val _
  dist_sq_shift x y _ := dist_sq_shift x.val y.val _

/-- Order by reversed identity emission. -/
local instance : PartialOrder (Em G A) where
  le x y := Emit y.val (Value.id _) x.val
  le_refl x := member_self x.mem
  le_trans _ _ _ h k := Emit.trans k h
  le_antisymm _ _ h k := Em.ext (antisymm k h)

variable [ProjLaw G]

/-- Take meet from the ambient sorter. -/
local instance : Min (Em G A) :=
  ⟨fun x y => ⟨_, member_meet x.mem y.mem⟩⟩

/-- Take join from the ambient sorter. -/
local instance : Max (Em G A) :=
  ⟨fun x y => ⟨_, member_join x.mem y.mem⟩⟩

lemma meet_spec (x y z : Em G A) :
    z ≤ min x y ↔ z ≤ x ∧ z ≤ y :=
  meet_out x.mem y.mem (linear_id _) _

lemma join_spec (x y z : Em G A) :
    max x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  join_in x.mem y.mem _ _

/-- Meet and join really are lattice operations. -/
local instance : Lattice (Em G A) where
  inf := min
  sup := max
  inf_le_left x y := ((meet_spec x y _).mp le_rfl).1
  inf_le_right x y := ((meet_spec x y _).mp le_rfl).2
  le_inf _ _ _ h k := (meet_spec ..).mpr ⟨h, k⟩
  le_sup_left x y := ((join_spec x y _).mp le_rfl).1
  le_sup_right x y := ((join_spec x y _).mp le_rfl).2
  sup_le _ _ _ h k := (join_spec ..).mpr ⟨h, k⟩

/-- Compatibility of axial and lattice structures via sorting. -/
local instance : WBT (Em G A) where
  len_mono _ _ h := len_le h
  len_val x y := sorter_len x.val y.val
  shift_mono t _ _ h := Emit.shift h t
  monotone_shift x _ _ h := (member_self x.mem).shift_of_le h
  dist_sq_sort x y z w := sorter_dist x.val y.val z.val w.val

/-- Density for BT via raw emitters. -/
local instance installed : BT (Em G A) where
  tight x := by
    refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
    obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.mp x.mem ε hε
    exact ⟨⟨y, subset_closure hy⟩, hy.2, lt⟩

theorem built : ∃ _ : BT (Em G A), Em.Built G A :=
  ⟨installed, {
    dist := fun _ _ => rfl
    zero := rfl
    shift := fun _ _ => rfl
    rate := G.rate_eq A
    len := fun _ => rfl
    le := fun _ _ => Iff.rfl
    dil := fun x t => member_dil x.mem t
    dil_ord := fun t _ _ h => Emit.dil h t
  }⟩

end Installation

theorem emAPI : EmAPI := ⟨fun _ _ _ => built⟩

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
