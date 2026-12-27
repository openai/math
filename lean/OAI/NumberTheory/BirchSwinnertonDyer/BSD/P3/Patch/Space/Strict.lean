module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Model

/-!
# Strictness in one variable

A simultaneous modification, after dividing the completed étale coordinates by
the cleared lattice matrix at i, embeds on every level at i. If unary, it is
even an isomorphism there. Also, the definition of simultaneous modification is
invariant under change of clearance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T}

variable {ι : Type*} {V : ι → Space C T}
variable {a b : Cut T}

/-- Completion of a product to product of completions. -/
def compPi (V : ι → Space C T) (a) :
    Map ((pi V).compAt a) (pi (fun i => (V i).compAt a)) :=
  piLift fun i => (proj i).compAt a

theorem degree_compPi (V : ι → Space C T) (a) : (compPi V a).Degree 0 :=
  degree_piLift fun i => (degree_proj V i).compAt a

@[simp] theorem proj_compPi (x : (pi V).compAt a) (i) :
    proj i (compPi V a x) = (proj i).compAt a x := rfl

theorem compPi_toComp (x : pi V) (a) :
    compPi V a ((pi V).toComp a x) = piMap (fun i => (V i).toComp a) x :=
  pi_ext fun i => (proj i).compAt_toComp _ _

theorem ev_compPi (x : (pi V).compAt a) (n) :
    piMap (fun i => (V i).ev a n) (compPi V a x) =
      slotPi V _ ((pi V).ev a n x) :=
  pi_ext fun i => by simp

theorem bijective_compPi (V : ι → Space C T) (a) : Bijective (compPi V a) := by
  constructor
  · intro x y h
    exact comp_ext fun _ => (bijective_slotPi ..).1 (by rw [← ev_compPi, ← ev_compPi, h])
  · intro y
    choose x hx using fun n => (bijective_slotPi V _).2 (piMap (fun i => (V i).ev a n) y)
    have he (i) (n) : (proj i).slot [n • a] (x n) = (V i).ev a n (proj i y) := by
      rw [← proj_slotPi, hx, proj_piMap]
    refine ⟨(pi V).compMk a x ?_, pi_ext fun i => comp_ext (he i)⟩
    intro m n h
    apply (bijective_slotPi V _).1
    exact pi_ext fun i => by rw [proj_slotPi, proj_slotPi, Map.slot_res, he, he, res_ev h]

theorem complete_pi (h : ∀ i, (V i).Complete a) : (pi V).Complete a := by
  rw [Complete, ← (bijective_compPi V a).of_comp_iff']
  convert bijective_piMap h using 1
  exact funext fun x => compPi_toComp x a

theorem Complete.arr (h : X.Complete a) (ι : Type*) : (X.arr ι).Complete a :=
  complete_pi fun _ => h

theorem BoxReg.arr (h : BoxReg N X) (ι : Type*) : BoxReg N (X.arr ι) :=
  fun i L hi k => (slotPi _ _).injective_shift (bijective_slotPi _ _).1
    (injective_shift_pi fun _ => h i L hi k)

theorem Map.map_range_shift {x} (f : Map X Y) (hx : x ∈ Set.range (X.shift a)) :
    f x ∈ Set.range (Y.shift a) := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨_, (f.map_shift a v).symm⟩

theorem range_shift (x : X) (a) : x ∈ Set.range (X.shift a) ↔ X.π [a] x = 0 :=
  (π_singleton_eq_zero x).symm

theorem toComp_range_shift (x : X) (a) (n : ℕ) :
    X.toComp a x ∈ Set.range ((X.compAt a).shift (n • a)) ↔ x ∈ Set.range (X.shift (n • a)) :=
  ((X.isSlot_ev a n).ker_singleton _).symm.trans ((X.isSlot_π _).ker_singleton x)

theorem toComp_arr_range_shift (x : X.arr ι) (a) (n : ℕ) :
    (X.toComp a).arr ι x ∈ Set.range (((X.compAt a).arr ι).shift (n • a)) ↔
    x ∈ Set.range ((X.arr ι).shift (n • a)) :=
  (((X.isSlot_ev a n).arr ι).ker_singleton _).symm.trans
    (((X.isSlot_π _).arr ι).ker_singleton x)

variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s} {k : I → ℕ}

namespace Win

variable (u : Win N X)

theorem pass_cancel (hk : B.Clears k) (i : I)
    (hi : ∀ n : ℕ, Injective ((X.slot [n • N.c i]).shift a)) (x) :
    u.Pass hk i ((X.arr s).shift a x) ↔ u.Pass hk i x := by
  obtain ⟨l, hl⟩ := N.P.clear_matrix ((B i)⁻¹).val
  rw [pass_cleared _ _ _ hl, pass_cleared _ _ _ hl,
    ((X.π _).arr s).map_shift, (action ..).map_shift]
  exact map_eq_zero_iff _ (injective_shift_pi fun _ => hi _)

variable [Finite I]

theorem pass_more (hk : B.Clears k) (i : I) (l) (x) :
    u.Pass (k := k+l) (hk.mono (fun _ => Nat.le_add_right ..)) i ((X.arr s).shift (N.cost l) x) ↔
    u.Pass hk i x := by
  rw [← N.off_add_one i, shift_add_apply,
    u.pass_cancel _ i (u.box.pair_off (by simp) l)]
  unfold Pass
  rw [((X.toComp _).arr s).map_shift]
  have he := (u.desk i).cleared_add_cost (hk i) (l i)
  erw [he]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, injective_shift_pi (fun _ => injective_shift_nsmul (u.desk i).reg (l i)) hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [Map.comp_apply, hv]⟩

theorem range_more (hk : B.Clears k) {l} {hk' : B.Clears (k+l)} {x}
    (hx : ∀ i, u.Pass hk' i x) :
    x ∈ Set.range ((X.arr s).shift (N.cost l)) := by
  rw [(u.box.arr s).range_cost]
  intro i
  rw [← toComp_arr_range_shift]
  obtain ⟨v, hv⟩ := hx i
  erw [(u.desk i).cleared_add_cost (hk i) (l i)] at hv
  exact ⟨_, hv⟩

end Win

namespace IsPatch

variable [Finite I] {u : Win N X}
variable {η : Map Y (X.arr s)} (p : IsPatch u B k η)

include p

/-- Increase clearance. -/
theorem more (l) : IsPatch u B (k+l) (((X.arr s).shift (N.cost l)).comp η) where
  clears := p.clears.mono (fun _ => Nat.le_add_right ..)
  degree := by
    rw [Net.cost_add]
    exact (degree_shift ..).comp p.degree
  injective := ((u.box.arr s).cost l).comp p.injective
  range x := by
    constructor
    · rintro ⟨y, rfl⟩ i
      exact (u.pass_more p.clears i l _).mpr (p.pass i y)
    · intro hx
      obtain ⟨v, rfl⟩ := u.range_more p.clears hx
      obtain ⟨y, rfl⟩ := (p.range v).mpr fun i => (u.pass_more p.clears i l _).mp (hx i)
      exact ⟨_, rfl⟩

omit p in
theorem less {l} (p : IsPatch u B (k+l) η) (hk : B.Clears k) :
    ∃ η', IsPatch u B k η' ∧ ∀ y, (X.arr s).shift (N.cost l) (η' y) = η y := by
  let f := (X.arr s).shift (N.cost l)
  have hi := (u.box.arr s).cost l
  let η' := f.lift hi η fun y => u.range_more hk fun i => p.pass i y
  have he y : (X.arr s).shift (N.cost l) (η' y) = η y := Map.apply_lift ..
  refine ⟨η', ⟨hk, (degree_shift ..).lift hi ?_ _, ?_, ?_⟩, he⟩
  · have hd := p.degree
    rw [Net.cost_add] at hd
    exact hd
  · exact fun y y' h => p.injective (by rw [← he, ← he, h])
  · intro x
    constructor
    · rintro ⟨y, rfl⟩ i
      rw [← u.pass_more hk i l, he]
      exact p.pass i y
    · intro hx
      obtain ⟨y, hy⟩ := (p.range ((X.arr s).shift (N.cost l) x)).mpr
        fun i => (u.pass_more hk i l _).mpr (hx i)
      exact ⟨y, hi ((he y).trans hy)⟩

/-- Change to any clearance. -/
theorem change {l} (hl : B.Clears l) :
    ∃ η', IsPatch u B l η' ∧
      ∀ y, (X.arr s).shift (N.cost k) (η' y) = (X.arr s).shift (N.cost l) (η y) := by
  have p' := p.more l
  rw [add_comm k l] at p'
  exact p'.less hl

/-- Normalized map on completion: divide étale coordinates by the cleared matrix. -/
def norm (i : I) : Map (Y.compAt (N.c i)) ((X.compAt (N.c i)).arr s) :=
  ((X.complete_compAt _).arr s).desc
    (((u.desk i).cleared (p.clears i)).lift ((u.desk i).injective_cleared _)
      (((X.toComp (N.c i)).arr s).comp η) (fun y => p.pass i y))

theorem degree_norm (i) : (p.norm i).Degree (N.off {i} k) := by
  refine Complete.degree_desc _ ((Desk.degree_cleared ..).lift _ ?_ _)
  have hd := p.degree
  rw [← N.off_add_one i] at hd
  exact ((X.degree_toComp _).arr s).zero_comp hd

theorem cleared_norm_toComp (i y) :
    (u.desk i).cleared (p.clears i) (p.norm i (Y.toComp (N.c i) y)) =
      (X.toComp (N.c i)).arr s (η y) := by
  rw [norm, Complete.desc_toComp, Map.apply_lift, Map.comp_apply]

theorem cleared_norm (i y) :
    (u.desk i).cleared (p.clears i) (p.norm i y) =
      compPi (fun _ => X) (N.c i) (η.compAt (N.c i) y) := by
  rw [← Map.comp_apply, ← Map.comp_apply]
  refine Map.congr_fun (((X.complete_compAt _).arr s).separated.hom_ext ?_) y
  intro v
  rw [Map.comp_apply, cleared_norm_toComp, Map.comp_apply, Map.compAt_toComp]
  exact (compPi_toComp _ _).symm

theorem proj_cleared_norm (i r y) :
    proj r ((u.desk i).cleared (p.clears i) (p.norm i y)) =
      ((proj r).comp η).compAt (N.c i) y := by
  simp [cleared_norm, Map.compAt_comp]

theorem strict_toComp (i) (n : ℕ) (y) :
    p.norm i (Y.toComp (N.c i) y) ∈
      Set.range (((X.compAt (N.c i)).arr s).shift (n • N.c i)) ↔
    y ∈ Set.range (Y.shift (n • N.c i)) := by
  refine ⟨?_, fun h => Map.map_range_shift ((p.norm i).comp (Y.toComp _)) h⟩
  rintro ⟨v, hv⟩
  let M := (u.desk i).cleared (p.clears i)
  have he : ((X.compAt (N.c i)).arr s).shift (n • N.c i) (M v) =
      (X.toComp (N.c i)).arr s (η y) := by
    rw [← M.map_shift, hv, cleared_norm_toComp]
  obtain ⟨x, hx⟩ := (toComp_arr_range_shift _ _ _).mp ⟨_, he⟩
  have : x ∈ Set.range η := by
    refine (p.range _).mpr fun j => ?_
    by_cases h : i = j
    · subst j
      refine ⟨v, injective_shift_pi (fun _ => injective_shift_nsmul (u.desk i).reg n) ?_⟩
      rw [he, ← ((X.toComp _).arr s).map_shift, hx]
    · apply (u.pass_cancel p.clears j
        (fun _ => injective_shift_nsmul (u.box.pair h _) n) x).mp
      rw [hx]
      exact p.pass j y
  obtain ⟨z, rfl⟩ := this
  exact ⟨z, p.injective (by rw [η.map_shift, hx])⟩

/-- The normalized map embeds on every level. -/
theorem injective_slot_norm (i) (n : ℕ) :
    Injective ((p.norm i).slot [n • N.c i]) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨z, rfl⟩ := (Y.bijective_slot_toComp (N.c i) n).2 y
  obtain ⟨v, rfl⟩ := Y.surjective_π _ z
  rw [Map.slot_π, Map.slot_π,
    ← range_shift, ← range_shift,
    p.strict_toComp, toComp_range_shift]
  exact id

theorem strict (i) (n : ℕ) (y) :
    p.norm i y ∈ Set.range (((X.compAt (N.c i)).arr s).shift (n • N.c i)) ↔
    y ∈ Set.range ((Y.compAt (N.c i)).shift (n • N.c i)) := by
  rw [range_shift, range_shift, ← Map.slot_π]
  exact map_eq_zero_iff _ (p.injective_slot_norm i n)

theorem injective_norm (i) : Injective (p.norm i) := fun _ _ he =>
  (Y.complete_compAt _).separated.ext fun n =>
    p.injective_slot_norm i n (by rw [Map.slot_π, Map.slot_π, he])

theorem injective_compAt (i) : Injective (η.compAt (N.c i)) := fun _ _ he =>
  p.injective_norm i ((u.desk i).injective_cleared (p.clears i)
    (by rw [cleared_norm, cleared_norm, he]))

theorem cancel_proj (i) {y z} (h : ∀ r, ((proj r).comp η).compAt (N.c i) y =
    ((proj r).comp η).compAt (N.c i) z) : y = z := by
  exact p.injective_compAt i ((bijective_compPi ..).1
    (pi_ext fun r => by simpa [Map.compAt_comp] using h r))

theorem compAt_apply_back {l} (hl : Grid.Clears B⁻¹ l) (a) (x) :
    η.compAt a ((p.back hl).compAt a x) =
      ((X.arr s).compAt a).shift (N.cost (k + l)) x := by
  have he : η.comp (p.back hl) = (X.arr s).shift (N.cost (k + l)) :=
    Map.ext (p.apply_back hl)
  rw [← Map.comp_apply, ← Map.compAt_comp, he, Map.compAt_shift]

/-- Unary case: normal form is an isomorphism on completion. -/
theorem bijective_norm {i} (hi : B.Unary i) (hk : ∀ j, j ≠ i → k j = 0) :
    Bijective (p.norm i) := by
  classical
  obtain ⟨l, hl⟩ := hi.inv.clear
  let n := k i + l
  have eqcost : N.cost (k + Pi.single i l) = n • N.c i := by
    have hoff : N.off {i} k = 0 := N.off_eq_zero (by simpa)
    rw [Net.cost_add, Net.cost_single, ← N.one_add_off i, hoff, add_zero, ← add_nsmul]
  refine ⟨p.injective_norm i, fun w => ?_⟩
  obtain ⟨x, hx⟩ := (bijective_compPi ..).2 ((u.desk i).cleared (p.clears i) w)
  let y := (p.back hl).compAt (N.c i) x
  have hy : p.norm i y = ((X.compAt (N.c i)).arr s).shift (n • N.c i) w := by
    apply (u.desk i).injective_cleared (p.clears i)
    unfold y
    rw [Map.map_shift, cleared_norm, compAt_apply_back, (compPi ..).map_shift, eqcost, hx]
  obtain ⟨z, hz⟩ := (p.strict i n y).mp ⟨_, hy.symm⟩
  refine ⟨z, injective_shift_pi (fun _ => injective_shift_nsmul (u.desk i).reg n) ?_⟩
  rw [← (p.norm i).map_shift, hz, hy]

variable {v : Win N Y}

/-- If compatible with windows, normalized maps also intertwine the action. -/
theorem norm_act (h : v.RespectsArr u η) (i r y) :
    p.norm i ((v.w i).act r y) = ((u.w i).act r).arr s (p.norm i y) := by
  apply (u.desk i).injective_cleared (p.clears i)
  have hr : (u.desk i).Respects (u.desk i) ((u.w i).act r) :=
    (u.desk i).respects_act r
  rw [← hr.cleared]
  exact pi_ext fun t => by rw [Map.proj_arr, proj_cleared_norm, proj_cleared_norm, h t i r]

theorem proj_norm_respects (h : v.RespectsArr u η) (i t) :
    (v.desk i).Respects (u.desk i) ((proj t).comp (p.norm i)) := fun r y =>
  congrArg (proj t) (p.norm_act h i r y)

theorem respects_iff {z : Win N Z} (h : v.RespectsArr u η) (f : Map Z Y) :
    z.Respects v f ↔ z.RespectsArr u (η.comp f) := by
  have e (t : s) (i) : ((proj t).comp (η.comp f)).compAt (N.c i) =
      (((proj t).comp η).compAt (N.c i)).comp (f.compAt (N.c i)) :=
    Map.compAt_comp ((proj t).comp η) f _
  constructor
  · intro hf t i r x
    rw [e, Map.comp_apply, Map.comp_apply, hf i r, h t i r]
  · intro hf i r x
    apply p.cancel_proj
    intro t
    rw [h t i r, ← Map.comp_apply, ← e, hf t i r, e, Map.comp_apply]

theorem unique_win {v' : Win N Y} (h : v.RespectsArr u η) (h' : v'.RespectsArr u η) :
    v = v' := by
  ext i r y
  apply p.cancel_proj
  intro t
  rw [h t i r, h' t i r]

end IsPatch
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
