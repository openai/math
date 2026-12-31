module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Syntax

/-!
# K records and quivers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Literal

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable {C D E L M N : Type}

namespace Dial

@[simp] lemma wire_zero (f : C → D) : wire f 0 = 0 := rfl

@[simp] lemma wire_add (f : C → D) (x y : Dial C) :
    wire f (x+y) = wire f x + wire f y := rfl

@[simp] lemma wire_sub (f : C → D) (x y : Dial C) :
    wire f (x-y) = wire f x - wire f y := rfl

@[simp] lemma wire_id (x : Dial C) : wire id x = x := rfl

lemma wire_comp (f : C → D) (f' : D → E) (x : Dial C) :
    wire f' (wire f x) = wire (f' ∘ f) x := rfl

end Dial

variable [VerticalSystem] {V : Venue}

namespace Pennant

lemma map_comp (f : C → D) (g : M → L) (f' : D → E) (g' : N → M) (s : Pennant V C L) :
    map f' g' (map f g s) = map (f' ∘ f) (g ∘ g') s := rfl

lemma cost_map (f : C → D) (g : M → L) (s : Pennant V C L) :
    (map f g s).cost = s.cost := rfl

lemma raw_map [Finite L] [Finite M] (f : C → D) (g : M → L) (s : Pennant V C L) (t : ℝ) :
    ((map f g s).tent 0 0).raw t = ((s.tent 0 0).raw t).pull g :=
  funext fun _ => funext fun _ => State.pull_comp g s.anchor _

end Pennant

def Pennant.panel [Finite L] (s : Pennant V C L) (y : Dial C) (σ : C → ℝ) : Pad V L :=
  ((s.tent 0 0).raw (σ s.tick)).vert (y σ)

namespace Rod


lemma ext {r s : Rod V C L} (ap : r.ap = s.ap) (x : r.x = s.x) (y : r.y = s.y)
    (c : r.code = s.code) (f : r.flags = s.flags) : r = s := by
  cases r; cases s; simp_all

variable (f : C → D) (g : M → L) (d : Dial D) (r : Rod V C L)

@[simp] lemma ap_send : (send f g d r).ap = r.ap := rfl
@[simp] lemma x_send : (send f g d r).x = Dial.wire f r.x := rfl
@[simp] lemma y_send : (send f g d r).y = Dial.wire f r.y + d := rfl
@[simp] lemma code_send : (send f g d r).code = r.code.pull g := rfl
@[simp] lemma flags_send : (send f g d r).flags = r.flags.map (Pennant.map f g) := rfl

@[simp] lemma cost_send : (send f g d r).cost = r.cost := by
  simp [cost,List.map_map,Function.comp_def,Pennant.cost_map]

@[simp] lemma send_id : send id id 0 r = r :=
  ext rfl rfl (add_zero _) rfl (List.map_id _)

lemma send_comp (f' : D → E) (g' : N → M) (d' : Dial E) :
    send f' g' d' (send f g d r) = send (f' ∘ f) (g ∘ g') (Dial.wire f' d + d') r :=
  ext rfl rfl (by simp [Dial.wire_comp,add_assoc]) rfl List.map_map


@[simp] lemma x_post (y : Dial C) (c : Code L) : (post (V := V) y c).x = 0 := rfl
@[simp] lemma y_post (y : Dial C) (c : Code L) : (post (V := V) y c).y = y := rfl
@[simp] lemma code_post (y : Dial C) (c : Code L) : (post (V := V) y c).code = c := rfl
@[simp] lemma flags_post (y : Dial C) (c : Code L) : (post (V := V) y c).flags = [] := rfl
@[simp] lemma cost_post (y : Dial C) (c : Code L) : (post (V := V) y c).cost = 0 := rfl

lemma send_post (y : Dial C) (c : Code L) :
    send (V := V) f g d (post y c) = post (Dial.wire f y + d) (c.pull g) := rfl

lemma site_send (σ) : (send f g d r).site σ = higher (d σ) (r.site (σ ∘ f)) := rfl

lemma site_axis (h : r.x = 0) (σ) : r.site σ = (0,r.y σ) := by
  simp [site,h,Apt.site]

variable [Finite L]


/-- Record. -/
def sled (σ : C → ℝ) : Pad V L := record (r.site σ) r.code

/-- Sensors. -/
def lid (σ : C → ℝ) : Pad V L :=
  ((Multiset.ofList r.flags).map fun s => s.panel r.y σ).sup

lemma split (σ) : r.board σ = r.sled σ ⊔ r.lid σ := rfl

lemma axial (h : r.x = 0) (σ) : r.sled σ = axis r.code (r.y σ) := by
  rw [sled,r.site_axis h]; rfl

lemma bare_lid (h : r.flags = []) (σ) : r.lid σ = ⊥ := by simp [lid,h]

lemma sled_send [Finite M] (σ) :
    (send f g d r).sled σ = ((r.sled (σ ∘ f)).pull g).vert (d σ) := by
  rw [sled,site_send,sled,pull_record,vert_record]; rfl

lemma lid_send [Finite M] (σ) :
    (send f g d r).lid σ = ((r.lid (σ ∘ f)).pull g).vert (d σ) := by
  simp only [lid,Pennant.panel,flags_send,y_send,LinearMap.add_apply,Dial.wire_apply]
  induction r.flags with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sup_cons,
      Pad.pull_sup,Pad.vert_sup,ih]
    rw [Pennant.raw_map, ← Pad.vert_pull,Pad.vert_vert]
    rfl


lemma board_send [Finite M] (σ) :
    (send f g d r).board σ = ((r.board (σ ∘ f)).pull g).vert (d σ) := by
  simp [split,sled_send,lid_send]

lemma axis_le (hx : r.x = 0) (σ) :
    axis r.code (r.y σ) ≤ r.board σ := by
  rw [board,r.site_axis hx]
  exact le_sup_left

lemma board_axis (hx : r.x = 0) (h : r.flags = []) (σ) :
    r.board σ = axis r.code (r.y σ) := by
  simp [board,r.site_axis hx,h,axis]

@[simp] lemma board_post (y : Dial C) (c : Code L) (σ) :
    (post (V := V) y c).board σ = axis c (y σ) :=
  board_axis _ rfl rfl σ

end Rod

namespace Quiver

variable (f : C → D) (g : M → L) (d : Dial D)
variable (q q' : Quiver V C L)

@[simp] lemma send_id : send id id 0 q = q := by
  simp [send]

lemma send_comp (f' : D → E) (g' : N → M) (d' : Dial E) :
    send f' g' d' (send f g d q) = send (f' ∘ f) (g ∘ g') (Dial.wire f' d + d') q := by
  simp [send,Function.comp_def,Rod.send_comp]

lemma send_mono (h : q ≤ q') : send f g d q ≤ send f g d q' :=
  Multiset.map_le_map h

@[simp] lemma send_zero : send (V := V) f g d 0 = 0 := rfl

@[simp] lemma send_add : send f g d (q+q') = send f g d q + send f g d q' := Multiset.map_add ..

@[simp] lemma send_singleton (r : Rod V C L) :
    send f g d {r} = {Rod.send f g d r} := rfl


@[simp] lemma send_cons (r : Rod V C L) :
    send f g d (r ::ₘ q) = Rod.send f g d r ::ₘ send f g d q := by simp [send]

lemma mem_send {r : Rod V C L} (h : r ∈ q) : Rod.send f g d r ∈ send f g d q :=
  Multiset.mem_map.mpr ⟨r,h,rfl⟩

@[simp] lemma cost_zero : cost (0 : Quiver V C L) = 0 := rfl

@[simp] lemma cost_add : cost (q+q') = cost q + cost q' := by simp [cost]

@[simp] lemma cost_singleton (r : Rod V C L) : cost {r} = r.cost := by simp [cost]

@[simp] lemma cost_send : cost (send f g d q) = cost q := by
  simp [send,cost]

variable {I : Type*}

section
variable [Finite L]

@[simp] lemma board_zero (σ) : board (0 : Quiver V C L) σ = ⊥ := rfl

@[simp] lemma board_add (σ) : board (q+q') σ = board q σ ⊔ board q' σ := by simp [board]

@[simp] lemma board_singleton (r : Rod V C L) (σ) : board {r} σ = r.board σ := by simp [board]

@[simp] lemma board_cons (r : Rod V C L) (σ) :
    board (r ::ₘ q) σ = r.board σ ⊔ board q σ := by simp [board]

lemma board_send [Finite M] (σ) :
    board (send f g d q) σ = ((board q (σ ∘ f)).pull g).vert (d σ) := by
  induction q using Multiset.induction with
  | empty => simp
  | cons r q ih => simp [ih,Rod.board_send]


lemma board_le {a : Pad V L} {σ} : board q σ ≤ a ↔ ∀ r ∈ q, r.board σ ≤ a := by
  simp [board,Multiset.sup_le]

lemma le_board {r} (h : r ∈ q) (σ) : r.board σ ≤ board q σ :=
  (board_le q).mp le_rfl r h

lemma board_mono (h : q ≤ q') (σ) : board q σ ≤ board q' σ :=
  (board_le q).mpr fun _ e => le_board _ (Multiset.mem_of_le h e) σ

end

omit [VerticalSystem] in
lemma mem_finsum {R : Type*} [Finite I] {r : R} {u : I → Multiset R} :
    r ∈ (∑ᶠ i, u i) ↔ ∃ i, r ∈ u i := by
  cases nonempty_fintype I
  simp [finsum_eq_sum_of_fintype,Multiset.mem_sum]

lemma board_finsum [Finite L] [Finite I] (u : I → Quiver V C L) (σ) :
    board (∑ᶠ i, u i) σ = ⨆ i, board (u i) σ := by
  apply eq_of_forall_ge_iff
  intro a
  simp_rw [iSup_le_iff,board_le,mem_finsum]
  exact ⟨fun h i r e => h r ⟨i,e⟩,fun h _ ⟨i,e⟩ => h i _ e⟩


lemma send_finsum [Finite I] (u : I → Quiver V C L) :
    send f g d (∑ᶠ i, u i) = ∑ᶠ i, send f g d (u i) :=
  map_finsum (f := u) (⟨⟨send f g d,send_zero ..⟩,send_add f g d⟩ : _ →+ _) (Set.toFinite _)

lemma cost_finsum [Finite I] (u : I → Quiver V C L) :
    cost (∑ᶠ i, u i) = ∑ᶠ i, cost (u i) :=
  map_finsum (f := u) (⟨⟨cost,cost_zero⟩,cost_add⟩ : _ →+ _) (Set.toFinite _)

variable {q q'}

lemma Reads.send {x} (h : q.Reads x) : (q.send f g d).Reads (x.pull g) := by
  intro _ m
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp m
  exact Code.pull_mono (h r hr) g

lemma Separates.mono (h : q.Separates) (sub : q ≤ q') : q'.Separates :=
  fun a b k => h a b fun r m => k r (Multiset.mem_of_le sub m)

lemma Holds.mono {y x} (h : q.Holds y x) (sub : q ≤ q') : q'.Holds y x :=
  fun a b k => h a b fun r m => k r (Multiset.mem_of_le sub m)

lemma Holds.weaken {y x x'} (h : q.Holds y x) (le : x' ≤ x) : q.Holds y x' :=
  fun a b k => le (h a b k)


lemma Holds.send {y x} (h : q.Holds y x) :
    (q.send f g d).Holds (Dial.wire f y+d) (x.pull g) := by
  intro a b k
  refine h (g a) (g b) fun r m ex ey => k _ (mem_send f g d q m) ?_ ?_
  · simp [ex]
  · simp [ey]

lemma holds_of_mem {r} (m : r ∈ q) (a : r.x = 0) : q.Holds r.y r.code :=
  fun _ _ k => k r m a rfl

end Quiver

omit [VerticalSystem] in
lemma code_iSup_rel {I : Sort*} (x : I → Code L) (a b : L) :
    (⨆ i, x i).rel a b ↔ ∀ i, (x i).rel a b := by
  change (∀ z ∈ Set.range x, z.rel a b) ↔ _
  simp

omit [VerticalSystem] in
lemma code_pull_iSup {I : Sort*} (x : I → Code L) (g : M → L) :
    (⨆ i, x i).pull g = ⨆ i, (x i).pull g :=
  Setoid.ext fun a b => (code_iSup_rel x (g a) (g b)).trans
    (code_iSup_rel (fun i => (x i).pull g) a b).symm

lemma Quiver.Holds.iSup {I : Sort*} {x : I → Code L} {q : Quiver V C L} {y}
    (h : ∀ i, q.Holds y (x i)) : q.Holds y (⨆ i, x i) :=
  fun a b k => (code_iSup_rel x a b).mpr fun i => h i a b k

variable [Finite L]


omit [VerticalSystem] in
lemma map_iSup_finite {I : Type*} [Finite I]
    {A B : Type*} [CompleteLattice A] [CompleteLattice B] (F : A → B)
    (bot : F ⊥ = ⊥) (sup : ∀ a b, F (a ⊔ b) = F a ⊔ F b) (x : I → A) :
    F (⨆ i, x i) = ⨆ i, F (x i) := by
  classical
  cases nonempty_fintype I
  have h (s : Finset I) : F (s.sup x) = s.sup fun i => F (x i) := by
    induction s using Finset.induction_on with
    | empty => exact bot
    | insert i s hi ih => rw [Finset.sup_insert,Finset.sup_insert,sup,ih]
  simpa [Finset.sup_eq_iSup] using h Finset.univ

lemma axis_iSup {I : Type*} [Finite I] (x : I → Code L) (y : ℝ) :
    axis (V := V) (⨆ i, x i) y = ⨆ i, axis (x i) y :=
  map_iSup_finite (record (0,y)) (record_bot _) (record_sup _) x

lemma pad_pull_iSup {I : Type*} [Finite I] [Finite M] (p : I → Pad V L) (f : M → L) :
    (⨆ i, p i).pull f = ⨆ i, (p i).pull f :=
  map_iSup_finite (Pad.pull · f) (Pad.pull_bot f) (fun _ _ => Pad.pull_sup ..) p


lemma Quiver.Holds.axis_le {q : Quiver V C L} {y x} (h : q.Holds y x) (σ) :
    axis x (y σ) ≤ q.board σ := by
  classical
  let I := {r : {z // z ∈ q} // r.val.x = 0 ∧ r.val.y = y}
  let c : I → Code L := fun r => r.val.val.code
  have le : x ≤ ⨆ i, c i := by
    intro a b e
    exact h a b fun r m hx hy => (code_iSup_rel c a b).mp e ⟨⟨r,m⟩,hx,hy⟩
  refine le_trans (show axis x (y σ) ≤ axis (⨆ i, c i) (y σ) from record_mono _ le) ?_
  rw [axis_iSup]
  apply iSup_le
  rintro ⟨⟨r,m⟩,hx,rfl⟩
  exact (r.axis_le hx σ).trans (Quiver.le_board q m σ)

lemma pad_pull_id (p : Pad V L) : p.pull id = p :=
  funext fun _ => funext fun _ => State.pull_id _

lemma pad_pull_comp [Finite M] [Finite N] (p : Pad V L) (f : M → L) (g : N → M) :
    (p.pull f).pull g = p.pull (f ∘ g) :=
  funext fun _ => funext fun _ => (State.pull_comp ..).symm


namespace Quiver
open scoped Classical

omit [Finite L] in
lemma send_sub {q q' : Quiver V C L} (f : C → D) (g : M → L) (d : Dial D) (h : q' ≤ q) :
    send f g d (q-q') = send f g d q - send f g d q' := by
  obtain ⟨t,rfl⟩ := exists_add_of_le h
  simp

lemma moved_zero {q : Quiver V C L} {r} (m : r ∈ q) (hx : r.x = 0) (e : r.flags = []) (σ) :
    moved q r σ 0 = board q σ := by
  rw [moved,add_zero,← r.board_axis hx e,← board_singleton,← board_add,
    tsub_add_cancel_of_le (by simpa)]

lemma moved_send [Finite M] {q : Quiver V C L} {r} (m : r ∈ q)
    (f : C → D) (g : M → L) (d : Dial D) (σ z) :
    moved (send f g d q) (Rod.send f g d r) σ z = ((moved q r (σ ∘ f) z).pull g).vert (d σ) := by
  rw [moved,← send_singleton,← send_sub _ _ _ (by simpa),board_send,
    moved,Pad.pull_sup,Pad.vert_sup]
  rw [axis,axis,pull_record,← axis,← axis,vert_axis]
  simp only [Rod.y_send,LinearMap.add_apply,Dial.wire_apply]
  rw [add_right_comm]
  rfl

end Quiver

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
