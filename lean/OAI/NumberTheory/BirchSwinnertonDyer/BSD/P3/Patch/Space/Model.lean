module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Desk

/-!
# The coefficient modification model

Total space criterion to be a patch. This is simultaneous, not iterative:
a single cleared map to étale coordinates, whose range is defined by one
completed test on each axis. Equivalently, by finitely many conditions on
slots.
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
variable {s : Type} [Fintype s] [DecidableEq s]

/-- Window structure for patching. -/
@[ext] structure Win (N : Net I T) (X : Space C T) where
  w (i : I) : WAct X (N.c i) N.P.A
  dur (i) : (w i).Duration N.P.z (N.c i)
  joint (i j) : (w i).Joint (w j)
  box : BoxReg N X

namespace Win

variable (u : Win N X) (v : Win N Y)

/-- A compatible map. -/
def Respects (f : Map X Y) : Prop := ∀ i, (u.w i).Respects (v.w i) f

/-- A compatible array of maps. -/
def RespectsArr {s : Type*} (f : Map X (Y.arr s)) : Prop :=
  ∀ r, u.Respects v ((proj r).comp f)

def desk (i) : Desk (X.compAt (N.c i)) (N.c i) N.P :=
  (u.w i).desk (u.dur i) (u.box.one i)

variable {B : Grid I N.P s} {k : I → ℕ}

/-- The i-th membership test: the given vector in i-completion belongs to the
image of shiftᵏ B on the completion. -/
def Pass (hk : B.Clears k) (i : I) (x : X.arr s) : Prop :=
  (X.toComp (N.c i)).arr s x ∈ Set.range ((u.desk i).cleared (hk i))

end Win

/-- Patch of X by B, presented with one cleared étale map.
The predicate is invariant under raising clearance. -/
structure IsPatch [Finite I] (u : Win N X) (B : Grid I N.P s)
    (k : I → ℕ) (η : Map Y (X.arr s)) : Prop where
  clears : B.Clears k
  degree : η.Degree (N.cost k)
  injective : Injective η
  range (x) : x ∈ Set.range η ↔ ∀ i, u.Pass clears i x

namespace Win

variable (u : Win N X) {B : Grid I N.P s} {k : I → ℕ}

/-- Reformulation in Laurent coordinates. -/
theorem pass_laurent (hk : B.Clears k) (i : I) (x) :
    u.Pass hk i x ↔
    action (u.desk i).extend ((B i)⁻¹).val
      (((X.compAt (N.c i)).toAway (N.c i)).arr s ((X.toComp (N.c i)).arr s x)) ∈
        Set.range ((((X.compAt (N.c i)).toAway (N.c i)).arr s).comp
          (((X.compAt (N.c i)).arr s).shift (k i • N.c i))) :=
  (u.desk i).range_cleared_away (hk i) _

/-- Single finite-slot test using any inverse clearance. -/
theorem pass_iff (hk : B.Clears k) (i : I) {l : ℕ} {M : Matrix s s N.P.A}
    (hm : M.map N.P.incl = (N.P.incl N.P.z ^ l) • ((B i)⁻¹).val)
    (x) :
    u.Pass hk i x ↔
    action ((u.w i).atN (k i + l)) M ((X.π [(k i + l) • N.c i]).arr s x) = 0 := by
  let ev := X.ev (N.c i) (k i + l)
  have he := (X.isSlot_ev (N.c i) (k i + l)).arr s
  have hh : ∀ r y, ev ((u.desk i).act r y) = ((u.w i).atN (k i + l)) r (ev y) :=
    fun r y => (u.w i).ev_act r _ y
  have he' : ev.arr s ((X.toComp (N.c i)).arr s x) = (X.π [(k i + l) • N.c i]).arr s x := by
    apply pi_ext; intro r; simp [ev]
  rw [Pass, (u.desk i).range_cleared_integral _ hm, ← he', ← ev.arr_action _ _ hh]
  exact (he.ker_singleton _).symm

theorem pass_cleared (hk : B.Clears k) (i : I) {l : ℕ}
    (hl : N.P.Clears ((B i)⁻¹).val l) (x) :
    u.Pass hk i x ↔
    action ((u.w i).atN (k i + l)) hl.integral ((X.π [(k i + l) • N.c i]).arr s x) = 0 :=
  u.pass_iff hk i hl.map_integral x

theorem pass_shift_of_clear (hk : B.Clears k) (i : I) {l : ℕ}
    (hl : N.P.Clears ((B i)⁻¹).val l) (x) :
    u.Pass hk i ((X.arr s).shift ((k i + l) • N.c i) x) := by
  rw [pass_cleared _ _ _ hl,
    ((X.isSlot_π _).arr s).kill (List.mem_singleton_self _), map_zero]

theorem pass_trivial (hk : B.Clears k) (i : I) (hi : B i = 1) (hk' : k i = 0) (x) :
    u.Pass hk i x := by
  simpa [hk'] using u.pass_shift_of_clear hk i (l := 0) (by simp [hi]) x

variable {u} {hk : B.Clears k} {i : I} {x : X.arr s}

theorem Pass.shift (h : u.Pass hk i x) (a : Cut T) :
    u.Pass hk i ((X.arr s).shift a x) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨((X.compAt (N.c i)).arr s).shift a v, ?_⟩
  rw [Map.map_shift, hv, ((X.toComp _).arr s).map_shift]

/-- The tests are preserved by all compatible maps. -/
theorem Pass.map {v : Win N Y} {f : Map X Y} (h : u.Pass hk i x) (hf : u.Respects v f) :
    v.Pass hk i (f.arr s x) := by
  have hr : (u.desk i).Respects (v.desk i) (f.compAt (N.c i)) := hf i
  obtain ⟨t, ht⟩ := h
  refine ⟨(f.compAt (N.c i)).arr s t, ?_⟩
  rw [← hr.cleared, ht]
  exact pi_ext fun r => f.compAt_toComp (N.c i) (proj r x)

end Win

namespace IsPatch

variable [Finite I] {u : Win N X} {B : Grid I N.P s} {k : I → ℕ}
variable {η : Map Y (X.arr s)} (p : IsPatch u B k η)

theorem pass (i : I) (y) : u.Pass p.clears i (η y) :=
  (p.range _).mp ⟨_, rfl⟩ i

include p

theorem range_unary {i : I} (hi : B.Unary i) (hk : ∀ j, j ≠ i → k j = 0) (x) :
    x ∈ Set.range η ↔ u.Pass p.clears i x := by
  rw [p.range]
  refine ⟨fun h => h i, fun hi' j => ?_⟩
  by_cases h : j = i
  · exact h ▸ hi'
  exact u.pass_trivial p.clears j (hi j h) (hk j h) x

theorem reg (i) : Injective (Y.shift (N.c i)) :=
  η.injective_shift p.injective (injective_shift_pi fun _ => u.box.one i)

variable {l : I → ℕ}

/-- Reverse map for a chosen opposite clearance. -/
def back (hl : Grid.Clears B⁻¹ l) : Map (X.arr s) Y :=
  η.lift p.injective ((X.arr s).shift (N.cost (k + l))) fun x => by
    apply (p.range _).mpr
    intro i
    rw [← N.one_add_off i, shift_add_apply]
    exact u.pass_shift_of_clear p.clears i (hl i) _

theorem degree_back (hl : Grid.Clears B⁻¹ l) :
    (p.back hl).Degree (N.cost l) :=
  p.degree.lift p.injective (by
    rw [add_comm k l, N.cost_add]
    exact degree_shift (X.arr s) (N.cost l + N.cost k)) _

theorem apply_back (hl : Grid.Clears B⁻¹ l) (x) :
    η (p.back hl x) = (X.arr s).shift (N.cost (k + l)) x :=
  Map.apply_lift ..

theorem back_apply (hl : Grid.Clears B⁻¹ l) (y) :
    p.back hl (η y) = Y.shift (N.cost (k + l)) y :=
  p.injective (by rw [apply_back, η.map_shift])

theorem injective_back (hl : Grid.Clears B⁻¹ l) : Injective (p.back hl) := by
  intro x x' h
  apply injective_shift_pi (fun _ => u.box.cost (k+l))
  rw [← p.apply_back hl, ← p.apply_back hl, h]

end IsPatch
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
