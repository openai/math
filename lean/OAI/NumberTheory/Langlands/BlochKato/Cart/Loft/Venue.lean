module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft.Bars
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.Mark.Holds

/-!
# Loft stabilization ambient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)


/-- The small space before applying stabilization. -/
def Space (_ : C.Loft R P) : Type := P.set

def val : h.Space → R.Room := Subtype.val
theorem mem_val (x : h.Space) : h.val x ∈ P.set := Subtype.property x
theorem inj : Function.Injective h.val := Subtype.val_injective

instance : MetricSpace h.Space := inferInstanceAs (MetricSpace P.set)
instance : Zero h.Space := ⟨⟨0,h.pool.zero_mem⟩⟩
instance : CAT0 h.Space := h.pool.convex.cat
instance : CompleteSpace h.Space := h.pool.closed.completeSpace_coe

instance : MulAction Sym h.Space where
  smul g x := ⟨g • h.val x,h.pool.symm g (h.mem_val x)⟩
  one_smul x := h.inj (one_smul Sym (h.val x))
  mul_smul g k x := h.inj (mul_smul g k (h.val x))

instance : MulAction Circuit h.Space where
  smul g x := ⟨g • h.val x,h.pool.gate g (h.mem_val x)⟩
  one_smul x := h.inj (one_smul Circuit (h.val x))
  mul_smul g k x := h.inj (mul_smul g k (h.val x))

theorem val_zero : h.val 0 = 0 := rfl
theorem val_sym (g : Sym) (x) : h.val (g • x) = g • h.val x := rfl
theorem val_gate (g : Circuit) (x) : h.val (g • x) = g • h.val x := rfl
theorem dist_eq (x y : h.Space) : dist x y = dist (h.val x) (h.val y) := rfl

instance [Scope.RoomAPI] : Compatible h.Space where
  conj g c d e x := h.inj (h.compatible.conj g c d e (h.val x))
  rename _ hs hm _ hg _ e x := h.inj (h.compatible.rename _ hs hm _ hg _ e (h.val x))

variable {s t : Set Wire} {x y : h.Space}

theorem holds : Holds s x ↔ Holds s (h.val x) :=
  ⟨fun i => ⟨fun g e => congrArg h.val (i.1 g e),fun c e => congrArg h.val (i.2 c e)⟩,
    fun i => ⟨fun g e => h.inj (i.1 g e),fun c e => h.inj (i.2 c e)⟩⟩

theorem on : On s x ↔ On s (h.val x) := and_congr_right' h.holds

open scoped Classical

def take (p : R.Room) : h.Space :=
  if hp : p ∈ P.set then ⟨p,hp⟩ else 0

theorem val_take {p} (hp : p ∈ P.set) : h.val (h.take p) = p := by
  erw [take, dite_eq_left hp]
  rfl

def venue : Ambient h.Space where
  tensor a b := h.take (P.tensor (h.val a) (h.val b))
  line s a := h.take (C.bar R s a)

theorem vt (i : On s x) (j : On t y) (d : Disjoint s t) :
    h.val (h.venue.tensor x y) = P.tensor (h.val x) (h.val y) :=
  h.val_take (h.mem (h.mem_val x) (h.mem_val y) (apart_of_on (h.on.mp i) (h.on.mp j) d))

theorem vl (hs : IsReg s) (a) : h.val (h.venue.line s a) = C.bar R s a :=
  h.val_take (h.bar hs a)

theorem parallel (hs : IsReg s) :
    h.venue.Parallel s x ↔ C.Level R s (h.val x) := by
  have e y : pairing x y = pairing (h.val x) (h.val y) := rfl
  simp only [Ambient.Parallel, Level, e, h.vl hs]

variable [Scope.RoomAPI] [Scope.SunAPI]

theorem vt_on (i : On s x) (j : On t y) (d : Disjoint s t) :
    On (s ∪ t) (h.venue.tensor x y) := by
  rw [h.on,h.vt i j d]
  exact h.tensor_on (h.mem_val x) (h.mem_val y) (h.on.mp i) (h.on.mp j) d

variable [Fam.SweepAPI] [StabilizeAPI]

omit [Scope.RoomAPI] [Scope.SunAPI] [StabilizeAPI] in
theorem vl_on (hs : IsReg s) (a) : On s (h.venue.line s a) := by
  rw [h.on,h.vl hs]
  exact h.bar_on hs a

theorem venue_law : h.venue.Law where
  zero_sym g := h.inj (R.liftAction_zero _ g)
  zero_circuit c := h.inj (R.liftAction_zero _ c)
  dist_sym g x y := R.liftAction_dist _ g (h.val x) (h.val y)
  dist_circuit g x y := R.liftAction_dist _ g (h.val x) (h.val y)
  tensor_on := h.vt_on
  tensor_zero {s x} _ := by
    apply h.inj
    change h.val (h.take (P.tensor (h.val x) 0)) = _
    rw [h.pool.tensor_zero (h.mem_val x), h.val_take (h.mem_val x)]
  tensor_comm i j d := h.inj (by
    rw [h.vt i j d,h.vt j i d.symm]
    exact h.stable.comm (h.mem_val _) (h.mem_val _) (apart_of_on (h.on.mp i) (h.on.mp j) d))
  tensor_assoc i j k d e f := h.inj (by
    rw [h.vt (h.vt_on i j d) k (Set.disjoint_union_left.mpr ⟨e,f⟩),
      h.vt i (h.vt_on j k f) (Set.disjoint_union_right.mpr ⟨d,e⟩), h.vt i j d, h.vt j k f]
    exact h.stable.assoc (fun _ a _ b => h.mem a b)
      (h.mem_val _) (h.mem_val _) (h.mem_val _) (apart_of_on (h.on.mp i) (h.on.mp j) d)
      (apart_of_on (h.on.mp i) (h.on.mp k) e) (apart_of_on (h.on.mp j) (h.on.mp k) f))
  tensor_circuit c i j d hc := h.inj (by
    rw [h.val_gate,h.vt i j d,h.vt (i.circuit hc) j d,h.val_gate]
    exact h.tensor_gate (h.mem_val _) (h.mem_val _) (h.on.mp i) (h.on.mp j) d hc)
  dist_tensor i i' j j' d := by
    simp only [h.dist_eq, h.vt i j d, h.vt i' j' d]
    exact h.pool.tensor_dist i.1.local' j.1.local' d (h.mem_val _) (h.mem_val _)
      (h.mem_val _) (h.mem_val _) (h.on.mp i).2.1 (h.on.mp i').2.1
      (h.on.mp j).2.1 (h.on.mp j').2.1
  line_on a hs := h.vl_on hs a
  line_zero hs := h.inj (by rw [h.vl hs,h.val_zero,h.bar_zero hs])
  dist_line a b hs := by simp only [h.dist_eq,h.val_zero,h.vl hs,h.dist_bar hs]
  line_tensor _ hs ht d := h.inj (by
    rw [h.vl (hs.union ht), h.vt (h.vl_on hs _) (h.vl_on ht _) d,
      h.vl hs, h.vl ht, h.bar_tensor hs ht d])
  control c _ _ hs ht d m e g := h.inj (by
    rw [h.val_gate,h.vt (h.vl_on hs _) (h.vl_on ht _) d,h.vl hs,h.vl ht]
    exact h.control hs ht d c m e g)

theorem stab : h.venue.StabSpec := h.venue_law.stabSpec

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato
