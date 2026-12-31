module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys.Frame

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

variable {d k : ℕ}

open Firmware

@[expose] public section

/-! ### Bands and symbolic marks -/

def RealVec (z : Pairs d ℂ) : Prop := ∀ x, (z x).im = 0

/-- A visibility condition.

* Symbolically (`Lit`): is this tape digit on top / is this the cue value?
* Geometrically: are we in the corresponding `band`? -/
inductive Mark (d k : ℕ)
  | blank
  | tape (x : Axis d) (a : Glyph k)
  | expose (x : Axis d) (n : ℕ)

namespace Mark

def strip (c : ℂ) (x : Axis d) (n : ℕ) : Set (Pairs d ℂ) :=
  {z | ‖c * z x - n‖ ≤ 1 / 4}

def band : Mark d k → Set (Pairs d ℂ)
  | .blank => Set.univ
  | .tape x a => strip (D k 1) x (digit a)
  | .expose x n => strip 1 x n

theorem mem_expose {x : Axis d} {n : ℕ} {z : Pairs d ℂ} (h : ‖z x - n‖ ≤ 1 / 4) :
    z ∈ (expose (k := k) x n).band := by
  change ‖1 * z x - n‖ ≤ 1 / 4
  rw [one_mul]
  exact h

inductive Apart : Mark d k → Mark d k → Prop
  | tape {x a b} : a ≠ b → Apart (.tape x a) (.tape x b)
  | expose {x n m} : n ≠ m → Apart (.expose x n) (.expose x m)

def Lit : Mark d k → ℕ → Stack d k → Prop
  | .blank, _, _ => True
  | .tape x a, _, S => (S.get x).head? = some a
  | .expose _ n, cue, _ => cue = n

def peel : Mark d k → Stack d k → Stack d k
  | .tape x _, S => S.pop x
  | _, S => S

def cover : Mark d k → Stack d k → Stack d k
  | .tape x a, S => S.push x a
  | _, S => S

def cost : Mark d k → ℕ
  | .tape .. => 1
  | _ => 0

theorem size_cover (m : Mark d k) (S) : (m.cover S).size = S.size + m.cost := by
  cases m with
  | tape => exact Stack.size_push ..
  | _ => rfl

variable {m n : Mark d k} {c : ℕ} {S : Stack d k}

theorem Lit.cover_peel (h : m.Lit c S) : m.cover (m.peel S) = S := by
  cases m with
  | tape => exact Stack.push_pop _ _ _ h
  | _ => rfl

theorem lit_push (S : Stack d k) (x a) : (tape x a).Lit c (S.push x a) := by
  rw [Lit, Stack.get_push_self, List.head?_cons]

theorem Apart.not_lit (h : Apart m n) (hm : m.Lit c S) (hn : n.Lit c S) : False := by
  cases h with
  | tape h =>
    rw [Lit] at hm hn
    exact h (Option.some.inj (hm.symm.trans hn))
  | expose h =>
    rw [Lit] at hm hn
    exact h (hm.symm.trans hn)

end Mark

/-! ### Edge labels -/

/-- A local instruction. `shape` ensures we can trim its domain to a nice
convex set meeting the band conditions on both sides.
`wt` is for prediction: diagonal exponents of the virtual action (if
not a button). -/
structure Stencil (d k : ℕ) where
  left : Mark d k
  right : Mark d k
  act : Lift d ℂ
  button : Bool
  wt : Fin d → ℤ
  balance : left.cost = right.cost
  kick : Kickable act
  weightless : button = true → wt = 0
  aff : button = false → Aff act
  shape : (left = .blank ∧ right = .blank) ∨
    (Aff act ∧ ∃ x ∈ left.band, act.f x ∈ right.band ∧ RealVec x ∧ RealVec (act.f x))

instance : Sep (Stencil d k) where
  split a b := a.left.Apart b.left
  join a b := a.right.Apart b.right

namespace Stencil

variable (a : Stencil d k)

def rev : Stencil d k where
  left := a.right
  right := a.left
  act := a.act⁻¹
  button := a.button
  wt := -a.wt
  balance := a.balance.symm
  kick := a.kick.inv
  weightless hb := by rw [a.weightless hb, neg_zero]
  aff hb := (a.aff hb).inv
  shape := by
    rcases a.shape with h | ⟨haf, x, hl, hr, hx, hy⟩
    · exact .inl ⟨h.2, h.1⟩
    · refine .inr ⟨haf.inv, a.act.f x, hr, ?_⟩
      have e : a.act⁻¹.f (a.act.f x) = x := Equiv.left_inv ..
      rw [e]
      exact ⟨hl, hy, hx⟩

def charge : Bool := decide (a.wt ≠ 0)

theorem rev_charge : a.rev.charge = a.charge := by simp [charge, rev]

theorem charge_false (h : a.wt = 0) : a.charge = false := by simp [charge, h]

def next (S) := a.right.cover (a.left.peel S)

theorem size_next {c S} (h : a.left.Lit c S) : (a.next S).size = S.size := by
  rw [next, Mark.size_cover, ← a.balance, ← Mark.size_cover, h.cover_peel]

/-- Action on raw coordinates. -/
def virt (S T : Stack d k) := T.frame⁻¹ * (a.act * S.frame)

theorem rev_virt (S T) : a.rev.virt T S = (a.virt S T)⁻¹ := by
  simp [virt, rev, mul_assoc]

/-- Basic diagonal, including for the null instruction. -/
def tick (m : Fin d → ℤ) : Stencil d k where
  left := .blank
  right := .blank
  act := diag m
  button := false
  wt := m
  balance := rfl
  kick := .diag m
  weightless := by nofun
  aff _ := .diag m
  shape := .inl ⟨rfl, rfl⟩

end Stencil

/-! ### Local semantics -/

structure Scene (d : ℕ) where
  cue : ℕ
  z : Pairs d ℂ
  B : ℝ
  one_le : 1 ≤ B

structure State (d k : ℕ) where
  stack : Stack d k
  pose : Lift d ℂ

def State.relative (s : State d k) := s.stack.frame * s.pose

def Scene.point (r : Scene d) (s : State d k) := s.relative.f r.z

theorem Scene.point_mk (r : Scene d) (S : Stack d k) (f) :
    r.point ⟨S, f⟩ = S.frame.f (f.f r.z) := rfl

/-- A correct local execution for an edge. -/
structure Local (r : Scene d) (a : Stencil d k) (s t : State d k) : Prop where
  litL : a.left.Lit r.cue s.stack
  litR : a.right.Lit r.cue t.stack
  peel : a.left.peel s.stack = a.right.peel t.stack
  step : t.pose = a.virt s.stack t.stack * s.pose
  normal : a.button = false → ∃ c, a.virt s.stack t.stack = Lift.central c * diag a.wt
  boundL : ‖r.point s‖ ≤ r.B
  boundR : ‖r.point t‖ ≤ r.B
  bandL : r.point s ∈ a.left.band
  bandR : r.point t ∈ a.right.band

namespace Local

variable {r : Scene d} {a : Stencil d k} {s t : State d k}

theorem rev (h : Local r a s t) : Local r a.rev t s := by
  refine ⟨h.litR, h.litL, h.peel.symm, ?_, ?_, h.boundR, h.boundL, h.bandR, h.bandL⟩
  · rw [Stencil.rev_virt, h.step, inv_mul_cancel_left]
  · intro hb
    obtain ⟨c, hc⟩ := h.normal hb
    refine ⟨-c, ?_⟩
    change _ = _ * diag (-a.wt)
    rw [Stencil.rev_virt, hc, (Lift.central_commute c _).eq, mul_inv_rev,
      Lift.central_neg, diag_neg]

theorem next (h : Local r a s t) : a.next s.stack = t.stack := by
  rw [Stencil.next, h.peel, h.litR.cover_peel]

theorem relative (h : Local r a s t) : t.relative = a.act * s.relative := by
  rw [State.relative, State.relative, h.step, Stencil.virt, mul_assoc (_⁻¹),
    mul_inv_cancel_left, mul_assoc]

theorem point (h : Local r a s t) : r.point t = a.act.f (r.point s) := by
  rw [Scene.point, h.relative]
  rfl

theorem tick (m : Fin d → ℤ) {S : Stack d k} {f : Lift d ℂ}
    (e : Commute S.frame (diag m))
    (hl : ‖r.point ⟨S, f⟩‖ ≤ r.B) (hr : ‖r.point ⟨S, diag m * f⟩‖ ≤ r.B) :
    Local r (.tick m) ⟨S, f⟩ ⟨S, diag m * f⟩ := by
  have eq : (Stencil.tick m).virt S S = diag m := by
    change S.frame⁻¹ * (diag m * S.frame) = _
    rw [← e.eq, inv_mul_cancel_left]
  refine ⟨trivial, trivial, rfl, ?_, fun _ => ⟨0, ?_⟩, hl, hr, trivial, trivial⟩
  · exact congrArg (· * f) eq.symm
  · rw [Lift.central_zero, one_mul]
    exact eq

end Local

/-! ### Execution -/

abbrev Prog (d k) (I O : Type) := Graph (Stencil d k) I O

variable {I O I' O' M : Type}

/-- Valid execution with the stated duration, charge budget, and number of buttons. -/
def Exec (r : Scene d) (g : Prog d k I O)
    (i : I) (s : State d k) (o : O) (t : State d k) (n q b : ℕ) : Prop :=
  ∃ u, g.Path i o u ∧ Plays (Local r) u s t ∧
    u.length = n ∧ u.countP Stencil.charge ≤ q ∧ u.countP Stencil.button = b

def reverse (g : Prog d k I O) : Prog d k O I :=
  g.op Stencil.rev (fun _ _ h => h) (fun _ _ h => h)

namespace Exec

variable {r : Scene d} {g : Prog d k I O} {i : I} {o : O} {s t : State d k} {n q b : ℕ}

theorem adjust (h : Exec r g i s o t n q b)
    {n' q'} (hn : n = n') (hq : q ≤ q') :
    Exec r g i s o t n' q' b := by
  obtain ⟨u, hu, h, rfl, hle, hb⟩ := h
  exact ⟨u, hu, h, hn, hle.trans hq, hb⟩

theorem seq [Finite O] (h : Exec r g i s o t n q b)
    {g' : Prog d k O M} {m s' n' q' b'}
    (h' : Exec r g' o t m s' n' q' b') :
    Exec r (g.seq g') i s m s' (n + n') (q + q') (b + b') := by
  obtain ⟨u, hu, h, rfl, hq, rfl⟩ := h
  obtain ⟨v, hv, h', rfl, hq', rfl⟩ := h'
  refine ⟨_, hu.seq hv, h.append h', List.length_append, ?_, List.countP_append⟩
  rw [List.countP_append]
  exact Nat.add_le_add hq hq'

theorem reverse (h : Exec r g i s o t n q b) :
    Exec r (reverse g) o t i s n q b := by
  obtain ⟨u, hu, h, rfl, hq, rfl⟩ := h
  refine ⟨_, hu.op _ _ _, h.rev _ (fun _ _ _ h => h.rev), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_reverse]
  · have e : (Stencil.charge ∘ Stencil.rev) = @Stencil.charge d k :=
      funext Stencil.rev_charge
    rw [List.countP_map, List.countP_reverse, e]
    exact hq
  · rw [List.countP_map, List.countP_reverse]
    rfl

theorem inl (h : Exec r g i s o t n q b) (g' : Prog d k I' O') :
    Exec r (g.sum g') (.inl i) s (.inl o) t n q b := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu.inl g', h⟩

theorem inr (h : Exec r g i s o t n q b) (g' : Prog d k I' O') :
    Exec r (g'.sum g) (.inr i) s (.inr o) t n q b := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu.inr g', h⟩

theorem singleton {a : Stencil d k} (hu : g.Path i o [a])
    (h : Local r a s t) (hq : a.charge = false) :
    Exec r g i s o t 1 0 a.button.toNat := by
  refine ⟨[a], hu, .single h, rfl, ?_, ?_⟩
  · simp [hq]
  · simp [Bool.toNat]

end Exec

theorem exec_trim [Finite I] [Finite O] {r : Scene d} {g : Prog d k I O}
    (x : I' ↪ I) (y : O' ↪ O) {i s o t n q b}
    (h : Exec r g (x i) s (y o) t n q b) :
    Exec r (g.trim x y) i s o t n q b := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, Graph.path_trim x y hu, h⟩

end -- public

/-! ### Fan

Graphs independently for each of finitely many cases.
-/

variable {I O J : Type}

namespace Fan

variable {N : J → Type}

private def lift (j : J) : I ⊕ N j → (J × I) ⊕ Sigma N :=
  Sum.map (Prod.mk j) (Sigma.mk j)

private theorem tag (j : J) (x : I ⊕ N j) :
    Sum.elim Prod.fst Sigma.fst (lift j x) = j := by cases x <;> rfl

private theorem lift_injective (j : J) :
    Function.Injective (lift (I := I) (N := N) j) :=
  (show Function.Injective (Prod.mk j) from fun _ _ e => congrArg Prod.snd e).sumMap
    sigma_mk_injective

private theorem sep {E : J → Type} {R : Sigma E → Sigma E → Prop}
    (loc : ∀ j, E j → I ⊕ N j)
    (h : ∀ j, ∀ ⦃a b⦄, a ≠ b → loc j a = loc j b → R ⟨j, a⟩ ⟨j, b⟩) :
    ∀ ⦃e e' : Sigma E⦄, e ≠ e' →
      lift e.1 (loc _ e.2) = lift e'.1 (loc _ e'.2) → R e e' := by
  rintro ⟨j, a⟩ ⟨j', b⟩ ne (eq : lift j (loc j a) = lift j' (loc j' b))
  have ej := congrArg (Sum.elim Prod.fst Sigma.fst) eq
  rw [tag, tag] at ej
  subst j'
  exact h j (ne ∘ congrArg (Sigma.mk j)) (lift_injective j eq)

end Fan

variable [Finite J]

public def fan (g : J → Prog d k I O) : Prog d k (J × I) (J × O) where
  N := Σ j, (g j).N
  E := Σ j, (g j).E
  src e := Fan.lift e.1 ((g e.1).src e.2)
  dst e := Fan.lift e.1 ((g e.1).dst e.2)
  lab e := (g e.1).lab e.2
  split := Fan.sep (fun j => (g j).src) (fun j => (g j).split)
  join := Fan.sep (fun j => (g j).dst) (fun j => (g j).join)

private theorem trace_fan (g : J → Prog d k I O) (j : J) {x y u}
    (h : (g j).Trace x y u) :
    (fan g).Trace (Fan.lift j x) (Fan.lift j y) u := by
  induction h with
  | edge e => exact .edge (g := fan g) (Sigma.mk j e)
  | @join _ _ _ _ n _ _ ih ih' => exact .join (n := Sigma.mk j n) ih ih'

public theorem exec_fan (g : J → Prog d k I O) (j : J) {r i s o t n q b}
    (h : Exec r (g j) i s o t n q b) :
    Exec r (fan g) (j, i) s (j, o) t n q b := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, trace_fan g j hu, h⟩

private def unitEmbed (I : Type) : I ↪ I × Unit :=
  ⟨fun i => (i, ()), fun _ _ h => congrArg Prod.fst h⟩

/-- Carry a flag (or other finite label) through a program. -/
public def carry (J : Type) [Finite J] (g : Prog d k Unit Unit) : Prog d k J J :=
  (fan (fun _ : J => g)).trim (unitEmbed J) (unitEmbed J)

public theorem Exec.carry {g : Prog d k Unit Unit} {r s t n q b}
    (h : Exec r g () s () t n q b) (j : J) :
    Exec r (carry J g) j s j t n q b :=
  exec_trim (unitEmbed J) (unitEmbed J) (exec_fan (fun _ => g) j h)

/-! ### Endpoints and unit delays -/

private theorem trace_length {g : Prog d k I O} {x y u}
    (h : g.Trace x y u) : 0 < u.length := by
  induction h with
  | edge => exact Nat.zero_lt_succ _
  | join _ _ ih _ =>
    rw [List.length_append]
    exact ih.trans_le (Nat.le_add_right ..)

public section

namespace Exec

variable {g : Prog d k I O} {r : Scene d} {i : I} {s t : State d k} {o : O} {n q b : ℕ}

theorem bound_start (h : Exec r g i s o t n q b) : ‖r.point s‖ ≤ r.B := by
  obtain ⟨u, hu, hp, _⟩ := h
  cases hp with
  | nil => exact False.elim ((Nat.lt_irrefl 0) (trace_length hu))
  | cons h => exact h.boundL

theorem bound_stop (h : Exec r g i s o t n q b) : ‖r.point t‖ ≤ r.B :=
  h.reverse.bound_start

end Exec

def idle (I : Type) [Finite I] : Prog d k I I :=
  Graph.single (fun _ => .tick 0)

theorem exec_idle [Finite I] (i : I) {r : Scene d} {s : State d k}
    (h : ‖r.point s‖ ≤ r.B) :
    Exec r (idle I) i s i s 1 0 0 := by
  obtain ⟨S, f⟩ := s
  have e : diag 0 * f = f := by rw [diag_zero, one_mul]
  have hl := Local.tick 0 (by rw [diag_zero]; exact Commute.one_right _) h (by rw [e]; exact h)
  rw [e] at hl
  exact Exec.singleton (Graph.path_single (fun _ => .tick 0) i)
    hl (Stencil.charge_false _ rfl)

end

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

open Firmware

variable {d k : ℕ}

private theorem single_band (x : Axis d) (a : Glyph k) :
    let z := (Stack.single x [a]).frame.f 0
    z ∈ (Mark.tape x a).band ∧ RealVec z := by
  dsimp only
  rw [Stack.frame_zero]
  refine ⟨?_, fun _ => Complex.ofReal_im _⟩
  change ‖(D k 1 : ℂ) * center ((Stack.single x [a]).get x) - digit a‖ ≤ 1 / 4
  rw [Stack.get_single, ite_eq_left rfl, mul_center_cons', center_nil, Complex.ofReal_zero,
    add_zero, sub_self, norm_zero]
  norm_num

private def crossing (x : Axis d) (a : Glyph k) (y : Axis d) (b : Glyph k) :
    Stencil d k where
  left := .tape x a
  right := .tape y b
  act := Stack.cross x a y b
  button := false
  wt := 0
  balance := rfl
  kick := .mul (Stack.single_kick ..) (.inv (Stack.single_kick ..))
  weightless _ := rfl
  aff _ := Stack.cross_aff ..
  shape := by
    have e : (Stack.cross x a y b).f ((Stack.single x [a]).frame.f 0) =
        (Stack.single y [b]).frame.f 0 := by simp [Stack.cross]
    refine .inr ⟨Stack.cross_aff .., _, (single_band x a).1, ?_⟩
    rw [e]
    exact ⟨(single_band y b).1, (single_band x a).2, (single_band y b).2⟩

/-! ### Lines -/

open Dig (Tape Pass)

public structure Line (d : ℕ) where
  ax : Bool → Axis d
  ne : ax false ≠ ax true
  kind : (ax false).pair = (ax true).pair ∨ ∀ b, ax b = .inl (ax b).pair

namespace Line

variable (L : Line d)

@[expose] public section

def two (i j : Fin d) (h : i ≠ j) : Line d where
  ax b := .inl (bif b then j else i)
  ne e := h (Sum.inl.inj e)
  kind := .inr (fun _ => rfl)

def solo (i : Fin d) : Line d where
  ax b := bif b then .inr i else .inl i
  ne := by nofun
  kind := .inl rfl

def solo' (i : Fin d) : Line d where
  ax b := bif b then .inl i else .inr i
  ne := by nofun
  kind := .inl rfl

end

private def Ordinary : Prop := ∀ b, L.ax b = .inl (L.ax b).pair

public def slot (p : Tape (Glyph k)) : Stack d k :=
  ⟨fun x => if x = L.ax false then p.1 else if x = L.ax true then p.2 else []⟩

public theorem first (l : List (Glyph k)) : L.slot (l, []) = Stack.single (L.ax false) l :=
  Stack.ext (fun _ => by simp [slot, Stack.get_single])

public theorem second (l : List (Glyph k)) : L.slot ([], l) = Stack.single (L.ax true) l :=
  Stack.ext (fun x => by
    by_cases h : x = L.ax false
    · subst x; simp [slot, Stack.get_single, L.ne]
    · simp [slot, Stack.get_single, h])

private theorem push (b : Bool) (a : Glyph k) (x y : List (Glyph k)) :
    L.slot (Dig.tape b (a :: x) y) = (L.slot (Dig.tape b x y)).push (L.ax b) a :=
  Stack.ext (fun z => by
    by_cases h : z = L.ax b
    · subst z
      rw [Stack.get_push_self]
      cases b <;> simp [Dig.tape, slot, L.ne.symm]
    · rw [Stack.get_push_other _ _ _ h]
      cases b <;> simp [Dig.tape, slot, h])

private theorem push' (b : Bool) (a : Glyph k) (x y : List (Glyph k)) :
    L.slot (Dig.tape b x (a :: y)) = (L.slot (Dig.tape b x y)).push (L.ax (!b)) a := by
  cases b
  · exact L.push true a y x
  · exact L.push false a y x

private theorem dry (p : Tape (Glyph k)) (h : L.Ordinary) : (L.slot p).Dry := by
  intro i
  simp only [slot]
  rw [h false, h true, ite_eq_right (by nofun), ite_eq_right (by nofun)]

private theorem clear (p : Tape (Glyph k)) (i) :
    (∃ b, i = (L.ax b).pair) ∨ (L.slot p).Clear i := by
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  have aux (x : Axis d) (hx : i = x.pair) : (L.slot p).get x = [] := by
    have ne (b) : x ≠ L.ax b := fun e => h ⟨b, e ▸ hx⟩
    simp [slot, ne]
  exact ⟨aux _ rfl, aux _ rfl⟩

/-! ### Program on a line -/

private def send (m : Fin d → ℤ) : Dig (Glyph k) → Stencil d k
  | .cross b a a' => crossing (L.ax b) a (L.ax (!b)) a'
  | .tick b => .tick (bif b then m else 0)

variable {I O : Type}

public def play (m : Fin d → ℤ) (g : Dig.Program (Glyph k) I O) : Prog d k I O :=
  g.map (L.send m)
    (fun _ _ h => by cases h with | cross h => exact Mark.Apart.tape h)
    (fun _ _ h => by cases h with | cross h => exact Mark.Apart.tape h)

private theorem charges (m : Fin d → ℤ) (u : List (Dig (Glyph k))) :
    (u.map (L.send m)).countP Stencil.charge ≤ u.countP Dig.active := by
  rw [List.countP_map]
  apply List.countP_mono_left
  intro x hx
  cases x with
  | cross => simp [Function.comp_apply, send, crossing, Stencil.charge]
  | tick b => cases b <;> simp [Function.comp_apply, send, Stencil.tick,
      Stencil.charge, Dig.active]

private theorem buttons (m : Fin d → ℤ) (u : List (Dig (Glyph k))) :
    (u.map (L.send m)).countP Stencil.button = 0 := by
  rw [List.countP_map]
  apply List.countP_eq_zero.mpr
  intro x _
  cases x <;> exact Bool.false_ne_true

/-! ### A local move -/

variable {r : Scene d} {N : ℕ}

private theorem bound {p : Tape (Glyph k)} {z}
    (hs : (L.slot p).size ≤ N)
    (hr : ∀ b, Room r.B k N (L.ax b).pair z) :
    ‖(L.slot p).frame.f z‖ ≤ r.B :=
  Stack.frame_bound r.one_le (hr false).bound hs (fun i =>
    (L.clear p i).imp_left (by rintro ⟨b, rfl⟩; exact hr b))

private theorem commute (p : Tape (Glyph k)) {m : Fin d → ℤ}
    (hm : ∀ b, m (L.ax b).pair = 0) :
    Commute (L.slot p).frame (diag m) :=
  Stack.commute_diag _ _ (fun i =>
    (L.clear p i).imp_left (by rintro ⟨b, rfl⟩; exact hm b))

private theorem localCross
    (x y : Axis d) (a b : Glyph k)
    {S : Stack d k} {c : ℂ} {f : Lift d ℂ}
    (hs : S.size < N)
    (he : (S.push y b).frame⁻¹ * (Stack.cross x a y b * (S.push x a).frame)
      = Lift.central c)
    (rx : Room r.B k N x.pair (f.f r.z)) (ry : Room r.B k N y.pair (f.f r.z))
    (hx : ‖(S.push x a).frame.f (f.f r.z)‖ ≤ r.B)
    (hy : ‖(S.push y b).frame.f (f.f r.z)‖ ≤ r.B) :
    Local r (crossing x a y b)
      ⟨S.push x a, f⟩ ⟨S.push y b, Lift.central c * f⟩ := by
  refine ⟨Mark.lit_push .., Mark.lit_push .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [crossing, Mark.peel]
  · dsimp only [Stencil.virt, crossing]
    rw [he]
  · refine fun _ => ⟨c, ?_⟩
    dsimp only [Stencil.virt, crossing]
    rw [he, diag_zero, mul_one]
  · rw [Scene.point_mk]; exact hx
  · rw [Scene.point_mk]; exact hy
  · rw [Scene.point_mk]; exact Stack.visible x a hs rx
  · rw [Scene.point_mk]; exact Stack.visible y b hs ry

private theorem central_cross (b : Bool) (a a' : Glyph k) (p : Tape (Glyph k)) :
    ∃ c, (L.Ordinary → c = 0) ∧
      ((L.slot p).push (L.ax (!b)) a').frame⁻¹ *
        (Stack.cross (L.ax b) a (L.ax (!b)) a' * ((L.slot p).push (L.ax b) a).frame)
        = Lift.central c := by
  by_cases h : L.Ordinary
  · rw [h b, h (!b)]
    exact ⟨0, fun _ => rfl, Stack.cross_dry _ _ _ _ _ (L.dry p h)⟩
  · have e := L.kind.resolve_right h
    have e' : (L.ax b).pair = (L.ax (!b)).pair := by
      cases b
      · exact e
      · exact e.symm
    obtain ⟨c, hc⟩ := (L.slot p).cross_same _ a _ a' e'
    exact ⟨c, fun ho => (h ho).elim, hc⟩

private theorem move {a : Dig (Glyph k)} {p q} (h : Dig.Action a p q)
    (hs : (L.slot p).size ≤ N) :
    (L.slot q).size ≤ N ∧ ∃ c, (L.Ordinary → c = 0) ∧
    ∀ (m : Fin d → ℤ) (f : Lift d ℂ),
      (∀ b, m (L.ax b).pair = 0) →
      (∀ b, Room r.B k N (L.ax b).pair (f.f r.z)) →
      ‖(scale m a.active.toNat).f (f.f r.z)‖ ≤ r.B →
      Local r (L.send m a) ⟨L.slot p, f⟩
        ⟨L.slot q, Lift.central c * (scale m a.active.toNat * f)⟩ := by
  cases h with
  | @cross b a a' x y =>
    have hs' := hs
    rw [push, Stack.size_push] at hs'
    have ht : (L.slot (Dig.tape b x (a' :: y))).size ≤ N := by
      rw [push', Stack.size_push]; exact hs'
    obtain ⟨c, hc, he⟩ := L.central_cross b a a' (Dig.tape b x y)
    refine ⟨ht, c, hc, fun m f _ hr _ => ?_⟩
    have hx := L.bound hs hr
    have hy := L.bound ht hr
    rw [push] at hx
    rw [push'] at hy
    rw [send, push, push', Dig.active, Bool.toNat_false, scale_zero, one_mul]
    exact localCross _ _ _ _ hs' he (hr b) (hr (!b)) hx hy
  | @tick b p =>
    refine ⟨hs, 0, fun _ => rfl, fun m f hm hr he => ?_⟩
    have hl := L.bound hs hr
    let v := bif b then m else 0
    have hd : scale m b.toNat = diag v := by cases b <;> simp [v]
    have hv (b') : v (L.ax b').pair = 0 := by
      unfold v
      cases b
      · rfl
      · exact hm b'
    have ht := L.bound hs (fun b' => (hr b').scale (hm b') he)
    rw [Dig.active, hd] at ht
    rw [send, Dig.active, hd, Lift.central_zero, one_mul]
    exact Local.tick v (L.commute p hv) hl ht

/-! ### Motion along a digital path -/

/-- Key point: quantify over scale exponents `m` and pose `f` **after**
specifying a central shift `c`. So we can retrace with no scaling in
order to cancel `c`. -/
private theorem motion {u : List (Dig (Glyph k))} {p q} (hp : Plays Dig.Action u p q)
    (hs : (L.slot p).size ≤ N) :
    ∃ c, (L.Ordinary → c = 0) ∧
    ∀ (m : Fin d → ℤ) (f : Lift d ℂ),
      (∀ b, m (L.ax b).pair = 0) →
      (∀ b, Room r.B k N (L.ax b).pair (f.f r.z)) →
      ‖(scale m (u.countP Dig.active)).f (f.f r.z)‖ ≤ r.B →
      Plays (Local r) (u.map (L.send m)) ⟨L.slot p, f⟩
        ⟨L.slot q, Lift.central c * (scale m (u.countP Dig.active) * f)⟩ := by
  induction hp with
  | nil =>
    refine ⟨0, fun _ => rfl, fun m f _ _ _ => ?_⟩
    rw [List.countP_nil, scale_zero, Lift.central_zero, one_mul, one_mul]
    exact .nil _
  | @cons a u _ _ _ h _ ih =>
    obtain ⟨hs', c, hc, H⟩ := L.move (r := r) h hs
    obtain ⟨c', hc', H'⟩ := ih hs'
    have count : (a :: u).countP Dig.active = u.countP Dig.active + a.active.toNat := by
      simp [List.countP_cons, Bool.toNat]
    rw [count]
    refine ⟨c' + c, fun ho => by rw [hc ho, hc' ho, add_zero], fun m f hm hr he => ?_⟩
    have ha := scale_between (hr false).bound he (Nat.le_add_left ..)
    have P := H m f hm hr ha
    have R := fun b => (hr b).scale (hm b) ha
    rw [scale_add] at he
    rw [Lift.central_add, scale_add, mul_assoc, mul_assoc (scale _ _),
      (Lift.central_commute c _).left_comm]
    exact .cons P (H' m (Lift.central c * (scale m _ * f)) hm R he)

private theorem play_pass {g : Dig.Program (Glyph k) I O} {i p o q n k'}
    (hp : Pass g i p o q n k') (hs : (L.slot p).size ≤ N) :
    ∃ c, (L.Ordinary → c = 0) ∧
    ∀ (m : Fin d → ℤ) (f : Lift d ℂ),
      (∀ b, m (L.ax b).pair = 0) →
      (∀ b, Room r.B k N (L.ax b).pair (f.f r.z)) →
      ‖(scale m k').f (f.f r.z)‖ ≤ r.B →
      Exec r (L.play m g) i ⟨L.slot p, f⟩
        o ⟨L.slot q, Lift.central c * (scale m k' * f)⟩ n k' 0 := by
  obtain ⟨u, hu, hp, rfl, rfl⟩ := hp
  obtain ⟨c, hc, H⟩ := L.motion (r := r) hp hs
  exact ⟨c, hc, fun m f hm hr he =>
    ⟨_, hu.map (L.send m) _ _, H m f hm hr he, List.length_map _, charges .., buttons ..⟩⟩

public theorem exec_two (i j : Fin d) (ne : i ≠ j) (f : Lift d ℂ)
    {g : Dig.Program (Glyph k) I O} {x p y q n}
    (hp : Pass g x p y q n 0) (hs : ((two i j ne).slot p).size ≤ N)
    (hi : Room r.B k N i (f.f r.z)) (hj : Room r.B k N j (f.f r.z)) :
    Exec r ((two i j ne).play 0 g)
      x ⟨(two i j ne).slot p, f⟩ y ⟨(two i j ne).slot q, f⟩ n 0 0 := by
  obtain ⟨c, hc, H⟩ := (two i j ne).play_pass (r := r) hp hs
  have h := H 0 f (fun _ => rfl) (Bool.rec hi hj) (by rw [scale_zero]; exact hi.bound)
  rw [hc (fun _ => rfl), Lift.central_zero, scale_zero, one_mul, one_mul] at h
  exact h

public def retrace [Finite O] (m : Fin d → ℤ) (g : Dig.Program (Glyph k) I O) :
    Prog d k I I :=
  (L.play m g).seq (reverse (L.play 0 g))

public theorem exec_retrace [Finite O]
    {g : Dig.Program (Glyph k) I O} {i p o q n k'}
    (hp : Pass g i p o q n k') (hs : (L.slot p).size ≤ N)
    (m : Fin d → ℤ) (f : Lift d ℂ)
    (hm : ∀ b, m (L.ax b).pair = 0)
    (hr : ∀ b, Room r.B k N (L.ax b).pair (f.f r.z))
    (he : ‖(scale m k').f (f.f r.z)‖ ≤ r.B) :
    Exec r (L.retrace m g) i ⟨L.slot p, f⟩
      i ⟨L.slot p, scale m k' * f⟩ (2 * n) (2 * k') 0 := by
  obtain ⟨c, _, H⟩ := L.play_pass (r := r) hp hs
  have h := H 0 (scale m k' * f) (fun _ => rfl) (fun b => (hr b).scale (hm b) he)
    (by rw [zero_scale]; exact he)
  rw [zero_scale, one_mul] at h
  rw [two_mul, two_mul]
  exact (H m f hm hr he).seq h.reverse

end Line

/-! ### Storage on a pair -/

open Dig (len word)

variable {w : ℕ}

public class Space (d : ℕ) : Prop where
  two_le : 2 ≤ d

variable [Space d]

@[expose] public section

def home : Fin d := ⟨0, (by decide : 0 < 2).trans_le Space.two_le⟩

def spare (i : Fin d) : Fin d :=
  if i.val = 0 then ⟨1, Space.two_le⟩ else home

theorem spare_ne (i : Fin d) : spare i ≠ i := by
  intro e
  have h := congrArg Fin.val e
  unfold spare home at h
  split at h <;> simp only at h <;> omega

section

variable (i : Fin d) (u : Fin w → Ink k)

/-- Tape orientation: forward at home, reversed elsewhere. -/
def tape := if i = home then word u else (word u).reverse

@[simp] theorem tape_home : tape (home (d := d)) u = word u := ite_eq_left rfl

theorem length_tape : (tape i u).length = len w := by
  unfold tape
  split <;> simp [Dig.length_word]

def store := Stack.single (.inl i) (tape i u)

theorem size_store : (store i u).size = len w := by
  rw [store, Stack.size_single, length_tape]

end

omit [Space d] in
def aspect (k w : ℕ) : ℕ := r k * len w

theorem store_frame (i : Fin d) (u : Fin w → Ink k) :
    (store i u).frame =
      place (Pi.single i (center (tape i u))) (Pi.single i (aspect k w)) := by
  rw [store, Stack.single_q_frame, length_tape, aspect]

theorem store_off (u : Fin w → Ink k) {i : Fin d} {x : Axis d}
    (h : x.pair ≠ i) (z) :
    (store i u).frame.f z x = z x :=
  Stack.frame_clear _ _ _ (Stack.clear_single _ _ _ h)

theorem Scene.store_bound (r : Scene d) (i : Fin d) (u : Fin w → Ink k) (f : Lift d ℂ)
    (hr : Room r.B k (len w) i (f.f r.z)) :
    ‖r.point ⟨store i u, f⟩‖ ≤ r.B := by
  rw [Scene.point_mk, store]
  exact Stack.frame_bound_single r.one_le hr (length_tape i u).le

end

variable {r : Scene d}

/-! ### Decoding program, transfers and scales -/

variable {I O : Type}

public def atHome (g : Dig.Program (Glyph k) I O) : Prog d k I O :=
  (Line.two home _ (spare_ne home).symm).play 0 g

public theorem exec_atHome
    {u v : Fin w → Ink k} {g : Dig.Program (Glyph k) I O} {i o n}
    (hp : Pass g i (word u, []) o (word v, []) n 0)
    (f : Lift d ℂ) (hr : ∀ j, Room r.B k (len w) j (f.f r.z)) :
    Exec r (atHome g) i ⟨store home u, f⟩ o ⟨store home v, f⟩ n 0 0 := by
  have h := Line.exec_two home _ (spare_ne home).symm f hp
    (by rw [Line.first, Stack.size_single, Dig.length_word]) (hr _) (hr _)
  rw [Line.first, Line.first] at h
  rw [store, store, tape_home, tape_home]
  exact h

private def sweep (b slow : Bool) : Dig.Program (Glyph k) Unit Unit :=
  Dig.Sweep.program (.refl _) (.refl _) b slow

private theorem forward' (u : Fin w → Ink k) (slow) :
    Pass (sweep false slow) () (word u, []) () ([], (word u).reverse)
      (Dig.Sweep.cost slow * len w) 0 :=
  Dig.Sweep.forward _ _ slow u u (fun _ => ()) (fun _ => ⟨_, rfl, rfl⟩)

private theorem forward (u : Fin w → Ink k) :
    Pass (sweep false false) () (word u, []) () ([], (word u).reverse) (len w) 0 := by
  simpa only [Dig.Sweep.cost, Bool.cond_false, one_mul] using forward' u false

private theorem backward (u : Fin w → Ink k) :
    Pass (sweep true false) () ([], (word u).reverse) () (word u, []) (len w) 0 := by
  have e : Dig.Sweep.cost false * len w = len w := one_mul _
  rw [← e]
  exact Dig.Sweep.backward _ _ false u u (fun _ => ()) (fun _ => ⟨_, rfl, rfl⟩)

-- Transfer out of home. Double-length sweep, or (when staying home)
-- a normal sweep and retrace.
private def fromHome (i : Fin d) : Prog d k Unit Unit :=
  if h : i = home then (Line.solo home).retrace 0 (sweep false false)
  else (Line.two home i (Ne.symm h)).play 0 (sweep false true)

private theorem exec_fromHome (u : Fin w → Ink k) (f : Lift d ℂ)
    (hr : ∀ j, Room r.B k (len w) j (f.f r.z)) (i : Fin d) :
    Exec r (fromHome i) () ⟨store home u, f⟩ () ⟨store i u, f⟩ (2 * len w) 0 0 := by
  rw [fromHome, store, store, tape_home]
  split
  · subst i
    have h := (Line.solo home).exec_retrace (forward u)
      (by rw [Line.first, Stack.size_single, Dig.length_word])
      0 f (fun _ => rfl) (fun _ => hr _) (by rw [zero_scale]; exact (hr home).bound)
    rw [Line.first, zero_scale, one_mul] at h
    rw [tape_home]
    exact h
  · rename_i hi
    have h := Line.exec_two home i (Ne.symm hi) f (forward' u true)
      (by rw [Line.first, Stack.size_single, Dig.length_word]) (hr _) (hr _)
    rw [Line.first, Line.second] at h
    rw [tape, ite_eq_right hi]
    exact h

@[expose] public def routeTime (w : ℕ) := 2 * len w + 2 * len w

public def route (i j : Fin d) : Prog d k Unit Unit :=
  (reverse (fromHome i)).seq (fromHome j)

public theorem exec_route (i j : Fin d) (u : Fin w → Ink k) (f : Lift d ℂ)
    (hr : ∀ a, Room r.B k (len w) a (f.f r.z)) :
    Exec r (route i j) () ⟨store i u, f⟩ () ⟨store j u, f⟩ (routeTime w) 0 0 :=
  (exec_fromHome u f hr i).reverse.seq (exec_fromHome u f hr j)

variable {A : Alphabet d} {M : NC.Machine} {P : Kit A M k}

@[expose] public def driveTime (w : ℕ) := 2 * (hum w + len w)

/-- Pulse out a knob setting, scaling other pairs; restore tape with
the contact carefully undone. -/
public def drive (P : Kit A M k) (b : Knob) (i : Fin d) (m : Fin d → ℤ) :
    Prog d k Unit Unit :=
  if i = home then
    (Line.solo i).retrace m ((P.scaler b).seq (sweep false false))
  else
    (Line.solo' i).retrace m ((sweep true false).seq (P.scaler b))

public theorem exec_drive {u : Fin w → Ink k} {s : Triple} (stock : P.Stock u s)
    (width : w ^ 2 < 2 ^ w)
    (b : Knob) (hj : b.count s ≤ w ^ 2)
    (i : Fin d) (m : Fin d → ℤ) (hm : m i = 0)
    (f g : Lift d ℂ) (he : scale m (b.count s) * f = g)
    (hf : Room r.B k (len w) i (f.f r.z))
    (hg : Room r.B k (len w) i (g.f r.z)) :
    Exec r (drive P b i m) () ⟨store i u, f⟩ () ⟨store i u, g⟩
      (driveTime w) (2 * w ^ 2) 0 := by
  subst g
  have h := stock.scaler b (hj.trans_lt width)
  rw [drive, store]
  split
  · rename_i e
    have h' := h.seq (forward u)
    rw [Nat.add_zero] at h'
    have result := (Line.solo i).exec_retrace h'
      (by rw [Line.first, Stack.size_single, Dig.length_word])
      m f (Bool.rec hm hm) (Bool.rec hf hf) hg.bound
    rw [Line.first] at result
    rw [tape, ite_eq_left e]
    exact result.adjust rfl (Nat.mul_le_mul_left 2 hj)
  · rename_i e
    have h' := (backward u).seq h
    rw [Nat.zero_add, Nat.add_comm] at h'
    have result := (Line.solo' i).exec_retrace h'
      (by rw [Line.second, Stack.size_single, List.length_reverse, Dig.length_word])
      m f (Bool.rec hm hm) (Bool.rec hf hf) hg.bound
    rw [Line.second] at result
    rw [tape, ite_eq_right e]
    exact result.adjust rfl (Nat.mul_le_mul_left 2 hj)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys
