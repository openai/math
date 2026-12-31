module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNPolygonScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Force

/-!
# Dials and two-stage tests

The parameters for the strong rig fit in one fixed compact space regardless
of score size. We give names to their coordinates and package the conclusion
of the degree argument as `Reap`, the ability to win on every suitable
finite-dimensional pullback. This form accommodates response families on a
larger parameter space, possibly defined only after solving the pin test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

section
namespace Strong

open Code Hb

/-- Names of knobs on the strong rig. Use ticks of the reference period;
for `sync`, path rows use echo zero. -/
inductive Key
  | pin
  | shim (t : Tick)
  | tip (t : Tick) (i : Fin 2)
  | sync (r : Row)
  | wing (x : Socket)
  | knob (x : Socket)
  | gap (x : Socket)
  | tilt (x : Socket)
  | place (g : Gate) (i : Fin 3)
  | turn (a : Arm) (i : Fin 2)
  deriving Inhabited, DecidableEq

abbrev Desk := ℕ → ℝ

def cube : Set Desk := {d | ∀ i, |d i| ≤ 1}

namespace Key

theorem countable : Countable Key := by
  have : Countable Kind := by
    apply Function.Surjective.countable
      (f := fun p : Bool × Bool =>
        if p.1 then Kind.ordinary else if p.2 then .transfer else .write)
    rintro (_ | _ | _)
    · exact ⟨(true, true), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(false, false), rfl⟩
  have : Countable Gate :=
    Function.Surjective.countable (f := fun (b, k, n) => Gate.mk b k n) (by
      rintro ⟨b, k, n⟩; exact ⟨(b, k, n), rfl⟩)
  have : Countable Terminal :=
    Function.Surjective.countable (f := fun (g, i) => Terminal.mk g i) (by
      rintro ⟨g, i⟩; exact ⟨(g, i), rfl⟩)
  have : Countable Wire :=
    Function.Surjective.countable (f := fun (g, t, n) => Wire.mk g t n) (by
      rintro ⟨g, t, n⟩; exact ⟨(g, t, n), rfl⟩)
  have : Countable Node := by
    apply Function.Surjective.countable (f :=
      Sum.elim (Function.uncurry Node.head)
        (Sum.elim (Function.uncurry Node.body) (Function.uncurry Node.tail)))
    rintro (⟨g, n⟩ | ⟨w, n⟩ | ⟨t, n⟩)
    · exact ⟨.inl (g, n), rfl⟩
    · exact ⟨.inr (.inl (w, n)), rfl⟩
    · exact ⟨.inr (.inr (t, n)), rfl⟩
  have : Countable Link :=
    Function.Surjective.countable (f := fun (a, b, c, d) => Link.mk a b c d) (by
      rintro ⟨a, b, c, d⟩; exact ⟨(a, b, c, d), rfl⟩)
  have : Countable Arm := by
    apply Function.Surjective.countable (f := Sum.elim Arm.into Arm.away)
    rintro (t | g)
    · exact ⟨.inl t, rfl⟩
    · exact ⟨.inr g, rfl⟩
  have : Countable Cord := by
    apply Function.Surjective.countable (f := Sum.elim Cord.arm Cord.link)
    rintro (a | e)
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr e, rfl⟩
  have : Countable End := by
    apply Function.Surjective.countable (f := fun b : Bool => if b then End.stable else .unstable)
    rintro (_ | _)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have : Countable Socket := by
    apply Function.Surjective.countable (f := Sum.elim Socket.arm (Function.uncurry Socket.link))
    rintro (a | ⟨e, s⟩)
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (e, s), rfl⟩
  have : Countable Row := by
    apply Function.Surjective.countable (f := Sum.elim Row.cy (Function.uncurry Row.path))
    rintro (j | ⟨p, z⟩)
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr (p, z), rfl⟩
  have : Countable Tick :=
    Function.Surjective.countable (f := fun (r, i) => Tick.mk r i) (by
      rintro ⟨r, i⟩; exact ⟨(r, i), rfl⟩)
  apply Function.Surjective.countable (f :=
    Sum.elim
      (Sum.elim
        (Sum.elim (fun _ : Unit => pin) shim)
        (Sum.elim (Function.uncurry tip) sync))
      (Sum.elim
        (Sum.elim (Sum.elim wing knob) (Sum.elim gap tilt))
        (Sum.elim (Function.uncurry place) (Function.uncurry turn))))
  rintro (_ | t | ⟨t, i⟩ | r | x | x | x | x | ⟨g, i⟩ | ⟨a, i⟩)
  · exact ⟨.inl (.inl (.inl ())), rfl⟩
  · exact ⟨.inl (.inl (.inr t)), rfl⟩
  · exact ⟨.inl (.inr (.inl (t, i))), rfl⟩
  · exact ⟨.inl (.inr (.inr r)), rfl⟩
  · exact ⟨.inr (.inl (.inl (.inl x))), rfl⟩
  · exact ⟨.inr (.inl (.inl (.inr x))), rfl⟩
  · exact ⟨.inr (.inl (.inr (.inl x))), rfl⟩
  · exact ⟨.inr (.inl (.inr (.inr x))), rfl⟩
  · exact ⟨.inr (.inr (.inl (g, i))), rfl⟩
  · exact ⟨.inr (.inr (.inr (a, i))), rfl⟩

def addr (k : Key) : ℕ :=
  if k = pin then 0
  else countable.exists_injective_nat'.choose k + 1

@[simp] theorem pin_addr : pin.addr = 0 := ite_eq_left rfl

theorem addr_injective : Function.Injective addr := by
  intro k l h
  unfold addr at h
  split_ifs at h with hk hl hl
  · exact hk.trans hl.symm
  · exact countable.exists_injective_nat'.choose_spec (Nat.succ.inj h)

def read (k : Key) (d : Desk) : ℝ := d k.addr

@[simp] theorem pin_read (d : Desk) : pin.read d = d 0 := by rw [read, pin_addr]

theorem bound (k : Key) {d : Desk} (h : d ∈ cube) : |k.read d| ≤ 1 := h _

theorem continuous_read (k : Key) : Continuous k.read := continuous_apply _

end Key

theorem cube_compact : IsCompact cube := by
  have : cube = Set.pi univ (fun _ => Icc (-1) 1) := by
    ext d
    simp only [cube, mem_ofPred, mem_pi, mem_univ, true_implies, abs_le, mem_Icc]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem zero_mem_cube : (0 : Desk) ∈ cube := by
  intro i
  exact (abs_zero (α := ℝ)).trans_le zero_le_one

/-- A test residual `r` points outwards at knob position `x`. -/
def Out (x r : ℝ) : Prop := |x| = 1 → 0 ≤ x * r

theorem Out.left {x r : ℝ} (h : Out x r) (hx : x = -1) : r ≤ 0 := by
  subst x
  simpa using h (by simp)

theorem Out.right {x r : ℝ} (h : Out x r) (hx : x = 1) : 0 ≤ r := by
  subst x
  simpa using h (by simp)

theorem out_zero (x : ℝ) : Out x 0 := fun _ => by simp

theorem out_self (x : ℝ) : Out x x := fun _ => mul_self_nonneg x

theorem out_of_close {x r : ℝ} (h : |r - x| ≤ 1) : Out x r := by
  intro hx
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  rcases (abs_eq zero_le_one).mp hx with e | e <;> subst x <;> linarith

/-- Closed winning set with continuation property.

Here `T` may encode, e.g., metric as well as knob position. Only the latter,
read off with `σ`, needs to lie in the unit cube. No compactness required on
`T`. Index zero is reserved for the pin, and the property is designed for
use after the pin test. -/
structure Reap (T : Set Desk) (σ : Desk → Desk) (W : Set Desk) : Prop where
  subset : W ⊆ T
  closed : ∃ u, IsClosed u ∧ W = T ∩ u
  hit : ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
          (_ : FiniteDimensional ℝ Y) (B : Set Y) (e : ℝ × Y → Desk),
    B.Nonempty ∧ IsCompact B ∧ Convex ℝ B ∧ Continuous e ∧
    MapsTo e (Icc (-1) 1 ×ˢ B) cube ∧ (∀ x, e x 0 = x.1) ∧
    ∀ (A : Set (ℝ × Y)), Force A B Prod.snd →
      ∀ (f : ℝ × Y → Desk), ContinuousOn f A → MapsTo f A T →
        (∀ x ∈ A, σ (f x) = e x) →
        ∃ x ∈ A, f x ∈ W

/-- One block of scalar outward tests. -/
structure Tests (T : Set Desk) (σ : Desk → Desk) (s : Set Key) (r : Desk → Key → ℝ) :
    Prop where
  finite : s.Finite
  pinned : .pin ∉ s
  continuous (k : Key) : k ∈ s → ContinuousOn (fun x => r x k) T
  out (x : Desk) : x ∈ T → ∀ k ∈ s, Out (k.read (σ x)) (r x k)

def pass (T : Set Desk) (s : Set Key) (r : Desk → Key → ℝ) : Set Desk :=
  {x ∈ T | ∀ k ∈ s, r x k = 0}

namespace Tests

variable {T : Set Desk} {σ : Desk → Desk} {s t : Set Key} {r : Desk → Key → ℝ}

theorem closed (h : Tests T σ s r) : ∃ u, IsClosed u ∧ pass T s r = T ∩ u := by
  have : ContinuousOn (fun x => fun k : s => r x k) T :=
    continuousOn_pi.mpr fun k => h.continuous _ k.property
  obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.mp this {0} isClosed_singleton
  refine ⟨u, hu, ?_⟩
  rw [inter_comm, ← he]
  ext x
  simp only [pass, mem_ofPred, mem_inter_iff, mem_preimage, mem_singleton_iff,
    funext_iff, Pi.zero_apply, Subtype.forall]
  exact and_comm

/-- Coordinate cube on a set of keys. -/
def box (s : Set Key) : Set (s → ℝ) := Set.pi univ fun _ => Icc (-1) 1

theorem nonempty_box : (box s).Nonempty :=
  ⟨0, fun _ _ => ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩⟩

theorem compact_box : IsCompact (box s) := isCompact_univ_pi fun _ => isCompact_Icc

theorem convex_box : Convex ℝ (box s) := convex_pi fun _ _ => convex_Icc _ _

/-- Two boxes plugged into the dials. -/
private theorem plug (hd : Disjoint s t) (hs : .pin ∉ s) (ht : .pin ∉ t) :
    ∃ e : ℝ × (s → ℝ) × (t → ℝ) → Desk, Continuous e ∧
      MapsTo e (Icc (-1) 1 ×ˢ box s ×ˢ box t) cube ∧ (∀ x, e x 0 = x.1) ∧
      (∀ x (k : s), k.val.read (e x) = x.2.1 k) ∧ (∀ x (k : t), k.val.read (e x) = x.2.2 k) := by
  classical
  obtain ⟨l, hl⟩ := (Key.addr_injective.hasLeftInverse)
  let f (k : Key) : ℝ × (s → ℝ) × (t → ℝ) → ℝ :=
    if h : k ∈ s then fun x => x.2.1 ⟨k, h⟩
    else if h : k ∈ t then fun x => x.2.2 ⟨k, h⟩
    else Prod.fst
  refine ⟨fun x n => f (l n) x, continuous_pi fun n => ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (f (l n))
    unfold f
    split
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    split
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
    exact continuous_fst
  · intro x hx n
    change |f (l n) x| ≤ 1
    rw [abs_le]
    unfold f
    split
    · exact hx.2.1 _ (mem_univ _)
    split
    · exact hx.2.2 _ (mem_univ _)
    exact hx.1
  · intro x
    change f (l 0) x = _
    rw [← Key.pin_addr, hl]
    unfold f
    rw [dite_eq_right hs, dite_eq_right ht]
  · intro x k
    change f (l k.val.addr) x = _
    rw [hl]
    unfold f
    rw [dite_eq_left k.property]
  · intro x k
    change f (l k.val.addr) x = _
    rw [hl]
    have hn : k.val ∉ s := fun h => disjoint_left.mp hd h k.property
    unfold f
    rw [dite_eq_right hn, dite_eq_left k.property]

private theorem update (h : Tests T σ s r) {X : Type} [PseudoMetricSpace X]
    {A : Set X} {f : X → Desk} {p : X → s → ℝ}
    (hc : ContinuousOn f A) (hm : MapsTo f A T)
    (hp : ContinuousOn p A) (he : ∀ x ∈ A, ∀ k : s, k.val.read (σ (f x)) = p x k) :
    ∃ g, ContinuousOn g A ∧ MapsTo g A (box s) ∧
      ∀ x ∈ A, p x = g x → f x ∈ pass T s r := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨fun x k => Force.nudge (-1) 1 (p x k) (-(r (f x) k)),
    continuousOn_pi.mpr fun k => ?_, fun _ _ _ _ => Force.nudge_mem hab _ _, ?_⟩
  · exact Force.continuousOn_nudge _ _ (continuousOn_pi.mp hp k)
      (((h.continuous _ k.property).comp hc hm).neg)
  · intro x hx eq
    refine ⟨hm hx, fun k hk => ?_⟩
    have ho := h.out _ (hm hx) k hk
    have hk' : k.read (σ (f x)) = p x ⟨k, hk⟩ := he x hx ⟨k, hk⟩
    rw [hk'] at ho
    exact neg_eq_zero.mp (Force.nudge_zero (fun h => neg_nonneg.mpr (ho.left h))
      (fun h => neg_nonpos.mpr (ho.right h)) hab (congrFun eq ⟨k, hk⟩))

/-- Solve two successive blocks of tests. -/
theorem reap {q : Desk → Key → ℝ} (h : Tests T σ s r)
    (h' : Tests (pass T s r) σ t q) (hst : Disjoint s t) :
    Reap T σ (pass (pass T s r) t q) := by
  refine ⟨fun _ hx => hx.1.1, ?_, ?_⟩
  · obtain ⟨u, hu, eu⟩ := h.closed
    obtain ⟨v, hv, ev⟩ := h'.closed
    exact ⟨_, hu.inter hv, by rw [ev, eu, inter_assoc]⟩
  obtain ⟨e, ec, em, e0, es, et⟩ := plug hst h.pinned h'.pinned
  let := h.finite.fintype
  let := h'.finite.fintype
  refine ⟨(s → ℝ) × (t → ℝ), inferInstance, inferInstance, inferInstance, box s ×ˢ box t, e,
    nonempty_box.prod nonempty_box, compact_box.prod compact_box,
    convex_box.prod convex_box, ec, em, e0, ?_⟩
  intro A hA f hc hm he
  obtain ⟨g, gc, gm, gh⟩ := h.update hc hm hA.continuousOn.fst
    (fun x hx k => by rw [he x hx]; exact es x k)
  have hs := hA.step gc gm
  obtain ⟨g', gc', gm', gh'⟩ := h'.update
    (hc.mono fun _ hx => hx.1) (fun _ hx => gh _ hx.1 hx.2) hs.continuousOn
    (fun x hx k => by rw [he x hx.1]; exact et x k)
  obtain ⟨x, hx, hx'⟩ := hs.hit gc' gm'
  exact ⟨x, hx.1, gh' x hx hx'⟩

end Tests

namespace Key

/-- Active coordinates for the two stages after pin. -/
def Active (s : Score) : Key → Prop
  | pin => False
  | shim t => t ∈ s.legs
  | tip t _ => t ∈ s.corners
  | sync r => r ∈ s.rows
  | wing x | knob x | gap x | tilt x => x ∈ s.c.sockets
  | place g _ => g ∈ s.c.gates
  | turn a _ => a ∈ s.c.arms

/-- Stage one keys pertain to solving on cycles. -/
def Early : Key → Prop
  | shim t | tip t _ => t.row.Cycle
  | sync r => r.Cycle
  | _ => False

def firstStage (s : Score) : Set Key := {k | k.Active s ∧ k.Early}

def secondStage (s : Score) : Set Key := {k | k.Active s ∧ ¬ k.Early}

theorem stages_disjoint (s : Score) : Disjoint (firstStage s) (secondStage s) :=
  disjoint_left.mpr fun _ h h' => h'.2 h.2

theorem finite_active (s : Score) : Set.Finite {k | Active s k} := by
  let L := s.c.sockets.finite_toSet
  apply Set.Finite.subset
    ((((s.legs.finite_toSet.image shim).union
      ((s.corners.finite_toSet.prod finite_univ).image (Function.uncurry tip))).union
       (s.rows.finite_toSet.image sync)).union
     ((((L.image wing).union (L.image knob)).union ((L.image gap).union (L.image tilt))).union
       (((s.c.gates.finite_toSet.prod finite_univ).image (Function.uncurry place)).union
        ((s.c.arms.finite_toSet.prod finite_univ).image (Function.uncurry turn)))))
  rintro (_ | t | ⟨t, i⟩ | r | x | x | x | x | ⟨g, i⟩ | ⟨a, i⟩) h
  · exact False.elim h
  · left; left; left; exact ⟨_, h, rfl⟩
  · left; left; right; exact ⟨(t, i), ⟨h, trivial⟩, rfl⟩
  · left; right; exact ⟨_, h, rfl⟩
  · right; left; left; left; exact ⟨_, h, rfl⟩
  · right; left; left; right; exact ⟨_, h, rfl⟩
  · right; left; right; left; exact ⟨_, h, rfl⟩
  · right; left; right; right; exact ⟨_, h, rfl⟩
  · right; right; left; exact ⟨(g, i), ⟨h, trivial⟩, rfl⟩
  · right; right; right; exact ⟨(a, i), ⟨h, trivial⟩, rfl⟩

theorem finite_firstStage (s : Score) : (firstStage s).Finite :=
  (finite_active s).subset fun _ h => h.1

theorem finite_secondStage (s : Score) : (secondStage s).Finite :=
  (finite_active s).subset fun _ h => h.1

end Key

end Strong
end

namespace Score

open Strong Hb

variable (s : Score)

def HasLever (t : Tick) (x : Socket) : Prop :=
  x ∈ s.c.sockets ∧ ∃ z, s.place t = s.fork x z

open Classical in
/-- A socket, detected at either of its two traversals. -/
def lever (t : Tick) : Option Socket :=
  if h : ∃ x, s.HasLever t x then some h.choose else none

/-- Amplitude factor, with one dial per socket. -/
def amp (β τ : ℝ) (d : Desk) (t : Tick) : ℝ :=
  match s.lever t with
  | some x => β + τ * (Key.knob x).read d
  | none => β

theorem amp_close (β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {d : Desk} (hd : d ∈ cube) (t : Tick) : |s.amp β τ d t - β| ≤ τ := by
  unfold amp
  cases s.lever t
  · simpa only [sub_self, abs_zero]
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hτ]
    exact mul_le_of_le_one_right hτ (Key.bound _ hd)

theorem continuous_amp (β τ : ℝ) (t : Tick) :
    Continuous (fun d => s.amp β τ d t) := by
  unfold amp
  cases s.lever t
  · exact continuous_const
  · exact continuous_const.add (continuous_const.mul (Key.continuous_read _))

@[simp] theorem lever_place (t : Tick) : s.lever (s.place t) = s.lever t := by
  have h : s.HasLever (s.place t) = s.HasLever t := by funext; simp [HasLever]
  rw [lever, lever, h]

@[simp] theorem amp_place (β τ : ℝ) (d : Desk) (t : Tick) :
    s.amp β τ d (s.place t) = s.amp β τ d t := by rw [amp, amp, lever_place]

@[simp] theorem lever_shift (k : ℤ) (t : Tick) : s.lever (s.shift k t) = s.lever t := by
  have h : s.HasLever (s.shift k t) = s.HasLever t := by
    funext x
    apply propext
    simp only [HasLever, place_shift]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z + -k, by rw [fork_add, ← hz, shift_neg_shift]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z + k, by rw [fork_add, hz]⟩
  rw [lever, lever, h]

@[simp] theorem amp_shift (β τ : ℝ) (d : Desk) (k : ℤ) (t : Tick) :
    s.amp β τ d (s.shift k t) = s.amp β τ d t := by rw [amp, amp, lever_shift]

@[simp] theorem lever_rep (t : Tick) : s.lever (s.rep t) = s.lever t := s.lever_shift ..

variable {s} {x : Socket} {t : Tick}

theorem hasLever_of_eq (h : s.lever t = some x) : s.HasLever t x := by
  rw [lever] at h
  split at h
  next h' =>
    rw [← Option.some.inj h]
    exact h'.choose_spec
  contradiction

namespace Good

variable (hs : s.Good)
include hs

theorem lever_eq (h : s.HasLever t x) : s.lever t = some x := by
  have h' : ∃ x, s.HasLever t x := ⟨_, h⟩
  rcases h with ⟨hx, z, e⟩
  rcases h'.choose_spec with ⟨hy, w, f⟩
  rw [lever, dite_eq_left h', (hs.fork_inj hy hx (f.symm.trans e)).1]

theorem lever_fork (hx : x ∈ s.c.sockets) (z : ℤ) : s.lever (s.fork x z) = some x :=
  hs.lever_eq ⟨hx, z, rfl⟩

theorem lever_aperture (hx : x ∈ s.c.sockets) (z : ℤ) : s.lever (s.aperture x z) = some x := by
  rw [← lever_place, hs.place_aperture, hs.lever_fork hx]

end Good
end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
