module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Fill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstSolvePulse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based

/-!
# Camps

Some consequences of reduction for the solver. `Camp` (in Peak)
at `x` with anchor `a`: reduction hypotheses (`Fleet`) plus
uniformly local bounds, also after filling. Perturbations:

* `Camp.nearby`: change base cell.
* `Drift.change`: change anchor. At solutions also control
  new residual (`Camp.cost`).

Also bridge from the solver's globally linear extensions (`linT`,
`linFill`) to actual linearized reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Solve.Budget

public section
noncomputable section

open scoped FastGear

namespace Red

-- Helpers for constructing camps

variable {v : Bool} {n : ℕ} {k : ℋ ℕ} {g g' : ℋ Met} {a a' : ℋ Anchor} {x : ℋ Cell}

lemma Moored.c_port (h : Moored n k a) (hn : 20 ≤ n) :
    Port n k a a.g :=
  ⟨hn, h.based.lower ¤{fuel}, h, h.secure⟩

lemma Port.c_move (h : Port n k a g) (hs : Ev g'.Symm)
    (hd : Gear.Uo k (n + 1) (g' - g) 1) :
    Port n k a g' := by
  have H := h.order
  have b := h.base.stable ¤[H] hs hd
  have m := h.dock.lower (Nat.zero_le _)
  exact ⟨H, b, h.dock, h.safe.persist (h.base.lower ¤[H])
    (b.lower ¤[H]) m m (Ev.all rfl) (Ev.all rfl)
    (Gear.pace_refl (Ev.all zero_le_one)) (hd.flip.lower ¤[H])⟩

lemma Port.c_fleet (h : Port n k a x.g) (b : Gear.Bounded k n x)
    (ha : Ev (x.Allowed v a.e)) (r : v = false → Roomy n k x.g) :
    Fleet n k v a x := by
  refine ⟨h, b.has, ha, r, ?_⟩
  obtain ⟨M, _, l⟩ := b.snd.fst
  exact ⟨M * 1, l.mono fun d => d.2⟩

private lemma Fleet.c_reset (h : Fleet n k v a x) (m : Moored n k a')
    (e : Ev (a.e = a'.e ∧ a.d = a'.d))
    (hd : Gear.Uo k (fuel 0) (a'.g - a.g) 1) :
    Fleet n k v a' x := by
  have H := h.order
  have b := h.base.lower (t := 20) ¤[H]
  have s := h.safe.persist b b (h.dock.lower (Nat.zero_le _)) (m.lower (Nat.zero_le _))
    (e.mono And.left) (e.mono And.right) hd.flip (Gear.pace_refl (Ev.all zero_le_one))
  refine ⟨⟨H, h.base, m, s⟩, h.has, ?_, h.room, h.launch⟩
  evt [h.allowed, e] with a e
  rwa [← e.1]

end Red

namespace Solve

open Red

variable {v : Bool} {n m : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} {x y : ℋ Cell} {u : ℋ Frame}

namespace Camp

lemma lower (h : Camp n v k a x) (lo : 20 ≤ m) (hi : m ≤ n) :
    Camp m v k a x :=
  ⟨h.toFleet.lower lo hi, h.bound.lower ¤[hi], h.filled.lower ¤[hi]⟩

lemma pos (h : Camp n v k a x) : Ev (0 < k) := h.base.pos

lemma met (h : Camp n v k a x) : Gear.Bounded k (n + 1) x.g := h.base.bounded

lemma gas (h : Camp n v k a x) : Gear.Bounded k n (bright x) := h.filled.snd

lemma stress (h : Camp n v k a x) : Gear.Bounded k n (cap a.ref x) := h.filled.fst.snd.snd.snd

lemma static {k : ℕ} {a : Anchor} {x : Cell} (h : Entry n k v a x) :
    Camp n v k a x :=
  ⟨h.fleet, h.has.bounded.uloc (Ev.all h.pos), h.filled_has.bounded.uloc (Ev.all h.pos)⟩

/-- Exact camp through equations. -/
lemma exact (p : Port n k a u.g) (r : v = false → Roomy n k u.g)
    (b : Gear.Bounded k n u) (ha : Ev (u.Allowed v a.e))
    (he : Ev (u.err = 0)) :
    Camp n v k a u.cell ∧ Ev (fill a.ref u.cell = u ∧ T a.ref u.cell = 0) := by
  have f := p.c_fleet b.fst (ha.mono fun t => t.1) r
  have t : Ev (fill a.ref u.cell = u ∧ T a.ref u.cell = 0) := by
    evt [f.entry, b.has, ha, he] with f b ha he
    have e := f.filled_eq b ha (by rw [he]; rfl)
    exact ⟨e, f.T_zero.mpr (by rwa [e])⟩
  exact ⟨⟨f, b.fst, b.congr (t.mono fun l => l.1.symm)⟩, t⟩

end Camp

variable {I : Set ℝ} {p : ℋ Coat} {L : ℋ LiftOp} {c : ℋ Cell}

lemma Shot.valid (h : Shot n v I k m a x y p L c) :
    Ev ((fill a.ref c).Allowed v a.e) :=
  h.camp.entry.mono fun l => l.filled_allowed

lemma Shot.solved (h : Shot n v I k m a x y p L c) :
    Ev ((fill a.ref c).err = 0) := by
  evt [h.camp.entry, h.solves] with e s
  exact e.T_zero.mp s

/-! ## Changing the reduction anchor -/

lemma Z_nil (g : Met) : Z g 0 = 0 := by
  funext x
  have a : x ≠ 0 → CAt 1 (0 : Vec) x := fun _ => contDiffAt_const
  change Z g 0 x = 0
  simpa only [zero_smul, add_zero] using Z_lin (g := g) 0 0 a a

variable {b : ℋ Anchor} {d : ℋ ℝ}

lemma Drift.dist (r : Drift k n a b x d) :
    Gear.UO k (fuel n) (b.g - a.g) d :=
  r.small.elim (fun h => h.1) fun h => h.1.big

lemma Drift.move (r : Drift k n a b x d)
    (h : Gear.o k n (y - x) 1)
    (l : Gear.o k n (fill a.ref y - fill a.ref x) 1) :
    Drift k n a b y d := by
  have e : Gear.o k n ((y.S - cap a.ref y) - (x.S - cap a.ref x)) 1 :=
    (h.snd.snd.snd.sub l.fst.snd.snd.snd).congr (Ev.all (sub_sub_sub_comm ..))
  exact ⟨r.cone, r.small.imp (fun h => ⟨h.1, e.lhs h.2⟩) (fun h => ⟨h.1, e.big.lhs h.2⟩)⟩

/-- Change anchor with the same thresholds (`Drift`),
showing change in cap and thus in filled frame is subleading. -/
lemma Drift.change (r : Drift k n a b x d)
    (h : Camp n v k a x)
    (t : Gear.Uo k (fuel 0) (b.g - a.g) 1)
    (m : Moored n k b)
    (hd : ordinary.Dom d 1) :
    Camp n v k b x ∧ Gear.o k n (fill b.ref x - fill a.ref x) d := by
  have f := h.toFleet.c_reset m r.cone t
  have e := r.cone.mono And.left
  have p := r.cone.mono And.right
  have s := h.bound.snd.snd.snd.has
  have c : Gear.o k n (cap b.ref x - cap a.ref x) d := by
    rcases r.small with ⟨a, q⟩ | ⟨a, q⟩
    · exact (h.toPort.anchor_change f.toPort e p a.flip s q).flip.rcongr (Ev.all (mul_one _))
    · exact a.upgrade fun _ g =>
        (h.toPort.anchor_change f.toPort e p g.flip s q).flip.rcongr (Ev.all (mul_one _))
  have g : Gear.o k n (fill b.ref x - fill a.ref x) d :=
    ((Gear.pace_refl c.nn).prod ((Gear.pace_refl c.nn).prod
      ((Gear.pace_refl c.nn).prod c))).prod (Gear.pace_refl c.nn)
  exact ⟨⟨f, h.bound, ((g.big.uloc h.pos).dom hd (Ev.all zero_le_one)).lhs h.filled⟩, g⟩

/-- At a solution there's no gauge cost of changing anchor; control
the new residual. -/
lemma Camp.cost (h : Camp n v k a x)
    (z : Ev (T a.ref x = 0))
    (e : Gear.o k n (fill b.ref x - fill a.ref x) d) :
    Gear.o k n (T b.ref x) d := by
  apply e.fst.snd.snd.snd.flip.congr
  evt [h.entry, z] with w z
  have f := w.T_zero.mp z
  have q : C x.g - x.a = 0 := congrArg (fun y => y.2.1) f
  have m : E x.g - G x = cap a.ref x := sub_eq_zero.mp (congrArg Prod.fst f)
  rw [T, m, q, Z_nil, add_zero]
  rfl

/-! ## Perturbing full cell -/

/-- A nearby admissible cell gives a nearby filled frame. -/
lemma Camp.nearby (h : Camp n v k a x)
    (lo : 20 ≤ m) (hi : m + 1 ≤ n)
    (hy : Ev (y.Allowed v a.e))
    (d : Gear.o k (m + 1) (y - x) 1) :
    Camp m v k a y ∧
    Gear.o k m (fill a.ref y - fill a.ref x) 1 := by
  have g := h.lower lo ¤[hi]
  have t := d.uloc h.pos
  have b := (t.lower ¤).big.lhs g.bound
  have s := hy.mono And.left
  have f := (g.c_move s t.fst).c_fleet b hy
    (fun e => (g.room e).stable lo s t.fst)
  have r : Gear.o k m (fill a.ref y - fill a.ref x) 1 :=
    d.upgrade fun _ l => (g.toFleet.increment f g.stress (h.gas.lower ¤[hi])
      (l.lower ¤) l.fst).1
  exact ⟨⟨f, b, (r.big.uloc h.pos).lhs g.filled⟩, r⟩

/-! ## Linearity on inputs -/

section

variable {k : ℕ} {a : Anchor} {x y : Cell} {e : ℝ}

private lemma extend_input {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : Cell → E) (hy : Input 20 k v e y)
    (h : ∀ x z, Input 20 k v e x → Input 20 k v e z →
      ∀ s t : ℝ, f (s • x + t • z) = s • f x + t • f z) :
    Hamel.extend f (Input 20 k v e) y = f y := by
  refine Hamel.extend_eq _ _ ⟨Gear.has_zero, Gear.has_zero, Cell.Allowed.zero⟩
    (fun a b => ⟨a.has.add b.has, a.higher.add b.higher, a.allowed.add b.allowed⟩)
    (fun s {_} a => ⟨a.has.smul _, a.higher.smul _, a.allowed.smul _⟩) ?_ ?_ hy
  · intro x z a b
    simpa only [one_smul] using h _ _ a b 1 1
  · intro s x a
    simpa only [zero_smul, add_zero] using h _ _ a a s 0

lemma linT_eq (h : Entry (20 + 1) k v a x) (i : Input 20 k v a.e y) :
    linT k v a x y = dT a.ref x y :=
  extend_input _ i fun _ _ r s c d => (h.lin le_rfl r s c d).1

lemma linFill_eq (h : Entry (20 + 1) k v a x) (i : Input 20 k v a.e y) :
    linFill k v a x y = dfill a.ref x y :=
  extend_input _ i fun _ _ r s c d => (h.lin le_rfl r s c d).2.1

end

end Solve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
