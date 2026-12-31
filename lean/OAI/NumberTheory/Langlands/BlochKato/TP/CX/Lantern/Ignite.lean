module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Fuse.Pull

/-!
# Producing seed presentations

Composition lemma: plug in

* epicity of a catalytic residue
* hot vanishing
* IPC liftability
* critical swing

to produce the joint presentation of a pair (given X-side vector
in the singleton summand, with a little reserve).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K L : Set (HD I G)} {d d' e fee : HD I G}
variable {S : Finset (Place ℚ)}

variable [Fintype ι] {l : Lantern U P X D ι} {m : l.Bill fee}
variable {w : Wind ι} {wt : Wind Unit}
variable {s : Fuse I G x y z} {t : Fuse I G x' y z}

-- Abbreviations for amplified slots and paths.
abbrev lane (_l : Lantern U P X D ι) (Y : Hull E I G) (K) (i) :=
  (stage Y.F K i).pow (Band D ι)

abbrev A (l : Lantern U P X D ι) (Y : Hull E I G) (K) (d) (i) :=
  ((l.lane Y K i).obj d).carrier

abbrev spot (_l : Lantern U P X D ι) (Y : Hull E I G) (K) (i) :=
  (Y.clip K i).pow (Band D ι)

abbrev shift (l : Lantern U P X D ι) (Y : Hull E I G) (K) :=
  (l.jump.lift Y.F K d1).pow (Band D ι)

omit [Fintype ι] in
theorem shift_spot (l : Lantern U P X D ι) (Y : Hull E I G)
    (h : l.jump.Here Y.F K) :
    l.shift Y K ≫ₛ l.spot Y K d2 = l.spot Y K d1 ≫ₛ l.shift Y K :=
  pow_pair (h.lift_op h _ d1) _

def Ignites (l : Lantern U P X D ι) (s : Fuse I G x y z)
    (K : Set (HD I G)) (d d' : HD I G) : Prop :=
  ∀ u : l.A X K d d1, Locks (l.spot X K d1) u →
    ∃ v : l.V K d' d1, l.Seed s v ∧ Lands (unit (l.lane X K d1)) u v.2

variable [Fintype D] [DecidableEq D] [DecidableEq ι]

private theorem seed_of_joint (r : l.Ready S w wt) (c : l.Fit S s K) (b : l.Here K)
    (e : d + l.jump.price = d')
    (bij : Bij (l.jump.lift P.F K d1) d d')
    {u : l.A X K d d1} (lock : Locks (l.spot X K d1) u)
    {v : l.V K d' d2} (inX : Lands (l.shift X K) u v.2)
    (joint : l.Joint s v) :
    ∃ p, l.Seed s (p,u) := by
  subst d'
  have vx := lock.forward inX rfl (l.shift_spot X b.x)
  obtain ⟨wP, proj, lw⟩ := ((P.split K d2).pow (Band D ι)).send v.1
  obtain ⟨p, inP⟩ := (bij.pow _).lift wP
  have lp := lw.back inP rfl (l.shift_spot P b.p) (bij.pow _)
  refine ⟨p, locks_zip.mpr ⟨lp, lock⟩, _, inP.zip inX rfl, ?_⟩
  exact joint.bill c r.clipBill_OK (proj.zip vx rfl)

theorem along_x (m : Dock U P X) (K d i) :
    Runs (wire m.x K i) d d (m.xH K d i) :=
  op_runs _ _ (add_zero d).le

theorem along_p (m : Dock U P X) (K d i) :
    Runs (wire m.p K i) d d (m.pH K d i) :=
  op_runs _ _ (add_zero d).le

private theorem attach {R A : Type} [Ring R] [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] {Y Y' Z : Node R A}
    (p : Path Z Y) {q : Path Z Y'} (fee : p.fee = q.fee)
    {a b : A} {x : Z.obj a} {u : Y'.obj b} (h : Lands q x u) :
    ∃ v : Y.obj b, Twins p q v u :=
  let ⟨_, m⟩ := p.land (by rw [fee]; exact h.le) x
  ⟨_, Twins.start m h⟩

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
private theorem joint_of_haul (surj : Function.Surjective (l.dock.xH (s.both K) d 0))
    {u : l.A X K d' d2} {n : ι → X.co (s.both K) d 0}
    (h : Lands (s.chain l.gX.r l.gX.t K) n u) :
    ∃ v, l.Joint s (v,u) := by
  choose p hp using fun i => surj (n i)
  have along (i : ι) : Lands (wire l.dock.x (s.both K) 0) (p i) (n i) :=
    ⟨_, along_x _ _ _ _, hp i⟩
  have haul : Lands (arm l.dock.x l.gX s K) p u :=
    (lands_coeff (p := wire l.dock.x (s.both K) 0) (add_zero d).le along).seq h
  exact attach (arm l.dock.p l.gP s K)
    ((arm_fee ..).trans (arm_fee ..).symm) haul

variable {e0 e1 e2 b0 b1 : HD I G}

/-- Here d and d' are the nominal input depths before/after consuming
reserve. b0, b1 add the jump price. e0, e1, e2 are successive depths
in pulling catalytic generators; e2 in particular is the depth for
the joint presentation input. -/
theorem Ready.ignite (r : l.Ready S w wt) (c : l.Fit S s K) (b : l.Here K)
    (reserve : b0 + (s.g.fee+s.g.fee) ≤ b1)
    (early : d + l.jump.price = b0)
    (late : d' + l.jump.price = b1)
    (first : e0 + (s.b.fee - s.b.flag) = b0)
    (second : e0 + s.g.flag = e1)
    (third : e1 + s.g.fee = e2)
    (bij : Bij (l.jump.lift P.F K d1) d' b1)
    (epic : ∀ u : l.A X K b0 d2, Locks (l.spot X K d2) u →
      ∃ y : ι → X.co (s.b.add K) e0 d1, Lands (s.b.pop l.gX.r K d1) y u)
    (hot : (X.F.slot (s.b.add K) e1).Van d1)
    (surj : Function.Surjective (l.dock.xH (s.both K) e2 0)) :
    l.Ignites s K d d' := by
  intro u lock
  have nn : 0 ≤ s.g.fee := c.g.fee_nonneg
  have le : b0 ≤ b1 := (le_add_of_nonneg_right (add_nonneg nn nn)).trans reserve
  obtain ⟨v, vpost⟩ := (unit (l.lane X K d1)).land (show d + _ ≤ d' by
    simpa only [unit_fee, add_zero] using
      le_of_add_le_add_right (early.le.trans (le.trans late.ge))) u
  have vlock : Locks (l.spot X K d1) v := lock.forward vpost rfl (by simp)
  obtain ⟨a, ea⟩ := (l.shift X K).land (show d + _ ≤ b0 by simp [shift, early]) u
  obtain ⟨a', ea'⟩ := (l.shift X K).land (show d' + _ ≤ b1 by simp [shift, late]) v
  have apost : Lands (unit (l.lane X K d2)) a a' :=
    (vpost.seq ea').slide ea (by simp [shift, early]) (by simp)
  obtain ⟨y, g⟩ := epic a (lock.forward ea rfl (l.shift_spot X b.x))
  obtain ⟨n, hn⟩ := s.pull c.x r.x.league_t.glides c.g c.g.turn nn first second third
    reserve hot apost g
  obtain ⟨p, h⟩ := joint_of_haul surj hn
  obtain ⟨p', hp⟩ := seed_of_joint r c b late bij vlock ea' h
  exact ⟨(p',v), hp, vpost⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
