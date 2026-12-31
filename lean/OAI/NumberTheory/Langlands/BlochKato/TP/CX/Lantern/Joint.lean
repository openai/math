module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern

/-!
# Joint presentations

A pair in second cohomology has a joint presentation if obtained
from a common input via two principal parts and movement.
Both sides use the same cuts and fees; there is no choice of sign
or volume comparison between the two sides in this definition.

We need three elementary operations:
* incident restriction
* uniform payment
* mutation: movement into a new root frame, at the expense of
  changing the two principal parts.

A "seed" is a pair downstairs giving such a presentation at the
critical swing, and lying in the singleton summand.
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

def arm (o : U.F.Op P.F ∅ 0) (g : Gambit P.F (D × ι)) (s : Fuse I G x y z) (K) :=
  (wire o (s.both K) 0).pow ι ≫ₛ s.chain g.r g.t K

@[simp] theorem arm_fee (o : U.F.Op P.F ∅ 0) (g : Gambit P.F (D × ι))
    (s : Fuse I G x y z) (K) :
    (arm o g s K).fee = s.g.fee - s.g.flag + (s.b.fee - s.b.flag) := by simp [arm]

/-- A joint presentation (two residues). -/
def Joint (l : Lantern U P X D ι) (s : Fuse I G x y z) (v : l.V K d d2) : Prop :=
  Twins (arm l.dock.p l.gP s K) (arm l.dock.x l.gX s K) v.1 v.2

structure Seed (l : Lantern U P X D ι) (s : Fuse I G x y z) (v : l.V K d d1) : Prop where
  lock : Locks (l.clip K d1) v
  jump : ∃ u : l.V K (d + l.jump.price) d2, Lands (l.swing K) v u ∧ l.Joint s u

structure Fit (l : Lantern U P X D ι) (S : Finset (Place ℚ))
    (s : Fuse I G x y z) (K) : Prop where
  b : s.b.Ok (Envoy S)
  g : s.g.Ok (Envoy S)
  u : s.Good U.F K
  p : s.Good P.F K
  x : s.Good X.F K

namespace Joint

variable {v : l.V K d d2}

theorem up (h : l.Joint s v) {u : l.V K d' d2}
    (post : Lands (unit (l.stage₂ K d2)) v u) :
    l.Joint s u := by
  have f : d ≤ d' := by simpa using post.le
  rw [post.uniq (.slot v f)]
  exact Twins.inc h f

theorem snip (h : l.Joint s v) (c : l.Fit S s K) (c' : l.Fit S s L)
    {u : l.V L d' d2} {sub : K ⊆ L} (post : Lands (l.snip sub d2) v u) :
    l.Joint s u := by
  refine (Twins.seq h post.fst post.snd).factor ((cut U.F (s.both_mono sub) 0).pow ι)
    (le_of_eq ?_) (le_of_eq ?_)
  · exact (square_join (s.chain_cut _ _ c.p c'.p sub) (pow_pair (wire_cut ..) _)).symm
  · exact (square_join (s.chain_cut _ _ c.x c'.x sub) (pow_pair (wire_cut ..) _)).symm

theorem bill (h : l.Joint s v) (c : l.Fit S s K) (b : m.OK S)
    {u : l.V K d' d2} (post : Lands (l.bill m K d2) v u) :
    l.Joint s u := by
  refine (Twins.seq h post.fst post.snd).factor ((wire m.u (s.both K) 0).pow ι)
    (le_of_eq ?_) (le_of_eq ?_)
  · exact (square_join (s.chain_wire c.p
      (b.calmP.calm_r.silent c.b) (b.calmP.calm_t.silent c.g))
      (pow_pair (wire_swap _ _ _ b.alongP ..) _)).symm
  · exact (square_join (s.chain_wire c.x
      (b.calmX.calm_r.silent c.b) (b.calmX.calm_t.silent c.g))
      (pow_pair (wire_swap _ _ _ b.alongX ..) _)).symm

end Joint

structure Step (l : Lantern U P X D ι) (S : Finset (Place ℚ))
    (s : Fuse I G x y z) (t : Fuse I G x' y z) (f : Trip I G x' x) (K : Set (HD I G)) : Prop where
  budget : Fuse.Budgets (Envoy S) s t f
  mem : f.flag ∈ K
  pop : HTriad (turn f.line) s.b.line t.b.line
  dose : HTriad (turn s.g.line) (f.rev.line) t.g.line
  u : Fuse.Cross s t U.F K
  p : Fuse.Cross s t P.F K
  x : Fuse.Cross s t X.F K

variable {f : Trip I G x' x}

section

variable [Fintype D] [DecidableEq D] [DecidableEq ι]

private theorem Step.arm_mutate (c : l.Step S s t f K)
    {Y : Hull E I G} (o : U.F.Op Y.F ∅ 0) {g : Gambit Y.F (D × ι)}
    (h : g.Right S Y.spin w wt) (k : Fuse.Cross s t Y.F K) :
    (s.switch t U.F K).pow ι ≫ₛ arm o g t K ≤
      arm o g s K ≫ₛ (f.plus f.fee).ride (g.v.right D) K d2 := by
  have b := c.budget
  unfold arm
  rw [Path.seq_assoc, postSeq₂_eq _ (pow_pair (s.wire_switch o c.u k).symm _)]
  exact preSeq _ (s.mutate h.league_r.glides h.league_t.glides h.pass h.pass_self h.factors b k
    (Trip.board_of_mem c.mem)
    (h.league_r.triangle b.cf b.sb b.tb.ok c.pop)
    (h.league_t.triangle b.sg b.rev b.tg.ok c.dose))

theorem Joint.mutate {v : l.V K d d2} (h : l.Joint s v)
    (r : l.Ready S w wt) (c : l.Step S s t f K)
    {u : l.V K d' d2} (post : Lands (l.roll (f.plus f.fee) K d2) v u) :
    l.Joint t u :=
  (Twins.seq h post.fst post.snd).factor _
    (c.arm_mutate l.dock.p r.p c.p) (c.arm_mutate l.dock.x r.x c.x)

end
namespace Seed

variable {v : l.V K d d1}

private theorem carry (h : l.Seed s v)
    {p : Path (l.stage₂ K d1) (l.stage₂ L d1)}
    {u : l.V L d' d1} (post : Lands p v u)
    (cl : p ≫ₛ l.clip L d1 = l.clip K d1 ≫ₛ p)
    {q : Path (l.stage₂ K d2) (l.stage₂ L d2)}
    (sq : l.swing K ≫ₛ q = p ≫ₛ l.swing L)
    (tr : ∀ i : l.V K (d + l.jump.price) d2, ∀ j : l.V L (d' + l.jump.price) d2,
      l.Joint s i → Lands q i j → l.Joint t j) :
    l.Seed t u where
  lock := h.lock.forward post rfl cl
  jump := by
    obtain ⟨i, si, hi⟩ := h.jump
    obtain ⟨j, sj⟩ := (l.swing L).land (show d' + _ ≤ d' + l.jump.price by simp) u
    exact ⟨j, sj, tr i j hi ((post.seq sj).slide si (by simp) sq.le)⟩

theorem up (h : l.Seed s v) {u : l.V K d' d1}
    (post : Lands (unit (l.stage₂ K d1)) v u) :
    l.Seed s u :=
  h.carry post (by simp) (q := unit _) (by simp) (fun _ _ g => g.up)

theorem snip (h : l.Seed s v) (c : l.Fit S s K) (b : l.Here K)
    (c' : l.Fit S s L) (b' : l.Here L)
    {u : l.V L d' d1} {sub : K ⊆ L} (post : Lands (l.snip sub d1) v u) :
    l.Seed s u :=
  h.carry post (l.snip_clip ..) (b.swing_snip b' sub) (fun _ _ g => g.snip c c')

theorem bill (h : l.Seed s v) (c : l.Fit S s K) (b : l.Here K)
    (ok : m.OK S) (still : m.Still)
    {u : l.V K d' d1} (post : Lands (l.bill m K d1) v u) :
    l.Seed s u :=
  h.carry post (still.bill_clip ..) (b.swing_bill m) (fun _ _ g => g.bill c ok)

theorem mutate [Fintype D] [DecidableEq D] [DecidableEq ι]
    (h : l.Seed s v) (r : l.Ready S w wt) (c : l.Step S s t f K) (b : l.Here K)
    {u : l.V K d' d1} (post : Lands (l.roll (f.plus f.fee) K d1) v u) :
    l.Seed t u :=
  h.carry post (r.roll_clip c.budget.plus c.mem _) (b.swing_roll _) (fun _ _ g => g.mutate r c)

end Seed
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern
