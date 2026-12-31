module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Fits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Sparse variations of polygon vertices

To apply the placement tests we want to prescribe the motion of a single
vertex, often keeping another stationary. Construct sparse compatible
tangents, turn them into adjustment instructions on the seeds, and
show paired witnesses indeed realize these motions up to power savings.

This does not require bounds for derivatives of our polygon as a
function of seeds (or even smooth dependence). We use a two-installation
comparison, with infinitesimal contraction at an edge carrying the largest
implementation error.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

noncomputable section
open scoped Dominance EvRW
open scoped Accelerate FastAdditive
set_option autoImplicit false

section
open Ray

variable {P : Gauge} {r : ℋ ℝ} {G : ℋ (X 4 → Mat 4)}
  {x y x' : ℋ (X 4)} {p p' : ℋ (X 3)}

/-! ## Stability on the polygon

One-edge estimate used when differencing two placements at a power-small
step with prescribed motions at the vertices. We carry the discrepancy
scale `r`, not known power-small; analyze the possibility that `r`
is not power-smaller than the step.
-/

def defect (h : ℝ) (x x' w : X 4) : X 4 :=
  x' - x - h • w

/-- Suppose `h ≲ₚ r` with `r` infinitesimal. Work in a gauge `P` where `r`
is still strictly small while the prescribed first-order terms are
bounded by `r`. Thus position differences are bounded by `r`,
so quadratic errors are ordinarily `o(r)`. -/
structure Floor (s : Step) (r : ℋ ℝ) (P : Gauge) : Prop where
  floor : s.h ≲ₚ r
  tiny : Strict P r 1
  step (w : ℋ (X 4)) : w ≲ₚ 1 → P.Dom (s.h • w) r

namespace Floor

variable {s : Step}

theorem pick (small : r ≺ₒ 1) (lo : s.h ≲ₚ r) : ∃ P : Gauge, Floor s r P := by
  by_cases h : (1 : ℋ ℝ) ≲ₚ ‖r‖
  · refine ⟨ordinary, lo, small, fun w hw => ?_⟩
    have : s.h • w ≺ₚ r := by dominance only [s.tiny, hw, h]
    exact this.ord.bound
  · exact ⟨Ep.K.g, lo, h, fun _ hw => by dominance only [lo, hw]⟩

variable (f : Floor s r P)
include f

theorem ne : Ev (r ≠ 0) := by dominance only [s.ne, f.floor]

theorem bound {w : ℋ (X 4)} (hw : w ≲ₚ 1) (d : defect s.h x x' w ≲ₒ r) :
    P.Dom (x' - x) r := by
  simpa only [defect, sub_add_cancel] using d.of_ordinary.add (f.step w hw)

theorem lift {E : Type*} [NormedAddCommGroup E] {v : ℋ E} (h : v ≺ₚ s.h) :
    v ≺ₒ r :=
  (h.trans f.floor).ord

end Floor

/-- The defect (at scale `r`) runs along tangent `v`. -/
structure Along (s : Step) (r : ℋ ℝ) (x x' w v : ℋ (X 4)) : Prop where
  motion : w ≲ₚ 1
  bound : defect s.h x x' w ≲ₒ r
  along : defect s.h x x' w - (defect s.h x x' w 0) • v ≺ₒ r

namespace Along

variable {s : Step} {w v v' : ℋ (X 4)}

theorem change (h : Along s r x x' w v) (d : v - v' ≺ₒ 1) :
    Along s r x x' w v' := by
  have e : defect s.h x x' w 0 • (v - v') ≺ₒ r := by
    dominance only [proj_dom h.bound 0, d, h.along.ne]
  refine ⟨h.motion, h.bound, (h.along.add e).congr ?_⟩
  evt []
  rw [smul_sub, sub_add_sub_cancel]

theorem stalled (bd : w ≲ₚ 1) (hv : v ≲ₒ 1) (d : defect s.h x x' w ≺ₒ r) :
    Along s r x x' w v :=
  ⟨bd, d.bound, d.sub ((d.proj 0).smul hv)⟩

theorem kill (h : Along s r x x' w v) (hv : v ≲ₒ 1)
    (e : defect s.h x x' w 0 ≺ₒ r) :
    defect s.h x x' w ≺ₒ r :=
  (h.along.add (e.smul hv)).congr (Ev.all (sub_add_cancel ..))

/-- Bend events lie on a ray translated by offsets `b`, `b'`. Thus
defect is displacement along that ray, up to `o(r)`. -/
theorem translated (f : Floor s r P) (hg : Reg G) (hp : Aim p)
    (d : defect s.h x x' w ≲ₒ r)
    {z b b' : ℋ (X 4)}
    (near : x - b - z ≺ₒ 1)
    (e : Ev (x - b = land G z p ((x - b) 0)))
    (e' : Ev (x' - b' = land G z p ((x' - b') 0)))
    (m : Move s b b' w) :
    Along s r x x' w (tangent G z p) := by
  have db : defect s.h b b' w ≺ₒ r := f.lift m.rem
  have diff : Ev (x' - b' - (x - b) = defect s.h x x' w - defect s.h b b' w) := by
    evt []
    unfold defect
    rw [sub_sub_sub_cancel_right]
    exact sub_sub_sub_comm ..
  have dy : x' - b' - (x - b) ≲ₒ r := by evrw [diff]; exact d.sub db.bound
  have dt : (x' - b') 0 - (x - b) 0 ≲ₒ r := proj_dom dy 0
  have on := hg.straight hp (near.proj 0) f.tiny.ord f.ne dt
  have rest := stalled m.bd (hg.tangent_bound z hp.shell) db
  refine ⟨m.bd, d, (on.add rest.along).congr ?_⟩
  evt [e, e', diff]
  rw [← e, ← e', ← Pi.sub_apply (x' - b') (x - b) 0, diff, Pi.sub_apply, sub_smul]
  rw [sub_sub_sub_comm, sub_add_cancel]

/-- Pin slides along its exact ray, motion tangent. -/
theorem pin (f : Floor s r P) (hg : Reg G) (hp : Aim p)
    (bd : w ≲ₚ 1) (d : defect s.h x x' w ≲ₒ r)
    (ray : Ev (x' = land G x p (x' 0)))
    (vel : Ev (w = w 0 • tangent G x p)) :
    Along s r x x' w (tangent G x p) := by
  have dt : P.Dom (x' 0 - x 0) r := proj_dom (f.bound bd d) 0
  have along := hg.drift hp hp .refl₁ .refl₁ f.tiny f.ne dt
  refine ⟨bd, d, along.ord.congr ?_⟩
  evt [ray, vel]
  rw [← ray]
  simp only [defect, Pi.sub_apply, Pi.smul_apply]
  conv_rhs => lhs; rw [vel]
  rw [smul_eq_mul, sub_smul (_ - _), mul_smul, sub_sub_sub_cancel_right]

/-- **One-edge contraction.** If the defects at both ends of an edge
run along the incoming tangents (`v` and `v'`), then at the first
endpoint the defect is actually `o(r)`. Indeed:

* At the second end, the pairing of edge momentum with defect
  is `o(r)` by nullness.
* This transfers along the edge: motions preserve pairing by
  hypothesis; actual displacements by contact identity
  (up to quadratic error, working in the floor gauge).
* Conclude by transversality at the first turn. -/
theorem back {y' j : ℋ (X 4)} (f : Floor s r P)
    (hp : Aim p) (hp' : Aim p')
    (edge : Ev (land G x p (y 0) = y))
    (edge' : Ev (land G x' p' (y' 0) = y'))
    (sharp : Sharp G ordinary x (y 0))
    (match_pair : Ev (coat G x p ⬝ᵥ w = burden G x p (y 0) ⬝ᵥ j))
    (hx : Along s r x x' w v)
    (hv : v ≲ₒ 1)
    (lo : (1 : ℋ ℝ) ≲ₒ (coat G x p ⬝ᵥ v))
    (hy : Along s r y y' j v')
    (null : Ev (burden G x p (y 0) ⬝ᵥ v' = 0)) :
    defect s.h x x' w ≺ₒ r := by
  have dx := f.bound hx.motion hx.bound
  have dy := f.bound hy.motion hy.bound
  have dp := sharp.widen.recover (t' := y' 0) hp hp' dx (by evrw [edge, edge']; exact dy)
  have dt : P.Dom (y' 0 - y 0) r := proj_dom dy 0
  have err := (f.tiny.quadratic f.ne
    (sharp.reg.contact hp.shell sharp.widen.span f.tiny dx dp dt)).ord
  have out := dot_strict (sharp.reg.burden_bound hp.shell sharp.span) hy.along
  refine hx.kill hv (kill_coeff (sharp.reg.coat_bound _ hp.shell)
    ((out.sub err).congr ?_) hx.along lo)
  evt [edge, edge', match_pair, null]
  rw [dotProduct_sub, dotProduct_smul, null, edge, edge', smul_zero, sub_zero]
  simp only [defect, dotProduct_sub, dotProduct_smul, match_pair]
  abel

end Along

end

namespace Shop

open Ep Ray

variable [Epoch] [Material]

/-! ## Comparing placements along a wire

A `Variation` compares our choice with another dice roll. We're given
motions at all bends, compatible (pins follow their gate rays and
the edge momenta pair consistently with these motions); now vary
the wobble slots with these same velocities. We prove the motions
are then realized by the polygon, in residue.
-/

section
variable [Cur]

def home (p : Port) (i : ℕ) := job roll p i

-- Edge momenta at departure/arrival (for edge between bends i and i+1).

def leave (p : Port) (i : ℕ) := coat stationI (eye (home p i)) (go (home p i))
def reach (p : Port) (i : ℕ) :=
  burden stationI (eye (home p i)) (go (home p i)) (eye (home p (i + 1)) 0)

def Follow (x v : X 4) : Prop := x = x 0 • v

structure Permit (p : Port) (i : ℕ) (x : X 4) : Prop where
  first : i = 0 → Follow x (vin (home p i))
  last : i + 1 = N p → Follow x (vout (home p i))

end

structure Variation (s : Step) (d : ℋ Dice) (p : ℋ Port)
    (w : ℋ (ℕ → X 4)) : Prop where
  fair : Fair d
  permit {i : ℋ ℕ} : Peg p i → Ev (Permit p i (w i))
  pair {i : ℋ ℕ} : Peg p (i + 1) → Ev (leave p i ⬝ᵥ w i = reach p i ⬝ᵥ w (i + 1))
  offset {i : ℋ ℕ} : Peg p i →
    Move s (wobble roll p i) (wobble d p i) (w i)

variable {s : Step} {d : ℋ Dice} {p : ℋ Port} {w : ℋ (ℕ → X 4)} {i : ℋ ℕ}

theorem Peg.bend (h : Peg p i) : Bend (home p i) := h.placed lucky.ball

theorem Peg.edge (h : Peg p (i + 1)) : Edge (home p i) (home p (i + 1)) := h.adjacent lucky.ball

namespace Variation
open scoped VDom

variable (v : Variation s d p w) {r : ℋ ℝ} {P : Gauge} (f : Floor s r P)

def err [Cur] (i : ℕ) : X 4 :=
  let _ := v
  defect s.h (eye (home p i)) (eye (job d p i)) (w i)

include v

theorem tiny (hi : Peg p i) : v.err i ≺ₒ 1 := by
  have dx : eye (job d p i) - eye (home p i) ≺ₒ 1 :=
    (hi.near v.fair).join (hi.near lucky.ball).flip
  exact dx.sub (s.tiny.smul (v.offset hi).bd).ord

include f

/-- Last pin moves according to prescription in time. -/
theorem last (hi : Peg p i) (hl : Ev (i + 1 = N p)) (bd : v.err i ≲ₒ r) :
    v.err i ≺ₒ r := by
  have motion := v.offset hi
  have a : Along s r (eye (home p i)) (eye (job d p i)) (w i) (vout (home p i)) := by
    refine Along.pin f reg hi.bend.outgoing motion.bd bd ?_ ?_
    · have c := hi.cable
      evt [desk, tied (c.draft lucky.ball), tied (c.draft v.fair),
        c.number lucky.ball, c.number v.fair, hl] with D h g n m hl
      have e := h.same_post D g
      unfold Wire.last at e
      rw [n, m, show N p - 1 = i by omega] at e
      exact e
    · evt [v.permit hi, hl] with ok hl
      exact ok.last hl
  apply a.kill hi.bend.vout_bound
  apply (f.lift (motion.rem.proj 0)).congr
  evt [hi.at_eye lucky.ball, hi.at_eye v.fair, hl] with x y hl
  unfold defect home
  simp only [Pi.sub_apply, (x.last hl).1, (y.last hl).1, add_sub_add_left_eq_sub]

theorem along (hi : Peg p i) (bd : v.err i ≲ₒ r) :
    Along s r (eye (home p i)) (eye (job d p i)) (w i) (vin (home p i)) := by
  have motion := v.offset hi
  by_cases first : Ev (i = 0)
  · apply Along.pin f reg hi.bend.incoming motion.bd bd
    · have c := hi.cable
      evt [desk, tied (c.draft lucky.ball), tied (c.draft v.fair), first] with D h g e
      rw [e]
      exact h.same_pre D g
    · evt [v.permit hi, first] with ok e
      exact ok.first e
  rcases hi.step with more|hl
  · refine Along.change ?_ (hi.near_vin lucky.ball).flip
    refine Along.translated f reg hi.base_bend.incoming bd ?_ ?_ ?_ motion
    · unfold home
      vdom [hi.near lucky.ball, wobble_tiny lucky.ball p i, cluster_tiny]
    · evt [hi.at_eye lucky.ball, more.valid, Ev.not_iff.mpr first] with x g e
      simpa only [home, nudge, ite_eq_right e] using x.point g
    · evt [hi.at_eye v.fair, more.valid, Ev.not_iff.mpr first] with x g e
      simpa only [nudge, ite_eq_right e] using x.point g
  · exact Along.stalled motion.bd hi.bend.vin_bound (v.last f hi hl bd)

theorem shrink (all : ∀ i : ℋ ℕ, Peg p i → v.err i ≲ₒ r) (hi : Peg p i) :
    v.err i ≺ₒ r := by
  rcases hi.step with g|hl
  · have e := g.edge
    have e' := g.adjacent v.fair
    exact Along.back f e.a.outgoing e'.a.outgoing e.reaches e'.reaches e.sharp
      (v.pair g) (v.along f hi (all _ hi)) e.a.vin_bound e.a.trans_in
      (v.along f g (all _ g)) e.burden_null
  · exact v.last f hi hl (all _ hi)

omit f in
/-- Motions realized, even along the entire wire. Else apply
`shrink` to maximum error, which wouldn't be negligible. -/
theorem move (hi : Peg p i) :
    Move s (eye (home p i)) (eye (job d p i)) (w i) := by
  have m : Ev (∃ j < N p, ∀ k < N p, ‖v.err k‖ ≤ ‖v.err j‖) := by
    evt [hi.valid] with hi
    simpa only [Finset.mem_range] using
      (Finset.range (N p)).exists_max_image (fun k => ‖v.err k‖) ⟨i, Finset.mem_range.mpr hi⟩
  obtain ⟨j, m⟩ := Ev.exists_iff.mp m
  have hj : Peg p j := ⟨hi.cable, m.mono fun g => g.1⟩
  have all (k : ℋ ℕ) (hk : Peg p k) : v.err k ≲ₒ ‖v.err j‖ := by
    have le : Ev (‖v.err k‖ ≤ ‖v.err j‖) := by
      evt [m, hk.valid] with m hk
      exact m.2 k hk
    exact Gauge.Dom.self_norm.mono_left le
  have tiny : v.err j ≺ₚ s.h := by
    intro big
    obtain ⟨_, g⟩ := Floor.pick (v.tiny hj).norm big
    exact (v.shrink g all hj) Gauge.Dom.refl
  exact ⟨(v.offset hi).bd, tiny.norm.smaller (all i hi).of_ordinary⟩

end Variation

/-! ## Extending a single-vertex motion

A neighboring vertex can follow the opposite edge, thus matching
the pairings on the shared edge and leaving the pairing at zero on
the opposite edge.
-/

def answer (a b v x : X 4) := ((b ⬝ᵥ x) / (a ⬝ᵥ v)) • v

section
omit [Material] [Epoch]

theorem answer_pair {a v : X 4} (ne : a ⬝ᵥ v ≠ 0) (b x : X 4) :
    a ⬝ᵥ answer a b v x = b ⬝ᵥ x := by
  rw [answer, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne]

theorem answer_follow {v : X 4} (e : v 0 = 1) (a b x : X 4) :
    Follow (answer a b v x) v := by simp [answer, Follow, e]

theorem Follow.zero (v : X 4) : Follow 0 v := by simp [Follow]

theorem Follow.null {v x a : X 4} (h : Follow x v) (e : a ⬝ᵥ v = 0) :
    a ⬝ᵥ x = 0 := by rw [h, dotProduct_smul, e, smul_zero]

end

section
omit [Material]
variable [Cur]

def assign (p : Port) (i : ℕ) (x : X 4) (q : Port) (j : ℕ) : X 4 :=
  if q = p ∧ j = i then x
  else if q = p ∧ j + 1 = i then answer (leave q j) (reach q j) (vin (home q j)) x
  else if q = p ∧ j = i + 1 ∧ i + 1 < N q then
    answer (reach q i) (leave q i) (vout (home q j)) x
  else 0

variable {p q : Port} {i j : ℕ} {x : X 4}

theorem assign_self : assign p i x p i = x := ite_eq_left ⟨rfl, rfl⟩

@[simp] theorem vin_time (l : Leg) : vin l 0 = 1 := tangent_time ..
@[simp] theorem vout_time (l : Leg) : vout l 0 = 1 := tangent_time ..

theorem assign_zero (h : q = p → i + 1 < j ∨ j + 1 < i) :
    assign p i x q j = 0 := by
  rw [assign, ite_eq_right, ite_eq_right, ite_eq_right] <;> rintro ⟨e, hj⟩ <;> specialize h e <;> omega

theorem assign_in (a : ¬ (q = p ∧ j = i)) (b : ¬ (q = p ∧ j = i + 1)) :
    Follow (assign p i x q j) (vin (home q j)) := by
  rw [assign, ite_eq_right a]
  split
  · apply answer_follow (vin_time _)
  · rw [ite_eq_right fun h => b ⟨h.1, h.2.1⟩]; exact Follow.zero _

theorem assign_out (a : ¬ (q = p ∧ j = i)) (b : ¬ (q = p ∧ j + 1 = i)) :
    Follow (assign p i x q j) (vout (home q j)) := by
  rw [assign, ite_eq_right a, ite_eq_right b]
  split
  · apply answer_follow (vout_time _)
  · exact Follow.zero _

theorem assign_permit (hi : i < N p) (h : Permit p i x) (q : Port) (j : ℕ) :
    Permit q j (assign p i x q j) := by
  by_cases a : q = p ∧ j = i
  · rcases a with ⟨rfl, rfl⟩; rw [assign_self]; exact h
  constructor
  · intro e
    exact assign_in a (by omega)
  · intro e
    apply assign_out a
    rintro ⟨rfl, rfl⟩
    omega

theorem assign_match (p : Port) (i : ℕ) (x : X 4)
    (hj : j + 1 < N q)
    (u : leave q j ⬝ᵥ vin (home q j) ≠ 0)
    (v : reach q j ⬝ᵥ vout (home q (j + 1)) ≠ 0)
    (l : leave q j ⬝ᵥ vout (home q j) = 0)
    (r : reach q j ⬝ᵥ vin (home q (j + 1)) = 0) :
    leave q j ⬝ᵥ assign p i x q j = reach q j ⬝ᵥ assign p i x q (j + 1) := by
  by_cases a : q = p ∧ j = i
  · rcases a with ⟨rfl, rfl⟩
    rw [assign_self, assign, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, hj⟩,
      answer_pair v]
  by_cases b : q = p ∧ j + 1 = i
  · rcases b with ⟨rfl, rfl⟩
    rw [assign_self, assign, ite_eq_right a, ite_eq_left ⟨rfl, rfl⟩, answer_pair u]
  exact ((assign_out a b).null l).trans
    ((assign_in b (fun h => a ⟨h.1, Nat.succ.inj h.2⟩)).null r).symm

end

theorem Peg.assign_match {q : ℋ Port} {j : ℋ ℕ} (hj : Peg q (j + 1)) (x : ℋ (X 4)) :
    Ev (leave q j ⬝ᵥ assign p i x q j = reach q j ⬝ᵥ assign p i x q (j + 1)) := by
  have ne {r : ℋ ℝ} (h : (1 : ℋ ℝ) ≲ₒ r) : Ev (r ≠ 0) := by dominance only [h]
  have g := hj.edge
  evt [hj.valid, ne g.a.trans_in, ne g.burden_lo, reg.null (eye (home q j)) g.a.outgoing.shell,
    g.burden_null] with h u v l r
  exact Shop.assign_match _ _ _ h u v l r

variable {n : ℕ}

section
omit [Epoch] [Material]

theorem play_answer {a b v : ℋ (X 4)} (lo : (1 : ℋ ℝ) ≲ₒ (a ⬝ᵥ v))
    (hb : b ≲ₒ 1) (hv : v ≲ₒ 1) {f : ℋ (X n → X 4)} (hf : Play f) :
    Play (fun u => answer a b v (f u)) where
  linear := by
    evt [hf.linear] with hf
    constructor
    · intro x y
      simp only [answer, hf.map_add, dotProduct_add, add_div, add_smul]
    · intro c x
      simp only [answer, hf.map_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_smul]
  bound u hu := by
    have d := dot_dom hb.of_ordinary (hf.bound u hu)
    unfold answer
    dominance only [lo, d, hv]

end

variable {f : ℋ (X n → X 4)}

theorem play_assign (hi : Peg p i) (hf : Play f) (q : ℋ Port) (j : ℋ ℕ) :
    Play (fun u => assign p i (f u) q j) := by
  unfold assign
  refine play_if (fun _ => hf) fun _ => play_if ?_ fun _ => play_if ?_ (fun _ => Play.zero)
  · intro e
    have h : Peg p (j + 1) := ⟨hi.cable, by evt [e, hi.valid] with e h; rwa [e.2]⟩
    have g := h.edge
    apply (play_answer g.a.trans_in g.burden_bound g.a.vin_bound hf).congr
    evt [e]; rw [e.1]; rfl
  · intro e
    have h : Peg p (i + 1) := ⟨hi.cable, by evt [e]; rw [← e.1]; exact e.2.2⟩
    have g := h.edge
    apply (play_answer g.burden_lo (reg.coat_bound (eye (home p i)) g.a.outgoing.shell)
      g.b.vout_bound hf).congr
    evt [e]; rw [e.1, e.2.1]; rfl

theorem sparse_assign (hi : Peg p i) (hf : Play f) :
    Sparse (fun a u => assign p i (f u) a.1 a.2) where
  point _ := play_assign hi hf _ _
  support := by
    refine ⟨3, ?_⟩
    evt []
    refine ⟨{(p, i), (p, i - 1), (p, i + 1)}, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
    rintro ⟨q, j⟩ h u
    change assign _ _ _ q j = 0
    apply assign_zero
    intro e
    subst q
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and] at h
    omega

/-! ## The one-vertex strategy

Plan any one bend's motion, respecting pin constraints. We get a sparse
strategy (`Plan.can`): the dice movements for such a strategy guarantee
`Act`, namely that this and the compatible motions are realized at all
bends (at least to first order in residue). Thus:

* `Act.self` for the target.
* `Act.apart` for bends away from the target (not the target or a neighbor,
  modulo copies): stationary.
* `Act.lock` to stop a neighbor too, given it is stationary in time.
-/

structure Act (t : Toss n) (l : ℋ Lens) (x : ℋ (X 4)) : Prop where
  lit : Lit l
  bend {m : ℋ Lens} : Lit m →
    Move t.s m.pt (loc t.d (.bend m)) (assign l.track l.index x m.track m.index)

structure Plan (l : ℋ Lens) (f : ℋ (X n → X 4)) : Prop where
  lit : Lit l
  plays : Play f
  may : Ev (∀ u, Permit l.track l.index (f u))

variable {t : Toss n} {l m : ℋ Lens} {x : ℋ (X 4)}

theorem Lit.pt (h : Lit l) :
    Ev (l.pt = eye (home l.track l.index) + X.cons (mark l.epoch) 0) := by
  evt [h.loc lucky.ball] with g
  rw [roll_loc] at g; exact g

theorem Plan.can (h : Plan l f) : Can n (fun t => Act t l (f t.v)) := by
  have hi := h.lit.peg
  refine (play_wobble (sparse_assign hi h.plays)).mono fun t act =>
    ⟨h.lit, fun {m} hm => ?_⟩
  have v : Variation t.s t.d m.track (assign l.track l.index (f t.v) m.track) := by
    refine ⟨t.fair, fun _ => ?_, fun g => g.assign_match _, fun g => act _ _ g.slot_mem⟩
    evt [hi.valid, h.may] with i may
    exact assign_permit i (may _) _ _
  have g := v.move hm.peg
  refine ⟨g.bd, g.rem.congr ?_⟩
  evt [hm.pt, hm.loc t.fair] with a b
  rw [a, b, add_sub_add_right_eq_sub]

omit [Material] in
theorem Act.self (g : Act t l x) :
    Move t.s l.pt (loc t.d (.bend l)) x := by
  simpa only [assign_self] using g.bend g.lit

theorem Act.lock (g : Act t l x) (h : Lit m) (ne : Ev (l.index ≠ m.index))
    (dt : date t.d (.bend m) - m.t ≺ₚ t.s.h) :
    loc t.d (.bend m) - m.pt ≺ₚ t.s.h := by
  let y : ℋ (X 4) := assign l.track l.index x m.track m.index
  have hz : y 0 ≺ₚ 1 := ((g.bend h).proj 0).zero_iff.mpr dt
  have choice : Ev (Follow y (vin (home m.track m.index)) ∨
      Follow y (vout (home m.track m.index))) := by
    evt [ne]
    by_cases a : m.index = l.index + 1
    · exact .inr (assign_out (by omega) (by omega))
    · exact .inl (assign_in (by omega) (by omega))
  apply (g.bend h).zero_iff.mp
  have b := h.peg.bend
  rcases Ev.or_iff.mp choice with f | f
  · exact (hz.smul b.vin_bound.of_ordinary).congr (f.mono fun e => e.symm)
  · exact (hz.smul b.vout_bound.of_ordinary).congr (f.mono fun e => e.symm)

section
omit [Material]

theorem Act.apart (g : Act t l x) (h : Lit m) (e : Ev (Apart l m)) :
    loc t.d (.bend m) - m.pt ≺ₚ t.s.h :=
  (g.bend h).zero_iff.mp ((Strict.zero (Ev.all one_ne_zero)).congr
    (e.mono fun h => (assign_zero (fun e => h e.symm)).symm))

theorem Act.remote (g : Act t l x) {k : ℋ Knot} (h : Ripe k) (e : Ev (Remote l k)) :
    loc t.d k - k.pt ≺ₚ t.s.h := by
  revert h e
  rcases knot_cases k with ⟨_, _, e⟩|⟨_, e⟩ <;> evrw [e]
  · exact fun _ _ => Strict.of_eq (Ev.all rfl) t.s.ne
  · exact fun h => g.apart h

/-! ## Motion plans

Time slide (at pins, along the pin line). For a non-pin
we can play any motion.
-/

def slide [Cur] (l : Lens) : X 4 :=
  if l.index = 0 then vin (home l.track l.index) else vout (home l.track l.index)

@[simp] theorem slide_time [Cur] (l : Lens) : slide l 0 = 1 := by
  unfold slide; split <;> simp

end

theorem Lit.slide_bound (h : Lit l) : slide l ≲ₒ 1 := by
  have e : Ev (slide l = vin (home l.track l.index) ∨ slide l = vout (home l.track l.index)) := by
    evt []; unfold slide; split <;> simp
  rcases Ev.or_iff.mp e with g|g <;> evrw [g]
  · exact h.peg.bend.vin_bound
  · exact h.peg.bend.vout_bound

theorem slide_plan (h : Lit l) (j : Fin n) :
    Plan l (fun u => u j • slide l) where
  lit := h
  plays := play_axis j h.slide_bound.of_ordinary
  may := by
    evt [h.peg.cable.many] with g
    intro u
    constructor <;> intro e <;>
      simp only [Follow, Pi.smul_apply, slide_time, smul_eq_mul, mul_one]
    · rw [slide, ite_eq_left e]
    · rw [slide, ite_eq_right (by omega)]

omit [Material] in
theorem plan_free (h : Lit l) (free : Ev (Free l)) (hf : Play f) : Plan l f where
  lit := h
  plays := hf
  may := by
    evt [free]; unfold Free at free; intro; constructor <;> (intro; exfalso; omega)

end Shop

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
