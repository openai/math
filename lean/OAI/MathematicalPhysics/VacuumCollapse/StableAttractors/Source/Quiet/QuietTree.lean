module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Mute
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet.QuietOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Cancellation spine [V] F3

Taylor terms that are neither indicial nor silenced by alignment
are propagated to the child node, if present. The child there
kills them exactly: this uses the slot equation and gain-recursion
velocity, including root lift dynamics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl ER Filter Topology Kernel Wave

variable {c : Config} {r : Conductor c} {x : X 4} {t : ℝ} {f : Signal}
    {A : LinearEq IdS}

def setter (r : Conductor c) : Setters c :=
  fun n t => r.amp t • Source.column (r.metric t) (r.s t) n

def Heard (r : Conductor c) (t : ℝ) : Prop := ∀ᶠ s in 𝓝 t, r.Plays s

lemma represent (hf : ∀ᶠ y in 𝓝 x, Signal.Law c r.v f y) :
    Represents c r.v f x Node.word (setter r) (r.emit f) := by
  refine ⟨hf, Node.small, Eventually.of_forall fun y => ?_⟩
  rw [Conductor.emit, singular, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [note, setter, map_smul]; rfl

lemma setter_eq (r : Conductor c) (n : Node c) (t : ℝ) :
    setter r n t = r.amp t • (r.scene t).C (r.voices t) n := by
  rw [setter, column_eq]; rfl

namespace Heard
open scoped EO
variable (h : Heard r t)
include h

lemma plays : r.Plays t := Filter.Eventually.self_of_nhds h
lemma runs : r.Runs t := Conductor.runs_of_plays h
lemma ev : ∀ᶠ s in 𝓝 t, Heard r s := Filter.Eventually.eventually_nhds h
lemma good : Good c r.v := h.plays.usable.good

lemma enough : Mute.Enough (r.scene t) := by
  have hh := h.plays.usable
  have hok : Ok (c.arity+1) (r.scene t) := ⟨hh.good, hh.valid, hh.temporal, hh.reg, hh.data⟩
  exact hok.lower (by have := order_lt h.good; enat_omega)

lemma weighted (n : Node c) {p q : ℝ → Column} {dq : Column}
    (he : p =ᶠ[𝓝 t] fun s => r.amp s • q s) (hd : HasDerivAt q dq t) :
    beat r.v n.word p t = r.amp t • (dq + (r.scene t).right n (q t)) := by
  rw [beat, he.self_of_nhds, ((h.plays.amp.smul hd).congr_of_eventuallyEq he).deriv]
  have hw : (r.scene t).right n (q t) = shift r.v n.word (q t) + r.mu t • q t := by
    rw [← h.runs.mu]; rfl
  have hs : shift r.v n.word (r.amp t • q t) = r.amp t • shift r.v n.word (q t) := by
    funext i; simp [shift]
  rw [hs, hw]; module

lemma first (n : Node c) :
    beat r.v n.word (setter r n) t = r.amp t • table c (r.scene t) (r.voices t) n := by
  rw [h.weighted _ (Eventually.of_forall (setter_eq _ _))
    (h.runs.column_deriv h.plays.voices n), Conductor.target, sub_add_cancel]

lemma twice (n : Node c) :
    beat r.v n.word (beat r.v n.word (setter r n)) t =
      r.amp t • more (table c) (r.scene t) (r.voices t) n := by
  have hd := h.runs.dt (table_note.eval n).1 (h.enough.lower (by simp)) h.plays.voices
  unfold more
  rw [h.weighted n (p := beat r.v n.word (setter r n)) (h.ev.mono fun _ hs => hs.first n) hd]
  rfl

/-- Reading circular? No: the `table` on coefficients specifies the
velocity in the ODE; the ODE in turn implies that actual column
transports through `setter` are specified by the very same table. -/
lemma paid (o : Op) (n : Node c) :
    hit r.v (setter r) o n t =
      r.amp t • forOp (table c) o (r.scene t) (r.voices t) n := by
  cases o with
  | time2 => exact h.twice n
  | mixed _ | time => exact h.first n
  | _ => exact setter_eq ..

lemma match_piece (hm : r.Matches A t) (hr : CAt c.D (slice A t) focus)
    (i : Term c) :
    piece A r.v t i = taylorMatrix (r.scene t).aligned (r.scene t).v i := by
  have he : JEq focus c.D (slice A t) (r.scene t).aligned := by
    refine ⟨hr, Mute.regD h.enough, fun w hw => ?_⟩
    have e : slice r.aligned t = (r.scene t).aligned := funext h.runs.aligned
    unfold Conductor.Matches at hm; rw [e] at hm
    exact congrFun hm ⟨w, Nat.cast_le.mp hw⟩
  unfold piece taylorMatrix
  have hq := (he.prodMk (.refl (contDiffAt_const (c := r.v) |>.prodMk contDiffAt_id))).post
    (weight_reg _ i.1)
  exact congrArg _ (hq.jets i.vars (Nat.cast_le.mpr i.2.property))

end Heard

/-! Reindexing the cancellation sum. -/

abbrev Pairing (c : Config) := Node c × Edge c
abbrev fits (p : Pairing c) := p.2.word.cost + p.1.word.cost ≤ c.D
abbrev Inside (c : Config) := {p : Pairing c // fits p}
abbrev Outside (c : Config) := {p : Pairing c // ¬fits p}

def child (p : Inside c) : Node c :=
  ⟨p.val.2 :: p.val.1.val, (pathWord_cost_cons ..).trans_le p.property⟩

lemma sum_tree {E : Type} [AddCommMonoid E] (F : Node c → E) :
    ∑ n, F n = F (Source.root c) + ∑ p, F (child p) := by
  let grow o := Option.elim o (Source.root c) child
  have hb : Function.Bijective grow := by
    constructor
    · rintro (_|⟨⟨⟨n, _⟩, e⟩, h⟩) (_|⟨⟨⟨m, _⟩, i⟩, h'⟩) he <;> cases he
      all_goals rfl
    · rintro ⟨_|⟨e, l⟩, h⟩
      · exact ⟨none, rfl⟩
      rw [pathWord_cost_cons] at h
      exact ⟨some ⟨(⟨l, by omega⟩, e), h⟩, rfl⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb), Fintype.sum_option]
  rfl

open Mute

/-- Keep only terms passed to would-be children outside the tree. -/
lemma telescope {E : Type} [AddCommGroup E] (W : Term c → Node c → E)
    (hs : ∀ i, ¬i.keep → i ≠ head c → i ≠ tail c → ∀ n, W i n = 0)
    (hr : W (head c) (Source.root c) + W (tail c) (Source.root c) = 0)
    (hc : ∀ p : Inside c,
      W (head c) (child p) + W (tail c) (child p) = -W p.val.2.val p.val.1) :
    ∑ n, ∑ i, W i n = ∑ p : Outside c, W p.val.2.val p.val.1 := by
  have he (n) : ∑ i, W i n =
      (∑ e : Edge c, W e.val n) + (W (head c) n + W (tail c) n) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Term c => i.keep)]
    refine congrArg₂ _ (Finset.sum_subtype _ (by simp) (fun i => W i n)) ?_
    refine (Finset.sum_subset ?_ ?_).symm.trans (Finset.sum_pair distinct)
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_filter, Finset.mem_univ, true_and] using And.intro (drop_head (c := c)) drop_tail
    · intro i hi hnot
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hs i (Finset.mem_filter.mp hi).2 hnot.1 hnot.2 n
  rw [funext he, Finset.sum_add_distrib,
    sum_tree (fun n => W (head c) n + W (tail c) n), hr, funext hc, Finset.sum_neg_distrib,
    ← Fintype.sum_prod_type' (fun n (e : Edge c) => W e.val n),
    ← Fintype.sum_subtype_add_sum_subtype fits]
  abel

/-! The cancellation equation, using the recursive table. -/

lemma dropped_pair {r : Scene c} (h : Enough r) (w : Voices c) (n : Node c) (z : X 2) :
    col (push (table c) r w (head c) n) z + col (push (table c) r w (tail c) n) z =
      -col (parentTerm (table c) r w n) z := by
  unfold push
  rw [← act_col, ← act_col, head_matrix, tail_matrix h, act_diag, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, act_col]
  change r.d • col (table c r w n) z + -(r.d • col (mix r.R (r.C w n)) z) = _
  conv_lhs => rw [table_eq, step]
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub,
    smul_inv_smul₀ (d_ne h)]
  abel

lemma prim (hf : Signal.Law c r.v f x) (hv : Good c r.v) (p : Inside c) :
    f (.diff 0 :: (child p).word) x = f (ringOut p.val.2.val p.val.1) x := by
  rw [← hf.diff 0 (w := (child p).word) (strike_small hv (.space 0) (child p))]
  exact hf.prim (child p).small

/-- Uncancelled terms only. -/
def error (A : LinearEq IdS) (r : Conductor c) (f : Signal) (x : X 4) :=
  (∑ o, ∑ n, dry A r.v (setter r) f x o n) +
    (∑ p : Outside c, wet A r.v (setter r) f x p.val.2.val p.val.1)

theorem quiet_eq (h : Heard r (x 0))
    (hm : r.Matches A (x 0)) (hr : CAt c.D (slice A (x 0)) focus)
    (hp : ∀ n, CAt 2 (setter r n) (x 0)) (hf : ∀ᶠ y in 𝓝 x, Signal.Law c r.v f y) :
    op A (r.emit f) x = error A r f x := by
  let W := wet A r.v (setter r) f x
  let s := r.scene (x 0)
  let w := r.voices (x 0)
  have hw (i n) :
      W i n = r.amp (x 0) • col (push (table c) s w i n) (f (ringOut i n) x) := by
    unfold W wet
    rw [h.match_piece hm hr, h.paid, map_smul, LinearMap.smul_apply, map_smul, act_col]
    rfl
  have he (n) : W (head c) n + W (tail c) n =
      -(r.amp (x 0) • col (parentTerm (table c) s w n) (f (.diff 0 :: n.word) x)) := by
    rw [hw, hw, ← smul_add, ← smul_neg]
    exact congrArg _ (dropped_pair h.enough w n _)
  -- All terms represented on the tree cancel. The child's head/tail
  -- pair cancels what the parent passed down, since the signal's
  -- vertical derivative in the child recovers the intended word.
  rw [expansion (represent hf) hp h.good]
  refine congrArg (_ + ·) (telescope W ?_ ?_ ?_)
  · intro i hi h1 h2 n
    unfold W wet; rw [h.match_piece hm hr, drop h.enough i hi h1 h2, map_zero]; rfl
  · rw [he, show parentTerm (table c) s w (Source.root c) = 0 from rfl]
    simp
  · intro p
    rw [he, prim hf.self_of_nhds h.good, hw]
    rfl

section
open scoped Est
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma quiet_germ {p : P}
    {A : P → LinearEq IdS} {r : P → Conductor c} {f : P → Signal}
    (he : ∀ᶠ q in 𝓝 (p, x 0), (r q.1).Plays q.2 ∧ (r q.1).Matches (A q.1) q.2)
    (hf : ∀ᶠ q in 𝓝 (p, x), Signal.Law c (r q.1).v (f q.1) q.2)
    (hr : CAt c.D (Function.uncurry A) (p, X.cons (x 0) focus))
    (hp : ∀ n, CAt 2 (fun q => setter (r q.1) n q.2) (p, x 0)) :
    (fun q => op (A q.1) ((r q.1).emit (f q.1)) q.2) =ᶠ[𝓝 (p, x)]
      fun q => error (A q.1) (r q.1) (f q.1) q.2 := by
  have ht : Tendsto (fun q => (q.1, q.2 0)) (𝓝 (p, x)) (𝓝 (p, x 0)) :=
    continuousAt_fst.prodMk_nhds ((continuous_apply _).continuousAt.comp continuousAt_snd)
  have hs (p : P) (t : ℝ) :
      CAt ⊤ (fun q => (q.1, X.cons q.2 focus)) (p, t) := by est
  filter_upwards [ht.eventually he.eventually_nhds, hf.eventually_nhds,
    ht.eventually ((hs p (x 0)).continuousAt.eventually (hr.ev (by simp))),
    ht.eventually (eventually_all.mpr fun n => (hp n).ev (by simp))]
    with q hqe hqf hqr hqp
  have heart := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hqe
  have hr0 : CAt c.D (fun y => (q.1, X.cons (q.2 0) y)) focus := by est
  exact quiet_eq (heart.mono fun _ h => h.1) hqe.self_of_nhds.2
    (hr0.thenPost hqr)
    (fun n => (hqp n).right)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hqf)
end

/-! Gains on the uncancelled terms. -/

section
open scoped Price
open Wedge
variable {v : Rates} (hv : Good c v)
include hv

lemma gain_length (w : Word) : |w.gain v| ≤ w.length := by
  unfold Word.gain
  induction w with
  | nil => simp
  | cons i w ih =>
    have hw (j) : |wt v j| ≤ 1 := by
      cases j using Fin.cases
      · simp [wt]
      · rename_i j
        simpa [wt] using! (show |v.α j| ≤ 1 by price only [hv.α_range j])
    have hi : |i.gain v| ≤ 1 := by cases i <;> simp [Letter.gain, hw]
    rw [List.map_cons, List.sum_cons, List.length_cons]
    price only [hi, ih]

lemma dry_gain (o : Op) (n : Node c) :
    c.α * c.D / 20 ≤ (strike o n).gain v + (c.α / 4) * (c.D + 1 : ℝ) := by
  let w : Word := o.dx.map Letter.diff
  have hw : w.length ≤ 2 := by simpa only [w, List.length_map] using o.dx_length
  have e : (strike o n).gain v = w.gain v + n.word.gain v := by simp [Word.gain, strike, w]
  price only [gain_length hv w, n.gain_nonneg hv, hv.deep_α, c.α_pos, hw, e]

lemma wet_gain (p : Outside c) :
    c.α * c.D / 20 ≤ (ringOut p.val.2.val p.val.1).gain v := by
  rcases p with ⟨⟨n, e⟩, hp⟩
  change _ ≤ (ringOut e.val n).gain v
  have he : e.word.gain v + n.word.gain v = 1 + (ringOut e.val n).gain v := by
    simp [Word.gain, Edge.word, ringOut, Letter.gain, add_assoc]
  price only [(max_le_iff.mp (e.gain hv)).1, n.gain hv, hv.deep_α,
    (lt_of_not_ge hp : c.D < e.word.cost + n.word.cost), c.α_pos, he]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet
