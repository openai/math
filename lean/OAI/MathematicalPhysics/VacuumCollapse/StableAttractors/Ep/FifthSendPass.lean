module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendWind
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Quartet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Check
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- end internal

/-!
# Building the printing senders

Each fibre has a bank of tokens feeding a final gate; the second
row, if any, also receives an external drive. All these blocks can
be installed in parallel.

For the final gate the two rows share a screen. Using slightly
perturbed quartets with *exactly* shared output label allows angular
clearance and keeps the chosen output normal and a margin at all
other ports; this works even though the screen is itself tilted on
a tiny angular scale (`slopeBias`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open Fifth Fifth.Send
open scoped Accelerate
namespace Wire
open scoped Price VDom

variable [Epoch]

lemma layout : Ev (senderLayout = senderBuild) := Ev.all rfl

lemma bias_pos [Cur] : 0 < slopeBias := inv_pos.mpr tiltScale.pos

lemma bias_small : Ev (slopeBias ≤ 0.01) := by
  evt [tiltScale.large 100] with h
  unfold slopeBias
  rw [inv_le_comm₀ tiltScale.pos (by norm_num)]
  exact le_trans (by norm_num) h

lemma mag_bias : K.Mag 0 slopeBias := by
  unfold slopeBias
  have b : K.Bd 0 tiltScale.val := fast_bd _
  vdom [b, tiltScale.large 1]

lemma gap_bias {x : ℋ ℝ} (h : Ev (slopeBias ≤ x)) : K.Lo 0 x := by
  vdom [mag_bias, h, Ev.all bias_pos]

lemma bd_screen : K.Bd 0 finalScreen := by
  apply Scale.Bd.pi
  intro i
  fin_cases i
  · change K.Bd 0 (1 + slopeBias)
    vdom [mag_bias]
  · exact K.const_bd (1 : ℝ)
  · exact K.const_bd (0 : ℝ)
  · exact K.const_bd (-1 : ℝ)

/-! ## Token validity -/

lemma relay_bias [Cur] (n : ℕ) (j : Far.RayId 3) :
    slopeBias ≤ (senderRelay n).τ ⬝ᵥ ((senderRelay n).P.atLeg j).ray := by
  have v (j : Far.RayId 3) : slopeBias ≤ finalScreen ⬝ᵥ (quartet.atLeg j).ray := by
    cases j with
    | none => exact (tilt_dot_out slopeBias).ge
    | some j =>
      exact le_trans (le_add_of_nonneg_right (by norm_num)) (tilt_dot_leaf j slopeBias)
  simp only [senderRelay]
  split
  · rw [Collision.atLeg_reverse]
    exact v _
  · exact v _

lemma relay_valid (n : ℋ ℕ) : Relay.Valid (senderRelay n) where
  fixed := by
    by_cases h : Ev (n % 2 = 0)
    · exact ⟨_, quartet_generic.reverse, h.mono (fun e => ite_eq_left e)⟩
    · exact ⟨_, quartet_generic, (Ev.not_iff.mpr h).mono (fun e => ite_eq_right e)⟩
  τ := bd_screen
  positive j := .all (bias_pos.trans_le (relay_bias n j))
  gap j := gap_bias (.all (relay_bias n j))
  tx := by
    refine ⟨.all ?_, K.const_bd (Mat.one 3), K.const_bd (Mat.one 3).inv, .zero⟩
    simp [senderRelay, Tx.Ok, Mat.IsRot]
  center := .all rfl
  amp := ⟨1, .all rfl⟩

lemma input_floor [Ladder] (l : Bool) : (Zone.send l).floor ≤ inputPrice l := by
  cases l <;> simp only [Zone.floor, inputPrice] <;> price only

lemma input_upper [Ladder] (l : Bool) : inputPrice l ≤ s := by
  cases l <;> simp only [inputPrice] <;> price only

lemma token_valid [Ladder] (i : ℋ Fibre) (j : ℋ Addr) :
    Token.Valid (senderToken i j) where
  zone := .all (by simp [senderToken, finalSocket, Zone.Supply])
  weak := .all rfl
  uncut := .all rfl
  floor := .all (input_floor i.sender)
  upper := .all (input_upper i.sender)
  cfg n := relay_valid n
  amp _ := .all one_ne_zero

/-! ## Final gates: discipline -/

section
variable [Cur] (i : Fibre)

lemma weak (a : Addr) : ((finalGate i).consumes a).strong = false := by
  simp only [finalGate]; split <;> rfl

lemma prints_iff (a : Addr) (l : Bool) :
    (finalGate i).Prints a l ↔ a = [] ∧ i.sender = l := by
  simp [Gate.Prints, finalGate, i.outs]

lemma printing_iff (a : Addr) : (finalGate i).Printing a ↔ a = [] := by
  simp [Gate.Printing, prints_iff]

lemma links : (finalGate i).links = ∅ := by
  ext
  simp [Gate.links, finalGate]

lemma discipline [Ladder] : (finalGate i).Discipline where
  input a h := by
    simp only [finalGate]
    split
    · rename_i e
      subst a
      have d := i.drive_mem.mp h
      have e : i.sender = true := by
        cases i with
        | early _ => cases d
        | late _ _ => rfl
      rw [e]
      refine ⟨.inr rfl, by simp, by simp [driveSock], fun _ => ?_⟩
      change 200*q*s ≤ wBus
      price only
    · exact ⟨rfl, by simp, fun _ => rfl, fun _ => input_floor _⟩
  output := by simp [links]
  detect := by simp [finalGate]
  detector_weak _ a _ := weak i a
  prints a l h := congrArg Zone.send ((prints_iff i a l).mp h).2
  print_unique := by simp [printing_iff]
  printer_weak _ _ a _ := weak i a
  pump := by simp [weak]
  row_weak _ _ _ := ⟨(0 : Fin 3), weak _ _⟩
  delay := by simp [links]
  price := by simp [links]

end

/-! ## Final gates: placement and screen

Bounded arity and number of ports by inspection: only vary in the
`doubled` flag. -/

omit [Epoch] in
lemma size (i : ℋ Fibre) (f : Far.StarGate 3 → ℕ) : Fifth.Small (f i.starGate) := by
  by_cases h : Ev (i.doubled = true)
  · exact (Small.const (f (.shared {[], [0]} none))).congr
      (h.mono (fun e => by simp [Fibre.starGate, e]))
  · exact (Small.const (f (.shared {[]} none))).congr
      ((Ev.not_iff.mpr h).mono (fun e => by simp [Fibre.starGate, e]))

lemma clear (i : ℋ Fibre) :
    Far.Clear K i.starGate.recipe i.starGate.ins i.starGate.outs (finalGate i).label :=
  Far.StarGate.clear_copies (s := i.starGate) quartet_generic [] (.all bias_pos)
    mag_bias.lo (size i (fun s => s.keys.card))
    (.all (by simp [Fibre.starGate, Far.StarGate.shared]))

section
variable [Cur] (i : Fibre)

lemma quartet_eq : i.starGate.collision (finalGate i).label [] = quartet :=
  Far.StarGate.copies_anchor _ _ _ _ i.nil_mem

lemma signal (j : Fin 3) :
    (finalGate i).label (i.starGate.leaf [] j) = quartet.leaf j :=
  congrArg (fun c => c.leaf j) (quartet_eq i)

lemma out : (finalGate i).label [] = quartet.out := by
  have h : (finalGate i).label (i.starGate.out []) = quartet.out :=
    congrArg Collision.out (quartet_eq i)
  rwa [i.out] at h

lemma leaf_margin (hs : slopeBias ≤ 0.01) (L : Label) (j : Fin 3)
    (h : dist L (quartet.leaf j) ≤ slopeBias) :
    slopeBias ≤ finalScreen ⬝ᵥ L.ray ∧
      L.freq ∈ Set.Icc (1/2) 2 ∧
      1/10 ≤ len (L.dir - quartet.out.dir) := by
  rw [dist_eq_norm, Label.norm_eq, max_le_iff, max_le_iff] at h
  have hf : L.freq ∈ Set.Icc (1/2) 2 := by
    have a := h.2.1
    rw [Label.freq_sub, show (quartet.leaf j).freq = 1 by fin_cases j <;> rfl,
      Real.norm_eq_abs, abs_le] at a
    constructor <;> linarith only [a.1, a.2, hs]
  have hd (k : Fin 3) : |L.dir k - (quartet.leaf j).dir k| ≤ 0.01 :=
    (norm_le_pi_norm (L.dir - (quartet.leaf j).dir) k).trans (h.1.trans hs)
  have a : 0 - 0.01 ≤ L.dir 0 := by
    have a := (abs_le.mp (hd 0)).1
    rw [show (quartet.leaf j).dir 0 = 0 by fin_cases j <;> rfl] at a
    linarith only [a]
  have b : L.dir 2 ≤ 0.76 := by
    linarith only [(abs_le.mp (hd 2)).2, quartet_z j]
  refine ⟨?_, hf, ?_⟩
  · have e : finalScreen ⬝ᵥ L.ray =
        L.freq * (1 + slopeBias + L.dir 0 - L.dir 2) := by
      rw [dotProduct, Fin.sum_univ_four]
      change (1+slopeBias)*L.freq + 1*(L.freq * L.dir 0) + 0*(L.freq * L.dir 1) +
        (-1)*(L.freq * L.dir 2) = _
      ring
    rw [e]
    suffices (1 : ℝ)/2 * 0.2 ≤ L.freq * (1 + slopeBias + L.dir 0 - L.dir 2) by
      exact (hs.trans (by norm_num)).trans this
    exact mul_le_mul hf.1 (by linarith only [a, b, bias_pos]) (by norm_num)
      (le_trans (by norm_num) hf.1)
  · refine le_trans ?_ (abs_apply_le_len _ 2)
    change _ ≤ |L.dir 2 - 1|
    linarith only [b, neg_le_abs (L.dir 2 - 1)]

lemma margin (hs : slopeBias ≤ 0.01) {a : Addr} (ha : a ∈ (finalGate i).ports) :
    slopeBias ≤ finalScreen ⬝ᵥ ((finalGate i).label a).ray ∧
      ((finalGate i).label a).freq ∈ Set.Icc (1/2) 2 ∧
      (a ≠ [] → 1/10 ≤ len (((finalGate i).label a).dir - quartet.out.dir)) := by
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨k, hk, j, rfl⟩ := i.mem_ins.mp h
    have d : dist (i.starGate.collision (finalGate i).label k) quartet ≤ slopeBias :=
      Far.StarGate.dist_copies _ _ _ bias_pos.le k hk
    obtain ⟨v, f, g⟩ := leaf_margin hs ((finalGate i).label (i.starGate.leaf k j)) j
      (Collision.dist_le_iff.mp d (some j))
    exact ⟨v, f, fun _ => g⟩
  · change a ∈ i.starGate.outs at h
    rw [i.outs, Finset.mem_singleton] at h
    subst a
    rw [out]
    exact ⟨(tilt_dot_out slopeBias).ge, show (1 : ℝ) ∈ Set.Icc (1/2) 2 from
      ⟨by norm_num, by norm_num⟩, fun h => (h rfl).elim⟩

lemma room (hs : slopeBias ≤ 0.01) : (finalGate i).Room 10 quartet.out.dir := by
  refine ⟨quartet_ok.out.len_dir, ?_, ?_⟩
  · intro a ha
    rw [(printing_iff i a).mp ha, out]
  · intro a ha
    obtain ⟨_, ⟨lo, hi⟩, h⟩ := margin i hs ha
    exact ⟨le_trans (by norm_num) lo, hi.trans (by norm_num),
      fun hn => le_trans (by norm_num) (h (mt (printing_iff i a).mpr hn))⟩

end

lemma screen (i : ℋ Fibre) {k : ℋ Addr} (hk : Ev (k ∈ (finalGate i).recipe.keys)) :
    SingleScreen 0 (finalGate i) k finalScreen where
  bd := bd_screen
  lo ha := gap_bias (by
    evt [bias_small, ha] with hs ha
    exact (margin i hs ha).1)
  pos ha := by
    evt [bias_small, ha] with hs ha
    exact bias_pos.trans_le (margin i hs ha).1
  mismatch := ⟨0, 0, .zero, by
    evt [hk, (clear i).collisions_ok] with hk h
    exact i.starGate.mismatch_chirps _ (fun _ => .screen finalScreen (K.val^χ)) hk h⟩

lemma valid [Ladder] (i : ℋ Fibre) : GateValid (finalGate i) where
  discipline := .all (discipline i)
  clear := clear i
  room := ⟨10, by norm_num, bias_small.mono (fun hs => ⟨_, room i hs⟩)⟩
  ports := size i (fun s => (s.ins ∪ s.outs).card)
  keys := size i (fun s => s.keys.card)
  chirp a _ := by
    have h : K.Bd χ ((finalGate i).chirp a) := Far.StarGate.chirps_bd i.starGate
      (finalGate i).label (fun _ => .screen finalScreen (K.val^χ))
      (fun k hk => (clear i).collision (leaf := i.starGate.leaf k)
        (out := i.starGate.out k) hk (.all rfl))
      (fun _ _ => Logic.screen_bd bd_screen .zero) a
    obtain ⟨h₁, h₂, h₃⟩ := (Chirp.bd_iff _ _).mp h
    exact ⟨h₁, h₂, h₃⟩
  slow he := by
    obtain ⟨_, h⟩ := he.exists
    cases h
  tx _ h := by
    simp only [links, Finset.notMem_empty] at h
    exact (h.exists.choose_spec).elim

/-! ## Wiring -/

def joins (i : Fibre) : Multiset Socket :=
  ∑ a ∈ i.slots, {finalSocket i a}

def extra (i : Fibre) : Multiset Socket :=
  if i.doubled then {driveSock i.spout} else 0

lemma take [Cur] (i : Fibre) : (finalGate i).take = joins i + extra i := by
  have e : extra i = ∑ a ∈ i.starGate.ins,
      if a = driveLeaf then ({driveSock i.spout} : Multiset Socket) else 0 := by
    rw [Finset.sum_ite_eq' _ _ (fun _ => ({driveSock i.spout} : Multiset Socket))]
    simp only [extra, i.drive_mem]
  unfold joins Gate.take
  rw [e, ← Logic.sum_singletons, Fibre.slots, ← Finset.filter_ne', Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [finalGate]
  split <;> simp [*]

lemma fresh (i : Fibre) : FreshWires i.root (joins i) := by
  rw [joins, Logic.sum_singletons]
  exact FreshWires.mapped _ _ (fun _ _ => ⟨rfl, rfl⟩)

lemma extra_sum [Cur] : ∑ i ∈ fibres, extra i = driveList := by
  unfold extra driveList
  rw [← Finset.sum_filter, ← Logic.sum_singletons]
  -- The active doubled fibres are exactly (late j true) for active drives j.
  have back (i : Fibre) (h : i ∈ fibres.filter (fun i => i.doubled)) :
      i.spout ∈ drives ∧ Fibre.late i.spout true = i := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp h
    rcases i with _ | ⟨j, _ | _⟩
    · cases hd
    · cases hd
    · exact ⟨late_mem_fibres.mp hm, rfl⟩
  exact Finset.sum_bij' (fun i _ => i.spout) (fun j _ => Fibre.late j true)
    (fun i hi => (back i hi).1)
    (fun _ hj => Finset.mem_filter.mpr ⟨late_mem_fibres.mpr hj, rfl⟩)
    (fun i hi => (back i hi).2) (fun _ _ => rfl) (fun _ _ => rfl)

variable [Ladder] (hp : ∀ t : ℋ Token, Token.Valid t → Token.Pass t)
include hp

lemma block (i : ℋ Fibre) :
    Build (.send true) i.root (extra i) 0 packageDepth (fibreBlock i) := by
  have b : Build (.send true) (i.root.child false) (∑ _ ∈ i.slots, 0) (joins i)
      Token.depth (∑ j ∈ i.slots, (senderToken i j).layout) :=
    Build.par (inputs := fun _ => 0) (outputs := fun j => {finalSocket i j})
      (size i (fun s => (s.ins.erase driveLeaf).card))
      (fun j _ => (hp _ (token_valid i j)).build.scope_mono (.all ⟨true, rfl⟩))
  simp only [Finset.sum_const_zero] at b
  have g : Build (.send true) (i.root.child true) (joins i + extra i) 0 1 {finalGate i} :=
    (Build.singleton (valid i) (.all ⟨true, rfl⟩) (.all (Addr.self_mem_tree _))).ports_congr
      (.all (take i)) (.all (by simp [Gate.give, links]))
  have h := b.seq_all g (.all (by intro; price only)) (.all (fresh i))
  simp only [zero_add] at h
  exact h.mono (.all (by intro; price only))

lemma build : SenderPass senderLayout := by
  have b : Build (.send true) senderRoot (∑ i ∈ fibres, extra i) (∑ _ ∈ fibres, 0)
      packageDepth (∑ i ∈ fibres, fibreBlock i) :=
    Build.par (outputs := fun _ => 0) fibres_bd (fun i _ => block hp i)
  simp only [extra_sum, Finset.sum_const_zero] at b
  exact b

end Wire

-- end internal

/-- The printing hardware passes the static checks. -/
public theorem sender_pass : Usually (SenderPass senderLayout) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    exact Wire.build (demand% Token.pass)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
