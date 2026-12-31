module

import OAI.NumberTheory.Langlands.Concave.MoreauMap
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
import OAI.NumberTheory.Langlands.RepEmbed
import OAI.NumberTheory.Langlands.EN.SplitDiagonal
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Flip proof

Rather than average over a group, we use a sequence of isometries
whose asymptotic fixed points exactly detect the split locus.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.FlipProof

open Langlands

open Langlands.Lab Langlands.EN _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K} {k n : ℕ}

section Gates

theorem early (h : n ≤ k) :
    repFlipGate k A n = .refl _ := by
  erw [repFlipGate, atStages, dite_eq_right (by omega)]

theorem first :
    repFlipGate k A (k+1) = Gate.swap (rep k A) (rep k A) :=
  atStages_self ..

theorem next (h : k < n) :
    repFlipGate k A (n+1) = (repFlipGate k A n).prod (repFlipGate k A n) :=
  atStages_succ _ _ _ h

local notation "R" => @rep K

def reads (k : ℕ) (i j : (R n).Coord) : Prop :=
  ∀ ⦃A⦄ x, (R n).read i (repFlipGate k A n x) = (R n).read j x

theorem reads.left {i j} (h : reads k i j) (x) :
    (R n).read i (repFlipLeftGate k A B n x) = (((R n).read j x).1, ((R n).read i x).2) := by
  simp [repFlipLeftGate, KitFun.read_mul, h _, KitFun.read_mul_fst, KitFun.read_mul_snd]

theorem reads.next {i j : (R n).Coord} (h : reads k i j) (hn : k < n) (b : Bool) :
    reads (n := n+1) k (i, b) (j, b) := by
  intro A x
  rw [FlipProof.next hn]
  cases b
  · exact h x.1
  · exact h x.2

theorem pair (k) (i : (R n).Coord) : ∃ j, reads k i j ∧ reads k j i := by
  rcases le_or_gt n k with hn | hn
  · have h : reads k i i := by intro A x; rw [early hn]; rfl
    exact ⟨i, h, h⟩
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨i, b⟩ := i
    refine ⟨(i, Bool.not b), ?_, ?_⟩ <;> intro A x <;> rw [first] <;> cases b <;> rfl
  | succ n hn ih =>
    obtain ⟨i, b⟩ := i
    obtain ⟨j, h, g⟩ := ih i
    exact ⟨_, h.next hn b, g.next hn b⟩

theorem leftNext (hn : k < n) :
    repFlipLeftGate k A B (n+1) =
      (repFlipLeftGate k A B n).prod (repFlipLeftGate k A B n) := by
  refine Gate.ext fun x => (R (n+1)).read_ext ?_
  rintro ⟨i, b⟩
  obtain ⟨j, h, -⟩ := pair k i
  rw [(h.next hn b).left]
  cases b
  · exact (h.left x.1).symm
  · exact (h.left x.2).symm

end Gates

theorem nextPush (k) (x : State G (rep n A)) :
    push (repFlipGate k A (n+1)) (repNext x) = repNext (push (repFlipGate k A n) x) := by
  rcases lt_trichotomy n k with h|rfl|h
  · rw [early h, early h.le, push_refl, push_refl]
  · rw [first, early le_rfl, push_refl]
    exact push_swap x x
  · rw [next h]
    exact push_prod ..

theorem leftNextPush (h : k < n) (x : State G (rep n (prod A B))) :
    push (repFlipLeftGate k A B (n+1)) (repNext x) =
      repNext (push (repFlipLeftGate k A B n) x) := by
  rw [leftNext h]
  exact push_prod ..

variable [ReplicaAPI] {d : PosReal}

local notation "S" => State (replica d G)

theorem repTo_flip (k) {u : RepSeq G A} {x : S A} (hx : RepTo u x) :
    RepTo (fun n => push (repFlipGate k A n) (u n)) (repFlip k x) :=
  repTo_map (fun n => push (repFlipGate k A n)) (fun _ => isometry_push _) 0
    (fun _ _ => nextPush k) hx

theorem repTo_flipLeft (k) {u : RepSeq G (prod A B)} {x : S (prod A B)} (hx : RepTo u x) :
    RepTo (fun n => push (repFlipLeftGate k A B n) (u n)) (repFlipLeft k x) :=
  repTo_map (fun n => push (repFlipLeftGate k A B n)) (fun _ => isometry_push _) (k+1)
    (fun _ h => leftNextPush h) hx

theorem repFlip_embed (x : State G (rep n A)) :
    repFlip k (repEmbed d x) = repEmbed d (push (repFlipGate k A n) x) := by
  refine tendsto_nhds_unique (repTo_flip k (repTo_further d x)).tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  induction m, hm using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m hm ih => rw [repFurther_succ _ hm, nextPush, repEmbed_next, ← ih]

theorem repFlipLeft_embed (h : k < n) (x : State G (rep n (prod A B))) :
    repFlipLeft k (repEmbed d x) = repEmbed d (push (repFlipLeftGate k A B n) x) := by
  refine tendsto_nhds_unique (repTo_flipLeft k (repTo_further d x)).tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  induction m, hm using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m hm ih =>
    rw [repFurther_succ _ hm, leftNextPush (h.trans_le hm), repEmbed_next, ← ih]

omit [ReplicaAPI] in
theorem congr {u v : RepSeq G A} {x y : S A} (hx : RepTo u x) (hy : RepTo v y)
    (e : ∀ n, u n = v n) : x = y := by
  rw [← hx.limit, ← hy.limit, funext e]

theorem dist_repFlipLeft (k) (x y : S (prod A B)) :
    dist (repFlipLeft k x) (repFlipLeft k y) = dist x y := by
  apply tendsto_nhds_unique
    ((repTo_flipLeft k (repTo_realizer x)).dist (repTo_flipLeft k (repTo_realizer y)))
  simp only [dist_push]
  exact (repTo_realizer x).dist (repTo_realizer y)

theorem repFlipLeft_invol (k) (x : S (prod A B)) :
    repFlipLeft k (repFlipLeft k x) = x := by
  refine congr (repTo_flipLeft k (repTo_flipLeft k (repTo_realizer x))) (repTo_realizer x) fun n => ?_
  rw [← push_trans]
  refine Eq.trans ?_ (push_refl _)
  congr 1
  refine Gate.ext fun x => (rep n).read_ext fun i => ?_
  obtain ⟨j, f, g⟩ := pair k i
  rw [Gate.trans_apply, f.left, g.left, f.left]
  rfl

theorem repFlipLeft_push (k) (g : Gate A C) (h : Gate B D) (x : S (prod A B)) :
    repFlipLeft k (push (g.prod h) x) = push (g.prod h) (repFlipLeft k x) := by
  refine congr (repTo_flipLeft k ((repTo_realizer x).push _))
    ((repTo_flipLeft k (repTo_realizer x)).push _) fun n => ?_
  rw [← push_trans, ← push_trans]
  congr 1
  refine Gate.ext fun x => (rep n).read_ext fun i => ?_
  obtain ⟨j, f, -⟩ := pair k i
  simp [f.left, KitFun.read_gate]

theorem repFlipLeft_tens (k) (x : S A) (y : S B) :
    repFlipLeft k (x ⊗ₑ y) = repFlip k x ⊗ₑ y := by
  refine congr (repTo_flipLeft k ((repTo_realizer x).tens (repTo_realizer y)))
    ((repTo_flip k (repTo_realizer x)).tens (repTo_realizer y)) fun n => ?_
  simp [repFlipLeftGate, push_trans, repTens, push_prod]

theorem tendsto_repFlip (x : S A) :
    Tendsto (fun k => repFlip k x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, y, hy⟩ := approx_repEmbed x (half_pos hε)
  filter_upwards [eventually_ge_atTop n] with k hk
  have h : dist (repFlip k x) (repFlip k (repEmbed d y)) = dist x (repEmbed d y) := by
    apply tendsto_nhds_unique ((repTo_flip k (repTo_realizer x)).dist (repTo_flip k (repTo_further d y)))
    simp only [dist_push]
    exact (repTo_realizer x).dist (repTo_further d y)
  rw [repFlip_embed, early hk, push_refl] at h
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (h.trans_lt hy) hy).trans_eq (add_halves _))

theorem tends_of_split {x : S (prod A B)} (h : IsSplit x) :
    Tendsto (fun k => repFlipLeft k x) atTop (𝓝 x) := by
  obtain ⟨a, b, rfl⟩ := h
  simp only [repFlipLeft_tens]
  exact (tendsto_repFlip a).tens tendsto_const_nhds

set_option backward.isDefEq.respectTransparency.types false in
omit [ReplicaAPI] in
theorem twist :
    let f := (rep k).mul A B
    -- cast via explicit target annotations
    (@Gate.trans K _ (rep (k+1) (A.prod B)) _ (f.prod f) (repFlipLeftGate k A B (k+1))) =
      (@Gate.trans K _ _ (rep (k+1) (A.prod B)) (swapFirst _ _) (f.prod f)) := by
  intro f
  refine Gate.ext fun x => (rep (k+1)).read_ext ?_
  rintro ⟨i, b⟩
  have h : reads (n := k+1) k (i,b) (i,!b) := by intro A x; rw [first]; cases b <;> rfl
  rw [Gate.trans_apply, Gate.trans_apply, h.left]
  cases b
  · change (((rep k).read i (f x.2)).1, ((rep k).read i (f x.1)).2) =
      (rep k).read i (f (x.2.1, x.1.2))
    simp [f, KitFun.read_mul]
  · change (((rep k).read i (f x.1)).1, ((rep k).read i (f x.2)).2) =
      (rep k).read i (f (x.1.1, x.2.2))
    simp [f, KitFun.read_mul]

theorem gap (h : Swap G) (x : State G (rep k (prod A B))) :
    dist (repEmbed d x) (splitProj (repEmbed d x)) ≤
      Real.sqrt 2 * dist (repEmbed d x) (repFlipLeft k (repEmbed d x)) := by
  let f := (rep k).mul A B
  obtain ⟨y, rfl⟩ := push_surjective f x
  obtain ⟨a, b, hab⟩ := h y
  refine (splitProj_min _ (repEmbed d a) (repEmbed d b)).trans ?_
  rw [← repEmbed_tens, dist_repEmbed, repTens, dist_push]
  refine (mul_le_mul_of_nonneg_left hab (repScale_pos ..).le).trans (le_of_eq ?_)
  rw [← repEmbed_next, repFlipLeft_embed (Nat.lt_succ_self k), dist_repEmbed, repScale_succ]
  let g : Gate _ (rep (k+1) (A.prod B)) := f.prod f
  have e : repNext (push f y) = push g (y ⊗ₑ y) := (push_prod ..).symm
  have t : g.trans (repFlipLeftGate k A B (k+1)) = (swapFirst _ _).trans g := twist
  rw [e, ← push_trans, t, push_trans, dist_push]
  field_simp

theorem split_of_tends (h : Swap G) {x : S (prod A B)}
    (hx : Tendsto (fun k => repFlipLeft k x) atTop (𝓝 x)) : IsSplit x := by
  obtain ⟨u, hu⟩ := exists_tendsto_repEmbed x
  have hz : Tendsto (fun k => repFlipLeft k (repEmbed d (u k))) atTop (𝓝 x) := by
    apply hx.congr_dist
    simpa only [dist_repFlipLeft, dist_self] using (tendsto_const_nhds (x := x)).dist hu

  have hg := le_of_tendsto_of_tendsto' (hu.dist hu.splitProj)
    ((hu.dist hz).const_mul (Real.sqrt 2)) (fun k => gap h (u k))
  rw [dist_self, mul_zero] at hg
  rw [dist_eq_zero.mp (hg.antisymm dist_nonneg)]
  exact isSplit_splitProj _

theorem improved (h : Swap G) (f : Concave (S (prod A B)))
    (hf : ∀ x ∈ f.dom, ∀ a < f x, ∀ᶠ k in atTop, repFlipLeft k x ∈ f.dom ∧ a ≤ f (repFlipLeft k x))
    (z) (hz : z ∈ f.dom) : splitProj z ∈ f.dom ∧ f z ≤ f (splitProj z) := by
  refine f.le_of_proj_invariant (isGeoProj_splitProj z) (fun t ht => split_of_tends h ?_) hz
  let x := splitProj z
  let y := f.prox t x
  have hd := ((tends_of_split (isSplit_splitProj z)).dist (tendsto_const_nhds (x := y))).pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha : f y - ε^2 / 2 / (2*t) < f y := sub_lt_self _ (by positivity)
  have hb : dist x y ^ 2 < dist x y ^ 2 + ε^2 / 2 := lt_add_of_pos_right _ (by positivity)
  filter_upwards [hf y (f.prox_mem ht x) _ ha, hd.eventually (gt_mem_nhds hb)] with k hk hk'
  have hk' : dist (repFlipLeft k x) y ^ 2 < _ := hk'
  rw [← dist_repFlipLeft k (repFlipLeft k x), repFlipLeft_invol] at hk'
  have hg := f.gap' ht x hk.1
  have hs := (le_div_iff₀ (by positivity : 0 < 2*t)).mp (sub_le_comm.mp hk.2)
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by unfold y x at *; linarith)

theorem cross (k) (x : S (prod A B)) (y : S (prod C D)) :
    repFlipLeft k (push (.shuffle A B C D) (x ⊗ₑ y)) =
      push (.shuffle A B C D) (repFlipLeft k x ⊗ₑ repFlipLeft k y) := by
  refine congr (repTo_flipLeft k (((repTo_realizer x).tens (repTo_realizer y)).push _))
    (((repTo_flipLeft k (repTo_realizer x)).tens (repTo_flipLeft k (repTo_realizer y))).push _)
    fun n => ?_
  unfold repTens
  rw [← push_prod]
  simp only [← push_trans]
  congr 1
  refine Gate.ext fun x => (rep n).read_ext fun i => ?_
  obtain ⟨j, f, -⟩ := pair k i
  simp [f.left, KitFun.read_gate, KitFun.read_mul]

theorem flippedSplit (k) (x : S (prod (prod A B) (prod C D))) :
    let s := Gate.shuffle A B C D
    let p := split (push s x)
    split (push s (repFlipLeft k x)) = (repFlipLeft k p.1, repFlipLeft k p.2) := by
  intro s p
  have e (x : S _) a b : dist (push s (repFlipLeft k x)) (repFlipLeft k a ⊗ₑ repFlipLeft k b) =
      dist (push s x) (a ⊗ₑ b) := by
    rw [← dist_push s.symm, ← dist_push s.symm (push s x), push_symm_push, push_symm_push]
    unfold s
    rw [Gate.shuffle_symm, ← cross, dist_repFlipLeft]
  refine split_eq_of_min _ _ _ fun c d => ?_
  rw [e, ← repFlipLeft_invol k c, ← repFlipLeft_invol k d, e]
  exact splitProj_min ..

theorem replica_split (h : Swap G) : Split (replica d G) := by
  constructor
  intro A B C D x y
  have h' := ((tends_of_split (isSplit_tens x y)).pushState (.shuffle A B C D)).splitState
  simp only [flippedSplit] at h'
  exact split_shuffle_of_split _ _
    (split_of_tends h ((continuous_fst.tendsto _).comp h'))
    (split_of_tends h ((continuous_snd.tendsto _).comp h'))

public theorem api : FlipAPI where
  repTo_flip := repTo_flip
  repTo_flipLeft := repTo_flipLeft
  repFlip_embed := repFlip_embed
  repFlipLeft_embed := repFlipLeft_embed
  repFlipLeft_invol := repFlipLeft_invol
  dist_repFlipLeft := dist_repFlipLeft
  repFlipLeft_push := repFlipLeft_push
  repFlipLeft_tens := repFlipLeft_tens
  tendsto_repFlip := tendsto_repFlip
  tends_of_split := tends_of_split
  split_of_tends h _ _ _ hx := split_of_tends h hx
  improved h _ _ f := improved h f
  replica_split := replica_split

end OAI.NumberTheory.Langlands.BlochKato.FlipProof
