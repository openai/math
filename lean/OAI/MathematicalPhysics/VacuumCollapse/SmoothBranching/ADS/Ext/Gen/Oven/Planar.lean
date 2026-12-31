module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven.Generic

/-!
# Planar amplitudes and the optical source

Following F A3, the planar amplitude of even length does not vanish
identically, even tested on all-like polarizations (either one). For four
legs, use the forward limit and opposite-wave stress. To go from $m$ to
$m+2$, use a $3:(m-1)$ cut. The state sum for its residue reduces, by
reflection parity, to a product.

Two details about making the kinematics work:

* One wants the four-leg witness (small side of cut, with cut momentum
  appended) with prescribed fourth leg. We use an explicit family in
  two parameters; a free dilation around its velocity ensures no other cut
  is singular.
* We take residues by limits, along shell data. At lengths $\ge 6$ there
  is no need for quantitative control of how we leave the cut locus;
  regular data (no internal singularities) are already dense.

Next, optical nonvanishing by a soft limit. Perturb a nonzero amplitude
off conservation by a soft spacelike momentum. This also opens up all
would-be singleton-complement channels.

Finally, combine with `Generic` to establish `Planar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven

set_option autoImplicit false

noncomputable section

open Filter Matrix
open Ext.Tree hiding vec
open SW.Rosen hiding mom
open scoped Topology Matrix
open Finset

variable {σ : Type}

private abbrev rays (z : Plane σ) := P z.1 z.2

private abbrev shade (z : Plane σ) (S : Finset σ) : ℝ :=
  Tree.sq (η ℝ) (mom (rays z) S)

section Cut

variable [DecidableEq σ] [Fintype σ]
variable {L I : Finset σ} {z : Plane σ} {a : Fin 2}

private abbrev endmark (z : Plane σ) (a) (I) :=
  tip (η ℝ) (rays z) (basis 1 1 (line z.1) (fun _ => a)) 0 I

/-- Nonzero amplitude at regular data. -/
private structure Lit (L : Finset σ) (z : Plane σ) (a : Fin 2) : Prop where
  regular : Regular L (line z.1) z.2
  test : row 1 1 1 (line z.1) z.2 L (fun _ => a) ≠ 0

/-- No simultaneous channels. -/
private def Single (L I : Finset σ) (z : Plane σ) : Prop :=
  ∀ S, S ⊆ L → 2 ≤ S.card → S.card + 2 ≤ L.card →
    S ≠ I → S ≠ L \ I → shade z S ≠ 0

private structure Pole (L I : Finset σ) (z : Plane σ) (a : Fin 2) : Prop where
  sub : I ⊆ L
  left : 2 ≤ I.card
  right : 2 ≤ (L \ I).card
  zero : shade z I = 0
  single : Single L I z
  pair : EE.pair (revLower (η ℝ) (endmark z a I)) (endmark z a (L \ I)) ≠ 0

private theorem Single.near (h : Single L I z) : ∀ᶠ y in 𝓝 z, Single L I y := by
  simp only [Single, eventually_all]
  intro S hs h2 hc hl hr
  exact (Reg.reg_sq (Reg.reg_mom (Ink.raw z).beam S)).continuous.eventually_ne
    (h S hs h2 hc hl hr)

namespace Pole
variable [Tree.Cuts] [SW.Theory]

private theorem recover (h : Pole L I z a) :
    ∀ᶠ y in 𝓝 z, Regular L (line y.1) y.2 → Lit L y a := by
  let s := {y : Plane σ | Regular L (line y.1) y.2}
  have hp : Tendsto rays (𝓝[s] z) (𝓝 (rays z)) := (Ink.raw z).motion.continuousWithinAt
  have hn : 4 ≤ L.card := by
    have := h.left; have := h.right; have := card_sdiff_of_subset h.sub
    omega
  have hr : ∀ᶠ y in 𝓝[s] z, Regular L (line y.1) y.2 := self_mem_nhdsWithin
  have ht := Tree.Cuts.cut h.sub h.left h.right (flat ℝ) hp
    ((Ink.raw z).fields (fun _ => a)).continuousWithinAt
    (hr.mono fun _ hy => shell hy hn _) h.zero h.single
  refine (eventually_nhdsWithin_iff (s := s)).mp ?_
  filter_upwards [hr, ht.eventually_ne (neg_ne_zero.mpr h.pair)] with y hy test
  exact ⟨hy, right_ne_zero_of_mul test⟩

private theorem opening (h : Pole L I z a) :
    ∀ᶠ y in 𝓝 z, mom (rays y) L = 0 → shade y I ≠ 0 → Lit L y a := by
  filter_upwards [h.single.near, h.recover] with y hy lit
  intro hc gap
  refine lit ⟨hc, ?_⟩
  intro S hs hc' hn
  by_cases hl : S = I
  · subst S
    exact gap
  by_cases hr : S = L \ I
  · subst S
    exact (sq_compl hc h.sub _).trans_ne gap
  exact hy S hs hn hc'.2 hl hr

private theorem cross (h : Pole L I z a) (hm : 6 ≤ L.card)
    (hv : (board L ∅).Valid z.1 z.2) : ∃ y, Lit L y a :=
  ((hv.near (Room.basic hm).regular).mp h.recover).exists

end Pole

/-! ## Exclusive singularity

A small combinatorial criterion for both poles. -/

section
omit [Fintype σ]

private def Clear (z : Plane σ) (I : Finset σ) : Prop :=
  ∀ S, S ⊂ I → 2 ≤ S.card → shade z S ≠ 0

omit [DecidableEq σ] in
private theorem clear_pair (h : I.card = 2) : Clear z I := by
  intro S hs hn
  have := card_lt_card hs
  omega

private def Mixed (z : Plane σ) (I J : Finset σ) : Prop :=
  ∀ i ∈ I, ∀ S, S ⊂ J → S.Nonempty →
    Tree.sq (η ℝ) (rays z i + mom (rays z) S) ≠ 0

omit [DecidableEq σ] in
private theorem Clear.no_subset (h : Clear z I) {S : Finset σ}
    (hn : 2 ≤ S.card) (hs : S ≠ I) (hz : shade z S = 0) : ¬ S ⊆ I :=
  fun e => h S (Finset.ssubset_iff_subset_ne.mpr ⟨e, hs⟩) hn hz

private theorem Mixed.two (h : Mixed z I (L \ I)) {S : Finset σ}
    (hz : shade z S = 0) (hs : S ⊆ L)
    (hl : ¬ S ⊆ I) (hr : ¬ S ⊆ L \ I) (ht : ¬ L \ S ⊆ I) :
    2 ≤ (I ∩ S).card := by
  by_contra! hn
  have eh := union_comm (S ∩ I) (S \ I) |>.trans (sdiff_union_inter S I)
  rw [inter_comm] at eh
  have sub : S \ I ⊆ L \ I := sdiff_subset_sdiff hs Subset.rfl
  have ne : (I ∩ S).card ≠ 0 := by
    intro e
    rw [card_eq_zero.mp e, empty_union] at eh
    exact hr (eh ▸ sub)
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (I ∩ S).card = 1 by omega)
  have hiI : i ∈ I := (mem_inter.mp (hi.symm ▸ mem_singleton_self i)).1
  obtain ⟨j, hj⟩ := sdiff_nonempty.mpr ht
  obtain ⟨hj, hjI⟩ := mem_sdiff.mp hj
  obtain ⟨hjL, hjS⟩ := mem_sdiff.mp hj
  have ss : S \ I ⊂ L \ I := (ssubset_iff_of_subset sub).mpr
    ⟨j, mem_sdiff.mpr ⟨hjL, hjI⟩, fun e => hjS (mem_sdiff.mp e).1⟩
  apply h i hiI _ ss (sdiff_nonempty.mpr hl)
  rw [hi, singleton_union] at eh
  rw [← mom_insert (fun e => (mem_sdiff.mp e).2 hiI), eh]
  exact hz

private theorem exclusive (hc : mom (rays z) L = 0)
    (hi : I ⊆ L) (hn : I.card ≤ 3)
    (left : Clear z I) (right : Clear z (L \ I))
    (mix : Mixed z I (L \ I)) : Single L I z := by
  intro S hs h2 hc' hl hr hz
  have eo := Finset.sdiff_sdiff_eq_self hs
  have enl : L \ S ≠ I := fun e => hr (by rw [← e, eo])
  have enr : L \ S ≠ L \ I := fun e => hl
    (eo.symm.trans ((congrArg (L \ ·) e).trans (Finset.sdiff_sdiff_eq_self hi)))
  have nto : 2 ≤ (L \ S).card := by rw [card_sdiff_of_subset hs]; omega
  have hzo : shade z (L \ S) = 0 := (sq_compl hc hs _).trans hz
  have sl := left.no_subset h2 hl hz
  have ol := left.no_subset nto enl hzo
  have e1 := mix.two hz hs sl (right.no_subset h2 hr hz) ol
  have e2 := mix.two hzo sdiff_subset ol (right.no_subset nto enr hzo) (by rwa [eo])
  rw [← inter_sdiff_assoc, inter_eq_left.mpr hi] at e2
  have := card_sdiff_add_card_inter I S
  omega

/-! ## The four-point forward pole -/

end

private def Pair (z : Plane σ) (I : Finset σ) (v b : ℝ) : Prop :=
  b ≠ 0 ∧ ∃ i j, i ≠ j ∧ I = {i, j} ∧
    z.1 i = v ∧ z.1 j = v ∧ z.2 i = b ∧ z.2 j = -b

namespace Pair
variable {v b : ℝ} (h : Pair z I v b)
include h

section
omit [Fintype σ]

private theorem card : I.card = 2 := by
  obtain ⟨-, i, j, e, rfl, -⟩ := h; exact card_pair e

private theorem shape {k} (hk : k ∈ I) : z.1 k = v ∧ z.2 k ≠ 0 := by
  obtain ⟨hb, i, j, -, rfl, h1, h2, h3, h4⟩ := h
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨h1, h3.trans_ne hb⟩
  · exact ⟨h2, h4.trans_ne (neg_ne_zero.mpr hb)⟩

private theorem total : mom (rays z) I = 0 := by
  obtain ⟨-, i, j, e, rfl, h1, h2, h3, h4⟩ := h
  rw [mom_pair e]
  change plane _ _ + plane _ _ = _
  rw [h1, h2, h3, h4, plane_neg, add_neg_cancel]

private theorem mixed {w c J} (h' : Pair z J w c) (e : v ≠ w) :
    Mixed z I J := by
  intro i hi S hs hn
  obtain ⟨j, rfl⟩ := card_eq_one.mp
    (show S.card = 1 by have := card_pos.mpr hn; have := card_lt_card hs; have := h'.card; omega)
  obtain ⟨u, b⟩ := h.shape hi
  obtain ⟨u', b'⟩ := h'.shape (hs.1 (mem_singleton_self j))
  rw [mom, sum_singleton]
  change Tree.sq _ (plane _ _ + plane _ _) ≠ _
  rw [plane_pair, u, u']
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr b) b') (pow_ne_zero _ (sub_ne_zero.mpr e))

end

variable [Tree.Theory] [SW.Theory]

private theorem endmark_eq (a) : endmark z a I = stress (plane v b) := by
  obtain ⟨hb, i, j, e, rfl, rfl, h2, rfl, h4⟩ := h
  exact opposite e (by rw [line, line, h2]) h4 hb _

private theorem pole {w c} (h' : Pair z (L \ I) w c) (e : v ≠ w)
    (hi : I ⊆ L) (a) : Pole L I z a := by
  refine ⟨hi, h.card.ge, h'.card.ge, ?_, ?_, ?_⟩
  · rw [shade, h.total, flat_sq]; simp
  · have hc : mom (rays z) L = 0 :=
      (sum_sdiff hi).symm.trans (by change mom _ _ + mom _ _ = _; rw [h'.total, h.total, add_zero])
    exact exclusive hc hi (by rw [h.card]; decide) (clear_pair h.card)
      (clear_pair h'.card) (h.mixed h' e)
  · rw [h.endmark_eq, h'.endmark_eq, stress_residue (beam_null ..), plane_dot]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr h.1) h'.1)
      (div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr e)) (by norm_num))))

end Pair

/-- Translation by a nonzero planar subtotal cannot stay null. -/
private theorem shift {y : V ℝ} (hy : y 2 = 0) (hne : y ≠ 0)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ x, Tree.sq (η ℝ) (plane x b + y) ≠ 0 := by
  by_contra! h
  let c := Tree.sq (η ℝ) y - 2 * b * y 3
  have quad (x : ℝ) : c + 2 * b * y 1 * x + (-(b * y 0)) * x ^ 2 = 0 := by
    have g := h x
    rw [sq_add, beam_null, flat_dot, plane_coords] at g
    simp at g
    dsimp only [c]
    linear_combination g
  let S : Finset ℝ := {-1, 0, 1}
  have hr : 3 ≤ (S.image id).card := by norm_num [S]
  obtain ⟨hc, h1, h0⟩ := vandermonde hr (fun x _ => quad x)
  have h0' := (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hb
  have h2b := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hb
  have h1' := (mul_eq_zero.mp h1).resolve_left h2b
  have h3 : y 3 = 0 := by
    unfold c at hc
    rw [flat_sq, h0', h1', hy] at hc
    have : 2 * b * y 3 = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp this).resolve_left h2b
  apply hne
  funext i; fin_cases i
  · exact h0'
  · exact h1'
  · exact hy
  · exact h3

private structure Quartet (σ : Type) where
  i : σ
  j : σ
  k : σ
  l : σ
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  v : ℝ
  b : ℝ
  ne : b ≠ 0

namespace Quartet

variable (q : Quartet σ)

private abbrev trio := ({q.j, q.k, q.l} : Finset σ)
private abbrev all := insert q.i q.trio
private abbrev two := ({q.i, q.j} : Finset σ)

/-- Forward family with leg i fixed. At parameter $(0, 1)$ we have
opposite pairs. The second parameter is a dilation about leg i. -/
private def path (x : ℝ × ℝ) : Plane σ :=
  let c := 1 + 2 * x.1
  (fun i =>
    if i = q.i then q.v else
    if i = q.j then q.v + x.2 * x.1 else
    if i = q.k then q.v + x.2 * (1 + x.1) else q.v + x.2 * c,
   fun i =>
    if i = q.i then q.b else
    if i = q.j then -(q.b * c) else
    if i = q.k then q.b * c else -q.b)

section
omit [Fintype σ]

private theorem rest : q.all \ q.two = {q.k, q.l} := by
  unfold all trio two
  rw [insert_sdiff_of_mem _ (by simp), insert_sdiff_of_mem _ (by simp)]
  simp [q.ik, q.il, q.jk, q.jl]

private theorem anchor (x) : (q.path x).1 q.i = q.v ∧ (q.path x).2 q.i = q.b :=
  ⟨ite_eq_left rfl, ite_eq_left rfl⟩

private theorem ink (x) : Ink x q.path := by
  have h := Reg.clm (x := x) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have k := Reg.clm (x := x) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have c := (Reg.const 1).add ((Reg.const 2).mul h)
  have ite {p : Prop} [Decidable p] {f g : ℝ × ℝ → ℝ} (hf : Reg x f) (hg : Reg x g) :
      Reg x (fun z => if p then f z else g z) := by
    by_cases hp : p
    · simpa [hp] using hf
    · simpa [hp] using hg
  have v := Reg.const (x := x) q.v
  have b := Reg.const (x := x) q.b
  constructor
  · intro i
    simp only [path]
    exact ite v (ite (v.add (k.mul h))
      (ite (v.add (k.mul ((Reg.const _).add h))) (v.add (k.mul c))))
  · intro i
    simp only [path]
    exact ite b (ite (b.mul c).neg (ite (b.mul c) b.neg))

private theorem p1 : Pair (q.path (0, 1)) q.two q.v q.b := by
  refine ⟨q.ne, _, _, q.ij, rfl, ?_⟩
  simp [path, q.ij.symm]

private theorem p2 : Pair (q.path (0, 1)) (q.all \ q.two) (q.v + 1) q.b := by
  refine ⟨q.ne, _, _, q.kl, q.rest, ?_⟩
  simp [path, q.ik.symm, q.jk.symm, q.il.symm, q.jl.symm, q.kl.symm]

private theorem path_sum (f : σ → ℝ) :
    ∑ i ∈ q.all, f i = f q.i + (f q.j + (f q.k + f q.l)) := by
  rw [all, trio, sum_insert (by simp [q.ij, q.ik, q.il]), sum_insert (by simp [q.jk, q.jl]),
    sum_pair q.kl]

private theorem conserved (x) : mom (rays (q.path x)) q.all = 0 := by
  rw [rays, Oven.conserved, q.path_sum, q.path_sum, q.path_sum]
  simp only [path, ite_true, ite_eq_right q.ij.symm, ite_eq_right q.ik.symm, ite_eq_right q.il.symm,
    ite_eq_right q.jk.symm, ite_eq_right q.jl.symm, ite_eq_right q.kl.symm]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem gap :
    ∀ᶠ x in general (ℝ × ℝ), shade (q.path x) q.two ≠ 0 := by
  refine (Reg.reg_sq (Reg.reg_mom (q.ink (1, 1)).beam q.two)).witness ?_
  rw [two, mom_pair q.ij, P_apply, P_apply, plane_pair]
  norm_num [path, q.ij.symm, q.ne]

private theorem moves {i} (hi : i ∈ q.trio) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ x : ℝ, ∃ z, (q.path z).1 i = x ∧ (q.path z).2 i = b := by
  have hn := mul_ne_zero q.ne (by norm_num : (3:ℝ) ≠ 0)
  simp only [trio, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · refine ⟨_, neg_ne_zero.mpr hn, fun x => ⟨(1, x - q.v), ?_⟩⟩
    norm_num [path, q.ij.symm]
  · refine ⟨_, hn, fun x => ⟨(1, (x - q.v) / 2), ?_⟩⟩
    norm_num [path, q.ik.symm, q.jk.symm]
  · refine ⟨_, neg_ne_zero.mpr q.ne, fun x => ⟨(1, (x - q.v) / 3), ?_⟩⟩
    norm_num [path, q.il.symm, q.jl.symm, q.kl.symm]

private theorem avoids {i} (hi : i ∈ q.trio) {y : V ℝ} (hy : y 2 = 0) (hne : y ≠ 0) :
    ∀ᶠ x in general (ℝ × ℝ), Tree.sq (η ℝ) (rays (q.path x) i + y) ≠ 0 := by
  obtain ⟨b, hb, h⟩ := q.moves hi
  obtain ⟨v, hv⟩ := shift hy hne hb
  obtain ⟨z, h1, h2⟩ := h v
  have r := Reg.reg_sq (x := z) (v := fun x => rays (q.path x) i + y)
    (fun j => ((q.ink z).beam i j).add (Reg.const _))
  refine r.witness ?_
  rw [rays, P_apply, h1, h2]
  exact hv

private theorem continuousAt (x) : ContinuousAt q.path x :=
  (continuousAt_pi.mpr (fun i => ((q.ink x).first i).continuous)).prodMk
    (continuousAt_pi.mpr fun i => ((q.ink x).second i).continuous)

end

variable [Tree.Theory] [Tree.Cuts] [SW.Theory]

private theorem pick (a) {P : ℝ × ℝ → Prop} (h : ∀ᶠ x in general (ℝ × ℝ), P x) :
    ∃ x, P x ∧ Lit q.all (q.path x) a := by
  have pole := q.p1.pole q.p2 (by simp)
    (by simp [two, all, trio, insert_subset_iff]) a
  have m := (q.continuousAt _).eventually pole.opening
  have f := mem_closure_iff_frequently.mp (general_dense (h.and q.gap) (0, 1))
  obtain ⟨x, ⟨hx, hg⟩, hm⟩ := (f.and_eventually m).exists
  exact ⟨x, hx, hm (q.conserved x) hg⟩

end Quartet

private theorem anchored [Tree.Theory] [Tree.Cuts] [SW.Theory]
    (hn : I.card = 3) {i} (hi : i ∉ I) (v : ℝ) {b : ℝ} (hb : b ≠ 0) (a)
    {τ : Type} [Finite τ] (y : τ → V ℝ) (hy : ∀ t, y t 2 = 0) (hne : ∀ t, y t ≠ 0) :
    ∃ z, Lit (insert i I) z a ∧ z.1 i = v ∧ z.2 i = b ∧
      ∀ j ∈ I, ∀ t, Tree.sq (η ℝ) (rays z j + y t) ≠ 0 := by
  obtain ⟨j, k, l, h1, h2, h3, rfl⟩ := card_eq_three.mp hn
  simp only [mem_insert, mem_singleton, not_or] at hi
  let q : Quartet σ := ⟨i, j, k, l, hi.1, hi.2.1, hi.2.2, h1, h2, h3, v, b, hb⟩
  have h : ∀ᶠ x in general (ℝ × ℝ),
      ∀ j ∈ q.trio, ∀ t, Tree.sq (η ℝ) (rays (q.path x) j + y t) ≠ 0 := by
    simp only [eventually_all]
    exact fun j hj t => q.avoids hj (hy t) (hne t)
  obtain ⟨x, hx, hL⟩ := q.pick a h
  exact ⟨_, hL, (q.anchor x).1, (q.anchor x).2, hx⟩

/-! ## Residue on gluing

An interface on each side of the putative cut. `Side.pick` says
precisely one polarization contributes — this will follow from the
missing-leg formula and reflection parity. -/

private structure Side (z : Plane σ) (a : Fin 2) (I : Finset σ) (v b : ℝ) : Prop where
  size : 3 ≤ I.card
  distinct : Set.InjOn z.1 ↑I
  weight (i) : i ∈ I → z.2 i ≠ 0
  total : mom (rays z) I = plane v b
  clear : Clear z I
  pick (k) : EE.pair (endmark z a I) (pol 1 1 ![v, 0] k) ≠ 0 ↔ k = a

private structure Agree (z x : Plane σ) (I : Finset σ) : Prop where
  first : Set.EqOn z.1 x.1 ↑I
  second : Set.EqOn z.2 x.2 ↑I

variable {x : Plane σ} {v b : ℝ}

section
omit [DecidableEq σ]

omit [Fintype σ] in
private theorem Agree.beam (h : Agree z x I) {i} (hi : i ∈ I) :
    rays z i = rays x i := by
  rw [rays, rays, P_apply, P_apply, h.first hi, h.second hi]

omit [Fintype σ] in
private theorem Agree.sub (h : Agree z x I) {S} (hs : S ⊆ I) :
    mom (rays z) S = mom (rays x) S :=
  sum_congr rfl fun _ hi => h.beam (hs hi)

private theorem Side.transfer [Tree.Theory] (h : Side x a I v b) (e : Agree z x I) :
    Side z a I v b where
  size := h.size
  distinct := h.distinct.congr e.first.symm
  weight i hi := (e.second hi).trans_ne (h.weight i hi)
  total := (e.sub Subset.rfl).trans h.total
  clear S hs hn := by
    rw [shade, e.sub hs.1]
    exact h.clear S hs hn
  pick k := by
    have t : endmark z a I = endmark x a I :=
      tip_congr (fun _ hi => e.beam hi)
        (fun i hi => by rw [basis, basis, line, line, e.first hi]) _
    rw [t, h.pick]

private theorem Side.subtotal (h : Side z a I v b) {S}
    (hs : S ⊂ I) (hne : S.Nonempty) : mom (rays z) S ≠ 0 := by
  intro e
  by_cases hn : 2 ≤ S.card
  · apply h.clear S hs hn
    rw [shade, e, flat_sq]; simp
  · obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr hne; omega)
    rw [mom, sum_singleton] at e
    exact h.weight i (hs.1 (mem_singleton_self i))
      ((beam_axis _ _).symm.trans (congrFun e 0))

variable [Tree.Theory] [SW.Theory]

private theorem Side.slice (h : Side z a I v b) :
    SW.Slice (plane v b) (endmark z a I) := by
  have m := (inputs (line z.1) h.weight (fun _ => a)).inputFacts
  have s : (endmark z a I).IsSymm :=
    ((m.field _ _).fieldFacts (rays z)).symm
  refine ⟨s, ?_⟩
  rw [← s.eq, mulVec_transpose, ← h.total]
  exact m.tip_conserved ((by decide : 2 ≤ 3).trans h.size) (fun S _ => h.clear S) 0

private theorem Side.pair {J} (left : Side z a I v b) (right : Side z a J v (-b))
    (hb : b ≠ 0) :
    EE.pair (revLower (η ℝ) (endmark z a I)) (endmark z a J) ≠ 0 := by
  have h : SW.Slice (plane v b) (endmark z a J) := by
    have e := right.slice.2
    rw [plane_neg, mulVec_neg, neg_eq_zero] at e
    exact ⟨right.slice.1, e⟩
  rw [residue hb left.slice h, sum_eq_single a]
  · exact mul_ne_zero (mul_ne_zero (by norm_num) ((left.pick a).mpr rfl))
      ((right.pick a).mpr rfl)
  · intro k _ ne
    rw [not_ne_iff.mp (mt (left.pick k).mp ne), mul_zero, zero_mul]
  · simp

end

variable [Tree.Theory] [SW.Theory]

/-- Pairing of the tip with the cut polarization: by the missing-leg
formula, this equals the amplitude of the corresponding subtree. -/
private theorem missing {j} (hj : j ∉ I)
    (hr : Regular (insert j I) (line z.1) z.2) (hn : 4 ≤ (insert j I).card) (a k) :
    EE.pair (endmark z a I) (pol 1 1 (line z.1 j) k) =
      row 1 1 1 (line z.1) z.2 (insert j I) (Function.update (fun _ => a) j k) := by
  let r := Function.update (fun _ => a) j k
  let f := basis 1 1 (line z.1) r
  have t := ((shell hr hn r).shellFacts (by omega)).tip (mem_insert_self j I) 0
  have e : endmark z a I = tip (η ℝ) (rays z) f 0 I := by
    refine tip_congr (fun _ _ => rfl) ?_ _
    intro i hi
    simp [f, basis, r, ne_of_mem_of_not_mem hi hj]
  have fj : pol 1 1 (line z.1 j) k = f j := by simp [f, basis, r]
  rw [e, fj, pair_comm]
  rw [erase_insert hj] at t
  exact t

private theorem Lit.side {j} (hj : j ∉ I)
    (hn : 4 ≤ (insert j I).card) (he : Even (insert j I).card)
    (h : Lit (insert j I) z a) : Side z a I (z.1 j) (-(z.2 j)) where
  size := by rw [card_insert_of_notMem hj] at hn; omega
  distinct := (plane_distinct h.regular hn).mono (coe_subset.mpr (subset_insert _ _))
  weight i hi := weight_ne h.regular hn i (mem_insert_of_mem hi)
  total := by
    rw [plane_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact (mom_insert hj (rays z)).symm.trans h.regular.conserve
  clear S hs hn := by
    have hc : S ⊆ insert j I := hs.1.trans (subset_insert _ _)
    refine h.regular.hard S hc ⟨hc, ?_⟩ hn
    rw [card_insert_of_notMem hj]
    exact Nat.add_le_add_right (card_lt_card hs) 1
  pick k := by
    rw [← line, missing hj h.regular hn]
    constructor
    · intro g
      by_contra e
      exact g (diagonal_zero _ _ he (mem_insert_self ..) (Ne.symm e))
    · rintro rfl
      rw [Function.update_eq_self j (fun _ => k)]
      exact h.test

variable [Tree.Cuts]

private theorem glued (hi : I ⊆ L) (hn : I.card = 3)
    (left : Side z a I v b) (right : Side z a (L \ I) v (-b))
    (hb : b ≠ 0) (mix : Mixed z I (L \ I)) : ∃ y, Lit L y a := by
  have hc : mom (rays z) L = 0 := by
    refine (sum_sdiff hi).symm.trans ?_
    change mom _ _ + mom _ _ = _
    rw [left.total, right.total, plane_neg, neg_add_cancel]
  have p : Pole L I z a :=
    ⟨hi, by omega, (by decide : 2 ≤ 3).trans right.size,
      by rw [shade, left.total]; exact beam_null ..,
      exclusive hc hi hn.le left.clear right.clear mix,
      left.pair right hb⟩
  have hm : 6 ≤ L.card := by
    have := right.size
    have := card_sdiff_of_subset hi
    omega
  have hr : 3 ≤ (L.image z.1).card :=
    calc
      _ = (I.image z.1).card := by rw [card_image_iff.mpr left.distinct, hn]
      _ ≤ _ := card_le_card (image_mono _ hi)
  exact p.cross hm (base hr hc)

private theorem attach (hi : I ⊆ L) (hn : I.card = 3)
    (right : Side x a (L \ I) v (-b)) (hb : b ≠ 0) : ∃ y, Lit L y a := by
  let J := L \ I
  obtain ⟨j, hj⟩ := card_pos.mp ((by decide : 0 < 3).trans_le right.size)
  have hji : j ∉ I := (mem_sdiff.mp hj).2
  let y (s : {S // S ⊂ J ∧ S.Nonempty}) := mom (rays x) s.val
  have hy (s) : y s 2 = 0 := by unfold y; rw [rays, mom_plane]; rfl
  obtain ⟨r, hr, h1, h2, avoid⟩ := anchored hn hji v (neg_ne_zero.mpr hb) a y hy
    (fun s => right.subtotal s.property.1 s.property.2)
  have h4 : (insert j I).card = 4 := by rw [card_insert_of_notMem hji, hn]
  have left := hr.side hji h4.ge (by rw [h4]; decide)
  rw [h1, h2, neg_neg] at left
  let z : Plane σ := (I.piecewise r.1 x.1, I.piecewise r.2 x.2)
  have l : Agree z r I :=
    ⟨fun _ e => piecewise_eq_of_mem I _ _ e, fun _ e => piecewise_eq_of_mem I _ _ e⟩
  have f : Agree z x J :=
    ⟨fun _ e => piecewise_eq_of_notMem I _ _ (mem_sdiff.mp e).2,
     fun _ e => piecewise_eq_of_notMem I _ _ (mem_sdiff.mp e).2⟩
  refine glued hi hn (left.transfer l) (right.transfer f) hb ?_
  intro i e S hs ne
  rw [l.beam e, f.sub hs.1]
  exact avoid i e ⟨S, hs, ne⟩

private theorem four (hn : L.card = 4) (a) : ∃ z, Lit L z a := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < L.card by omega)
  have h3 : (L.erase i).card = 3 := by rw [card_erase_of_mem hi, hn]
  obtain ⟨z, hz, -⟩ := anchored h3 (notMem_erase _ _) 0 one_ne_zero a
    (τ := Empty) Empty.elim (by simp) (by simp)
  exact ⟨z, by rwa [insert_erase hi] at hz⟩

private theorem lit (L : Finset σ) (he : Even L.card) (hn : 4 ≤ L.card) (a) :
    ∃ z, Lit L z a := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases h : L.card = 4
    · exact four h _
    obtain ⟨I, hi, h3⟩ := exists_subset_card_eq (show 3 ≤ L.card by omega)
    obtain ⟨i, hii⟩ := card_pos.mp (show 0 < I.card by omega)
    have hf : i ∉ L \ I := fun e => (mem_sdiff.mp e).2 hii
    let S := insert i (L \ I)
    have hc : S.card = L.card - 2 := by
      rw [card_insert_of_notMem hf, card_sdiff_of_subset hi, h3]
      omega
    have hs : S ⊂ L := by
      refine ⟨insert_subset (hi hii) sdiff_subset, fun g => ?_⟩
      have := card_le_card g
      omega
    rw [Nat.even_iff] at he
    have h4 : 4 ≤ S.card := by omega
    have even : Even S.card := by rw [Nat.even_iff]; omega
    obtain ⟨x, hx⟩ := ih S hs even h4
    exact attach hi h3 (hx.side hf h4 even)
      (weight_ne hx.regular h4 i (mem_insert_self ..))

omit [DecidableEq σ] in
/-- The even-length planar amplitude tested on like polarizations:
there are regular conserving data where this is nonzero. -/
public theorem light (L : Finset σ) (he : Even L.card) (hn : 4 ≤ L.card) (a : Fin 2) :
    ∃ u w, Regular L (line u) w ∧ row 1 1 1 (line u) w L (fun _ => a) ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := lit L he hn a
  exact ⟨_, _, hz.regular, hz.test⟩

end Cut

/-! ## Optical source at a soft configuration

Use $q=(0, 1, 0, c)$ and $W=(\partial_U)^\flat \otimes (\partial_U)^\flat$.
The soft factor has unshared poles as a function of $c$. -/

namespace Beam

private abbrev q (c : ℝ) : V ℝ := ![0, 1, 0, c]
private abbrev U : V ℝ := gauge 1

private def W : M ℝ := vecMulVec (η ℝ *ᵥ U) (η ℝ *ᵥ U)

private theorem sym : W.IsSymm := transpose_vecMulVec ..

private theorem dot_u (x : V ℝ) : x ⬝ᵥ U = x 0 := by
  simp [U, gauge, vec, dotProduct, Fin.sum_univ_four]

private theorem adj (x y : V ℝ) :
    x ⬝ᵥ (η ℝ *ᵥ y) = (η ℝ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (flat ℝ).isSymm.eq]

private theorem num (x : V ℝ) :
    ((η ℝ)⁻¹ *ᵥ x) ⬝ᵥ (W *ᵥ ((η ℝ)⁻¹ *ᵥ x)) = x 0 ^ 2 := by
  rw [eta_inv, W, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
    dotProduct_comm _ (η ℝ *ᵥ x), adj, mulVec_mulVec, eta_sq, one_mulVec, dot_u]
  exact (pow_two _).symm

private theorem ray_test (x : V ℝ) (J : M ℝ) :
    -(U ⬝ᵥ (propagator (η ℝ) x 0 J *ᵥ U)) =
      (Tree.sq (η ℝ) x)⁻¹ * EE.pair J W := by
  have null : U ⬝ᵥ (η ℝ *ᵥ U) = 0 := by
    rw [adj, dot_u, U, gauge, flat_vec]
    simp [vec]
  simp only [propagator, zero_vecMulVec, sub_zero, transpose_one, one_mul, mul_one]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul, neg_neg,
    revLower, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, null, smul_zero,
    sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, adj, W, rank_one]

private theorem gap (c v b : ℝ) :
    dot (η ℝ) (q c) (plane v b) = b * (v - c) := by
  rw [flat_dot, plane_coords]; simp [q]; ring

variable {L : Finset σ} {u w : σ → ℝ}

private theorem factor (hw : ∀ i ∈ L, w i ≠ 0) (c) :
    softFactor (η ℝ) (P u w) L (q c) W = ∑ i ∈ L, (w i / 2) / (u i - c) := by
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [num, P_apply, gap, plane, beam_axis, pow_two, mul_left_comm (2 : ℝ),
    mul_div_mul_left _ _ (hw i hi), div_div]

private theorem active (hr : Regular L (line u) w) (hn : 4 ≤ L.card) :
    ∃ c, (∀ i ∈ L, dot (η ℝ) (q c) (P u w i) ≠ 0) ∧
      softFactor (η ℝ) (P u w) L (q c) W ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := card_pos.mp ((by decide : 0 < 4).trans_le hn)
  have hw := weight_ne hr hn
  let l := 𝓝[≠] (u j)
  have t : Tendsto (fun c => c) l (𝓝 (u j)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have avoid : ∀ᶠ c in l, ∀ i ∈ L, c ≠ u i := by
    rw [eventually_all_finset]
    intro i _
    by_cases e : u i = u j
    · rw [e]; exact self_mem_nhdsWithin
    · exact t.eventually_ne (Ne.symm e)
  have res : Tendsto (fun c => (u j - c) * softFactor (η ℝ) (P u w) L (q c) W)
      l (𝓝 (w j / 2)) := by
    simp_rw [factor hw, Finset.mul_sum]
    rw [show w j / 2 = ∑ i ∈ L, if i = j then w i / 2 else 0 by simp [hj]]
    refine tendsto_finsetSum L fun i hi => ?_
    by_cases e : i = j
    · subst i
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [avoid] with c hc
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (hc j hj).symm)).symm
    · rw [ite_eq_right e]
      have d := (plane_distinct hr hn).ne hi hj e
      simpa only [sub_self, zero_mul, Pi.div_apply] using
        ((tendsto_const_nhds (x := u j)).sub t).mul
          ((tendsto_const_nhds (x := w i / 2)).div (tendsto_const_nhds.sub t) (sub_ne_zero.mpr d))
  have ne := div_ne_zero (hw j hj) (by norm_num : (2:ℝ) ≠ 0)
  obtain ⟨c, ac, g⟩ := (avoid.and (res.eventually_ne ne)).exists
  refine ⟨c, fun i hi => ?_, right_ne_zero_of_mul g⟩
  rw [P_apply, gap]
  exact mul_ne_zero (hw i hi) (sub_ne_zero.mpr (ac i hi).symm)

private def Separated (L : Finset σ) (w : σ → ℝ) : Prop :=
  ∀ S, S ⊂ L → S.Nonempty → ∑ i ∈ S, w i ≠ 0

private theorem tilt (hard : Hard (η ℝ) (P u w) L Set.univ)
    (hn : 2 ≤ L.card) (h : ∑ i ∈ L, w i = 0) :
    ∑ i ∈ L, w i * u i ≠ 0 := by
  intro e
  apply hard L Subset.rfl trivial hn
  rw [flat_sq, mom_plane, h, e]
  simp

variable [Fintype σ]

private theorem finish (hn : 2 ≤ L.card) (hs : Separated L w)
    {c t : ℝ} (ne : t ≠ 0) (total : mom (P u w) L = -(t • q c))
    (gap : Hard (η ℝ) (P u w) L {I | I ⊂ L})
    (test : EE.pair (tip (η ℝ) (P u w) (basis 1 1 (line u) 0) (ray (P u w) U) L) W ≠ 0) :
    Bright L u w := by
  have hnew : Tree.sq (η ℝ) (mom (P u w) L) ≠ 0 := by
    rw [total, flat_sq]
    simp [q, ne]
  have hard : Hard (η ℝ) (P u w) L Set.univ := by
    intro S hs _ hn
    by_cases e : S = L
    · subst S; exact hnew
    · exact gap S hs (Finset.ssubset_iff_subset_ne.mpr ⟨hs, e⟩) hn
  rw [mom_plane] at total
  have e : ∑ i ∈ L, w i = 0 := by simpa [q] using congrFun total 0
  refine ⟨?_, e, tilt hard hn e, hs, hard⟩
  change optic (η ℝ) (P u w) _ U L ≠ 0
  rw [optic, ray_test]
  exact mul_ne_zero (inv_ne_zero hnew) test

variable [Tree.Cuts] [SW.Theory]

private abbrev punct := 𝓝[≠] (0 : ℝ)

private theorem soft (hr : Regular L (line u) w) (hn : 4 ≤ L.card) {j} (hj : j ∉ L)
    (hs : Separated L w)
    (test : row 1 1 1 (line u) w L 0 ≠ 0)
    {c} (dot : ∀ i ∈ L, Tree.dot (η ℝ) (q c) (P u w i) ≠ 0)
    (active : softFactor (η ℝ) (P u w) L (q c) W ≠ 0)
    {f : ℝ → σ → ℝ} (hf : Tendsto f punct (𝓝 w))
    (total : ∀ t, mom (P u (f t)) L = -(t • q c)) :
    ∀ᶠ t in punct, Bright L u (f t) := by
  let r v := ray (P u v) U
  let H := basis 1 1 (line u) 0
  have p : Tendsto (fun t => P u (f t)) punct (𝓝 (P u w)) := by
    have h := (Ink.raw (u, w)).motion.tendsto.comp (tendsto_const_nhds.prodMk_nhds hf)
    exact h
  have fw := tendsto_pi_nhds.mp hf
  have fw' (S) : Tendsto (fun t => ∑ i ∈ S, f t i) punct (𝓝 (∑ i ∈ S, w i)) :=
    tendsto_finsetSum S fun i _ => fw i
  have v : ∀ S, S ⊂ L → 2 ≤ S.card → Tendsto (fun t => r (f t) S) punct (𝓝 (r w S)) := by
    intro S h hS
    simp only [r, ray, U, gauge_value]
    exact ((fw' S).inv₀ (hs S h (card_pos.mp (by omega)))).smul_const _
  have weights := weight_ne hr hn
  have ne : ∀ᶠ t in punct, t ≠ 0 := self_mem_nhdsWithin
  have ev : ∀ᶠ t in punct, t ≠ 0 ∧ mom (P u (f t)) L + t • q c = 0 ∧
      ∀ i ∈ L, Polar (η ℝ) (P u (f t) i) (H i) := by
    have e : ∀ᶠ t in punct, ∀ i ∈ L, f t i ≠ 0 :=
      (eventually_all_finset _).mpr fun i hi => (fw i).eventually_ne (weights i hi)
    filter_upwards [ne, e] with t ht hw
    exact ⟨ht, by rw [total, neg_add_cancel], fun i hi => polar_pol _ (hw i hi) _⟩
  have lim : Tendsto (fun t => t) punct (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨gap, law⟩ := Tree.Cuts.soft hn hj p tendsto_const_nhds (shell hr hn 0)
    (fun i hi => polar_pol _ (weights i hi) _) tendsto_const_nhds dot lim ev
    (v := fun t => r (f t)) (v₀ := r w) v tendsto_const_nhds sym
    (Eventually.of_forall fun _ => sym)
  have sep : ∀ᶠ t in punct, Separated L (f t) := by
    simp only [Separated, eventually_all]
    exact fun S h n => (fw' S).eventually_ne (hs S h n)
  filter_upwards [ne, gap, sep, law.eventually_ne (mul_ne_zero test active)] with t ht g s e
  exact finish (by omega) s ht (total t) g (right_ne_zero_of_mul e)

private theorem kindle (hr : Regular L (line u) w) (hn : 4 ≤ L.card) {j} (hj : j ∉ L)
    (hs : Separated L w)
    (test : row 1 1 1 (line u) w L 0 ≠ 0) : ∃ v, Bright L u v := by
  classical
  obtain ⟨c, d, a⟩ := active hr hn
  have rank : 3 ≤ (L.image u).card := by
    rw [card_image_iff.mpr (plane_distinct hr hn)]
    omega
  obtain ⟨g, hg⟩ := realize rank (show q c 2 = 0 from rfl)
  let f (t : ℝ) := w - t • g
  have hf : Tendsto f punct (𝓝 w) := by
    have lim : Tendsto (fun t => t) punct (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, sub_zero] using
      (tendsto_const_nhds (x := w)).sub (lim.smul_const g)
  have total (t) : mom (P u (f t)) L = -(t • q c) := by
    have hw : mom (P u w) L = 0 := hr.conserve
    rw [Room.mom_sub, hw, zero_sub, ← hg]
    simp only [mom, Finset.smul_sum, P_apply, Pi.smul_apply, smul_eq_mul, plane, beam_vec, mul_smul]
  obtain ⟨t, h⟩ := (soft hr hn hj hs test d a hf total).exists
  exact ⟨_, h⟩

end Beam

variable [Fintype σ] {L I : Finset σ}

/-! ## Putting the witnesses together -/

private theorem fires [DecidableEq σ] [Tree.Theory] [SW.Theory] [Tree.Cuts]
    (he : Even L.card) (hn : 4 ≤ L.card) (a) :
    ∀ᶠ z in (board L ∅).generic, row 1 1 1 (line z.1) z.2 L (fun _ => a) ≠ 0 := by
  obtain ⟨u, w, hr, test⟩ := light L he hn a
  exact row_witness (valid_regular hr hn) hr test

private theorem bright [Tree.Theory] [SW.Theory] [Tree.Cuts]
    (he : Even L.card) (hn : 6 ≤ L.card) {j} (hj : j ∉ L) :
    ∃ u w, Bright L u w := by
  classical
  have room := Room.basic hn
  have sep := room.separation (Subset.refl L) (by simp)
  have h4 : 4 ≤ L.card := by omega
  obtain ⟨_, h⟩ := room.example_valid
  obtain ⟨z, hr, hs, test⟩ := (h.near (room.regular.and (sep.and (fires he h4 0)))).exists
  obtain ⟨v, hv⟩ := Beam.kindle hr h4 hj hs test
  exact ⟨_, _, hv⟩

private theorem Agree.bright [Tree.Theory] {z x : Plane σ}
    (e : Agree z x L) (b : Bright L x.1 x.2) (hn : 2 ≤ L.card) :
    Bright L z.1 z.2 := by
  have s {S} (hs : S ⊆ L) : ∑ i ∈ S, z.2 i = ∑ i ∈ S, x.2 i :=
    sum_congr rfl fun _ hi => e.second (hs hi)
  have inc := (s Subset.rfl).trans b.incident
  have hard : Hard (η ℝ) (rays z) L Set.univ := by
    intro S hs hh h2
    rw [e.sub hs]
    exact b.hard S hs hh h2
  refine ⟨?_, inc, Beam.tilt hard hn inc, fun S hs ne => (s hs.1).trans_ne (b.sep S hs ne), hard⟩
  have m : Tree.Map (RingHom.id ℝ) L (η ℝ) (η ℝ) (rays z) (rays x) :=
    ⟨rfl, fun _ hi => e.beam hi⟩
  suffices opticRow 1 1 1 (line z.1) z.2 L 0 = opticRow 1 1 1 (line x.1) x.2 L 0 from
    this.trans_ne b.test
  refine m.optic (h := basis 1 1 (line z.1) 0) ?_ (u := gauge 1) rfl hn
  intro i hi
  rw [basis, basis, line, line, e.first hi]; rfl

section Halves
variable [DecidableEq σ]

/-- The two halves, with a distinguished one. -/
private structure Part (I L : Finset σ) : Prop where
  split : L = I ∨ L = Iᶜ
  large : 6 ≤ I.card
  complement : 6 ≤ Iᶜ.card

namespace Part
variable (h : Part I L)
include h

private theorem room : Room univ I :=
  ⟨subset_univ _, h.complement, .inr h.large⟩

private theorem size : 6 ≤ L.card :=
  h.split.elim (fun e => e.symm ▸ h.large) (fun e => e.symm ▸ h.complement)

private theorem flip : Part I Lᶜ := by
  refine ⟨?_, h.large, h.complement⟩
  rcases h.split with rfl | rfl
  · right; rfl
  · left; rw [compl_compl]

private theorem two : 2 ≤ L.card := (by decide : 2 ≤ 6).trans h.size

private theorem ne : L.Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le h.two)

private theorem mass {u w : σ → ℝ} (hc : mom (P u w) univ = 0) :
    ∑ i ∈ I, w i = 0 ↔ ∑ i ∈ L, w i = 0 := by
  rcases h.split with rfl | rfl
  · rfl
  · have e := (sum_add_sum_compl I w).trans (balance_iff.mpr hc).mass
    rw [eq_neg_of_add_eq_zero_left e, neg_eq_zero]

private theorem valid {u w : σ → ℝ} (hc : mom (P u w) univ = 0)
    (inc : ∑ i ∈ L, w i = 0)
    (hr : 3 ≤ (Lᶜ.image u).card) :
    (board univ I).Valid u w := by
  have out : Iᶜ.Nonempty := card_pos.mp ((by decide : 0 < 6).trans_le h.complement)
  refine mark (wide_rank (subset_univ _) out ?_) hc ((h.mass hc).mpr inc)
  rcases h.split with rfl | rfl
  · exact .inl hr
  · rw [compl_compl] at hr; exact .inr hr

variable [Tree.Theory] [SW.Theory] [Tree.Cuts]

private theorem test (he : Even L.card) :
    ∀ᶠ z in (board univ I).generic, opticRow 1 1 1 (line z.1) z.2 L 0 ≠ 0 := by
  obtain ⟨j, hj⟩ := h.flip.ne
  obtain ⟨u, w, b⟩ := bright he h.size (mem_compl.mp hj)
  -- Extend to full balanced kinematics.
  obtain ⟨f⟩ := numbering σ
  have r : 3 ≤ (Lᶜ.image f).card := by
    rw [card_image_of_injective _ f.injective]
    exact (by decide : 3 ≤ 6).trans h.flip.size
  have m : (-mom (P u w) L) 2 = 0 := by simp [mom_plane]
  obtain ⟨g, hg⟩ := realize r m
  let z : Plane σ := (L.piecewise u f, L.piecewise w g)
  have l : Agree z (u, w) L :=
    ⟨fun _ hh => piecewise_eq_of_mem L _ _ hh, fun _ hh => piecewise_eq_of_mem L _ _ hh⟩
  have e : Agree z (f, g) Lᶜ :=
    ⟨fun _ hh => piecewise_eq_of_notMem L _ _ (mem_compl.mp hh),
      fun _ hh => piecewise_eq_of_notMem L _ _ (mem_compl.mp hh)⟩
  have bz := l.bright b h.two
  refine optic_witness (h.valid ?_ bz.incident ?_) h.two bz
  · refine (sum_add_sum_compl L (rays z)).symm.trans ?_
    change mom (rays z) _ + mom (rays z) _ = _
    rw [l.sub Subset.rfl, e.sub Subset.rfl]
    exact add_eq_zero_iff_neg_eq.mpr hg.symm
  · rwa [image_congr e.first]

private theorem bright (he : Even L.card) :
    ∀ᶠ z in (board univ I).generic, Bright L z.1 z.2 := by
  have rel : ∀ i ∈ L, ∀ j ∈ L, i ∈ I ↔ j ∈ I := by
    rcases h.split with rfl | rfl
    · intro i hi j hj; exact iff_of_true hi hj
    · intro i hi j hj; exact iff_of_false (mem_compl.mp hi) (mem_compl.mp hj)
  filter_upwards [h.test he, h.room.regular, h.room.generic_valid,
      h.room.separation (subset_univ _) rel] with z t r v sep
  have inc := (h.mass r.conserve).mp (balanced.mp v.balance).2
  have hard : Hard (η ℝ) (P z.1 z.2) L Set.univ := by
    intro S hs _ hn
    refine r.hard S (subset_univ _) ⟨subset_univ _, ?_⟩ hn
    calc
      _ ≤ L.card + Lᶜ.card := Nat.add_le_add (card_le_card hs) h.flip.two
      _ = _ := by simp
  exact ⟨t, inc, Beam.tilt hard h.two inc, sep, hard⟩

end Part
end Halves

/-! ## Baire and rational data -/

private theorem all_gaps {u w : σ → ℝ}
    (h : ∀ c : σ → ℤ, Gaps I u w {c}) : Gaps I u w where
  longitudinal c _ := (h c).longitudinal c rfl
  transverse c _ := (h c).transverse c rfl
  __ := h 0

private theorem half_valid [DecidableEq σ] (hn : 6 ≤ Iᶜ.card)
    {u w : σ → ℝ} (hc : Balance u w) (hi : ∑ i ∈ I, w i = 0)
    (hr : 3 ≤ (I.image u).card) :
    (board univ I).Valid u w := by
  have ne : Iᶜ.Nonempty := card_pos.mp ((by decide : 0 < 6).trans_le hn)
  exact mark (wide_rank (subset_univ _) ne (.inr hr)) (balance_iff.mp hc) hi

variable [Tree.Theory] [SW.Theory] [Tree.Cuts]

private theorem physical [d : DecidableEq σ]
    (he : Even (Fintype.card σ)) (hn : 6 ≤ Fintype.card σ)
    {S : Set (σ → ℤ)} (hs : S.Finite) :
    ∀ᶠ z in (board univ ∅).generic, Physical z.1 z.2 S := by
  rw [← card_univ] at he hn
  have test := eventually_all.mpr (fires he ((by decide : 4 ≤ 6).trans hn))
  filter_upwards [(Room.basic hn).gaps hs, test] with z gaps t
  refine ⟨gaps, t, ?_⟩
  intro i d' a b ne
  cases Subsingleton.elim d d'
  exact diagonal_zero _ _ he (mem_univ i) ne

private theorem optical [DecidableEq σ]
    (he : Even I.card) (hn : 6 ≤ I.card) (he' : Even Iᶜ.card) (hn' : 6 ≤ Iᶜ.card)
    {S : Set (σ → ℤ)} (hs : S.Finite) :
    ∀ᶠ z in (board univ I).generic, Optical I z.1 z.2 S := by
  have h : Part I I := ⟨.inl rfl, hn, hn'⟩
  filter_upwards [h.room.gaps hs, h.bright he, h.flip.bright he'] with z hg l r
  exact ⟨hg, l, r⟩

public theorem planar : Planar where
  reflection := reflection
  physical_rat he hn _ _ h hr _ hs := by
    classical
    exact (base hr (balance_iff.mp h)).rational board_rat (physical he hn hs)
  optical_rat he hn he' hn' _ _ h hi hr _ hs :=
    (half_valid hn' h hi hr).rational board_rat (optical he hn he' hn' hs)
  physical he hn _ _ h hr := by
    classical
    have f := (base hr (balance_iff.mp h)).baire (P := fun z c => Physical z.1 z.2 {c})
      (fun c => physical he hn (Set.finite_singleton c))
    exact f.mono fun z g =>
      ⟨all_gaps (fun c => (g c).toGaps), (g 0).test, (g 0).diagonal⟩
  optical := by
    intro σ _ _ I he hn he' hn' _ _ h hi hr
    have f := (half_valid hn' h hi hr).baire (P := fun z c => Optical I z.1 z.2 {c})
      (fun c => optical he hn he' hn' (Set.finite_singleton c))
    exact f.mono fun z g =>
      ⟨all_gaps (fun c => (g c).toGaps), (g 0).left, (g 0).right⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Gen.Oven.planar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven
