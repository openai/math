module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Menu
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import Mathlib.Tactic.LinearCombination

/-!
# Gathering levels

Given a finite list of horizontal and vertical envelopes with weights, and
separate superlevel witnesses, attain all superlevels (up to a bounded loss)
*and* control all weighted surpluses. A single implicit horizontal proximal
step (starting at the vertical witness) suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ports
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {G : Ground} (p : Ports ι G)
variable {I : Type} [Fintype I]

omit [Nonempty ι] in
lemma Menu.sum {F : I → G.X → ℝ} {Z : I → G.X → ℝ → ℝ → ℝ}
    (m : ∀ i, p.Menu (F i) (Z i)) :
    p.Menu (fun x => ∑ i, F i x) (fun x b r => ∑ i, Z i x b r) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, by simp, 0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (m i).add ih

structure Pick where
  a : ℝ
  s : ℝ
  d : ℝ
namespace Pick

structure OK (m : Pick) : Prop where
  pos : 0 < m.a
  short : m.a ≤ 1
  nn : 0 ≤ m.d
  small : m.d ≤ 1

end Pick

def hPick (x : G.X) (i : Pick) := i.d * p.H x i.a i.s
def vPick (x : G.X) (i : Pick) := i.d * p.V x i.a i.s

def sPick (x : G.X) (i j : Pick) :=
  j.d * (i.d * p.S x i.a j.a i.s j.s)

omit [Nonempty ι] in
lemma pick_growth :
    ∃ K, 0 ≤ K ∧ ∀ x (i : Pick), i.OK →
      p.hPick x i ≤ K * (1 + dist x G.o) ∧
      p.vPick x i ≤ K * (1 + dist x G.o) := by
  obtain ⟨L, hl⟩ := p.growth
  refine ⟨|L|, abs_nonneg _, ?_⟩
  intro x i hi
  have upper {t} (h : t ≤ L * (1 + dist x G.o)) :
      i.d * t ≤ |L| * (1 + dist x G.o) :=
    calc
      _ ≤ i.d * (|L| * (1 + dist x G.o)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hi.nn
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hi.small
  exact ⟨upper ((p.H_mono hi.pos hi.short ..).trans (hl _ _).1),
    upper ((p.V_mono hi.pos hi.short ..).trans (hl _ _).2)⟩

theorem gain_pick (hp : p.Projection) (m : I → Pick) (hm : ∀ i, (m i).OK)
    (z : G.X) :
    ∃ x : G.X,
      Menu.Prox (fun x => ∑ i, p.hPick x (m i)) 1 z x ∧
      ∀ i j, p.sPick x (m i) (m j) ≤ p.vPick x (m j) - p.vPick z (m j) := by
  have menu := Menu.sum p fun i => (p.menu_single (hm i).pos (m i).s).scale (hm i).nn
  obtain ⟨x,hx⟩ := menu.exists_prox one_pos z
  refine ⟨x,hx,fun i j => ?_⟩
  have gain := menu.gain hp one_pos hx (hm j).pos (m j).s
  rw [one_mul] at gain
  unfold sPick vPick
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hm j).nn
  refine le_trans ?_ gain
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hm k).nn
    (p.S_nonneg (hm k).pos (hm j).pos x (m k).s (m j).s)) (Finset.mem_univ i)

omit [Nonempty ι] in
lemma sPick_nonneg {i j : Pick} (hi : i.OK) (hj : j.OK) (x : G.X) :
    0 ≤ p.sPick x i j :=
  mul_nonneg hj.nn (mul_nonneg hi.nn (p.S_nonneg hi.pos hj.pos ..))

structure Gather (x : G.X) (m : I → Pick) (C : ℝ) : Prop where
  near : dist x G.o ≤ C
  horiz (i) : -C ≤ p.hPick x (m i)
  vert (i) : -C ≤ p.vPick x (m i)
  both (i j) : p.sPick x (m i) (m j) ≤ C

omit [Nonempty ι] [Fintype I] in
lemma Gather.mirror {p : Ports ι G} {x} {m : I → Pick} {C} {q}
    (h : p.Gather x m C) (mir : p.Mirror q) (hm : ∀ i, (m i).OK) :
    q.Gather x m C where
  near := h.near
  horiz i := by rw [hPick, ← mir.vert _ _ (hm i).pos]; exact h.vert i
  vert i := by rw [vPick, ← mir.horiz _ _ (hm i).pos]; exact h.horiz i
  both i j := by
    rw [sPick, ← mir.both _ _ _ (hm j).pos (hm i).pos, mul_left_comm]
    exact h.both ..

private lemma prox_bound {x y z : G.X} {F : G.X → ℝ} {K N B : ℝ}
    (hx : Menu.Prox F 1 z x)
    (hy : dist y G.o ≤ B) (hz : dist z G.o ≤ B) (hl : -N ≤ F y)
    (hk : 0 ≤ K)
    (hu : F x ≤ K * (1 + dist x G.o)) :
    -(N + 2*B^2) ≤ F x ∧
    dist x G.o ≤ N + 2*B^2 + K*(1+B) + (K+1)^2/2 + B := by
  have hzy : dist z y ≤ B+B :=
    (dist_triangle z G.o y).trans (add_le_add hz ((dist_comm ..).le.trans hy))
  have low : -(N+2*B^2) + dist z x ^ 2 / 2 ≤ F x := by
    have h := hx.pay y
    unfold halfDist at h
    linear_combination h + hl + sq_le_sq' (show -(B+B) ≤ dist z y by
      linarith [dist_nonneg (x:=z) (y:=y)]) hzy / 2
  have move : dist x G.o ≤ dist z x + B :=
    (dist_triangle x z G.o).trans (add_le_add (dist_comm ..).le hz)
  constructor
  · exact le_trans (le_add_of_nonneg_right (by positivity)) low
  · linear_combination low + hu + (K+1) * move + (sq_nonneg (dist z x - (K+1))) / 2

theorem gather (hp : p.Projection) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ (m : I → Pick), (∀ i, (m i).OK) →
      (∃ y, dist y G.o ≤ B ∧ ∀ i, -1 ≤ p.hPick y (m i)) →
      (∃ z, dist z G.o ≤ B ∧ ∀ i, -1 ≤ p.vPick z (m i)) →
      ∃ x, p.Gather x m C := by
  obtain ⟨K,hk,u⟩ := p.pick_growth
  let N : ℝ := Fintype.card I
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let L := N + 2*B^2
  have hl : 0 ≤ L := by unfold L; positivity
  let D := L + N*K*(1+B) + (N*K+1)^2/2 + B
  have hd : 0 ≤ D := by unfold D; positivity
  let T := K*(1+D)
  have ht : 0 ≤ T := by unfold T; positivity
  have hnt : 0 ≤ N*T := by positivity
  refine ⟨D + (L + N*T) + (T + 1), by positivity, ?_⟩
  rintro m hm ⟨y, hy, hyy⟩ ⟨z, hz, hzz⟩
  obtain ⟨x,hx,gain⟩ := p.gain_pick hp m hm z
  have low : -N ≤ ∑ i, p.hPick y (m i) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hyy i)
  have high : (∑ i, p.hPick x (m i)) ≤ N*K*(1+dist x G.o) := by
    rw [mul_assoc]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (u x _ (hm i)).1)
  obtain ⟨low',dist'⟩ := prox_bound hx hy hz low (mul_nonneg hn hk) high
  change -L ≤ ∑ i, p.hPick x (m i) at low'
  change dist x G.o ≤ D at dist'
  have tu : K*(1+dist x G.o) ≤ T :=
    mul_le_mul_of_nonneg_left (by linarith only [dist']) hk
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · linarith only [dist',hl,hnt,ht]
  · intro i
    have hi := Finset.single_le_sum (fun j _ =>
      sub_nonneg.mpr ((u x _ (hm j)).1.trans tu)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hi
    linarith only [low',hi,hd,ht]
  · intro i
    have := (p.sPick_nonneg (hm i) (hm i) x).trans (gain i i)
    linarith only [this,hzz i,hd,hl,hnt,ht]
  · intro i j
    linarith only [gain i j,(u x _ (hm j)).2.trans tu,hzz j,hd,hl,hnt]

end OAI.NumberTheory.Langlands.BlochKato.SR.Ports
