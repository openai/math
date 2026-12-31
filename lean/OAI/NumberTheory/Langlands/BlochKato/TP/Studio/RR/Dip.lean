module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Warm
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
A link W to a smaller rectangular system V pays prescribed costs on two
axes, respects pullback, and is constrained by rectangular tests.

Then on the four-face quotient of W, at fixed spectator stage, V already
surjects. This is the near-full jaw argument again, but compared with
critical rectangles of W. The transfer of lengths applies to arbitrary
images killing W faces; no assumption on duality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

structure Fall (t u : Weight) (e : Chair) (a b : ℝ) : Prop where
  i : t.w e.i = u.w e.i + a
  j : t.w e.j = u.w e.j + b
  other : ∀ k, k ∉ e.list → t.w k = u.w k
  fee : t.c = u.c
  ref : t.b = u.b

open Pebble

variable {t u : Weight} {e : Chair} {a b : ℝ} {P : Type*} [AddCommGroup P] [Fuel P]

namespace Fall

theorem wi (h : Fall t u e a b) (B : Box P) :
    (t.atBox B).w e.i = (u.atBox B).w e.i + a := by
  rw [Weight.atBox_w, Weight.atBox_w, h.i]
  abel

theorem wj (h : Fall t u e a b) (B : Box P) :
    (t.atBox B).w e.j = (u.atBox B).w e.j + b := by
  rw [Weight.atBox_w, Weight.atBox_w, h.j]
  abel

theorem di (h : Fall t u e a b) (p : P) : debt u e.i p = debt t e.i p + a := by
  rw [debt,debt,h.i]; ring

theorem dj (h : Fall t u e a b) (p : P) : debt u e.j p = debt t e.j p + b := by
  rw [debt,debt,h.j]; ring

theorem same (h : Fall t u e a b) (B : Box P) :
    (u.atBox B).coeff e.list = (t.atBox B).coeff e.list := by
  symm
  refine Weight.coeff_congr _ h.fee h.ref (fun k hk => ?_)
  rw [Weight.atBox_w,Weight.atBox_w,h.other k hk]

end Fall

variable [Lattice P] [Banks P] {E : Point} {A F : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]

structure Dip (t : Weight) (W : Box P → Pebble E A)
    (u : Weight) (V : Box P → Pebble E A)
    (e : Chair) (test : P → P → Prop) (a b : ℝ) : Prop where
  rwW : Rect t W
  rwV : Rect u V
  fall : Fall t u e a b
  fireL : Fires test a
  fireR : Fires (Function.swap test) b
  sub : ∀ B, V B ≤ W B
  pull : ∀ {B C}, B ≤ C → W B ⊓ V C = V B
  hit : ∀ {x y}, Left x → Left y → test x y → ∀ B, V B ≤ pane W B e.i e.j x y

namespace Dip

variable {W V : Box P → Pebble E A} {test : P → P → Prop} (g : Dip t W u V e test a b)
  {D B S T : Box P} {f : A →ₗ[E.R] F}
include g

theorem low (l : Low t e D) : Low u e D := by
  intro k hk
  rcases Chair.cases hk with rfl|rfl
  · rw [g.fall.di]; exact add_nonneg (l _ hk) g.fireL.1.le
  rw [g.fall.dj]; exact add_nonneg (l _ hk) g.fireR.1.le

theorem more_kills (kills : Kills W f e D S) : Kills V f e D S :=
  fun out thin => bot_unique ((send_mono f (g.sub _)).trans (kills out thin).le)

variable [IsOrderedAddMonoid P] [Flowing P]
  {x y z : P} {C : Box P}
  (kills : Kills W f e D S) (base : Base e D C) (oc : Out e C S) (l : Level u e C)

include l in
omit [IsOrderedAddMonoid P] [Flowing P] in
private theorem grid_w :
    (t.atBox C).w e.i = a ∧ (t.atBox C).w e.j = b := by
  rw [g.fall.wi,g.fall.wj,l _ e.hi,l _ e.hj,zero_add,zero_add]; exact ⟨rfl,rfl⟩

-- Read one thin y probe, after raising x by its forced penalty.
include oc l in
private theorem price (hx : Left x) (hy : Left y) :
    gap (W (grid e C x y)) (W (grid e C x 0)) =
      (a + mass x) * mass y * (t.atBox S).coeff e.list := by
  obtain ⟨i,j⟩ := g.grid_w l
  have ni : 0 ≤ (t.atBox C).w e.i + mass x :=
    add_nonneg (i.symm ▸ g.fireL.1.le) (money hx.nn)
  have nj := g.fireR.1.le.trans j.ge
  have cut : cut (grid e C x y) e.j y = grid e C x 0 := by
    simpa using grid_cutR e C x 0 y
  rw [gap, inf_eq_right.mpr (by rw [← cut]; exact g.rwW.below hy.nn),
    g.rwW.len, g.rwW.len,grid_vol oc ni (add_nonneg nj (money hy.nn)),
    grid_vol oc ni (by simpa using nj),map_zero,i]
  ring

include oc l in
private theorem gain (hx : Left x) (hy : Left y) :
    gap (V (grid e C x y)) (W (grid e C x 0)) =
      mass x * mass y * (t.atBox S).coeff e.list := by
  have cut : cut (grid e C x y) e.j y = grid e C x 0 := by
    simpa using grid_cutR e C x 0 y
  have ni := add_nonneg (l _ e.hi).ge (money hx.nn)
  have nj := (l _ e.hj).ge
  rw [gap,inf_comm,g.pull (by rw [← cut]; exact cut_le hy.nn),
    g.rwV.len,g.rwV.len,grid_vol oc ni (add_nonneg nj (money hy.nn)),
    grid_vol oc ni (by simpa using nj), map_zero, l _ e.hi,l _ e.hj,g.fall.same S]
  ring

include kills base oc l

private theorem probe (hx : Left x) (hy : Left y) (hz : Left z) (pen : test z y) :
    gap (send f (W (grid e C x y))) (send f (V (grid e C (x+z) y))) ≤
      (a - mass z)*mass y*(t.atBox S).coeff e.list := by
  let N := W (grid e C (x+z) 0)
  let U := W (grid e C x y)
  let R := V (grid e C (x+z) y)
  have bot : send f N = ⊥ := kills (grid_out.trans oc)
    ⟨_,e.hj,false,by rw [grid_j,add_zero,base.left e.hj]⟩
  have read : R ≤ U ⊔ N := by
    have h := g.hit hz hy pen (grid e C (x+z) y)
    have cut : cut (grid e C (x+z) y) e.j y = grid e C (x+z) 0 := by
      simpa using grid_cutR e C (x+z) 0 y
    rwa [pane,cut,grid_cutL] at h
  have claim : gap U (R ⊔ N) = gap U N - gap R N := by
    have eq : U ⊔ (R ⊔ N) = U ⊔ N := le_antisymm
      (sup_le le_sup_left (sup_le read le_sup_right)) (sup_le_sup le_rfl le_sup_right)
    rw [gap_eq, gap_eq, gap_eq, eq]
    ring
  change gap (send f U) (send f R) ≤ _
  nth_rw 1 [← sup_bot_eq (send f R)]
  rw [← bot, ← send_sup]
  apply (send_gap ..).trans
  have nw : W (grid e C x 0) ≤ N := by
    rw [← grid_cutL _ _ _ _ z]; exact g.rwW.below hz.nn
  rw [claim]
  unfold U R N
  rw [g.gain oc l (hx.add hz) hy,map_add]
  refine (sub_le_sub (gap_anti_right nw _) le_rfl).trans ?_
  rw [g.price oc l hx hy]
  exact le_of_eq (by ring)

private theorem spray (wide : Wide2 u e D T) (ot : Out e T S)
    (hx : Left x) {δ : ℝ}
    (sy : Spray (fun y => ∃ z, Left z ∧ mass z = a-δ ∧ Apart z 0 ∧ test z y) y) :
    gap (send f (W (grid e C x y))) (send f (V T)) ≤ δ*mass y*(t.atBox S).coeff e.list := by
  induction sy with
  | @tip y hy hz =>
    obtain ⟨z,lz,ez,_,pen⟩ := hz
    apply (gap_anti_right (g.rwV.onto (g.more_kills kills) wide ot
      ((grid_out (x := x+z) (y := y)).trans oc)) _).trans
    simpa only [ez, sub_sub_cancel] using g.probe kills base oc l hx hy lz pen
  | @pair y z d _ _ h k =>
    have nj := g.fireR.1.le.trans (g.grid_w l).2.ge
    rw [g.rwW.joinR nj d,send_sup,map_add,mul_add,add_mul]
    apply le_trans _ (add_le_add h k)
    generalize send f (V T) = P
    -- subadditivity in first
    have p := gap_sup_add_gap_inf (send f (W (grid e C x y))) (send f (W (grid e C x z))) P P
    rw [sup_idem] at p
    exact (le_add_of_nonneg_right (gap_nonneg _ _)).trans p

omit base oc l

open Filter Topology in
theorem spans (low : Low t e D) (wide : Wide2 u e D T)
    (ot : Out e T S) (out : Out e B S) :
    send f (W B) ≤ send f (V T) := by
  obtain ⟨C,oc,base,l⟩ := get_level (g.low low) S
  obtain ⟨x,lx,ex⟩ := get_side (P := P) false (low _ e.hi)
  rw [← gap_nonpos]
  let price δ := δ * debt t e.j (D e.j) * (t.atBox S).coeff e.list
  have p0 : price 0 = 0 := by simp [price]
  rw [← p0]
  have cont : Continuous price := by unfold price; fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0)) ?_
  filter_upwards [Ioc_mem_nhdsGT g.fireL.1] with δ d
  obtain ⟨y,ey,sy⟩ := g.fireL.2 δ d.1 d.2 _ (side_zero false) _ (low _ e.hj)
  obtain ⟨wi,wj⟩ := g.grid_w l
  have wt := base.grid_wide (g.fireL.1.le.trans wi.ge) (g.fireR.1.le.trans wj.ge)
    lx sy.left ex.ge ey.ge
  unfold price; rw [← ey]
  exact (gap_mono_left (g.rwW.onto kills wt (grid_out.trans oc) out) _).trans
    (g.spray kills base oc l wide ot lx sy)

end Dip
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
