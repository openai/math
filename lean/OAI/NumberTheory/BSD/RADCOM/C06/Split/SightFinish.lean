module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Sight
import OAI.NumberTheory.BSD.RADCOM.C06.Split.SightAPI

/-!
# Retention from coupled sights
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split.Sight.Coupled
open Coh Sheet OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {W : Coh} {p : Scale} {u : ℕ → W.G.Cut}
  {B C D P Q : W.C.Ob} {L : Sight B} {R : Sight C} {x x' y y' : W.G.Cut}
  (h : L.Coupled R D u p)
include h

lemma old (hx : W.Reg P x) :
    Match L R p P (x * (gen B).full) (x * (gen C).full) := by
  refine ⟨h.left.old hx, h.right.old hx, ?_⟩
  rw [funext (h.left.old_view hx), funext (h.right.old_view hx)]

lemma bot (a : W.Bundle P) : Match L R p P ⊥ ⊥ := by simpa using h.old a.reg_bot

lemma inf (m : Match L R p P x y) (k : Match L R p P x' y') :
    Match L R p P (x ⊓ x') (y ⊓ y') := by
  refine ⟨h.left.inf m.left k.left, h.right.inf m.right k.right, ?_⟩
  rw [h.left.view_inf m.left k.left, h.right.view_inf m.right k.right]
  exact m.near.inf k.near

lemma sup (m : Match L R p P x y) (k : Match L R p P x' y') :
    Match L R p P (x ⊔ x') (y ⊔ y') := by
  refine ⟨h.left.sup m.left k.left, h.right.sup m.right k.right, ?_⟩
  rw [h.left.view_sup m.left k.left, h.right.view_sup m.right k.right]
  exact m.near.sup k.near

lemma match_left (a : W.Bundle P) (m : Match L R p Q x y) :
    Match L R p (P*Q) ((gen P).full * x) ((gen P).full * y) := by
  refine ⟨h.left.left a m.left, h.right.left a m.right, ?_⟩
  refine m.near.of_lipschitz (gen P).rk_nonneg fun n ↦ ?_
  rw [h.left.view_left a m.left, h.right.view_left a m.right, ← Cut.dist_eq, ← Cut.dist_eq,
    Cut.dist_mul_left le_rfl (h.left.reg_view m.left n).le (h.right.reg_view m.right n).le]
  exact le_rfl

lemma match_map {g} (i : W.Integral P Q g) (m : Match L R p P x y) :
    Match L R p Q ((g * (gen B).id).map x) ((g * (gen C).id).map y) := by
  refine ⟨h.left.map i m.left, h.right.map i m.right, ?_⟩
  refine m.near.of_lipschitz zero_le_one fun n ↦ ?_
  rw [h.left.view_map i m.left, h.right.view_map i m.right, one_mul, ← Cut.dist_eq, ← Cut.dist_eq]
  exact Arr.dist_map_le ..

lemma liftPair (m : (L.retain R p).Keep P x) (k : (L.retain R p).Keep P x') (l : x ≤ x') :
    ∃ y y', Match L R p P x y ∧ Match L R p P x' y' ∧ L.Window P x x' ∧ R.Window P y y' := by
  obtain ⟨y, m⟩ := m
  obtain ⟨z, n⟩ := k
  have u := h.sup m n
  rw [sup_eq_right.mpr l] at u
  exact ⟨y, y ⊔ z, m, u, ⟨m.left, n.left, l⟩, ⟨m.right, u.right, le_sup_left⟩⟩

variable [W.Strict] [W.Metric]

lemma compare_law (m : Match L R p P x y) (k : Match L R p P x' y')
    (v : L.Window P x x') (w : R.Window P y y') :
    cellLaw (P*B) x x' = cellLaw (P*C) y y' :=
  (h.exLeft.profile v).compare (h.exRight.profile w)
    (h.degLaw (h.left.bundle v.lo)) m.near k.near

lemma compare_low (m : Match L R p P x y) :
    cellLaw (P*B) ⊥ x = cellLaw (P*C) ⊥ y :=
  h.compare_law (h.bot (h.left.bundle m.left)) m (h.left.low m.left) (h.right.low m.right)

lemma compare_peak (m : Match L R p P x y) (k : Match L R p P x' y')
    (v : L.Window P x x') (w : R.Window P y y') (t) :
    Match L R p P (peak (P*B) x x' t) (peak (P*C) y y' t) :=
  ⟨h.left.opt v.lo v.hi v.le t, h.right.opt w.lo w.hi w.le t,
   (h.exLeft.profile v).near_peak (h.exRight.profile w) (h.degLaw (h.left.bundle v.lo))
    m.near k.near (h.exLeft.peak_view v t) (h.exRight.peak_view w t)⟩

lemma deg_eq (m : Match L R p P x y) : W.deg (P*B) x = W.deg (P*C) y := by
  rw [← moment_low (h.left.reg m.left), h.compare_low m, moment_low (h.right.reg m.right)]

lemma len_eq (m : Match L R p P x y) : len x = len y := by
  rw [← mass_low (h.left.reg m.left), h.compare_low m, mass_low (h.right.reg m.right)]

lemma dist_eq (m : Match L R p P x y) (k : Match L R p P x' y') :
    dist x x' = dist y y' := by
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub,
    h.len_eq (h.inf m k), h.len_eq (h.sup m k)]

/-! ## Closedness -/

lemma match_limit (a : L.Sees P x) (b : R.Sees P y) {X Y : ℕ → W.G.Cut}
    (m : ∀ i, Match L R p P (X i) (Y i))
    (lx : Tendsto X atTop (𝓝 x)) (ly : Tendsto Y atTop (𝓝 y)) :
    Match L R p P x y := by
  refine ⟨a, b, .of_d1_pre (.of_forall_pos fun ε he ↦ ?_)⟩
  have t := ((tendsto_const_nhds (x := x)).dist lx).add (ly.dist (tendsto_const_nhds (x := y)))
  rw [dist_self, dist_self, add_zero] at t
  obtain ⟨i, hi⟩ := (t.eventually (gt_mem_nhds he)).exists
  have le : dist x (X i) + dist (Y i) y ≤ ε := hi.le
  refine (m i).near.d1_pre.of_sub_le fun n ↦ ?_
  rw [← Cut.dist_eq, ← Cut.dist_eq, sub_zero, sub_le_iff_le_add]
  refine (dist_triangle4 _ (L.view P (X i) n) (R.view P (Y i) n) _).trans ?_
  rw [h.exLeft.dist_view a (m i).left, h.exRight.dist_view (m i).right b]
  unfold Scale.mul
  linarith [mul_le_mul_of_nonneg_right le (p.mass_pos n).le]

lemma closed (a : W.Bundle P) :
    IsClosed {z : W.G.Cut × ℝ | (L.retain R p).Keep P z.1 ∧ z.2 ≤ W.deg (P*B) z.1} := by
  apply IsSeqClosed.isClosed
  intro X x hx lx
  choose Y m using show ∀ i, ∃ y, Match L R p P (X i).1 y from fun i ↦ (hx i).1
  have cy : CauchySeq Y := by
    refine Metric.cauchySeq_iff.mpr fun ε he ↦ ?_
    obtain ⟨N, k⟩ := Metric.cauchySeq_iff.mp lx.fst_nhds.cauchySeq ε he
    exact ⟨N, fun i hi j hj ↦ (h.dist_eq (m i) (m j)).symm.trans_lt (k i hi j hj)⟩
  obtain ⟨y, -, ly⟩ := IicComplete.complete (gen (P*C)).full _ cy
    (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem
      (fun i _ ↦ (h.right.reg (m i).right).le))))
  change Tendsto Y atTop (𝓝 y) at ly
  have l := (h.left.closed a).mem_of_tendsto lx
    (.of_forall fun i ↦ ⟨(m i).left, (hx i).2⟩)
  have r := (h.right.closed a).mem_of_tendsto (ly.prodMk_nhds lx.snd_nhds)
    (.of_forall fun i ↦ ⟨(m i).right, (hx i).2.trans_eq (h.deg_eq (m i))⟩)
  exact ⟨⟨y, h.match_limit l.1 r.1 m lx.fst_nhds ly⟩, l.2⟩

/-! ## Grid -/

omit [W.Metric] in
lemma rectangle (a : L.Sees P x) {z} (m : Match L R p Q y z) :
    L.Sees (P*Q) (rect B P Q x y) ∧
      p.Near (L.view (P*Q) (rect B P Q x y)) (mixed L R P Q x z) := by
  have l := h.left.insert_cyl a (h.left.bundle m.left)
  have k := h.match_left (h.left.bundle a) m
  refine ⟨h.left.inf l k.left, ?_⟩
  rw [rect, h.left.view_inf l k.left]
  exact (Scale.Near.refl _ _).inf k.near

lemma grid (v : L.Window P x x') (m : (L.retain R p).Keep Q y) (k : (L.retain R p).Keep Q y')
    (le : y ≤ y') :
    cellLaw (P*Q*B) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') =
      cellLaw (P*B) x x' * cellLaw (Q*B) y y' := by
  obtain ⟨z, z', a, b, l, r⟩ := h.liftPair m k le
  obtain ⟨s, sn⟩ := h.rectangle v.lo b
  obtain ⟨t, tn⟩ := h.rectangle v.hi a
  obtain ⟨e, en⟩ := h.rectangle v.hi b
  have w : L.Window (P*Q) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') :=
    ⟨h.left.sup s t, e, sup_le (inf_le_inf (cyl_mono v.le) le_rfl)
      (inf_le_inf le_rfl (mul_le_mul' le_rfl le))⟩
  rw [h.compare_law a b l r]
  refine (h.exLeft.profile w).compare (h.mixed_profile v r)
    (h.degLaw (h.left.bundle e)) ?_ en
  rw [h.left.view_sup s t]
  exact sn.sup tn

lemma good : (L.retain R p).Good where
  anchor := h.left.anchor
  slope := h.left.slope
  bundle := by rintro _ _ ⟨_, a⟩; exact h.left.bundle a.left
  reg := by rintro _ _ ⟨_, a⟩; exact h.left.reg a.left
  old hx := ⟨_, h.old hx⟩
  inf := by rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, h.inf a b⟩
  sup := by rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, h.sup a b⟩
  left a := by rintro ⟨_, b⟩; exact ⟨_, h.match_left a b⟩
  map g := by rintro ⟨_, b⟩; exact ⟨_, h.match_map g b⟩
  closed := h.closed
  opt m k l t := by
    obtain ⟨_, _, a, b, v, w⟩ := h.liftPair m k l
    have d := h.left.box v
    have o := d.opt t
    exact ⟨⟨_, o.1.2⟩, ⟨_, h.compare_peak a b v w t⟩, (d.seg.opt_interval _).mpr o⟩
  grid := by rintro _ _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ l; exact h.grid ⟨a.left, b.left, l⟩

end OAI.NumberTheory.BSD.RADCOM.Split.Sight.Coupled

namespace OAI.NumberTheory.BSD.RADCOM.Split

public theorem sightTheory : SightTheory where
  apply h := ⟨h.exLeft.scales, h.exRight.scales, h.good⟩

end OAI.NumberTheory.BSD.RADCOM.Split
