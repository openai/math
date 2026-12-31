module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.MenuRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Snowfall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.WarmGrant

/-!
# The axioms of the menu, apart from the price inequality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node
variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

variable (d : Press B)

variable [VerticalSystem] [HaveSun] (S : Story.Schedule)

variable {d} {s s' : (d.raw E).stack} {x : (d.raw E).Path s}
variable {g : Grant s} {v : ℝ}

namespace Ready

omit [VerticalSystem] in
lemma good (rd : d.Ready) (e : d.Echoes x g) (hs : g.Sailed E d.U.f v) :
    (d.raw E).PathGood x := by
  obtain ⟨k,hk,w,tw,ev⟩ := hs
  refine ⟨w, ⟨_,tw⟩, fun t u ht hu => ?_⟩
  obtain ⟨m,em⟩ := e t ht
  obtain ⟨l,el⟩ := e u hu
  obtain ⟨o,eo⟩ := e 0 le_rfl
  refine ⟨max (max (t*k) (u*k)) (max m (max l o)), ?_⟩
  filter_upwards [ev,em,el,eo] with n run a b c p i
  have r := run (d.listener i) p.property
  have scan := rd.scans n i
  constructor
  · refine ⟨Drawer.inertia (s n), fun M N hM hN => ?_⟩
    simp only [max_le_iff] at hM hN
    dsimp only
    rw [a p i M hM.2.1,a p i N hN.2.1]
    exact scan.dist_sq ((d.L n).sensorRow _) (r.tame ht hM.1.1) (r.tame ht hN.1.1)
      (r.hot ht hM.1.1 hN.1.1)

  · intro M hM
    simp only [max_le_iff] at hM
    have h0 := (mul_nonneg ht hk).trans hM.1.1
    rw [rd.base p _ _ _ h0, a p i M hM.2.1, b p i M hM.2.2.1, c p i M hM.2.2.2]
    exact ⟨congrArg (d.mark n i _) (r.zero M),
      scan.rank ((d.L n).sensorRow _) (r.tame ht hM.1.1),
      (rd.shines 0 n i).snow (r.white ht hM.1.1),
      scan.dist_sq ((d.L n).sensorRow _) (r.tame ht hM.1.1) (r.tame hu hM.1.2)
        (r.travel ht hu hM.1.1 hM.1.2)⟩

open scoped SG

omit [VerticalSystem] in
lemma echoes_mul (rd : d.Ready)
    {y : (d.raw E).Path s'} {g' : Grant s'} {v'}
    (e : d.Echoes x g) (hs : g.Sailed E d.U.f v)
    (e' : d.Echoes y g') (hs' : g'.Sailed E d.U.f v') :
    d.Echoes (s := s ⋄₉ s') (fun p n i M t =>
      ((d.raw E).S p n i).act ((d.L n).sensorMul (s n) (s' n))
        (((d.raw E).S p n i).mul (x p n i M t) (y p n i M t))) (g.pair g') := by
  obtain ⟨k,-,_,-,ev⟩ := hs
  obtain ⟨k',-,_,-,ev'⟩ := hs'
  intro t ht
  obtain ⟨m,em⟩ := e t ht
  obtain ⟨m',em'⟩ := e' t ht
  refine ⟨max (max m m') (max (t*k) (t*k')), ?_⟩
  filter_upwards [ev,ev',em,em'] with n run run' a b p i M hM
  simp only [max_le_iff] at hM
  rw [a p i M hM.1.1, b p i M hM.1.2]
  exact (rd.scans n i).prod (s n) (s' n)
    ((run (d.listener i) p.property).tame ht hM.2.1)
    ((run' (d.listener i) p.property).tame ht hM.2.2)

variable {S} [TestAPI] [EvalRank]

theorem valid (rd : d.Ready) (cmp : (d.menu S E).Comparison) :
    (d.menu S E).Valid where
  hn_bound := d.hn_bound S
  ray_dist_zero := rd.ray_dist_zero S
  ray_dist := rd.ray_dist S
  good := by
    rintro _ _ _ ⟨_,e,-,_,hs⟩
    exact rd.good e hs
  zero s := by
    refine ⟨_,?_,Grant.paid_warmer ..,_,Grant.sailed_zero _ _ s⟩
    intro t _
    refine ⟨0, .of_forall fun n p i M hM => ?_⟩
    dsimp only
    rw [rd.base p _ _ _ hM, path, Grant.warmer, mul_zero, add_zero]
    rfl
  scale := by
    rintro _ _ _ ⟨_,e,hp,_,hs⟩ r hr
    refine ⟨_,?_,hp.dil hr,_,hs.dil hr.le⟩
    intro t ht
    dsimp only
    rw [mul_comm r t]
    exact e _ (mul_nonneg ht hr.le)
  mul := by
    rintro _ _ _ _ _ _ ⟨_,e,hp,_,hs⟩ ⟨_,e',hp',_,hs'⟩
    exact ⟨_,rd.echoes_mul e hs e' hs',hp.pair hp',_,hs.pair hs'⟩
  comparison := cmp

end Ready
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
