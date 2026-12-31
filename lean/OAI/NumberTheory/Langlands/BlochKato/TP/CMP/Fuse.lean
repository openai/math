module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve.CurveJoint
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Song

/-!
# Sibling welds

From fabric hypotheses on a split (a coupon and H⁰-lifting),
attaching curve squares to raw siblings
(no change of root here).
Consequently Laurent, principal parts gluing and depth reflection.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {F : Coef → Fabric R (Paint K)} {W : Nominal R} {B : Album W}
variable {A : Affix F B}
variable {X : Fan}

namespace Fan.Cut

structure Fuse (F : Fabric R (Paint K)) (c : X.Cut) (g : Holes) : Prop where
  valid : Coupon F (X.cut K) (c.l.cut K) (c.r.cut K) (c.m.cut K) (drip K X.root g)
  lift : ∃ T, ∀ d, charge d ≤ T →
    ∀ u : F.To (c.l.cut K) (-drip K X.root d) (c.m.cut K) (-drip K X.root d),
      Function.Surjective (u.map.cycles 0)

end Fan.Cut

namespace Affix.Credible

open Fan

variable (a : A.Credible)

variable {M : Coef} {g : Holes} {c : X.Cut}
variable (j : c.Fuse (F M) g)
include a j

lemma weld :
    Port.Weld ((A.uncoloredAt X).port M) ((A.uncoloredAt c.l).port M)
      ((A.uncoloredAt c.r).port M) ((A.uncoloredAt c.m).port M)
      (A.plain M (test_mono c.l_le)) (A.plain M (test_mono c.r_le))
      (A.plain M (test_mono c.le_l)) (A.plain M (test_mono c.le_r)) (drip K X.root g) where
  coupon := j.valid
  fee := Pegs.drip X.rooted _
  tl hd := ⟨_, a.place_fits _ _ _ _ hd⟩
  tr hd := ⟨_, a.place_fits _ _ _ _ hd⟩
  lm hd := ⟨_, a.place_fits _ _ _ _ hd⟩
  rm hd := ⟨_, a.place_fits _ _ _ _ hd⟩

omit j in
private lemma bijStamp (M X) :
    Function.Bijective (fun x => (⟨_, (a.on M X).cycle x⟩ : (A.Z M X).cycles 0)) :=
  ⟨fun _ _ h => (a.on M X).mono (congrArg Subtype.val h), fun y => by
    obtain ⟨x,hx⟩ := show (y : A.Z M X) ∈ (A.stamp M X).range from
      (a.on M X).range.symm ▸ y.prop
    exact ⟨x,Subtype.ext hx⟩⟩

lemma weld_glob : Solder
    (B.plain M (test_mono c.l_le)).glob (B.plain M (test_mono c.r_le)).glob
    (B.plain M (test_mono c.le_l)).glob (B.plain M (test_mono c.le_r)).glob := by
  apply ((a.weld j).solder.cycles 0).transfer _ _ _ _ (a.bijStamp ..)
    (a.bijStamp ..).1 (a.bijStamp ..).1 (a.bijStamp ..).1 <;>
      exact fun x => Subtype.ext ((a.plain_sync M _).stamp x).symm

lemma weld_reg {d x} (p : (B.plain M (test_mono c.l_le)).glob x ∈ (B.fil M _).reg d)
    (q : (B.plain M (test_mono c.r_le)).glob x ∈ (B.fil M _).reg d) :
    x ∈ (B.fil M X.test).reg (d-g) := by
  rw [((A.uncoloredAt _).on a _).reg_iff, ← (a.plain_sync M _).stamp] at p q
  rw [((A.uncoloredAt _).on a _).reg_iff]
  change _ ∈ Fog.strand _ _
  rw [map_sub, neg_sub, sub_eq_add_neg, add_comm]
  exact (a.weld j).reflect (Pegs.drip X.rooted d).neg _ p q

lemma weld_lift : ∃ T, ∀ d, charge d ≤ T →
    (B.fil M c.m.test).reg d ≤
      ((B.fil M c.l.test).reg d).map (B.plain M (test_mono c.le_l)).glob := by
  obtain ⟨T,h⟩ := j.lift
  refine ⟨T,fun d hd x hx => ?_⟩
  have l := (A.uncoloredAt c.l).on a M
  have m := (A.uncoloredAt c.m).on a M
  obtain ⟨y,hy⟩ := (m.cycleEquiv d).surjective ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := h d hd (a.toAt (A.uncoloredAt c.m) (A.uncoloredAt c.l) M c.le_l _) y
  refine ⟨l.cycleRead d z,l.cycleRead_mem _,?_⟩
  erw [(a.plain_sync M _).cycle l m (a.over _ _ _ c.le_l d)]
  exact congrArg Subtype.val hy

lemma fuse_joint (b : B.Basic) :
    Curve.Joint (B.fil M X.test) (B.fil M c.l.test) (B.fil M c.r.test) (B.fil M c.m.test)
      (B.plain M (test_mono c.l_le)) (B.plain M (test_mono c.r_le))
      (B.plain M (test_mono c.le_l)) (B.plain M (test_mono c.le_r)) g where
  ga := b.good ..
  gb := b.good ..
  gc := b.good ..
  gd := b.good ..
  comm v x := by
    have h := (b.plain_comp M (test_mono c.le_l) (test_mono c.l_le)).symm.trans
      (b.plain_comp M (test_mono c.le_r) (test_mono c.r_le))
    exact congrArg (fun f => f.loc v x) h
  fp _ _ := b.plain_tail M _ _ _ (.inl rfl)
  fq _ _ := b.plain_tail M _ _ _ (.inl rfl)
  fl _ _ := b.plain_tail M _ _ _ (.inl rfl)
  fr _ _ := b.plain_tail M _ _ _ (.inl rfl)
  weld := a.weld_glob j
  reflect := a.weld_reg j
  lift := a.weld_lift j

lemma fuse_switch (b : B.Basic) {α : Dye M} (ha : α.Action) :
    Curve.Joint (B.fil M X.test) (B.fil M c.l.test) (B.fil M c.r.test) (B.fil M c.m.test)
      (B.switch α (test_mono c.l_le)) (B.switch α (test_mono c.r_le))
      (B.switch α (test_mono c.le_l)) (B.switch α (test_mono c.le_r)) g := by
  rw [b.switch_same ha (test_mono c.l_le) rfl,
      b.switch_same ha (test_mono c.r_le) rfl,
      b.switch_same ha (test_mono c.le_l) rfl,
      b.switch_same ha (test_mono c.le_r) rfl]
  exact a.fuse_joint j b

variable {α : Dye M} {S : Finset VPlace} {h : ℝ}
  (s : Scene S h) (ha : α.Good S) (b : B.Operates) (sh : X.Short h)
include s ha b sh

omit a j in
private lemma photo (c : X.Cut) :
    Curve.Photo (B.fil M X.test) (B.fil M c.l.test) (B.fil M c.r.test) (B.fil M c.m.test)
      (B.switch α (test_mono c.l_le)) (B.switch α (test_mono c.r_le))
      (B.switch α (test_mono c.le_l)) (B.switch α (test_mono c.le_r)) S
      (B.send S α c.l_le) (B.send S α c.r_le)
      (B.send S α c.le_l) (B.send S α c.le_r) where
  p_mk := b.send_mk s ha (c.short_l sh) _
  q_mk := b.send_mk s ha (c.short_r sh) _
  l_mk := b.send_mk s ha (c.short_m sh) _
  r_mk := b.send_mk s ha (c.short_m sh) _

omit a j ha b sh in
private lemma scene_ne : S.Nonempty := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  exact ⟨_, s.arch v⟩

lemma fuse_parts (support : Here S g) :
    Solder (B.send S α c.l_le) (B.send S α c.r_le)
      (B.send S α c.le_l) (B.send S α c.le_r) :=
  (a.fuse_switch j b.toBasic ha.toAction).parts support (scene_ne s) (photo s ha b sh c)

omit s ha b sh j in
lemma injective_pour (d : Holes) (here : Here S d)
    (cold : Subsingleton ((Hold (F M) (X.cut K) X.root d).cycles 0)) :
    Function.Injective (B.pour S M X d) := by
  intro x y e
  obtain ⟨z,hz⟩ := (a.feed_exact (A.uncoloredAt X) M here (x-y)).mp (by rw [map_sub,e,sub_self])
  exact sub_eq_zero.mp (by rw [←hz, cold.elim z 0, map_zero])

lemma fuse_range (support : Here S g)
    (d t : Holes) (low : t ≤ d-g) (here : Here S d)
    (cold : Subsingleton ((Hold (F M) (c.m.cut K) c.m.root d).cycles 0))
    (x : B.p S M X)
    (l : B.send S α c.l_le x ∈ (B.pour S M c.l d).range)
    (r : B.send S α c.r_le x ∈ (B.pour S M c.r d).range) :
    x ∈ (B.pour S M X t).range :=
  (a.fuse_switch j b.toBasic ha.toAction).range support (scene_ne s) (photo s ha b sh c)
    d t low (a.injective_pour d here cold) x l r

end Affix.Credible

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
