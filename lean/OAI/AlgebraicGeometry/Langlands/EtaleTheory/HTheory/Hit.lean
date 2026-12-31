module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Ground
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Hit calculus

A hit of an ideal by a class requires a witness modification such that
the pulled-back ideal is stamped and the stamp computes the class.

The ideal is allowed to be a unit; no effectiveness conditions are
required. Calculations after further modification are compatible with this
definition, permitting unrestricted pullback (within proper objects).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d n : ℕ}
variable {X Y Z : Over (spec K)}


def Realizes (d : ℕ) (I : QIdeal X.left) (x : T.H X (2*d)) : Prop :=
  ∃ s : Stamp X.left, s.ideal = I ∧ x = (T.H X).pow (T.c _ s.L.cls) d

def Hit (d : ℕ) (I : QIdeal X.left) (x : T.H X (2*d)) : Prop :=
  ∃ (Y : Over (spec K)) (q : Y ⟶ X),
    Proper Y.hom ∧ IsoOver q.left I.good ∧
    T.Realizes d (I.pull q.left) (T.pull q _ x)

variable {T} {I J : QIdeal X.left} {x y : T.H X (2*d)}

lemma Realizes.hit (r : T.Realizes d I x) (hp : Proper X.hom) : T.Hit d I x :=
  ⟨X, 𝟙 X, hp, IsoOver.id _, by rw [pull_id_apply]; exact r⟩

lemma hit_one (hd : 0 < d) (hp : Proper X.hom) : T.Hit d (X := X) 1 0 := by
  apply Realizes.hit _ hp
  have hs := Stamp.ideal_one (X := X.left)
  exact ⟨_, hs, by rw [Stamp.cls_eq_zero _ hs, map_zero, GAlg.pow_zero_of_pos _ hd]⟩

namespace EtaleLaws
variable (h : T.EtaleLaws)
include h

lemma pull_realizes (hp : Proper X.hom) (hp' : Proper Y.hom) (f : Y ⟶ X)
    (r : T.Realizes d I x) : T.Realizes d (I.pull f.left) (T.pull f _ x) := by
  obtain ⟨s, rfl, rfl⟩ := r
  exact ⟨s.pull f.left, rfl, by rw [GAlg.Hom.map_pow, h.pull_c hp' hp]; rfl⟩

lemma pull_hit (hp : Proper X.hom) (hp' : Proper Y.hom) (f : Y ⟶ X)
    (r : T.Hit d I x) : T.Hit d (I.pull f.left) (T.pull f _ x) := by
  obtain ⟨Z, p, hz, ho, hr⟩ := r
  obtain ⟨W, i, q, hw, e, sq⟩ := base_square (proper_map hz hp p) f hp'
  refine ⟨W, q, hw, by rw [good_pull]; exact ho.base sq, ?_⟩
  rw [← QIdeal.pull_comp, ← pull_comp_apply, ← e, ← sq.w, pull_comp_apply, QIdeal.pull_comp]
  exact h.pull_realizes hz hw i hr

lemma common_witness (hp : Proper X.hom) (r : T.Hit d I x) (s : T.Hit d J y) :
    ∃ (Y : Over (spec K)) (q : Y ⟶ X), Proper Y.hom ∧ IsoOver q.left (I.good ∩ J.good) ∧
      T.Realizes d (I.pull q.left) (T.pull q _ x) ∧ T.Realizes d (J.pull q.left) (T.pull q _ y) := by
  obtain ⟨Z, p, hz, hp', hr⟩ := r
  obtain ⟨Y, q, hy, hq, hs⟩ := h.pull_hit hp hz p s
  refine ⟨Y, q ≫ p, hy, (hp'.mono Set.inter_subset_left).comp (hq.mono ?_), ?_, ?_⟩
  · rw [good_pull]
    exact Set.preimage_mono Set.inter_subset_right
  · rw [pull_comp_apply]
    exact h.pull_realizes hz hy q hr
  · rw [pull_comp_apply]
    exact hs

omit h in
lemma exists_defines (hp : Proper X.hom) (I : QIdeal X.left) :
    ∃ (Y : Over (spec K)) (j : Y ⟶ X), Proper Y.hom ∧ I.Defines j.left :=
  ⟨Over.mk _, Over.homMk _ rfl, I.defines_zeros.closedImm.finiteMap.proper.comp hp,
    I.defines_zeros⟩

lemma stamp_disjoint (hp : Proper X.hom) (s t : Stamp X.left)
    (hst : Disjoint s.ideal.vanishing t.ideal.vanishing) :
    (T.H X).cup rfl (T.c X s.L.cls) (T.c X t.L.cls) = 0 := by
  obtain ⟨Y, j, hy, hj⟩ := exists_defines hp t.ideal
  have hi : Set.range (ptMap j.left) ⊆ s.ideal.good := by
    rw [image_defines hj]
    exact fun _ ht hs => Set.disjoint_left.mp hst hs ht
  apply h.support hp hy hj
  rw [h.pull_c hy hp, s.pull_cls_eq_zero _ hi, map_zero]

lemma add_realizes (hp : Proper X.hom) (hd : 0 < d)
    (rx : T.Realizes d I x) (ry : T.Realizes d J y)
    (hij : Disjoint I.vanishing J.vanishing) : T.Realizes d (I*J) (x+y) := by
  obtain ⟨s, rfl, rfl⟩ := rx
  obtain ⟨t, rfl, rfl⟩ := ry
  refine ⟨s.mul t, s.ideal_mul t, ?_⟩
  rw [← (T.H X).pow_add (h.stamp_disjoint hp s t hij) hd, ← map_add]
  rfl

lemma add_hit (hp : Proper X.hom) (hd : 0 < d)
    (rx : T.Hit d I x) (ry : T.Hit d J y)
    (hij : Disjoint I.vanishing J.vanishing) : T.Hit d (I*J) (x+y) := by
  obtain ⟨Y, q, hy, hq, r, s⟩ := h.common_witness hp rx ry
  refine ⟨Y, q, hy, by rwa [good_mul], ?_⟩
  rw [pull_mul, map_add]
  refine h.add_realizes hy hd r s ?_
  rw [vanishing_pull, vanishing_pull]
  exact Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hij hs ht

variable {ι : Type*}

omit h in
lemma good_product (w : Finset ι) (I : ι → QIdeal X.left) (x : X.left.Pt) :
    x ∈ (∏ i ∈ w, I i).good ↔ ∀ i ∈ w, x ∈ (I i).good := by
  classical
  induction w using Finset.induction_on with
  | empty => simp [QIdeal.one_eq_top]
  | @insert i w hi ih => rw [Finset.prod_insert hi, good_mul, Set.mem_inter_iff, ih,
      Finset.forall_mem_insert]

lemma sum_hit (hp : Proper X.hom) (hd : 0 < d)
    (w : Finset ι) {I : ι → QIdeal X.left} {x : ι → T.H X (2*d)}
    (r : ∀ i, T.Hit d (I i) (x i))
    (djt : Pairwise (fun i j => Disjoint (I i).vanishing (I j).vanishing)) :
    T.Hit d (∏ i ∈ w, I i) (∑ i ∈ w, x i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using (hit_one (T := T) hd hp)
  | @insert i w hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine h.add_hit hp hd (r i) ih (Set.disjoint_left.mpr fun a ha => ?_)
    exact (good_product w I a).mpr fun j hj =>
      Set.disjoint_left.mp (djt (show i ≠ j from fun e => hi (e ▸ hj))) ha

variable {S : Square X d} {ρ : Resolution d S.diag}

lemma pair_hit (hz : T.Residue ρ) (hy : Proper Y.hom) (f : Y ⟶ S.Y)
    (sharp : ∀ {Z : Over (spec K)} (j : Z ⟶ Y), (ρ.I.pull f.left).pull j.left = ⊥ →
      ∀ {i : ℕ}, i ≠ 0 → ∀ x, T.pull (j ≫ f ≫ S.l) i x = 0) :
    T.Hit d (ρ.I.pull f.left) (T.pull f _ hz.z) := by
  obtain ⟨W, i, q, hw, e, sq⟩ := base_square (ρ.spB.proper_map S.spY ρ.π) f hy
  refine ⟨W, q, hw, by rw [good_pull]; exact ρ.isoOver.base sq, ?_⟩
  let t := ρ.s.pull i.left
  have et : t.ideal = (ρ.I.pull f.left).pull q.left := by
    rw [show t.ideal = ρ.s.ideal.pull i.left from rfl, ρ.ideal, ← QIdeal.pull_comp, sq.w]
    rfl
  have ee : T.pull i _ (ρ.e T) = T.c _ t.L.cls := h.pull_c hw ρ.spB.proper i ρ.s.L.cls
  obtain ⟨Z, j, hZ, hj⟩ := exists_defines hw t.ideal
  have ej : (ρ.I.pull f.left).pull (j ≫ q).left = ⊥ := by
    change ((ρ.I.pull f.left).pull q.left).pull j.left = ⊥
    rw [← et]
    exact (hj.lift j.left).mp ⟨_, Category.id_comp _⟩
  have hc (y) : T.pull i (2*d) (hz.corr y) = 0 := by
    induction y using ρ.induction hz.basis with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | slot s x =>
      rw [hz.corr_slot]
      split
      · exact map_zero _
      next hs =>
        have hdeg : s.j ≠ 0 := by
          have : s.j + 2*s.i.val = 2*d := s.eq
          omega
        rw [ρ.term_apply, GAlg.Hom.map_cup, GAlg.Hom.map_pow, ee, ← pull_comp_apply,
          ← Category.assoc, e, Category.assoc]
        refine (T.H W).cup_pow_zero (h.support hw hZ hj rfl _ ?_) (Nat.pos_of_ne_zero hs) _
        rw [← pull_comp_apply, ← Category.assoc]
        exact sharp _ ej hdeg _
  refine ⟨t, et, ?_⟩
  rw [← pull_comp_apply, ← e, pull_comp_apply, hz.pull_z, map_sub, hc, sub_zero,
    GAlg.Hom.map_pow, ee]

lemma slice_hit (hz : T.Residue ρ) (x : basePt K ⟶ X) :
    T.Hit d (ρ.I.pull (S.slice x).left) (T.pointClass S hz.z) := by
  rw [← h.basic.pull_slice S x]
  refine h.pair_hit hz S.spX.proper _ ?_
  intro Z j _ i hi y
  rw [S.pair_l, ← Category.assoc, pull_comp_apply, (h.basic.point.2 i hi).allEq
    (T.pull x i y) 0, map_zero]

lemma cone_hit (g : Forms K) (c : Cones K) (A : Cone K d) :
    ∃ x, T.Hit d A.I x ∧ x ≠ 0 :=
  ⟨_, ⟨_, A.π, A.sp.proper, A.isoOver, A.stamp, A.ideal, h.cone_pow g c A⟩,
    neg_ne_zero.mpr ((h.proj_tower g c (Nat.zero_lt_succ d)).nonzero (Nat.lt_succ_self d))⟩

end EtaleLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
