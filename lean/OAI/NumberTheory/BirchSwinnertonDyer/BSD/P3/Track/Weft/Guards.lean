module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Weft.Sizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.BonusRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Rules

/-!
# Guard incidences in green twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track.Weft

open P2 Refinement SharedCat Log Realization
open scoped RootOrder Cut

variable {R : Realization} [R.World] {c p : Nat.Primes} {z : ℝ}
variable {M : Refinement R z c p} {σ : SeatMode p} (T : Weft M σ)
variable {I : Type} [Finite I] (k : I ↪ Axis z) (n : ℕ+)
variable {x y g : Cut (Fine p I)}
local notation "V" => T.X.sensedGreen (golds R c) k n

theorem incidence (h : CanRule R.b x y g) (D : Fine p I)
    (hw : (D - x.val).Green → (D - y.val).Green → 0 ≤ (D - (x.val + y.val)).width) :
    (V).Incidence x y g D := by
  let := LinearOrder.lift' k k.injective
  let B := AxBlock.of k
  intro d dx dy dg
  rw [← Subobject.fmap_le_fmap_iff (R.testFin _),Subobject.fmap_sup,
    Subobject.fmap_image,Subobject.fmap_image,Subobject.fmap_image]
  obtain ⟨U,u,l⟩ : ∃ U : Plain I, U.Green ∧ D ≤ zoom p U :=
    ⟨_,(Tight.of_cap R.ref D).green d,(Tight.of_cap ..).le⟩
  let Fimg (a : Cut (Fine p I)) (da : (D - a.val).Green) :=
    imageSubobject ((bill R c n).map (T.push B da d (sub_le_self _ a.property)))
  change Fimg g dg ≤ Fimg x dx ⊔ Fimg y dy
  unfold Fimg
  rw [← Subobject.push_le_push_iff (T.J n B d u l),Subobject.push_sup,
    T.J_gap n B d dg u (sub_le_self _ g.property) l _ rfl,
    T.J_gap n B d dx u (sub_le_self _ x.property) l _ rfl,
    T.J_gap n B d dy u (sub_le_self _ y.property) l _ rfl]
  have fit (a : Cut (Fine p I)) (da : (D - a.val).Green) :
      Fits (shapeZ (hang R.ref U) - shape (gap l + a).val) := by
    change Fits (_ - shape ((gap l).val + a.val))
    rw [shapeZ_hang,map_add,← sub_sub,shape_gap,← map_sub]
    exact fits_of_green da
  apply (panel M n B σ).K_incidence h
  rw [add_assoc]
  apply fit
  refine ⟨?_,hw dx dy⟩
  have : D - (x+y).val = (D-x.val) - (D-(D-y.val)) := by simp [sub_sub]
  rw [this]
  exact dx.null.sub (d.null.sub dy.null)

theorem high (h : CanRule R.b x y g) : (V).High x y g := by
  obtain ⟨t,ht⟩ := (Set.finite_range (x.val + y.val).width).bddAbove
  intro _
  refine ⟨t, fun D _ hd => T.incidence k n h D fun _ _ => ?_⟩
  rw [Twist.width_sub,sub_nonneg]
  exact fun i => (ht (Set.mem_range_self i)).trans (hd i)

section Geometry

variable {i j : I} {s t : Cut Seam} {a b : Cut (RefinedPole p)} {m : ℝ}

omit [Finite I] in
private theorem full (i : I) (h : a.val.away = 0) :
    unaryCut i a = leaf i ⟨a.val.here,a.property.2⟩ := by
  apply Subtype.ext
  change Twist.unary i a.val = Twist.unary i (RefinedPole.ofDuration a.val.here)
  congr 1
  exact RefinedPole.ext h rfl

private theorem rule_cover (hm : 0 < m) (h : i ≠ j) (hs : edge s.val)
    (test : (phaseBonus p).covers a.val b.val s.val) :
    CanRule m (unaryCut i a) (unaryCut j b) (seamCut i j s) := by
  rw [full _ test.1,full _ test.2.1]
  exact canRule_triangle hm test.2.2 h hs

private theorem rule_side (hm : 0 < m) (h : i ≠ j) (hs : s.val.Compact)
    (test : (phaseBonus p).side s.val a.val b.val) :
    CanRule m (seamCut i j s) (unaryCut i a) (unaryCut j b) := by
  rw [full _ test.1,full _ test.2.1,← seamCut_rev]
  exact canRule_side hm test.2.2 h.symm hs.transpose

private theorem side_of (h : CanRule R.b (seamCut i j s) (unaryCut i a) (unaryCut j b)) :
    (V).Side i j s a b := by
  intro t u _ _ l r
  apply T.high
  refine h.grow (Twist.pair_mono i j l) le_rfl ?_
  rw [sub_self,add_zero,add_comm]
  apply add_le_add_left
  simpa using (Twist.pair_mono (P := RefinedPole p) i j r)

private theorem joint_width (h : i ≠ j) (D : Fine p I)
    (x : (D - (unaryCut i a).val).Green) (y : (D - (unaryCut j b).val).Green) :
    0 ≤ (D - ((unaryCut i a).val + (unaryCut j b).val)).width := by
  intro l
  by_cases e : l = i
  · subst l; simpa [h] using x.nn i
  · simpa [e] using y.nn l

end Geometry

theorem guards : (V).Guards (phaseBonus p) where
  anchor h _ _ _ _ test D := T.incidence k n (rule_anchor h test) D (joint_width h D)
  pin h _ _ _ _ test := T.side_of k n (rule_pin h test)
  edges {i j} h _ _ _ hs ht ha test _ _ _ _ _ _ l r _ e := by
    apply T.high
    refine (rule_edges h hs ht ha test).grow (Twist.pair_mono i j l) (Twist.pair_mono i j r) ?_
    rw [add_assoc,add_comm]
    apply add_le_add_left
    simpa using (Twist.pair_mono (P := RefinedPole p) i j e)
  bonusCovers h _ _ _ hs test _ _ l := T.high k n (grow_cover (rule_cover R.b_pos h hs test) l)
  bonusSide h _ _ _ hs test := T.side_of k n (rule_side R.b_pos h hs test)

theorem nullData : T.X.NullData (golds R c) (phaseBonus p) where
  binary := T.binary
  volume := T.volume
  guards := T.guards

end BSD.P3.Track.Weft

end OAI.NumberTheory.BirchSwinnertonDyer
