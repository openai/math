module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SoundOrd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends

/-!
# Reduction of orbit support

We detect finite joint location events via a high probe, and also via
reduction transactions reflecting isomorphisms on represented objects.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

open Filter

namespace BSD
open P2 SharedCat TowerEnd
open QSlot hiding map_zero

variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {M : Type*} [Category* M] [Preadditive M]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]
  {P : Obj M ⥤ A} [P.Additive]
  {C : Type*} [Category* C] [Abelian C]
  {F : Obj M ⥤ C} [F.Additive] {τ : TMap T U}
  {X : Sh I T (Obj M)} {Y : Sh J U C}
  {r : RayData I W T}
  {S : Txn F τ X Y}
  {ps us : List (Cut T)} {qs vs : List (Cut U)}

namespace P2.Txn.TowerRel

lemma reflects_idem (ST : TowerEnd.Setting r P X)
    (reflects : ∀ {Z : Obj M}, (reps M).essImage Z →
      ∀ f : Z ⟶ Z, IsIso (F.map f) → IsIso f)
    {a : TowerEnd X ps} {b : TowerEnd Y qs}
    (h : S.TowerRel a b) (he : IsIdempotentElem a)
    (rx : Regular X us) (ry : Regular Y vs) (d : S.Descends us vs)
    (lx : Live X ps us) (ly : Live Y qs vs)
    (hz : slot vs ly b = 0) : slot us lx a = 0 := by
  rw [← map_zero (slot us lx)]
  apply ST.slot_ext_high rx
  filter_upwards [(ST.mat rx).repr_high] with t ht
  suffices (gamma us lx t a).coeHom = 0 by
    rw [map_zero]
    change (probe P us lx t a).coeHom = 0
    rw [probe_coeHom, this, P.map_zero]
  have hm : F.map (gamma us lx t a).coeHom = 0 := by
    rw [← cancel_mono ((S.qslot d).app t).hom, gamma_coeHom]
    refine (h rx ry lx ly (S.natRel_π d) t).trans ?_
    rw [hz]
    simp
  have hi : IsIso (𝟙 _ - (gamma us lx t a).coeHom) := by
    apply reflects ht
    rw [F.map_sub, hm, sub_zero, F.map_id]
    infer_instance
  rw [← cancel_mono (𝟙 _ - (gamma us lx t a).coeHom), Preadditive.comp_sub, Category.comp_id]
  rw [zero_comp, sub_eq_zero]
  exact congrArg End.coeHom (he.map (gamma us lx t)).eq.symm

end P2.Txn.TowerRel

namespace P3.WindowActions.Orbit

variable {p : Nat.Primes} {x y : WindowActions p (TowerEnd X ps)} {labels : Set TimeAxis}

lemma slot_of_probe (ST : Setting r P X)
    (reg : Regular X us) (l : Live X ps us)
    (h : ∀ t,
      (x.map (probe P us l t)).Orbit (y.map (probe P us l t)) labels) :
    (x.map (slot us l)).Orbit (y.map (slot us l)) labels := by
  intro u hu
  by_contra e
  apply hu
  rw [← u.map_eval, ← map_zero (slot us l)]
  refine ST.slot_ext_high reg <| Eventually.of_forall fun t => ?_
  rw [u.map_eval, map_zero]
  exact not_ne_iff.mp (mt (h t u) e)

lemma slot_of_descends (ST : Setting r P X)
    (reflects : ∀ {Z : Obj M}, (reps M).essImage Z →
      ∀ f : Z ⟶ Z, IsIso (F.map f) → IsIso f)
    {x' y' : WindowActions p (TowerEnd Y qs)}
    (rx : Regular X us) (ry : Regular Y vs) (d : S.Descends us vs)
    (lx : Live X ps us) (ly : Live Y qs vs)
    (J : x.Joint y) (Xr : x.Rel x' S.TowerRel) (Yr : y.Rel y' S.TowerRel)
    (h : (x'.map (slot vs ly)).Orbit (y'.map (slot vs ly)) labels) :
    (x.map (slot us lx)).Orbit (y.map (slot us lx)) labels := by
  intro t ht
  rw [← t.map_eval] at ht
  apply h t
  rw [← t.map_eval]
  have rel := Xr.test Yr (.zero ..) (fun h => h.add) (fun h => h.mul) t
  exact mt (rel.reflects_idem ST reflects (t.idem J) rx ry d lx ly) ht

end P3.WindowActions.Orbit
end BSD

namespace BSD
open P2 P3 SharedCat TowerEnd QSlot

lemma P3.WindowActions.Orbit.res {T C : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* C] [Abelian C]
    {X : T ⥤ C} {p : Nat.Primes} {ps us vs : List (Cut T)}
    {a b : WindowActions p (TowerEnd X ps)} {labels : Set TimeAxis}
    {l : Live X ps us}
    (h : (a.map (slot us l)).Orbit (b.map (slot us l)) labels)
    (r : Restr X us vs) :
    (a.map (slot vs (l.res r))).Orbit (b.map (slot vs (l.res r))) labels := by
  have e : slot vs (l.res r) = (descend r).comp (slot us l) :=
    RingHom.ext fun _ => (descend_slot ..).symm
  rw [e, ← WindowActions.map_map, ← WindowActions.map_map]
  exact h.map (descend r)

namespace P2.Realization

variable (R : Realization) [R.World]
variable {I : Type} [Finite I] [LinearOrder I] {i j : I}
variable (p : Nat.Primes) (B : AxBlock ℝ I)

local notation "S" n:max => sounder R (Subtype.val p ^ n) B
local notation "L" n:max => WindowActions.map (windowActs R p n B i) (pairL _ p i j)
local notation "M" n:max => WindowActions.map (windowActs R p n B j) (pairR _ p i j)

lemma window_joint (n : ℕ) (ne : i ≠ j) :
    (L n).Joint (M n) where
  left := (R.broadcast p n B i rfl).laws.map _
  right := (R.broadcast p n B j rfl).laws.map _
  commute k l := by
    simp only [WindowActions.map_eval]
    exact (comm_iff_append ..).mp (R.window_comm p n B ne _ _)

private lemma orbit_step (ij : Twins i j) (E : Cut Seam) (he : E.val.Compact) (s)
    (n : ℕ) (rel : 1 ≤ n → ∀ (h : p.val ^ 1 ∣ p.val ^ n) (i),
      (R.windowActs p n B i).Rel (R.windowActs p 1 B i) (R.redTxn h B).TowerRel)
    (h : ∀ d, let φ := (S 1).wire p ij.ne he s d;
      ((L 1).map φ).Orbit ((M 1).map φ) (tsupport E.val)) :
    let σ := TowerEnd.slot _ ((S n).live_contact p ij.ne he s)
    ((L n).map σ).Orbit ((M n).map σ) (tsupport E.val) := by
  dsimp only
  have h1 :
      let σ := TowerEnd.slot _ ((S 1).live_contact p ij.ne he s)
      ((L 1).map σ).Orbit ((M 1).map σ) (tsupport E.val) := by
    refine .slot_of_probe (R.setting _ B) ((S 1).regular_contact p ij.ne E s) _ fun d => ?_
    exact (h d).map ((LengthInf.finite _).ι.mapEndRingHom _)
  by_cases hn : n = 0
  · subst n
    have hz := congrArg
      (fun z => TowerEnd.slot _ ((S 0).live_contact p ij.ne he s)
        (pairL _ p i j z)) (R.windowStamp p 0 B i).killed
    simp only [pow_zero, map_one, _root_.map_zero] at hz
    exact fun t ht => False.elim <| ht (by rw [← one_mul (t.eval ..), hz, zero_mul])
  have d : p.val ^ 1 ∣ p.val ^ n := pow_dvd_pow _ (by omega)
  have rx := (S n).regular_contact p ij.ne E s
  have ry := (S 1).regular_contact p ij.ne E s
  have desc := (R.redTxn d B).descends (.id _)
    (S n).sheaf.toIsWeak (S 1).sheaf.toIsWeak ((R.framem _).isPMat B).conc_high
    rx ry (fun _ => .rfl)
  refine .slot_of_descends (R.setting _ B) ?_ rx ry desc _ _ (R.window_joint p B n ij.ne) ?_ ?_ h1
  · intro Z hZ f hf
    exact R.baseChange_reflects d (R.redHom_supported d B.s) hZ hZ f n (by simp) hf
  · intro k
    simp only [WindowActions.map_eval]
    exact (rel (by omega) d i k).widen _ _
  · intro k
    simp only [WindowActions.map_eval]
    exact (rel (by omega) d j k).widen _ _

lemma orbit_reduce (ij : Twins i j) {E : Cut Seam} (he : E.val.Compact)
    (h : ∀ s d, let φ := (S 1).wire p ij.ne he s d;
      ((L 1).map φ).Orbit ((M 1).map φ) (tsupport E.val))
    (n : ℕ) (rel : 1 ≤ n → ∀ (d : p.val ^ 1 ∣ p.val ^ n) (i),
      (R.windowActs p n B i).Rel (R.windowActs p 1 B i) (R.redTxn d B).TowerRel)
    (ps : List (Cut (Twist I Pole Seam)))
    (hk : Killed (QSlot ((R.framem (p.val ^ n)).mat B) ps) (seamCut i j E))
    (lx : Live ((R.framem (p.val ^ n)).mat B) [window p i 1] ps)
    (ly : Live ((R.framem (p.val ^ n)).mat B) [window p j 1] ps) :
    ((R.windowActs p n B i).map (slot ps lx)).Orbit
      ((R.windowActs p n B j).map (slot ps ly)) (tsupport E.val) := by
  obtain ⟨s,hs⟩ := window_live_iff.mp lx
  have r : Restr ((R.framem (p.val ^ n)).mat B) (contactCuts p i j E s) ps := by
    simpa [Restr,contactCuts] using And.intro hk hs
  exact (orbit_step R p B ij E he s n rel (h s)).res r

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
