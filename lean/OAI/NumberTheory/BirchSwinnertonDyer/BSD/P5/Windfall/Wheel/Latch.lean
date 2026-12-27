module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump

/-! # Detecting by rectangular bumps -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P4 SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped SharedCat.Cut

variable {W V : Store}

section
variable {ι : Type} [Fintype ι]
  {a b : Obj W.O} {c d : ι → Obj W.O}
  {u : Ward W a} {v : Ward W b}
  {x : ∀ i, Ward W (c i)} {y : ∀ i, Ward W (d i)}
  {f : a ⟶ b} {g : ∀ i, c i ⟶ d i}
  {s : ∀ i, a ⟶ c i} {t : ∀ i, b ⟶ d i}
  {s' : ∀ i, u.rep ⟶ (x i).rep}

private lemma detect (p : u.Paid v f)
    (m : ∀ i, u.Match (x i) (s i) (s' i)) (q : ∀ i, v.Paid (y i) (t i))
    (r : ∀ i, (x i).rep ⟶ u.rep) (e : ∑ i, s' i ≫ r i = 𝟙 _)
    (sq : ∀ i, f ≫ t i = s i ≫ g i)
    (ps : ∀ i, (x i).PSM (y i) (g i)) :
    u.PSM v f := by
  let F := Obj.change W.rinse
  choose k l h using fun i => Rig.LSM.exists_ret (ps i)
  refine ⟨p,∑ i, F.map (t i) ≫ k i ≫ (x i).rig.ap u.rig (r i),?_,?_⟩
  · apply Finset.sum_induction
    · exact fun _ _ => Rig.Lift.add
    · exact Rig.lift_zero ..
    intro i _
    exact (Ward.paid_lift.mp (q i)).comp ((l i).comp (Rig.lift_ap ..))
  · have : u.rig.ap u.rig (∑ i, s' i ≫ r i) = 𝟙 _ := e.symm ▸ Rig.ap_id _
    rw [Preadditive.comp_sum,← this]
    conv => rhs; rw [Rig.ap,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro i _
    change F.map f ≫ _ = u.rig.ap u.rig _
    rw [← Category.assoc, ← F.map_comp,sq,F.map_comp,Category.assoc,
      ← Category.assoc (F.map (g i)),h,Category.id_comp,u.rig.ap_comp (x i).rig,m]

/-- If we can detect through represented objects, it's enough to get PSM
on those (prices allowing a change of rules at this last step). -/
private lemma detect_there (z : Aisle W V) (p : u.Paid v f)
    (m : ∀ i, u.Match (x i) (s i) (s' i)) (q : ∀ i, v.Paid (y i) (t i))
    (ru : u.Shows) (rx : ∀ i, (x i).Shows) (sm : Mono (biproduct.lift s'))
    (sq : ∀ i, f ≫ t i = s i ≫ g i)
    (ps : ∀ i, ((x i).hike z).PSM ((y i).hike z) ((Obj.change z.O).map (g i))) :
    (u.hike z).PSM (v.hike z) ((Obj.change z.O).map f) := by
  have := Obj.splitMono ru (Obj.repr_biproduct rx) (biproduct.lift s')
  let r i := biproduct.ι _ i ≫ retraction (biproduct.lift s')
  have e : ∑ i, s' i ≫ r i = 𝟙 _ := by
    rw [← biproduct.lift_desc]
    rw [show biproduct.desc r = retraction (biproduct.lift s') by apply biproduct.hom_ext'; intro; simp [r]]
    simp
  refine detect (p.hike z) (fun i => (m i).hike z) (fun i => (q i).hike z)
    (fun i => (Obj.change z.S).map (r i)) ?_ ?_ ps
  · simp only [← Functor.map_comp]
    erw [← Functor.map_sum,e,(Obj.change _).map_id]
    rfl
  · intro i; rw [← Functor.map_comp,sq,Functor.map_comp]

end

open Filter
variable {I A T : Type} [Finite I] [LinearOrder I]
    [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
    [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {r : RayData I A T} {X Y : Sh I T (Obj W.O)}
    (z : Aisle W V)
    (u : Dress W X) (v : Dress W Y) (f : X ⟶ Y)
    (ps : List (Cut T)) (p : Cut T)


abbrev Win (d : T) : Prop :=
  (((u.slot ps).ward d).hike z).PSM (((v.slot ps).ward d).hike z)
    ((Obj.change z.O).map ((Γmap (QSlot.map ps f)).app d))

abbrev Pay (d : T) : Prop :=
  ((u.slot ps).ward d).Paid ((v.slot ps).ward d) ((Γmap (QSlot.map ps f)).app d)

private lemma down (d : T)
    (spl : IsSplitEpi ((Γmap (QSlot.π u.Y ps)).app d))
    (wire : (u.ward d).Paid (v.ward d) ((Γmap f).app d)) :
    Pay u v f ps d := by
  apply (((u.matchHom_pi ps).app d).pse spl).paid_of_comp
  rw [← NatTrans.comp_app,← Γmap_comp,QSlot.π_map,Γmap_comp,NatTrans.comp_app]
  exact wire.comp ((v.matchHom_pi ps).app d).paid


open QSlot

private abbrev thru {P : Type 1} [Category.{0} P] [Preadditive P]
    (X : Sh I T (Obj P)) :=
  res X ps (p::ps) (killed_of_subset _ (List.subset_cons_of_subset _ (.refl _)))

private abbrev follow {P : Type 1} [Category.{0} P] [Preadditive P]
    (X : Sh I T (Obj P)) {d e : T} (i : d ⟶ e) :=
  (Γmap (thru ps p X)).app d ≫ (Γ (QSlot X (p::ps))).map i

private lemma match_follow {d e : T} (i : d ⟶ e) :
    ((u.slot ps).ward d).Match ((u.slot (p::ps)).ward e)
      (follow ps p X i) (follow ps p u.Y i) := by
  rw [follow, follow]
  exact ((u.matchHom_res ..).app d).comp ((u.slot _).match_rise _)

omit [LinearOrder I] in
private lemma follow_sq {d e : T} (i : d ⟶ e) :
    (Γmap (QSlot.map ps f)).app d ≫ follow ps p Y i =
    follow ps p X i ≫ (Γmap (QSlot.map (p::ps) f)).app e := by
  have h : QSlot.map ps f ≫ thru ps p Y = thru ps p X ≫ QSlot.map (p::ps) f := by
    rw [thru,thru,← cancel_epi (π X ps)]
    simp
  rw [follow,follow,Category.assoc, NatTrans.naturality, ← Category.assoc, ← Category.assoc]
  simp only [← NatTrans.comp_app, ← Γmap_comp,h]

theorem latch (d : T)
    (pm : IsPMat r u.Y)
    (reg : Regular u.Y (p::ps))
    (det : Mono ((Γmap (π (QSlot u.Y ps) [p])).app d))
    (repr : ((u.slot ps).ward d).Shows)
    (wire : ∀ᶠ w : Cut A in atTop, ∀ c,
      let t := d + r.bump c w.val
      (u.ward t).Paid (v.ward t) ((Γmap f).app t))
    (ret : ∀ t, Pay u v f (p::ps) t → Win z u v f (p::ps) t)
    (pay : Pay u v f ps d) :
    Win z u v f ps d := by
  have q := pm.qslot reg
  obtain ⟨w,wire,hi⟩ := (wire.and (r.bump_eventually (q.repr_high.and (pm.splitEpi_high reg)) d)).exists
  let := Fintype.ofFinite (Chart I)
  refine detect_there z pay
    (fun c => match_follow u ps p (r.bumpLeg d w c))
    (fun c => (match_follow v ps p (r.bumpLeg d w c)).paid)
    repr (fun c => (hi c).1) ?_
    (fun c => follow_sq f ps p _) (fun c => ret _ (down u v f _ _ (hi c).2 (wire c)))
  have : Mono ((Γmap (thru ps p u.Y)).app d) := by
    erw [thru,res_cons_pi]; exact det
  constructor
  intro M g h e
  rw [← cancel_mono ((Γmap (thru ps p u.Y)).app d)]
  refine q.toIsSheaf.pullbacks.bump_ext w fun c => ?_
  simpa [follow] using e =≫ biproduct.π _ c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
