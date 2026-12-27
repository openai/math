module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsTwin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GuardSensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PinSupply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Two rational left inverses to cutoff increase across an edge

Detect twice, by two disjoint batches of finite primes. On
each pin the cutoff step is rationally invertible by the finite
return theorem combined with batch CRT, and invertible in each
reduction off the batch. Take bumps to get representatives for
the joint slots. Then the rational inverse has denominators
supported on the batch. Pull back, retracting on the source.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

section General

variable {I : Type*} {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

open QSlot

private def cross (ps qs : List (Cut T)) (X : T ⥤ C) :
    QSlot (QSlot X qs) ps ≅ QSlot (QSlot X ps) qs :=
  (appendIso X ps qs).symm ≪≫ perm X List.perm_append_comm ≪≫ appendIso X qs ps

@[reassoc] private lemma π_cross (ps qs : List (Cut T)) (X : T ⥤ C) :
    π X qs ≫ π _ ps ≫ (cross ps qs X).hom = π X ps ≫ π _ qs := by
  simp [cross,perm]

private lemma cross_nat (ps qs : List (Cut T)) {X Y : T ⥤ C} (f : X ⟶ Y) :
    map ps (map qs f) ≫ (cross ps qs Y).hom =
    (cross ps qs X).hom ≫ map qs (map ps f) := by
  rw [← cancel_epi (π _ ps), ← cancel_epi (π X qs)]
  simp [π_cross, π_cross_assoc]

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

private lemma whisker_map {X Y : T ⥤ C} (ps : List (Cut T)) (f : X ⟶ Y)
    (hf : IsIso (Functor.whiskerRight f F)) :
    IsIso (Functor.whiskerRight (map ps f) F) := by
  rw [← isIso_comp_left_iff (comparison X ps F), ← comparison_natural, isIso_comp_right_iff]
  exact (functor ps).map_isIso _

private lemma pushed_cross {X Y : Sh I T C} (ps qs : List (Cut T)) (f : X ⟶ Y)
    (hf : IsIso ((Sh.push F).map (map ps f))) :
    IsIso ((Sh.push F).map (map ps (map qs f))) := by
  rw [← isIso_comp_right_iff _ ((Sh.push F).map (cross ps qs Y).hom),
    ← Functor.map_comp, cross_nat, Functor.map_comp, isIso_comp_left_iff]
  have : PreservesFiniteColimits ((Functor.whiskeringRight (Chart I) C D).obj F) := by
    constructor; intro J _ _; infer_instance
  exact whisker_map ((Functor.whiskeringRight _ _ _).obj F) qs _ hf

variable [Finite I] [PreservesFiniteLimits F]

omit [PreservesFiniteColimits F] [F.Additive] [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma pushed_app {X Y : Sh I T C} (f : X ⟶ Y)
    (hf : IsIso ((Sh.push F).map f)) (d : T) :
    IsIso (F.map ((Γmap f).app d)) := by
  have : IsIso (Functor.whiskerRight (Γmap f) F) := by
    rw [← isIso_comp_right_iff _ (Sh.Γpush F Y).hom, Sh.Γpush_naturality,
      isIso_comp_left_iff]
    infer_instance
  exact inferInstanceAs (IsIso ((Functor.whiskerRight (Γmap f) F).app d))

end General

attribute [local instance] Abelian.hasFiniteBiproducts
private lemma big_iso {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive]
    {ι : Type} [Finite ι] {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) (h : ∀ i, IsIso (F.map (f i))) :
    IsIso (F.map (biproduct.map f)) := by
  have e : F.map (biproduct.map f) ≫ (F.mapBiproduct Y).hom =
      (F.mapBiproduct X).hom ≫
        biproduct.map (f := F.obj ∘ X) (g := F.obj ∘ Y) (fun i => F.map (f i)) := by
    ext
    rw [Functor.mapBiproduct_hom, Functor.mapBiproduct_hom]
    erw [Category.assoc, biproduct.lift_π, ← F.map_comp, biproduct.map_π, Category.assoc,
      biproduct.map_π, ← Category.assoc, biproduct.lift_π, F.map_comp]
  rw [← isIso_comp_right_iff _ (F.mapBiproduct Y).hom, e]
  rw [isIso_comp_left_iff]
  exact inferInstanceAs (IsIso (biproduct.mapIso fun i => asIso (F.map (f i))).hom)
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {α I : Type} {b : Budget α}

lemma Track.invoice_x (t : Track b I) (d) : ∃ s : Span b, t.flip.Invoice d s.val := by
  obtain ⟨c,hc⟩ := t.flip.exists_tip (d.width t.y + d.width t.y)
  exact ⟨⟨(c + (d.width t.x + d.width t.x)) ⊔ 0, le_sup_right⟩,
    hc.mono le_rfl (le_sub_iff_add_le.mpr le_sup_left)⟩

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}


private lemma guard_rep {A D : Obj (House R b B)} (f : A ⟶ D)
    (S : α → Set Nat.Primes)
    {X Y : Room R B (.ord b I)} (g : X ⟶ Y)
    (hq : IsIso ((Sh.push (Obj.change (House.rat R b B))).map g))
    (hs : ∀ s : Sonde R b B, s.p ∉ S s.i → IsIso ((Sh.push (Obj.change s.change)).map g))
    (hx : IsPMat (Dial.ord b I).rays X) (hy : IsPMat (Dial.ord b I).rays Y)
    {d} (u : A ⟶ (Γ X).obj d) (v : D ⟶ (Γ Y).obj d) (m : Mono u)
    (sq : f ≫ v = u ≫ (Γmap g).app d) :
    SingleLeft S f := by
  obtain ⟨ι,_,c,i,h,mono⟩ := hx.toIsWeak.pullbacks.exists_mono (hx.repr_high.and hy.repr_high) d
  have k : SingleLeft S (biproduct.map (fun j => (Γmap g).app (c j))) :=
    .of_iso (big_iso _ _ (fun j => pushed_app _ _ hq _))
      (fun s h => big_iso _ _ (fun j => pushed_app _ _ (hs s h) _))
  refine k.square (Obj.repr_biproduct (fun j => (h j).1)) (Obj.repr_biproduct (fun j => (h j).2))
    (u ≫ biproduct.lift (fun j => (Γ X).map (i j)))
    (v ≫ biproduct.lift (fun j => (Γ Y).map (i j))) ?_ inferInstance
  rw [← Category.assoc, sq]
  refine biproduct.hom_ext _ _ fun j => ?_
  simp

namespace Track
variable (t : Track b I)

omit [M.Full] in
private lemma pm_pair {w} (hw : M.Valid b B w) (p : Cut (Ctrl b.u Pole)) :
    IsPMat (Dial.ord b I).rays (QSlot (QSlot (M.X b B w) t.cuts) [unaryCut t.x p]) := by
  have reg := ((M.frame hw).regular_contact (M.isPMat hw).toIsSheaf (t.contact t.x_mem p)).subperm
    (List.Perm.swap ..).subperm
  exact ((M.isPMat hw).qslot reg.tail).qslot (QSlot.regular_singleton.mpr reg.head)

open P3

variable (a : Letter) {c d : α → ℝ}
    (hh : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a t.x (c i)))
    (hd : M.Valid b B (fun i => .ins a t.x (d i)))
    {w} (hw : M.Valid b B w)
    {D} (hs : t.Stable (hc.mul hw).margin D)

include hh hd hs

private lemma single_pin (S : α → Set Nat.Primes)
    (p : Cut (Ctrl b.u Pole)) (pin : ∀ i, (p.val i).IsPin)
    (hi : t.flip.Invoice D (mass p.val))
    (dur : ∀ i g, p.val i g ≤ Real.exp (min (c i) (d i)))
    (away : ∀ s : Sonde R b B, s.p ∉ S s.i →
      (ordinary (RefinedPole s.p) (p.val s.i)).here = 0) :
    SingleLeft S
      ((Γmap (QSlot.map t.cuts ((M.station b B).evalX0
        (fun i => (WOp.cutoff a t.x (c i) (d i)).right (w i))))).app D) := by
  have h := M.isIso_cutoff_right_rat b B a t.x hh hc hd hw p pin
    ⟨_,Poly.const _ 1,by simpa only [one_mul] using dur⟩
  refine guard_rep _ _ _ (pushed_cross _ _ _ _ h)
    (fun s hp => pushed_cross _ _ _ _ (M.sensor_pin_iso a t.x hh hc hd hw p s (away s hp)))
    (t.pm_pair (hc.mul hw) p) (t.pm_pair (hd.mul hw) p)
    ((Γmap (QSlot.π _ _)).app D) ((Γmap (QSlot.π _ _)).app D) ?_ ?_
  · have := hs.detector_x (M.paired (hc.mul hw)) p hi
    infer_instance
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp, QSlot.π_map]

open MeasureTheory RefinedPole

lemma twin_x :
    TwinLeft
      ((Γmap (QSlot.map t.cuts ((M.station b B).evalX0
        (fun i => (WOp.cutoff a t.x (c i) (d i)).right (w i))))).app D) := by
  obtain ⟨s,hi⟩ := t.invoice_x D
  let f := (Γmap (QSlot.map t.cuts ((M.station b B).evalX0
        (fun i => (WOp.cutoff a t.x (c i) (d i)).right (w i))))).app D
  have aux {m : α → ℝ} (hm : ExpLin b.u m) :
      ∃ P : PinBatch b.u, (∀ i j, m i < (P.prime i j).val) ∧
        SingleLeft (fun i => Set.range (P.prime i)) f := by
    obtain ⟨P,l,hp,hl,hdur,h⟩ := PinBatch.exists_supply s.val s.property hm
      (hc.lin_ins.min hd.lin_ins)
    refine ⟨P,hp,?_⟩
    refine t.single_pin a hh hc hd hw hs _ ⟨l • P.total,fun i g =>
      mul_nonneg (hl i) (P.total_nonneg i g)⟩ ?_ ?_ ?_ ?_
    · intro i g; simp [P.total_apply]
    · change t.flip.Invoice D (mass (l • P.total))
      rwa [h]
    · exact fun i g =>
        (mul_le_of_le_one_right (hl i) (P.mask_le_one ..)).trans (hdur i)
    · intro q hq
      rw [here_ordinary]
      apply Lp.ext
      filter_upwards [duration_ae q.p ((l • P.total) q.i)] with z e
      rw [e, Duration.zero_apply,Ctrl.smul_apply,P.total_apply,Pole.smul_apply,P.mask_inl,
        ite_eq_right,mul_zero]
      rintro ⟨j,_,e⟩
      exact hq ⟨j,Place.finite.inj (e.symm.trans z.place.property)⟩
  obtain ⟨P,_,hP⟩ := aux (.const _ 0)
  obtain ⟨Q,h,hQ⟩ := aux P.exp_upper
  refine ⟨_,_,hP,hQ,fun i => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨j,rfl⟩ ⟨k,e⟩
  exact (not_lt_of_ge (P.prime_le i j)) (e ▸ h i k)

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
