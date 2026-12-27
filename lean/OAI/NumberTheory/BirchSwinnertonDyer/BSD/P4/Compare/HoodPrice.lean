module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Hood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Air

/-!
# Estimates for closing
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
open Category Preadditive Limits Shore Rec P3.Paired P3.Vol

open OpenPort Laurent Returns

variable {X : ℤ → Shore R} {p : Rec.Profile}
variable (g : Shore.Fleet intParam X)

abbrev cabinAt (C : Shore R) (q : ℝ) {s : Gates} (a : Caps) (hs : arch ∈ s) :=
  (C.sea q).model s a hs

variable {s : Gates} (q : ℝ) (hs : arch ∈ s) (hp : p.Tidy)
include g hp

lemma cabin_tame :
    Laurent.Model.Tame R.W.tameA Place.sizeR intParam
      (fun n => cabinAt (X n) q (p n) hs) :=
  (g.tame.frame (.const _ q)).model (Raw.pack _) (.const ..) (hp.small _) _

lemma cabin_H :
    Poly intParam fun n => (cabinAt (X n) q (p n) hs).H := by
  have x : TightPole intParam fun n => Laurent.fill s (p n) 0 := by
    refine hp.piece (.const _ 0) ?_
    intro i w
    by_cases h : w ∈ s
    · right; simp [h]
    · left; simp [h]
  have m := ((g.tight.ceil q).max (g.tight.floor q).neg).add x.degree.abs
  refine ((Poly.const _ 1).max (m.add (.const _ 1))).of_le' fun n => ?_
  rw [abs_of_nonneg (Int.cast_nonneg (cabinAt (X n) q (p n) hs).pos.le)]
  exact radius_upper ..

omit g hp in
lemma lit_clear {P Q : ℤ → Shore.L R} {f : ∀ n, P n ⟶ Q n}
    (h : RWt R.W.tameA .L intParam (fun _ => Depth.Label.basic) (fun n => (f n).mat)) :
    ClearSlotsMap _ _ fun n => (lit R.W).map (f n) :=
  ⟨_,fun _ => le_rfl,.const ..,R.W.visibleA.pwt (.const ..) h⟩

abbrev radius2 (C : Shore R) (q : ℝ) (a : Caps) (hs : arch ∈ s) : ℝ :=
  2 * |((cabinAt C q a hs).H : ℝ)|

lemma radius2_poly :
    Poly intParam fun n => radius2 (X n) q (p n) hs :=
  (Poly.const _ 2).mul (cabin_H g q hs hp).abs

omit g hp in
lemma litProj_drop (C : Shore R) (a : Caps) (v : s) :
    (litProj (C.sea q) s a hs v).mat.Drop (radius2 C q a hs) := by
  change (Mat.map (realA R)
    (RCat.σι (fun v : s => (C.sea q).LA v) v ≫ (C.sea q).proj s a hs).mat).Drop _
  apply Mat.Drop.map
  rw [MatSystem.mat_comp,Atlantic.proj_mat]
  exact ((DSeq.σι_drop ..).comp (cabinAt C q a hs).proj_fringe.drop).mono (by simp)

lemma litProj_clear (v : s) :
    ClearSlotsMap _ _ fun n => litProj ((X n).sea q) s (p n) hs v := by
  have t := cabin_tame g q hs hp
  have u := Docks.ZeroLag.of_drop t.proj (radius2_poly g q hs hp)
    fun n => (cabinAt _ _ _ _).proj_fringe.drop
  have w := (Docks.ZeroLag.of_drop
    (.level ((t.obj.band (.const _ (Place.sizeR v.val))).LA) t.proj.source
       (fun _ => DSeq.σι_level _ v))
    (.const ..) (fun _ => DSeq.σι_drop ..)).comp u
  unfold litProj
  apply lit_clear
  simp_rw [MatSystem.mat_comp,Atlantic.proj_mat]
  exact w

lemma litSec_clear (v : s) :
    ClearSlotsMap _ _ fun n => litSec ((X n).sea q) s (p n) hs v := by
  have t := cabin_tame g q hs hp
  have u := Docks.ZeroLag.of_drop t.sec (radius2_poly g q hs hp)
    fun n => (cabinAt _ _ _ _).sec_fringe.drop
  have w := u.comp (Docks.ZeroLag.of_drop
    (.level t.sec.target ((t.obj.band (.const _ (Place.sizeR v.val))).LA)
       (fun _ => DSeq.σπ_level _ v))
    (.const ..) (fun _ => DSeq.σπ_drop ..))
  unfold litSec
  apply lit_clear
  simp_rw [MatSystem.mat_comp,Atlantic.sec_mat]
  exact w

variable {q}
omit hp

lemma riseL_clear (v) (hq : 0 ≤ q) :
    ClearSlotsMap _ _ fun n => riseL (X n) v hq := by
  unfold riseL litLMap
  apply lit_clear
  exact Docks.ZeroLag.of_drop
    (Shore.Tame.wet_inc (X := X) g.tame (.const _ 0) (.const _ q)
      (fun _ => hq) (v := fun _ => v) (.const ..))
    (.const _ (0+1)) (fun n =>
      Wide.Band.Hom.Fits.shift_drop (by simpa using (X n).fits hq v) _ _)

abbrev mistLane (n : ℤ) := Bound.ell (lane n)

omit g in
lemma runs_clear {U V : ℤ → ArchSea R}
    {f : ∀ n, U n ⟶ V n} {a : ℝ} {b}
    (h : Runs lane mistLane (fun _ => a) b (fun n => (f n).mat)) :
    Returns.Clear _ _ lane (fun _ => a) f := by
  obtain ⟨l,d,h⟩ := h
  exact ⟨l,fun _ => (d.a _).ge,by simpa using d.budget.poly_ell,h⟩

omit g in
lemma inv_riseL_clear (b : Breeze intParam X) (v) (hq : 0 ≤ q)
    (f : ∀ n, litL ((X n).sea q) v ⟶ litL ((X n).sea 0) v)
    (h : ∀ n, riseL (X n) v hq ≫ f n = 𝟙 _) :
    ClearSlotsMap _ _ f :=
  runs_clear (b.runs ((Poly.refl _).moderate.ell)
    (.const _ 0) (.const _ q) (v:=fun _ => v) (.const ..) (fun _ => hq) f h)

include hp

variable {q r : ℝ}

lemma y_clear {a : ℝ} (ha : 0 ≤ a)
    (f : ∀ n, litY ((X n).sea q) s (p n) hs ⟶ litY ((X n).sea r) s (p n) hs)
    (l : ∀ v : s, ∀ n, litL ((X n).sea q) v ⟶ litL ((X n).sea r) v)
    (sq : ∀ n v, litProj _ _ _ _ v ≫ f n = l v n ≫ litProj _ _ _ _ v)
    (d : ∀ v, Returns.Clear _ _ lane (fun _ => a) (l v)) :
    Returns.Clear _ _ lane (fun _ => a) f := by
  let w (v : s) n :=
    litSec ((X n).sea q) s (p n) hs v ≫ l v n ≫ litProj ((X n).sea r) s (p n) hs v
  have k (v) : Returns.Clear _ _ lane (fun _ => a) (w v) := by
    simpa using Fuel.comp (litSec_clear g q hs hp v)
      ((d v).comp (litProj_clear g r hs hp v) (by simpa)) (by simp)
  have k' (t : Finset s) : Returns.Clear _ _ lane (fun _ => a) (fun n => ∑ v ∈ t, w v n) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using (k ⟨_,hs⟩).sub (k ⟨_,hs⟩)
    | @insert v t h ih => simpa [h] using (k v).add ih
  refine (k' Finset.univ).congr fun n => ?_
  simp only [w,← sq,← assoc,← Preadditive.sum_comp,litSec_proj,id_comp]

lemma riseY_clear (hq : 0 ≤ q) :
    ClearSlotsMap _ _ (fun n => riseY (X n) s (p n) hs hq) :=
  y_clear g hs hp le_rfl _ (fun v n => riseL (X n) v hq)
    (fun _ _ => rise_proj ..) (fun v => riseL_clear g v hq)

lemma down_clear (b : Breeze intParam X) (hq : 0 ≤ q) :
    ∃ f : ∀ n, litY ((X n).sea q) s (p n) hs ⟶ litY ((X n).sea 0) s (p n) hs,
      ClearSlotsMap _ _ f ∧
      (∀ n, riseY (X n) s (p n) hs hq ≫ f n = 𝟙 _) ∧
      (∀ n, f n ≫ riseY (X n) s (p n) hs hq = 𝟙 _) := by
  have := fun n => (b.point n).good.isoY q hq s hs (p n)
  have := fun n => (b.point n).good.isoL q hq
  refine ⟨(fun n => inv _), ?_, (fun n => IsIso.hom_inv_id _), (fun n => IsIso.inv_hom_id _)⟩
  refine y_clear g hs hp le_rfl _ (fun v n => inv (riseL (X n) v hq)) (fun n v => ?_)
    (fun v => inv_riseL_clear b v hq _ (fun _ => IsIso.hom_inv_id _))
  rw [IsIso.comp_inv_eq,assoc,rise_proj,IsIso.inv_hom_id_assoc]

variable {K : ℤ → Place ℚ → ℤ} (e : ∀ n, Hood s (p n) (K n))

lemma closeBudget :
    Poly intParam (fun n => 2 * |((cabinAt (X n) 0 (p n) arch_mem).closeCost
      (cabinAt (X n) 0 0 ((e n).sub arch_mem)) (K n) : ℝ)|) := by
  let := Fintype.ofFinite (Closings sky s)
  have hs := (e 0).sub arch_mem
  have t (z : Finset (Closings sky s)) : Poly intParam (fun n => ∑ v ∈ z, |(K n v : ℝ)|) := by
    classical
    induction z using Finset.induction_on with
    | empty => simp; exact .const ..
    | @insert v z h ih =>
      simp only [Finset.sum_insert h]
      exact (((hp.eval v).neg.congr fun n => ((e n).edge v).symm).abs).add ih
  refine (Poly.const _ 2).mul (Poly.abs (?_))
  refine (((cabin_H g 0 arch_mem hp).max (cabin_H g 0 hs (.const _ 0))).max
    (t Finset.univ)).of_le' fun n => ?_
  rw [abs_of_nonneg (Int.cast_nonneg ((cabinAt ..).pos.le.trans
      (Laurent.Model.left_closeCost _ _)))]
  norm_cast
  refine Laurent.Model.closeCost_le _ _ (le_max_of_le_left (le_max_left ..))
    (le_max_of_le_left (le_max_right ..)) fun v => ?_
  exact le_max_of_le_right (Finset.single_le_sum (f := fun v : Closings sky s => |K n v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ v))


lemma hoodPrice (b : Breeze intParam X) (hq : 0 ≤ q) :
    HoodPrice hq e X := by
  have t := (cabin_tame g 0 arch_mem hp).closeYSES
    (cabin_tame g 0 ((e 0).sub arch_mem) (.const _ 0))
    (g.tame.frame (.const ..)) e
  refine ⟨?_,?_,riseY_clear g arch_mem hp hq, down_clear g arch_mem hp b hq⟩
  · unfold cover
    apply lit_clear
    simp_rw [Atlantic.closeY_mat]
    exact Docks.ZeroLag.of_drop t.proj (closeBudget g hp e)
      fun n => (Laurent.Model.closeY_fringe ..).drop
  · unfold hatch
    apply lit_clear
    simp_rw [Atlantic.closeYSES_s_mat]
    exact Docks.ZeroLag.of_drop t.s (closeBudget g hp e)
      fun n => (Laurent.Model.closeYSES_s_fringe ..).drop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare
