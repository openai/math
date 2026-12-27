module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Normalized readings at a tail

Lift an interval reading back to a fixed section chamber. Estimate:
on sections starting later than the chamber, this canonical lift is
cheap, with decay proportional to how late. We use shrinking on the
archimedean coordinate and simultaneous elimination on the finite
pole increases.

A primer: elimination uses column lifts one place at a time but
independently (not iteratively). It thus costs a *sum*. This is
important as the number of changed places may grow exponentially. Tail
readings in the application need only consider a few places, but
joint epimorphism arguments are cleaner without finite-set bookkeeping.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Tide Preadditive BSD.P3.Vol BSD.Depth

private def correction (X : XTide v C) (reg : X.Regular) {q r} (hqr : q ≤ r)
    {a b} (hq : (X.X q).High a) (hr : (X.X r).High a) (hab : a ≤ b) :
    (X.X r).E b ⟶ (X.X q).E b :=
  ∑ w : changes a b, (X.X r).read w _ (hr.mono hab) le_rfl ≫
    reg.back hqr w _ _ ≫ (X.frame q).column hq hab w


section Single
variable (X : XTide v C) (reg : X.Regular) {q r : ℝ} {hqr : q ≤ r}
    (S : X.toTide.Step hqr) {a b} (hq : (X.X q).High a) (hr : (X.X r).High a)

private theorem correction_read (hab : a ≤ b) :
    (𝟙 _ - X.correction reg hqr hq hr hab ≫ X.alpha hqr (hq.mono hab) (hr.mono hab)) ≫
      ((X.frame _).pull hr hab v).retraction ≫ S.read.atE _ hr =
        S.read.atE _ (hr.mono hab) := by
  let d := 𝟙 _ - X.correction reg hqr hq hr hab ≫ X.alpha hqr (hq.mono hab) (hr.mono hab)
  obtain ⟨y,hy⟩ := (X.X r).inc_kernel hr hab d (fun w => by
    by_cases e : w ∈ changes a b
    · unfold d correction
      rw [sub_comp,Category.id_comp,Category.assoc,Tide.alpha_read,sum_comp]
      rw [Finset.sum_eq_single_of_mem (⟨w,e⟩ : changes a b) (Finset.mem_univ _)]
      · simp
      intro z _ n
      have : z.val ≠ w := fun t => n (Subtype.ext t)
      simp [this]
    exact (((X.X r).localData w).empty (neg_le_neg (changes_covers a b e))).eq_of_tgt ..
    )
  change d ≫ _ = _
  rw [← hy,Category.assoc, SplitMono.id_assoc,← S.read.inc_atE _ hr hab,
    ← Category.assoc,hy]
  simp [d]


def normLift : S.K ⟶ (X.X r).E a :=
  lift (S.splits hq hr) (X.probe reg hqr hq hr).retraction

@[reassoc (attr := simp)]
theorem normLift_read : X.normLift reg S hq hr ≫ S.read.atE _ hr = 𝟙 _ :=
  lift_p ..

theorem read_normLift : S.read.atE _ hr ≫ X.normLift reg S hq hr =
    𝟙 _ - (X.probe reg hqr hq hr).retraction ≫ X.alpha hqr hq hr :=
  p_lift _ (SplitMono.id _)

/-- Reading normalized at the given poles. -/
def normalized : X.toTide.Form ((X.X r).E a) :=
  S.read.post (X.normLift reg S hq hr)

end Single


variable {I : Type} {h : V → ℝ} {u : I → ℝ}
    {X : I → XTide v C} {q r : I → ℝ} {a b : I → Pole V}

namespace FlexBand
variable {T : TameSys C} [T.Law] {reg : ∀ i, (X i).Regular}
    (H : FlexBand T h u reg) (mx : Tame T h u X)
    (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (hq : High X q a) (hr : High X r a) (hab : a ≤ b)
    (he : ∀ i, a i v = b i v)
include H mx mq mr ma mb he hq

private theorem correction_tame :
    T.GoodMap u (fun i => (X i).correction (reg i) (hqr i) (hq i) (hr i) (hab i)) := by
  let s : (Σ i, (changes (a i) (b i))) → I := Sigma.fst
  have mw := (ma.changes mb).joint
  unfold XTide.correction
  apply TameSys.GoodMap.sum
  · simpa using (ma.changes mb).card
  exact (((mx.frame mr).reindex s).here.obj.read mw (mb.comp s)
    ((mb.comp s).eval _).neg ((ma.comp s).eval _).neg _ _).comp
    ((H s (.refl _) (mq.comp s) (mr.comp s) (fun _ => hqr _) mw
      (fun p eq => mem_changes.mp p.2.property (by rw [eq]; exact he _))
      ((mb.comp s).eval _).neg ((ma.comp s).eval _).neg).comp
      (((mx.frame mq).reindex s).column mw (ma.comp s) (mb.comp s) _ _))


theorem readLift (S : ∀ i, (X i).toTide.Step (hqr i)) :
    ∃ f : ∀ i, ((X i).X (r i)).E (b i) ⟶ ((X i).X (r i)).E (a i),
      T.GoodMap u f ∧ ∀ i,
      f i ≫ (S i).read.atE _ (hr i) = (S i).read.atE _ ((hr i).mono (hab i)) := by
  have mh := correction_tame H mx mq mr hqr ma mb hq hr hab he
  have br i := (hr i).mono (hab i)
  have mf := (((mx.frame mr).here.obj.E mb br).id.sub
    (mh.comp (mx.here.alpha mq mr hqr mb (fun i => (hq i).mono (hab i)) br))).comp
      ((mx.frame mr).pull (v := fun _ => v) (.const ..) ma mb hr hab)
  refine ⟨_,mf, fun i => ?_⟩
  rw [Category.assoc,correction_read]

theorem normalized (S : ∀ i, (X i).toTide.Step (hqr i)) :
    T.GoodMap u (fun i => ((X i).normalized (reg i) (S i) (hq i) (hr i)).atE _
      ((hr i).mono (hab i))) := by
  obtain ⟨f,mf,hf⟩ := readLift H mx mq mr hqr ma mb hq hr hab he S
  have mp := FlexBandTest.probe H.here mx.here mq mr hqr ma hq hr
  refine (mf.comp (((mx.frame mr).here.obj.E ma hr).id.sub
    (mp.comp (mx.here.alpha mq mr hqr ma hq hr)))).congr fun i => ?_
  rw [← read_normLift (S := S i),← Category.assoc,hf]
  rfl

end FlexBand


namespace Divisible

variable [CostCat C] {c : ℝ} (D : Divisible h u c X)
    (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (hq : High X q a) (hr : High X r a)
    (he : ∀ i, b i v ≤ a i v)

include mq mr ma mb he

theorem normalized_at (S : ∀ i, (X i).toTide.Step (hqr i)) (hb : High X r b) :
    Weight u (fun i => -(a i v - b i v) / budget c (r i))
      (fun i => ((X i).normalized (D.regular i) (S i) (hq i) (hr i)).atE _ (hb i)) := by
  have eq : ∀ i, a i v = (a i ⊔ b i) v := fun i => by simp [he i]
  have mf := FlexBand.normalized D.band D.tame mq mr hqr ma (ma.sup mb)
    hq hr (fun _ => le_sup_left) eq S
  have z := D.annihilate mq mr hqr mb (ma.sup mb) hb (fun i => (hq i).mono le_sup_left)
    (fun _ => le_sup_right) mf.weight (fun i => by rw [Form.alpha_atE]; simp [normalized])
  simp only [← eq, Form.inc_atE] at z
  exact z


/-- Cost of normalized reading at any later cutoff in a moderate chamber.
The input chamber `b` need not relate to the normalization chamber `a`
except that its archimedean origin is not earlier. -/
theorem norm_cost {A : ∀ i, (X i).toTide.Atlas}
    (H : FlexStep (tameSys C) h u A)
    {t} (mt : Poly u t) (hrt : r ≤ t) (ht : High X t b) :
    Weight u (fun i => -(a i v - b i v) / budget c (r i))
      (fun i => ((X i).normalized (D.regular i) ((A i).step (hqr i))
        (hq i) (hr i)).atE _ (ht i)) := by
  let d i := raiseTo (max ((X i).X (q i)).ceil ((X i).X (r i)).ceil) (b i) (other v)
  have md : SmallPole h u d :=
    mb.raiseTo ((D.tame.here.frame mq).obj.ceil.max (D.tame.here.frame mr).obj.ceil) (.const ..)
  have e : b ≤ d := fun _ => (raiseTo_bump ..).le
  have eq i : b i v = d i v := (raiseTo_bump ..).away (other_ne v).symm
  have hd : High X r d := fun _ => (le_max_right ..).trans (raiseTo_deg ..)
  obtain ⟨f,mf,hf⟩ := H.here mq mr mt hqr hrt md
    (fun _ => (le_max_left ..).trans (raiseTo_deg ..)) hd (fun i => (ht i).mono (e i))
  have w := D.normalized_at mq mr hqr ma md hq hr (fun i => (eq i).ge.trans (he i))
    (fun i => (A i).step (hqr i)) hd

  refine (((D.tame.here.frame mt).obj.inc mb md ht e).weight.comp (mf.weight.comp w)
    |>.of_le (by simp [eq])).congr fun i => ?_
  simp only [normalized,Form.post_atE]
  rw [← Category.assoc (f i),hf, Form.inc_atE_assoc]

end Divisible
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
