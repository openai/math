module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealPetal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EElasticZealDetect

/-!
# Finding internal sets of choke sessions

The eligibility conditions are closed (`SealedZ`). Thus we can
restrict a problem on all eligible sessions to an internal set,
via the support of the data (`exists_basket`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Place Engine.Aurora G.Head
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

namespace SealedZ

attribute [mk_iff fits_iff] Session.Fits
attribute [mk_iff funds_iff] Engine.Aurora.Funds
attribute [mk_iff eligible_iff] Session.Eligible

theorem funds (a : Atlas b) (g σ j i) : SealedZ (Funds a g σ j i) := by
  apply congr _ (fun _ => (funds_iff ..).symm)
  refine and (int .id) ?_
  refine and (price .id _) ?_
  refine and (imp (fun _ => price (.mul .id (.const _)) _)) ?_
  refine and (imp (fun _ => price .id _)) ?_
  refine and (imp (fun _ => imp (fun _ => little .id (.const _)))) ?_
  refine and (all (fun _ => imp (fun _ => imp (fun _ => little .id (.const _))))) ?_
  refine and (all (fun _ => imp (fun _ => imp (fun _ => little .id (.const _))))) ?_
  refine and (all (fun _ => imp (fun _ => imp (fun _ => little .id (.const _))))) ?_
  exact all (fun _ => all (fun _ => imp (fun _ => imp (fun _ => price .id _))))

omit [Request] [Design] [Forecast] [Zoom] in
theorem lifts_all {A R : Type} [Reps A R] {ι : Type} [Finite ι]
    {P : ι → A → Prop} (h : ∀ i, Lifts (P i)) :
    Lifts (fun a => ∀ i, P i a) :=
  liftsOn_iff_detect_both.mpr ⟨DetectOn.forall_finite (fun i => (h i).detect),
    all (fun i => of_lifts (h i))⟩

omit [Request] [Design] [Forecast] in
theorem lifts_pos_int {A R : Type} [Reps A R] {f : A → K}
    (hf : Lifts f) (hint : ∀ x, IntK (f x)) :
    Lifts (fun x => 0 < f x) :=
  liftsOn_iff_detect_both.mpr ⟨DetectOn.lt (.const 0) hf,
    (le (LiftsOn.const 1) hf).congr fun x => ⟨zero_lt_one.trans_le,
      fun h => (zero_add _).symm.trans_le (IntK.zero.add_one_le (hint x) h)⟩⟩

omit [Request] [Design] [Forecast] in
theorem lifts_zero_int {A R : Type} [Reps A R] {f : A → K}
    (hf : Lifts f) (hint : ∀ x, IntK (f x)) :
    Lifts (fun x => f x = 0) :=
  ((lifts_pos_int hf hint).not.and
    (lifts_pos_int hf.neg (fun x => (hint x).neg)).not).congr
    (fun x _ => propext (by dsimp only; rw [not_lt, not_lt, neg_nonpos, le_antisymm_iff]))

theorem lifts_fits (n : Node b.page) : Lifts (fun s : Session a => s.Fits n) := by
  have hp : Lifts (Session.parent (a := a)) := Session.lifts_parent .id
  have hz (i) : Lifts (fun s : Session a => s.parent i = 0) :=
    lifts_zero_int (hp.apply i) (fun s => s.int_parent i)
  have he : Lifts (fun s : Session a => s.parent = 0) :=
    (lifts_all hz).congr (fun _ _ => propext funext_iff.symm)
  apply LiftsOn.congr _ (fun _ _ => propext (fits_iff ..).symm)
  apply LiftsOn.and (lifts_pos_int (Session.lifts_cash .id) Session.int_cash)
  apply LiftsOn.and ((LiftsOn.const _).imp he)
  exact lifts_all (fun _ => lifts_all (fun _ =>
    (LiftsOn.const _).imp (he.not.and
      (lifts_all fun i => (LiftsOn.const _).imp (hz i)))))

theorem fits (n : Node b.page) : SealedZ (fun s : Session a => s.Fits n) :=
  of_lifts (lifts_fits n)

theorem eligible (h : a.toSheet.Readable) (ha : b.ann.a ≠ 0)
    (g : Roll b.page K) (n : Node b.page) :
    SealedZ (fun s : Session a => s.Eligible g n) := by
  have cell : Lifts (Session.cell (a := a)) := Session.lifts_cell .id
  have aper (t) : SealedZ (fun s : Session a => b.dial.Ap b.ann t (a.y s.cell)) :=
    (ap _ _ _ (mon_pos _).le ha).comp (h.y.comp cell (Set.mapsTo_univ ..))
  have book (j : Job b.page) : SealedZ (fun s : Session a => Age.book a s.cell j) := by
    cases j <;> exact aper _
  apply congr _ (fun _ => (eligible_iff ..).symm)
  refine and (fits _) ?_
  refine and (of_lifts ((h.works.apply n.job).comp cell (Set.mapsTo_univ ..))) ?_
  refine and (aper _) ?_
  refine and (book _) ?_
  exact and
    (all (fun i => (funds a _ _ _ _).comp ((Session.lifts_parent .id).apply i)))
    (price ((Session.lifts_cash .id).mul (.const _)) _)

end SealedZ

variable {g : Roll b.page K} {n : Node b.page}

theorem exists_basket_of_detect (h : a.toSheet.Readable) (ha : b.ann.a ≠ 0)
    {P : Session a → Prop} (hd : DetectOn Set.univ P)
    (he : ∀ s, P s → s.Eligible g n) :
    ∃ U, Basket g n U ∧ ∀ s, P s → s ∈ U :=
  let ⟨_,hl,hp,hm⟩ := (SealedZ.eligible h ha g n).cuts hd he
  ⟨_, ⟨hl, hm _⟩, hp⟩

variable {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem exists_basket (h : a.toSheet.Readable) (ha : b.ann.a ≠ 0)
    {f : Session a → A → B} (hf : Lifts (Function.uncurry f))
    (mask : ∀ s, ¬ s.Eligible g n → f s = 0) :
    ∃ U, Basket g n U ∧ ∀ s, s ∉ U → f s = 0 := by
  have hd : DetectOn Set.univ (fun s => f s ≠ 0) :=
    (((DetectOn.ne hf (.const 0)).mono (Set.subset_univ _)).exists_cart).congr
      fun _ _ => Function.ne_iff.symm
  obtain ⟨U,hb,hm⟩ := exists_basket_of_detect h ha hd
    (fun s => not_imp_comm.mp (mask s))
  exact ⟨U,hb,fun s => not_imp_comm.mp (hm s)⟩

theorem Petal.sandwich (h : a.toSheet.Readable) (ha : b.ann.a ≠ 0)
    {f : Session a → Booth → B}
    (hf : Petal n {s | s.Eligible g n} f) :
    ∃ U, Basket g n U ∧ Petal n U f :=
  let ⟨_,hb,hm⟩ := exists_basket h ha hf.lift fun _ => hf.mask
  ⟨_, hb, hf.lift, hf.ready, hm _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
