module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco

/-!
# Away-padding

Here is a way to compute ideal relations in a box slot even though its degree
need not be wide. Add a sufficiently large breeze (archimedean padding on every
active axis). Not only the slot map but also the slot map at the lower end of
*any* cut is an isomorphism; thus ideals transport across too.

At the padded degree the box and any other regular slots of interest (cut internally)
can be computed as ordinary quotients of sections, by corner concentration. If a
guard kills such a slot, this gives an ideal inequality in the padded box, hence in
the original box. And if the target slot is killed by the box pins we can compute
the kernel in the box itself of restriction to that slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat
open scoped Cut Classical ENNReal

variable {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
variable [Fintype I]

namespace Eco
open Filter Subobject
-- allowing uniform ambient assumptions

variable [LinearOrder I] [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {P Q : Box I p} {D E : T I p}
variable {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c)

variable {ps : List (Cut (T I p))}

abbrev drop (X : Sh I (T I p) C) (ps) (D : T I p) :=
  (Γmap (QSlot.π X ps)).app D

abbrev seed (X : Sh I (T I p) C) (D) (e : Cut (T I p)) : Subobject ((Γ X).obj D) :=
  imageSubobject (QSlot.inc (Γ X) e D)

omit [LinearOrder I] [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
private lemma push_seed [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {P : Box I p} {D : T I p} {X : Sh I (T I p) C}
    (e) (t : Epi (drop X P.pins (D-e.1))) :
    (seed X D e).push (drop X P.pins D) = (book X).ideal P D e := by
  rw [seed, ← Subobject.image_comp, QSlot.inc, drop, NatTrans.naturality,
      Subobject.image_comp, image_eq_top_iff.mpr t, push_top]
  exact congrArg (imageSubobject ·) (book.up X P (sub_le_self D e.property)).symm

omit [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
lemma projection [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {D : T I p} {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c) {ps : List (Cut (T I p))}
    (a : QSlot.Regular X ps) (w : Corners ps D Twist.Wide) :
    QSlot.IsProjection (Γ X) ps (drop X ps D) :=
  a.isProjection (w.mono fun _ hw => h.price.frame.concentrated hw)

include h in
-- As in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.IsProjection.kernel`.
lemma kernel_drop (a : QSlot.Regular X ps) (w : Corners ps D Twist.Wide) :
    kernelSubobject (drop X ps D) = ⨆ e ∈ ps, seed X D e := by
  have k := h.projection a w
  set S := ⨆ e ∈ ps, seed X D e
  refine le_antisymm ?_ (iSup₂_le fun e he => image_le_kernel_iff.mpr (k.kills _ he))
  obtain ⟨g,hg⟩ := k.factors S.proj (fun e he => image_le_kernel_iff.mp (by
    rw [← pull_bot,pull_proj_bot]; exact le_iSup₂_of_le e he le_rfl))
  conv_rhs => rw [← pull_proj_bot S, pull_bot, ← hg, kernel_comp]
  exact kernel_le_pull ..

omit [LinearOrder I] [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
lemma killed_seed [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {D : T I p} {X : Sh I (T I p) C} {ps : List (Cut (T I p))}
    {e} (k : QSlot.Killed (QSlot X ps) e) :
    seed X D e ≤ kernelSubobject (drop X ps D) := by
  rw [seed,image_le_kernel_iff,QSlot.inc,drop,NatTrans.naturality]
  have z : QSlot.inc (Γ (QSlot X ps)) e D = 0 :=
    (congrArg (sections I C).map (k D)).trans ((sections I C).map_zero ..)
  exact (congrArg (_ ≫ ·) z).trans (comp_zero ..)

include h

omit h [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
lemma up_iso [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {D E : T I p} {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c)
    (P : Box I p) {r} (hr : 0 ≤ r) (d : D ≤ E)
    (he : E = D + breeze P.active r) :
    IsIso ((book X).up P d) := by
  subst E; rw [book.up]
  exact h.breeze_iso hr (h.pins P)
    (fun i hi => ⟨_,QSlot.killed _ (P.pin_mem hi)⟩) D

lemma up_ideal (P : Box I p) {r} (hr : 0 ≤ r) (d : D ≤ E)
    (he : E = D + breeze P.active r) (e) :
    ((book X).ideal P D e).push ((book X).up P d) = (book X).ideal P E e := by
  have := h.up_iso P hr (sub_le_sub_right d e.1) (by rw [he,add_sub_right_comm])
  exact (book X).onto (le_refl P) d e inferInstance

private lemma high (hd : Good P.active D) :
    ∀ᶠ r in atTop, Epi (drop X P.pins (D + breeze P.active r)) := by
  filter_upwards [hd.corners (fun _ he => P.internal he)] with r w
  exact (h.projection (h.pins P) w).epi

lemma harvest (hd : Good P.active D) {e} (he : Internal P.active e) :
    ∀ᶠ r in atTop,
      let E := D + breeze P.active r
      (seed X E e).push (drop X P.pins E) = (book X).ideal P E e := by
  filter_upwards [h.high (hd.lower he)] with r w
  exact push_seed _ (by rwa [add_sub_right_comm])

private lemma kernel_high (hd : Good P.active D)
    (a : QSlot.Regular X ps) (hp : ∀ e ∈ ps, Internal P.active e) :
    ∀ᶠ r in atTop,
      let E := D + breeze P.active r
      (kernelSubobject (drop X ps E)).push (drop X P.pins E) =
        ⨆ e ∈ ps, (book X).ideal P E e := by
  filter_upwards [hd.corners hp,
    (eventually_all_finite (List.finite_toSet ps)).mpr
      (fun e he => h.harvest hd (hp e he))] with r w k
  dsimp only
  rw [h.kernel_drop a w]
  simpa only [push_iSup] using (iSup_congr fun e => iSup_congr fun he => k e he)

/-- Incidence in the box. -/
lemma bound {e f g} (he : Internal P.active e) (hf : Internal P.active f)
    (hg : Internal P.active g)
    (a : QSlot.Regular X [e,f]) (k : QSlot.Killed (QSlot X [e,f]) g) :
    (book X).Bound P e f g := by
  intro D hd
  obtain ⟨r,hr,hg,hk⟩ := ((eventually_ge_atTop 0).and
    ((h.harvest hd hg).and (h.kernel_high hd a (by simpa using And.intro he hf)))).exists
  have := h.up_iso P hr (breeze_le hr P.active D) rfl
  rw [← push_le_push_iff ((book X).up P (breeze_le hr P.active D)), push_sup]
  simp only [h.up_ideal P hr _ rfl]
  dsimp only at hg hk
  rw [← hg]
  apply (push_mono _ (killed_seed k)).trans
  rw [hk]
  simp

omit h in
/-- The box restricts to this slot, in any degree. -/
def Sends (X : Sh I (T I p) C) (P : Box I p) (ps : List (Cut (T I p))) : Prop :=
  ∀ e ∈ P.pins, QSlot.Killed (QSlot X ps) e

omit h [LinearOrder I] [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
lemma Sends.folio [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {P : Box I p} {X : Sh I (T I p) C} {ps : List (Cut (T I p))}
    (k : Sends X P ps) (D) :
    Folio.Sends X (P.page D) ⟨ps,D⟩ :=
  Folio.sends_res X le_rfl k

omit h in
lemma Sends.comm (k : Sends X P ps) (d : D ≤ E) :
    (k.folio D).res ≫ (Γ (QSlot X ps)).map (homOfLE d) =
      (book X).up P d ≫ (k.folio E).res := by
  let j : Folio.Sends X ⟨ps,D⟩ ⟨ps,E⟩ := Folio.sends _ (Folio.le_of_subset d fun _ => id)
  let i := Folio.sends X (Row.page_mono (le_refl P) d)
  rw [← j.res_of_deg,(k.folio _).res_comp]
  exact (i.res_comp (k.folio E)).symm

omit h [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
private lemma carry [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {A B D E : C} (l : A ⟶ B) (r : D ⟶ E)
    (i : A ⟶ D) [IsIso i] (j : B ⟶ E) [IsIso j]
    (w : l ≫ j = i ≫ r) [Epi r] :
    Epi l ∧ (kernelSubobject l).push i = kernelSubobject r := by
  constructor
  · have e : l = i ≫ r ≫ inv j := by rw [← Category.assoc, ← w, Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
    rw [e]; infer_instance
  · have hk : kernelSubobject (l ≫ j) = kernelSubobject l := by
      rw [kernel_comp,kernel_eq_bot_iff.mpr inferInstance,pull_bot]
    rw [← hk,congrArg (kernelSubobject ·) w,kernel_comp,push_pull_of_epi]

lemma reads (hd : Good P.active D) (a : QSlot.Regular X ps)
    (hp : ∀ e ∈ ps, Internal P.active e) (k : Sends X P ps) :
    Epi (k.folio D).res ∧ kernelSubobject (k.folio D).res = ⨆ e ∈ ps, (book X).ideal P D e := by
  obtain ⟨r,hr,hs,hw,hk⟩ := ((eventually_ge_atTop 0).and
    ((h.high hd).and ((hd.corners hp).and (h.kernel_high hd a hp)))).exists
  let E := D + breeze P.active r
  have eq : drop X P.pins E ≫ (k.folio E).res = drop X ps E :=
    (k.folio E).π_res.trans (by
      change (Γ X).map (𝟙 E) ≫ _ = _
      rw [(Γ X).map_id,Category.id_comp])
  have : Epi (drop X ps E) := (h.projection a hw).epi
  have := epi_of_epi_fac eq
  let d := breeze_le hr P.active D
  have := h.breeze_iso hr a (S := P.active) (fun i hi => ⟨_,k _ (P.pin_mem hi)⟩) D
  have := h.up_iso P hr d rfl
  obtain ⟨t,b⟩ := carry _ _ _ _ (k.comm d)
  refine ⟨t,push_injective ((book X).up P d) ?_⟩
  rw [b]
  simp only [push_iSup,h.up_ideal P hr d rfl]
  dsimp only at hk
  rw [← hk, ← eq, kernel_comp, push_pull_of_epi]

lemma by_rule {e f g} (he : Internal P.active e) (hf : Internal P.active f)
    (hg : Internal P.active g) (r : (phaseBonus p).Rule e f g) :
    (book X).Bound P e f g :=
  h.bound he hf hg (h.bonus.regular_pair h.sheaf r) (h.bonus.killed_pair h.sheaf r)

lemma crt {i} (hi : i ∈ P.active) {f g : Stop p} (w : apart f.1 g.1) :
    (book X).Bound P (pin i f) (pin i g) 0 := by
  have ha : SlotAcyclic (RΓ X) [pin i f,pin i g] :=
    h.bonus.cr i (p := stamp f) (q := stamp g)
      ((RefinedPole.apart_ofDuration_right ..).mpr w)
  have a : QSlot.Regular X [pin i f,pin i g] :=
    h.sheaf.regular (.pair h.bonus.toInertia.ge
      (h.bonus.regular_single h.sheaf _).clean.nonneg
      (h.bonus.regular_single h.sheaf _).clean.nonneg ha.nonneg)
  exact h.bound (.pin hi) (.pin hi) .zero a (h.sheaf.killed_qslot a (ha.guard _))

omit h [Fintype I] [LinearOrder I] in
lemma triangle [Fintype I] [LinearOrder I]
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {E F G : Cut Seam} (e : E.1.Compact) (f : F.1.Compact) (g : G.1.Compact)
    (w : Profile.Triangle F.1.transpose G.1.transpose E.1) :
    (phaseBonus p).Rule (seamCut i k F) (seamCut j k G) (seamCut i j E) := by
  rw [← seamCut_rev k i, ← seamCut_rev k j]
  exact .inl (.triangle ik.symm jk.symm ij f.transpose g.transpose e w)

omit h [LinearOrder I] [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
lemma of_pins [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {P Q : Box I p} {X : Sh I (T I p) C}
    (w : P ≤ Q) : Sends X P Q.pins := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := P.mem_pins.mp he
  exact (QSlot.killed _ (Q.pin_mem (w.1 hi))).mono (pin_mono (w.2 hi))

lemma press (w : Press P Q) (hd : Good P.active D) :
    Epi ((book X).res w.le D) ∧
    kernelSubobject ((book X).res w.le D) =
      ⨆ i ∈ P.active, (book X).ideal P D (pin i (Q.d i)) := by
  obtain ⟨a,b⟩ := h.reads hd (h.pins Q)
    (fun e he => w.axes ▸ Q.internal he) (of_pins w.le)
  refine ⟨a,b.trans ?_⟩
  refine le_antisymm (iSup₂_le fun e he => ?_) (iSup₂_le fun i hi => ?_)
  · obtain ⟨i,hi,rfl⟩ := Q.mem_pins.mp he
    exact le_iSup₂_of_le i (w.axes.le hi) le_rfl
  · exact le_iSup₂_of_le _ (Q.pin_mem (w.axes.ge hi)) le_rfl

omit h [LinearOrder I] [LengthInf C] [SubobjectComplete C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] in
lemma zero_ideal [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {P : Box I p} {D : T I p} {X : Sh I (T I p) C}
    {e} (k : QSlot.Killed (QSlot X P.pins) e) :
    (book X).ideal P D e = ⊥ := by
  rw [Ledger.ideal,image_eq_bot_iff,Ledger.inc,book.up]
  exact (congrArg (sections I C).map (k D)).trans ((sections I C).map_zero ..)

end Eco
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
