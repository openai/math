module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.WildAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Intersection tile for a cubby

In the tape at cubby width, `hold` inside the saturation of
a kernel, `bin` for a branch set or `belt` for one branch
with age.

* `two`: `T.tile` allows paying the asking depth (`Stage.ask`)
  to join two such subobjects. Apply this to age increments,
  `two_belt`.
* Iterate for disjoint sets of full branches (`partition`),
  paying the total bill across pairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K : Level} {h : K₀ ≤ K}

namespace Cubby

variable (c : Cubby s h) {A : Arith} (T : Tape A)


variable (σ τ : Branch h) (i j : unitInterval)

abbrev ink : Profile := c.box.pulse K σ.color

def hold (p : Profile) : Subobject (T.obj c.w) := sat (T.kernel c.w p)

abbrev bin (a) := c.hold T (c.paint a)

abbrev belt := c.hold T (i.val • c.ink σ)

section pull

variable [T.Base]

lemma paint_rational (a) : Rational (T.kernel c.w (c.paint a)) := by
  induction a using Finset.induction_on with
  | empty => rw [paint_empty, T.kernel_zero]; exact rational_top _
  | insert σ a hs ih =>
    rw [paint_insert_sup _ _ hs, T.kernel_sup _ (c.box.pulse_nonneg _ _) (c.paint_nonneg _)]
    exact (T.rational_kernel_pulse ..).inf ih

lemma bin_anti : Antitone (c.bin T) := fun a b le =>
  (c.paint_rational T b).sat_mono (c.paint_rational T a)
    (T.kernel_antitone _ (c.paint_nonneg a) (c.paint_mono le))

lemma bin_empty : c.bin T ∅ = ⊤ := by simp [bin,paint_empty,hold]

lemma belt_anti : Antitone (c.belt T σ) := fun _ _ le =>
  (c.kernel_ratio T _ _).sat_mono (c.kernel_ratio T _ _) (c.anti_ratio T _ le)

lemma belt_pull :
    c.belt T σ i = (sat (c.ageB T σ i)).pull (c.fork T σ) := by
  rw [← (c.rational_ageB T σ i).sat_pull, pull_ageB]
  rfl

lemma belt_one : c.belt T σ 1 = kernelSubobject (c.fork T σ) := by
  rw [belt_pull, ageB_one, sat_bot, Subobject.pull_bot]

lemma bin_singleton : c.bin T {σ} = kernelSubobject (c.fork T σ) := by
  rw [← belt_one]
  simp [bin,belt,paint_singleton,ink]

lemma tailIn_eq {Y : A.C} (f : c.branch T σ ⟶ Y) :
    c.tailIn T f i = (c.belt T σ i).push (c.fork T σ ≫ f) := by
  rw [belt_pull, Subobject.push_comp, Subobject.push_pull_of_epi]
  rfl

end pull

lemma ink_regular : (c.ink σ).Regular K :=
  ⟨c.box.lsc_pulse _ _, c.box.bv_pulse _ _, c.box.atLevel_pulse _ _⟩

lemma ink_sep (hne : σ ≠ τ) : σ.color ≠ τ.color :=
  fun he => hne (Subtype.ext (inv_injective he))

lemma ink_joint (hne : σ ≠ τ) :
    i.val • c.ink σ + j.val • c.ink τ = i.val • c.ink σ ⊔ j.val • c.ink τ := by
  ext z
  simp only [ink, Profile.add_apply, Profile.smul_apply, FreqBox.pulse_apply, Profile.sup_apply]
  split_ifs with hs ht
  · exact False.elim (ink_sep σ τ hne (hs.2.symm.trans ht.2))
  · rw [mul_zero, add_zero, max_eq_left (mul_nonneg i.property.1 c.box.pos.le)]
  · rw [mul_zero, zero_add, max_eq_right (mul_nonneg j.property.1 c.box.pos.le)]
  · simp

lemma belt_inf [T.Base] (hne : σ ≠ τ) :
    c.belt T σ i ⊓ c.belt T τ j = c.hold T (i.val • c.ink σ + j.val • c.ink τ) := by
  rw [hold, ink_joint _ _ _ _ _ hne, T.kernel_sup _
    ((c.ink_regular σ).smul i.property.1).nonneg
    ((c.ink_regular τ).smul j.property.1).nonneg]
  exact ((c.kernel_ratio T i _).sat_inf (c.kernel_ratio T j _)).symm

lemma ink_le :
    i.val • c.ink σ ≤ c.box.pulse K₀ 1 := by
  apply le_trans _ (c.branch_le σ)
  simpa using smul_le_smul_of_nonneg_right i.property.2 (c.ink_regular σ).nonneg

private def edge : Strip K := ⟨c.box.x,c.box.y,σ.color,c.box.xy.le⟩

private lemma ink_mem (a : ℝ) (x) (hx : (a • c.ink σ).down K x ≠ 0) :
    x ∈ (c.edge σ).set := by
  rw [Profile.down_smul] at hx
  obtain ⟨⟨lo,hi⟩,he⟩ := (c.box.pulse_ne_iff ..).mp (right_ne_zero_of_mul hx)
  exact ⟨⟨lo.le,hi.le⟩,by rw [← K.resTime_liftTime x]; exact he⟩

private lemma ink_height (δ : unitInterval) {a : ℝ} (ha : a ≤ δ.val) (x) :
    (a • c.ink σ).down K x ≤ δ.val * c.box.h :=
  mul_le_mul ha (c.box.pulse_le_h ..) ((c.ink_regular σ).nonneg _) δ.property.1

variable [Shifts A] [H.Good A] [T.Good] [T.Detection]

private lemma two (hne : σ ≠ τ) (δ : unitInterval)
    (r : Profile) (hr : r.Regular K)
    (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ δ.val) (hb : 0 ≤ b) (hb' : b ≤ δ.val)
    (hle : r + a • c.ink σ + b • c.ink τ ≤ c.box.pulse K₀ 1) :
    (s.ask A σ τ δ).onSub (c.hold T r) ≤
    c.hold T (r + a • c.ink σ) ⊔ c.hold T (r + b • c.ink τ) := by
  have ne : (c.edge σ).g ≠ (c.edge τ).g := ink_sep σ τ hne
  refine T.tile hr ((c.ink_regular σ).smul ha) ((c.ink_regular τ).smul hb)
    (c.ink_mem σ _) (c.ink_mem τ _) (c.ink_height σ δ ha') (c.ink_height τ δ hb')
    (Set.disjoint_left.mpr fun _ hs ht => ne (hs.2.symm.trans ht.2))
    (s.toll_nonneg σ τ δ) (s.toll_pin σ τ δ) (s.toll_level σ τ δ)
    (fun v => ?_) (((Profile.mu_mono hle).trans (c.μ_pulse_le _ _)).trans_lt c.box_μ_lt)
  rw [Stage.toll_down,Stage.rate]
  refine mul_le_mul ?_ ?_ MeasureTheory.measureReal_nonneg
    (mul_nonneg δ.property.1 (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_left c.contact δ.property.1)
    dsimp [edge]
    exact le_of_eq (by ring)
  · have hlen : c.box.len ≤ 0.54 := c.box.len_le.trans (by norm_num)
    simpa only [edge,Branch.color,inv_inv] using strip_le_brush v _ _ ne hlen hlen

lemma two_belt (hne : σ ≠ τ) (δ i' j' : unitInterval)
    (hi : i ≤ i') (hj : j ≤ j') (hi' : i'.val ≤ i.val + δ.val)
    (hj' : j'.val ≤ j.val + δ.val) :
    (s.ask A σ τ δ).onSub (c.belt T σ i ⊓ c.belt T τ j) ≤
      (c.belt T σ i' ⊓ c.belt T τ j) ⊔ (c.belt T σ i ⊓ c.belt T τ j') := by
  have hiadd (X : Profile) : i.val • c.ink σ + X + (i'.val-i.val) • c.ink σ =
      i'.val • c.ink σ + X := by rw [sub_smul]; abel
  have hjadd (X : Profile) : X + j.val • c.ink τ + (j'.val-j.val) • c.ink τ =
      X + j'.val • c.ink τ := by rw [sub_smul]; abel
  simp only [belt_inf _ _ _ _ _ _ hne]
  conv_rhs =>
    lhs; arg 3
    rw [← hiadd]
  conv_rhs =>
    rhs; arg 3
    rw [← hjadd]
  refine c.two T σ τ hne δ _
    (((c.ink_regular σ).smul i.property.1).add ((c.ink_regular τ).smul j.property.1))
    _ _ (sub_nonneg.mpr hi) (by linarith only [hi']) (sub_nonneg.mpr hj)
    (by linarith only [hj']) ?_
  rw [hiadd,hjadd,ink_joint _ _ _ _ _ hne]
  exact sup_le (c.ink_le _ _) (c.ink_le _ _)

/-- Iteration with two disjoint blocks, abstracting the prior. -/
private def Contest (a b : Finset (Branch h)) (d : Depth A) : Prop :=
  Disjoint a b → ∀ p, Disjoint a p → Disjoint b p →
    d.onSub (c.bin T p) ≤ c.bin T (a ∪ p) ⊔ c.bin T (b ∪ p)

private lemma contest_one :
    c.Contest T {σ} {τ} (s.ask A σ τ 1) := by
  intro hab p hs ht
  rw [Finset.disjoint_singleton_left] at hs ht
  have hne : σ ≠ τ := by simpa using hab
  have he (a) {p} (hn : a ∉ p) :
      c.paint p + (1 : ℝ) • c.ink a = c.paint (insert a p) := by
    rw [c.paint_insert _ hn, one_smul, add_comm]
  rw [Finset.singleton_union,Finset.singleton_union]
  unfold bin
  rw [← he σ hs, ← he τ ht]
  refine c.two T σ τ hne 1 (c.paint p)
    (Profile.Regular.sum fun u _ => c.ink_regular u) _ _
    zero_le_one le_rfl zero_le_one le_rfl ?_
  rw [he σ hs, he τ (by simp [hne.symm,ht])]
  exact c.paint_le _

section
variable {c T} {a b : Finset (Branch h)} {d e : Depth A}
omit [Shifts A] [H.Good A] [T.Good] [T.Detection]

private lemma Contest.swap (h : c.Contest T a b d) : c.Contest T b a d := by
  intro h' p hb ha
  rw [sup_comm]
  exact h h'.symm p ha hb

private lemma empty : c.Contest T ∅ b d := by
  intro _ p _ _
  rw [Finset.empty_union]
  exact le_sup_of_le_left (d.onSub_le _)

private lemma Contest.addOne [T.Base] {σ} (hs : σ ∉ a)
    (hs' : c.Contest T {σ} b d) (ha' : c.Contest T a b e) :
    c.Contest T (insert σ a) b (d + e) := by
  intro hab p hap hbp
  rw [Finset.disjoint_insert_left] at hab hap
  rw [Depth.add_onSub]
  refine (e.onSub_mono (hs' (by simpa using hab.1) p (by simpa using hap.1) hbp)).trans ?_
  rw [Depth.onSub_sup,Finset.singleton_union]
  refine sup_le ((ha' hab.2 (insert σ p) (Finset.disjoint_insert_right.mpr ⟨hs,hap.2⟩)
    (Finset.disjoint_insert_right.mpr ⟨hab.1,hbp⟩)).trans ?_)
    (le_sup_of_le_right (e.onSub_le _))
  rw [Finset.union_insert, Finset.union_insert, Finset.insert_union]
  exact sup_le_sup le_rfl (c.bin_anti T (Finset.subset_insert _ _))

end

private lemma contest (a b : Finset (Branch h)) :
    c.Contest T a b (s.bill A a b) := by
  unfold Stage.bill
  induction a using Finset.induction_on with
  | empty => exact empty
  | insert σ a hs ha =>
    rw [Finset.sum_insert hs]
    refine Contest.addOne hs ?_ ha
    clear ha
    apply Contest.swap
    induction b using Finset.induction_on with
    | empty => exact empty
    | insert τ b ht hb =>
      rw [Finset.sum_insert ht]
      exact Contest.addOne ht (c.contest_one T σ τ).swap hb

lemma partition (a : Finset (Branch h)) :
    (s.bill A a aᶜ).down (T.obj c.w) ≤ c.bin T a ⊔ c.bin T aᶜ := by
  simpa only [bin_empty, Depth.onSub_top, Finset.union_empty] using
    c.contest T a aᶜ disjoint_compl_right ∅ (by simp) (by simp)

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
