module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bounds

/-!
Support and subdivision, adapting `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Cuts`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Geometry

variable {ι : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype ι] (S : Geometry ι X) {s t : Zone ι} {u v : Series ι X}
variable {f : Form ι} {a b : ℝ} {p : (ι → ℝ) → Prop}

lemma act_comm (s t u) : (S.cut t).act ((S.cut s).act u) = (S.cut s).act ((S.cut t).act u) := by
  rw [← LM.act_mul, (S.commute _ _).eq, LM.act_mul]

lemma act_proj (s u) : (S.cut s).act ((S.cut s).act u) = (S.cut s).act u := by
  rw [← LM.act_mul, S.cut_idem]

lemma act_compl (s u) : (S.cut sᶜ).act u = u - (S.cut s).act u := by
  rw [S.cut_compl, LM.act_sub, LM.act_one]

lemma split (s u) : (S.cut s).act u + (S.cut sᶜ).act u = u := by
  rw [S.act_compl, add_sub_cancel]

lemma band_iff {I : Band} : (∀ᶠ x in S.supp u, f x ∈ I) ↔ (S.cut (I.cut f)).act u = u := by
  simp [← S.zone]

lemma blind_zone (h : S.cut s = S.cut t) :
    ∀ᶠ x in S.supp u, x ∈ s ↔ x ∈ t := by
  have h' {s t} (h : S.cut s = S.cut t) : ∀ᶠ x in S.supp u, x ∈ s → x ∈ t := by
    have : ∀ᶠ x in S.supp u, x ∉ s ⊓ tᶜ := by
      rw [S.outside, S.cut_inf, h, ← S.cut_inf]
      simp
    simpa using this
  exact ((h' h).and (h' h.symm)).mono fun _ hx => ⟨hx.1, hx.2⟩

@[simp] lemma supp_bot : S.supp u = ⊥ ↔ u = 0 := by
  rw [← eventually_false_iff_eq_bot]
  change (∀ᶠ x in S.supp u, x ∈ (⊥ : Zone ι)) ↔ _
  rw [S.zone, S.cut_bot, LM.act_zero, eq_comm]

lemma eq_zero (h : ∀ᶠ _ in S.supp u, False) : u = 0 :=
  S.supp_bot.mp (eventually_false_iff_eq_bot.mp h)

lemma neBot (h : u ≠ 0) : (S.supp u).NeBot := by simpa [neBot_iff] using h

@[simp] lemma supp_zero : S.supp 0 = ⊥ := S.supp_bot.mpr rfl

lemma supp_test {F : Filter (ι → ℝ)}
    (h : ∀ s : Zone ι, (S.cut s).act u = u → ∀ᶠ x in F, x ∈ s) : F ≤ S.supp u :=
  fun _ ⟨_, hs, hs'⟩ => (h _ hs).mono hs'

@[simp] lemma supp_neg (u) : S.supp (-u) = S.supp u := by
  apply le_antisymm <;> apply S.supp_test <;> simp [S.zone]

lemma ev_add (h : ∀ᶠ x in S.supp u, p x) (k : ∀ᶠ x in S.supp v, p x) :
    ∀ᶠ x in S.supp (u + v), p x := by
  obtain ⟨s, h, hs⟩ := h; obtain ⟨t, k, ht⟩ := k
  have h' : ∀ᶠ x in S.supp u, x ∈ s ⊔ t := (S.zone.mpr h).mono (fun _ => Or.inl)
  have k' : ∀ᶠ x in S.supp v, x ∈ s ⊔ t := (S.zone.mpr k).mono (fun _ => Or.inr)
  exact ⟨s ⊔ t, by rw [map_add, S.zone.mp h', S.zone.mp k'],
    fun _ hx => Or.elim hx (fun h => hs h) (fun h => ht h)⟩

lemma ev_sub (h : ∀ᶠ x in S.supp u, p x) (k : ∀ᶠ x in S.supp v, p x) :
    ∀ᶠ x in S.supp (u - v), p x := by
  rw [sub_eq_add_neg]; exact S.ev_add h (by rwa [S.supp_neg])

lemma ev_cut (s) (h : ∀ᶠ x in S.supp u, p x) : ∀ᶠ x in S.supp ((S.cut s).act u), p x :=
  h.filter_mono (S.supp_cut_le ..)

lemma cut_iff : (∀ᶠ x in S.supp ((S.cut s).act u), p x) ↔ ∀ᶠ x in S.supp u, x ∈ s → p x := by
  constructor
  · intro h
    rw [← S.split s u]
    exact S.ev_add (h.mono fun _ hx _ => hx)
      ((S.supp_cut sᶜ u).mono fun _ hx k => (Zone.mem_compl.mp hx k).elim)
  · intro h
    exact ((S.ev_cut s h).and (S.supp_cut s u)).mono fun _ hx => hx.1 hx.2

lemma cut_act_eq (h : ∀ᶠ x in S.supp u, x ∈ s ↔ x ∈ t) :
    (S.cut s).act u = (S.cut t).act u := by
  rw [← S.zone.mp (S.cut_iff.mpr (h.mono fun _ => Iff.mp)), S.act_comm]
  exact S.zone.mp (S.cut_iff.mpr (h.mono fun _ => Iff.mpr))

lemma cut_high (f a u) : ∀ᶠ x in S.supp ((S.cut (high f a)).act u), a ≤ f x :=
  S.supp_cut (high f a) u

lemma cut_low (f a u) : ∀ᶠ x in S.supp ((S.cut (high f a)ᶜ).act u), f x < a := by
  simpa using S.supp_cut (high f a)ᶜ u

lemma cut_band (I : Band) (f u) : ∀ᶠ x in S.supp ((S.cut (I.cut f)).act u), f x ∈ I := by
  simpa using S.supp_cut (I.cut f) u

lemma ev_zero : ∀ᶠ x in S.supp 0, p x := by simp

lemma bdd_zero : S.Bdd 0 := ⟨_, Zone.bdd_bot, ev_zero _⟩

lemma bdd_cut (h : s.Bdd) (u) : S.Bdd ((S.cut s).act u) := ⟨_, h, S.supp_cut ..⟩

variable {S}

lemma Bdd.cut (h : S.Bdd u) (s) : S.Bdd ((S.cut s).act u) :=
  let ⟨_, ht, h⟩ := h; ⟨_, ht, S.ev_cut s h⟩

lemma Bdd.neg (h : S.Bdd u) : S.Bdd (-u) := by simpa only [Bdd, S.supp_neg] using h

lemma Bdd.add (h : S.Bdd u) (k : S.Bdd v) : S.Bdd (u + v) :=
  let ⟨_, hs, h⟩ := h; let ⟨_, ht, k⟩ := k
  ⟨_, hs.sup ht, S.ev_add (h.mono fun _ => Or.inl) (k.mono fun _ => Or.inr)⟩

lemma Bdd.sub (h : S.Bdd u) (k : S.Bdd v) : S.Bdd (u - v) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma bdd_iff : S.Bdd u ↔ ∀ i, Tight (S.supp u) (ax i) := tight_axes

lemma Bdd.tight (h : S.Bdd u) (f : Form ι) : Tight (S.supp u) f :=
  Tight.of_ax fun i _ => bdd_iff.mp h i

variable (S)

lemma slab_sub (f : Form ι) (hab : a ≤ b) :
    S.cut (slab f a b) = S.cut (high f a) - S.cut (high f b) := by
  rw [slab, sdiff_eq, S.cut_inf, S.cut_compl, mul_sub, mul_one,
    ← S.cut_inf, inf_eq_right.mpr (high_anti f hab)]

lemma band_sub (I : Band) (f) :
    S.cut (I.cut f) = S.cut (high f I.lo) - S.cut (high f I.hi) :=
  S.slab_sub _ (le_add_of_nonneg_right I.pos.le)

/-- To prove an additive property on a bounded element, one may assume its support
lies in a narrow band (obtained by a projection). -/
lemma narrow (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w) {q : Series ι X → Prop}
    (zero : q 0) (add : ∀ y z, q y → q z → q (y + z))
    (band : ∀ I : Band, I.width = w → q ((S.cut (I.cut f)).act u)) : q u := by
  obtain ⟨a,b,hf⟩ := hf
  let t (n : ℕ) := b - n * w
  have h (n : ℕ) : q ((S.cut (high f (t n))).act u) := by
    induction n with
    | zero =>
      rw [S.low_iff.mp (by simpa [t] using hf.mono (fun _ => And.right))]
      exact zero
    | succ n ih =>
      let I : Band := ⟨t (n+1), w, hw⟩
      have k := add _ _ (band I rfl) ih
      have ht : I.hi = t n := by simp [Band.hi, I, t]; ring
      rw [S.band_sub, ht, LM.act_sub, sub_add_cancel] at k
      exact k
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/w)
  have k : t n ≤ a := by rw [div_lt_iff₀ hw] at hn; unfold t; linarith
  rw [← S.high_iff.mp (hf.mono fun _ hx => k.trans hx.1)]
  exact h n

lemma exists_narrow (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w) (hu : u ≠ 0) :
    ∃ I : Band, I.width = w ∧ (S.cut (I.cut f)).act u ≠ 0 := by
  by_contra! h
  exact hu (S.narrow hf hw (q := fun y => y = 0) rfl
    (by rintro _ _ rfl rfl; exact zero_add _) h)

lemma narrow_zero (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w)
    (band : ∀ I : Band, I.width = w → (S.cut (I.cut f)).act u = 0) : u = 0 :=
  S.narrow hf hw (q := fun y => y = 0) rfl (by rintro _ _ rfl rfl; exact zero_add _) band

/-- Simultaneous narrow subdivision. -/
lemma narrow_many {α : Type*} (d : Finset α) (g : α → Form ι)
    {w : ℝ} (hw : 0 < w) {q : Series ι X → Prop}
    (zero : q 0) (add : ∀ y z, q y → q z → q (y + z))
    (hg : ∀ i ∈ d, Tight (S.supp u) (g i))
    (goal : ∀ v, S.supp v ≤ S.supp u →
      (∀ i ∈ d, ∃ a, ∀ᶠ x in S.supp v, g i x ∈ Set.Ico a (a + w)) → q v) : q u := by
  induction d using Finset.induction_on generalizing u with
  | empty => exact goal u le_rfl (by simp)
  | @insert i d _ ih =>
    refine S.narrow (hg i (Finset.mem_insert_self ..)) hw zero add ?_
    intro I hi
    have le := S.supp_cut_le (I.cut (g i)) u
    refine ih (fun j hj => (hg _ (Finset.mem_insert_of_mem hj)).mono le) ?_
    intro v hv hd
    refine goal _ (hv.trans le) ?_
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨I.lo, by rw [← hi]; exact (S.cut_band I _ _).filter_mono hv⟩
    · exact hd _ hj

variable {α : Type*} {d : Finset α} {z : α → Series ι X}

lemma ev_sum (h : ∀ i ∈ d, ∀ᶠ x in S.supp (z i), p x) :
    ∀ᶠ x in S.supp (∑ i ∈ d, z i), p x :=
  Finset.sum_induction z (fun u => ∀ᶠ x in S.supp u, p x) (fun _ _ => S.ev_add) S.ev_zero h

lemma bdd_sum (h : ∀ i ∈ d, S.Bdd (z i)) : S.Bdd (∑ i ∈ d, z i) :=
  Finset.sum_induction z S.Bdd (fun _ _ => Bdd.add) S.bdd_zero h

lemma supp_smul (r : R C) (u) : S.supp (r • u) ≤ S.supp u := by
  apply S.supp_test
  intro s h
  rw [S.zone, map_smul, h]

lemma ev_smul (r : R C) (h : ∀ᶠ x in S.supp u, p x) : ∀ᶠ x in S.supp (r • u), p x :=
  h.filter_mono (S.supp_smul ..)

lemma Bdd.smul {S : Geometry ι X} (h : S.Bdd u) (r : R C) : S.Bdd (r • u) :=
  let ⟨_, hs, h⟩ := h; ⟨_, hs, S.ev_smul r h⟩

lemma slab_iff : (∀ᶠ x in S.supp u, f x ∈ Set.Ico a b) ↔
    (S.cut (slab f a b)).act u = u := by simp [← S.zone]

lemma cut_slab (f a b u) :
    ∀ᶠ x in S.supp ((S.cut (slab f a b)).act u), f x ∈ Set.Ico a b := by
  simpa using S.supp_cut (slab f a b) u

lemma supp_single (m : Cell ι) (a : El X) :
    ∀ᶠ x in S.supp (Series.single m a), x ∈ cell S.c m := by
  rw [S.zone, S.cut_cell, LM.act_delta, Series.single_same]

lemma bdd_single (m : Cell ι) (a : El X) : S.Bdd (Series.single m a) :=
  ⟨_, bdd_cell _ _, S.supp_single m a⟩

lemma outside_cell (m) : (∀ᶠ x in S.supp u, x ∉ cell S.c m) ↔ u m = 0 := by
  rw [S.outside, S.cut_cell, LM.act_delta]
  constructor
  · intro h; simpa using congrArg (Series.eval m) h
  · intro h; rw [h, map_zero]

/-- Pick a point from the support inside a given active cell.
This is for any fixed finite test, not a claim that the support has a point. -/
lemma point {m} (hm : u m ≠ 0) (h : ∀ᶠ x in S.supp u, p x) :
    ∃ x ∈ cell S.c m, p x := by
  by_contra! k
  exact hm ((S.outside_cell _).mp (h.mono (fun x hp hx => k x hx hp)))

/-- Derive a support zone cellwise. -/
lemma zone_of_cell (h : ∀ m, u m ≠ 0 → cell S.c m ≤ s) :
    ∀ᶠ x in S.supp u, x ∈ s := by
  rw [S.zone]
  ext m
  rw [S.act_cut]
  by_cases hm : u m = 0
  · simp [hm]
  · have : S.proj m s = 1 := by
      rw [← S.proj_local, inf_eq_right.mpr (h m hm)]
      simp
    rw [this]
    exact FM.ap_id (u m)

lemma support_subset (h : ∀ᶠ x in S.supp u, x ∈ s) : support u ⊆ cells S.c s := by
  intro m hm
  obtain ⟨x, hx, hs⟩ := S.point hm h
  exact ⟨x, hs, hx⟩

lemma Bdd.finite {S : Geometry ι X} (h : S.Bdd u) : HasFiniteSupport u :=
  let ⟨_, hs, h⟩ := h; (finite_cells S.pos hs).subset (S.support_subset h)

omit [Fintype ι] [Length C] in
lemma sum_single (T : Finset (Cell ι)) (h : support u ⊆ T) :
    ∑ m ∈ T, Series.single m (u m) = u := by
  ext i
  rw [Series.sum_apply, Finset.sum_eq_single i, Series.single_same]
  · intro j _ h
    exact Series.single_of_ne h.symm _
  · intro hi; rw [Series.single_same]; exact not_ne_iff.mp (fun hx => hi (h hx))

lemma bdd_of_finite (h : HasFiniteSupport u) : S.Bdd u := by
  rw [← sum_single h.toFinset h.coe_toFinset.ge]
  exact S.bdd_sum (fun _ _ => S.bdd_single _ _)

lemma bdd_iff_finite : S.Bdd u ↔ HasFiniteSupport u :=
  ⟨Bdd.finite, S.bdd_of_finite⟩

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
