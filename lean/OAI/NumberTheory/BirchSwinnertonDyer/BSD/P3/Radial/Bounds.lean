module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Zone
public import Mathlib.Order.Filter.Finite

/-!
# Bounds on linear forms and coordinate scalings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open Filter

variable {ι : Type} {i j : ι} {f g : Form ι}

@[simp] lemma coeff_zero (i : ι) : coeff 0 i = 0 := rfl
@[simp] lemma coeff_add (f g : Form ι) (i) : coeff (f + g) i = coeff f i + coeff g i := rfl
@[simp] lemma coeff_sub (f g : Form ι) (i) : coeff (f - g) i = coeff f i - coeff g i := rfl
@[simp] lemma coeff_neg (f : Form ι) (i) : coeff (-f) i = -coeff f i := rfl
@[simp] lemma coeff_smul (r : ℝ) (f : Form ι) (i) : coeff (r • f) i = r * coeff f i := rfl
@[simp] lemma coeff_ax (i : ι) : coeff (ax i) i = 1 := by simp [coeff]
@[simp] lemma coeff_ax_ne (h : i ≠ j) : coeff (ax i) j = 0 := by simp [coeff, h]
@[simp] lemma coeff_total [Fintype ι] (i : ι) : coeff total i = 1 := by
  classical
  simp [coeff, total_apply, Pi.single_apply]

@[simp] lemma ax_ne_zero (i : ι) : ax i ≠ 0 := by
  intro h; simpa [h] using coeff_ax i

lemma by_coeff [Fintype ι] (f : Form ι) : f = ∑ i, coeff f i • ax i := by
  classical
  apply LinearMap.ext; intro x
  have : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv => lhs; rw [this]
  simp [coeff, mul_comm]

lemma of_coeff [Fintype ι] {p : Form ι → Prop} (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g))
    (h : ∀ i, coeff f i ≠ 0 → p (coeff f i • ax i)) :
    p f := by
  rw [by_coeff f]; apply Finset.sum_induction _ _ add zero
  intro i _
  by_cases hi : coeff f i = 0
  · simpa [hi] using zero
  · exact h i hi

namespace Edge
variable {e d : Edge ι} {k : ι} {r : ℝ}

lemma Apart.symm (h : e.Apart d) : d.Apart e :=
  ⟨⟨h.1.1.symm, h.2.1.symm⟩, ⟨h.1.2.symm, h.2.2.symm⟩⟩

@[simp] lemma rev_away : e.rev.Away k ↔ e.Away k := and_comm
@[simp] lemma rev_apart : e.rev.Apart d ↔ e.Apart d := and_congr rev_away rev_away
@[simp] lemma apart_rev : e.Apart d.rev ↔ e.Apart d := and_comm

@[simp] lemma coeff_pair_i (e : Edge ι) : coeff e.pair e.i = 1 := by simp [pair, e.ne.symm]
@[simp] lemma coeff_pair_j (e : Edge ι) : coeff e.pair e.j = 1 := by simp [pair, e.ne]
lemma coeff_pair_away (h : e.Away k) : coeff e.pair k = 0 := by simp [pair, h.1.symm, h.2.symm]

lemma trichotomy (e : Edge ι) (k : ι) : k = e.i ∨ k = e.j ∨ e.Away k :=
  or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun h' => ⟨h, h'⟩

lemma inv_scale (e : Edge ι) (hr : r ≠ 0) (x) : e.scale r⁻¹ (e.scale r x) = x := by
  ext k
  rcases e.trichotomy k with rfl|rfl|h
  · simp [hr]
  · simp [hr]
  · rw [scale_away h, scale_away h]

lemma scale_inv (e : Edge ι) (hr : r ≠ 0) (x) : e.scale r (e.scale r⁻¹ x) = x := by
  simpa using inv_scale e (inv_ne_zero hr) x

lemma total_scale [Fintype ι] (e : Edge ι) (r : ℝ) :
    total.comp (e.scale r) = total + (r - 1) • e.pair := by
  classical
  apply LinearMap.ext; intro x
  let y := e.scale r x
  have h (k) : y k = x k + ((if k = e.i then (r - 1) * x e.i else 0) +
      (if k = e.j then (r - 1) * x e.j else 0)) := by
    rcases e.trichotomy k with rfl|rfl|h
    · simp [y, e.ne]; ring
    · simp [y, e.ne.symm]; ring
    · simpa [h.1, h.2] using scale_away h r x
  change total y = total x + (r - 1) * e.pair x
  simp [total_apply, h, Finset.sum_add_distrib, pair_apply, mul_add]

end Edge

/-- A form is bounded on a filter. -/
def Tight (F : Filter (ι → ℝ)) (f : Form ι) : Prop :=
  ∃ a b : ℝ, ∀ᶠ x in F, a ≤ f x ∧ f x < b

variable {F G : Filter (ι → ℝ)}

namespace Tight

lemma mono (h : Tight F f) (h' : G ≤ F) : Tight G f :=
  let ⟨_, _, h⟩ := h; ⟨_, _, h.filter_mono h'⟩

lemma zero (F : Filter (ι → ℝ)) : Tight F 0 :=
  ⟨0, 1, Eventually.of_forall fun _ => ⟨le_rfl, zero_lt_one⟩⟩

lemma band {I : Band} (h : ∀ᶠ x in F, f x ∈ I) : Tight F f := ⟨_, _, h⟩

lemma add (h : Tight F f) (k : Tight F g) : Tight F (f + g) := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨c,d,k⟩ := k
  exact ⟨a+c, b+d, (h.and k).mono fun _ ⟨x,y⟩ => ⟨add_le_add x.1 y.1, add_lt_add x.2 y.2⟩⟩

lemma smul (h : Tight F f) (r : ℝ) : Tight F (r • f) := by
  obtain ⟨a,b,h⟩ := h
  rcases le_or_gt r 0 with hr|hr
  · exact ⟨r*b, r*a+1, h.mono fun _ ⟨x,y⟩ =>
      ⟨mul_le_mul_of_nonpos_left y.le hr,
        lt_add_of_le_of_pos (mul_le_mul_of_nonpos_left x hr) zero_lt_one⟩⟩
  · exact ⟨_, _, h.mono fun _ ⟨x,y⟩ =>
      ⟨mul_le_mul_of_nonneg_left x hr.le, mul_lt_mul_of_pos_left y hr⟩⟩

lemma neg (h : Tight F f) : Tight F (-f) := by
  rw [← neg_one_smul ℝ f]
  exact h.smul _
lemma sub (h : Tight F f) (k : Tight F g) : Tight F (f - g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma of_ax [Fintype ι] (h : ∀ i, coeff f i ≠ 0 → Tight F (ax i)) : Tight F f :=
  of_coeff (zero _) (fun _ _ => add) fun i hi => (h i hi).smul _

lemma omitted [Fintype ι] (j : ι) (h : Tight F total)
    (h' : ∀ i, i ≠ j → Tight F (ax i)) : ∀ i, Tight F (ax i) := by
  intro i
  by_cases hi : i = j
  · have : Tight F (total - ax j) := by
      apply of_ax
      intro k hk; exact h' k (by rintro rfl; simp at hk)
    simpa [hi] using h.sub this
  · exact h' i hi

end Tight

namespace Zone

variable {s t : Zone ι}

lemma bdd_bot : (⊥ : Zone ι).Bdd := fun _ => ⟨0,1, fun _ h => h.elim⟩

lemma Bdd.mono (h : s.Bdd) (k : t ≤ s) : t.Bdd :=
  fun i => let ⟨_,_,h⟩ := h i; ⟨_,_, fun _ hx => h _ (k hx)⟩

lemma Bdd.sup (h : s.Bdd) (k : t.Bdd) : (s ⊔ t).Bdd := by
  intro i
  obtain ⟨a,b,h⟩ := h i; obtain ⟨c,d,k⟩ := k i
  refine ⟨min a c, max b d, ?_⟩
  rintro x (hx | hx)
  · exact Set.Ico_subset_Ico (min_le_left ..) (le_max_left ..) (h x hx)
  · exact Set.Ico_subset_Ico (min_le_right ..) (le_max_right ..) (k x hx)

lemma bdd_iff : s.Bdd ↔ ∀ i, Tight (principal s.carrier) (ax i) := by
  simp [Bdd, Tight, eventually_principal, Set.mem_Ico]
  rfl

lemma Bdd.form [Fintype ι] (h : s.Bdd) (f : Form ι) :
    ∃ a b, ∀ x ∈ s, a ≤ f x ∧ f x < b := by
  have H : Tight (principal s.carrier) f := Tight.of_ax fun i _ => bdd_iff.mp h i
  simp only [Tight, eventually_principal] at H
  exact H

lemma Bdd.pull_scale [Fintype ι] (h : s.Bdd) (e : Edge ι) {r : ℝ} (hr : r ≠ 0) :
    (s.pull (e.scale r)).Bdd := by
  intro i
  obtain ⟨a,b,H⟩ := h.form ((ax i).comp (e.scale r⁻¹))
  refine ⟨a,b,fun x hx => ?_⟩
  simpa [e.inv_scale hr, Set.mem_Ico] using H _ (mem_pull.mp hx)

@[ext] lemma ext_mem (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := SetLike.ext h

lemma pull_inv_scale (s : Zone ι) (e : Edge ι) {r : ℝ} (hr : r ≠ 0) :
    (s.pull (e.scale r⁻¹)).pull (e.scale r) = s := by ext; simp [e.inv_scale hr]

lemma pull_scale_inv (s : Zone ι) (e : Edge ι) {r : ℝ} (hr : r ≠ 0) :
    (s.pull (e.scale r)).pull (e.scale r⁻¹) = s := by ext; simp [e.scale_inv hr]

end Zone

lemma tight_axes [Fintype ι] :
    (∃ s : Zone ι, s.Bdd ∧ ∀ᶠ x in F, x ∈ s) ↔ ∀ i, Tight F (ax i) := by
  constructor
  · rintro ⟨s, hs, h⟩ i
    obtain ⟨_, _, H⟩ := hs i
    exact ⟨_, _, h.mono H⟩
  · intro h
    unfold Tight at h
    choose a b hx using h
    refine ⟨Finset.univ.inf (fun i => slab (ax i) (a i) (b i)), ?_, ?_⟩
    · exact fun i => ⟨_, _, fun x h => mem_slab.mp (Zone.mem_finset_inf.mp h i (Finset.mem_univ i))⟩
    · exact (eventually_all.mpr hx).mono fun x h =>
        Zone.mem_finset_inf.mpr fun i _ => mem_slab.mpr (h i)

lemma high_anti (f : Form ι) : Antitone (high f) := fun _ _ h _ hx => h.trans hx

lemma pull_high {κ : Type} (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (f : Form ι) (a) :
    (high f a).pull A = high (f.comp A) a := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
