module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn

/-!
# The ramification tree and its two heights

At each finite resolution:

* height as an upper parameter u, giving clustering
  ("Near": same coset at u);
* height as similarity, k at u: integral of the index. Two
  distinct labels have a last common parameter; k there is
  their full similarity and controls cross contact exactly.

This also sets up the linear form of potential truncated at u.
Truncation sees only the coarsened profile; in particular it puts
the diagonal contribution at k times the total local width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Venation
open Ramp P2 Common MeasureTheory Set
open scoped Classical
variable {p : Nat.Primes} {f g : Prof p}

private lemma int (f : Prof p) (x : inert p) (r : ℝ) :
    IntegrableOn (fun u => avg u f x) (Ioc (-1) r) := by
  have h := (integrable_avg_sub f x (-1)).mono_set (Ioc_subset_Ioi_self : Ioc _ r ⊆ _)
  have h' : IntegrableOn (fun _ => f x) (Ioc (-1) r) := integrable_const _
  exact (h.integrable.add h'.integrable).congr (ae_of_all _ fun _ => sub_add_cancel _ _)

/-- Truncated potential, as a functional of the profile. -/
def clipped (r : ℝ) (x : inert p) : Prof p →ₗ[ℝ] ℝ where
  toFun f := ∫ u in Ioc (-1) r, avg u f x
  map_add' f g := by simp [integral_add (int f x r) (int g x r)]
  map_smul' a f := by simp [integral_const_mul]

lemma clipped_nonneg (r : ℝ) (x : inert p) (h : 0 ≤ f) :
    0 ≤ clipped r x f :=
  integral_nonneg fun u => avg_nonneg u h x

lemma clipped_mono (r : ℝ) (x : inert p) (h : f ≤ g) :
    clipped r x f ≤ clipped r x g := by
  rw [← sub_nonneg, ← map_sub]
  exact clipped_nonneg _ _ (sub_nonneg.mpr h)

lemma clipped_avg (r : ℝ) (x : inert p) (f : Prof p) :
    clipped r x (avg r f) = clipped r x f :=
  setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [avg_avg, min_eq_left hu.2]

lemma clipped_const {r : ℝ} (hr : 0 ≤ r) (x : inert p) (c : ℝ) :
    clipped r x (LocallyConstant.const _ c) = (r + 1) * c := by
  have e : ∀ (u : ℝ), avg u (LocallyConstant.const _ c) x = c :=
    fun u => by rw [avg_eq_self _ _ (by intros; rfl)]; rfl
  change ∫ u in Ioc (-1) r, _ = _
  simp [e, Real.volume_real_Ioc_of_le (by linarith : -1 ≤ r)]

/-- A finite inertia quotient, resolving both profiles later on. -/
structure Chart (p : Nat.Primes) where
  G : Type
  [group : Group G]
  [fin : Finite G]
  label : inert p →* G
  onto : Function.Surjective label
  lc : IsLocallyConstant label

attribute [instance] Chart.group Chart.fin

namespace Chart
variable {c : Chart p} {i j l : c.G} {s t : Set c.G} {u v r : ℝ}

def reads (c : Chart p) (f : Prof p) : Prop :=
  ∀ x y, c.label x = c.label y → f x = f y

lemma exists_reads (f g : Prof p) : ∃ c : Chart p, c.reads f ∧ c.reads g := by
  obtain ⟨F, h, h'⟩ := ((eventually_resolved f).and (eventually_resolved g)).exists
  let π := (color p F).toMonoidHom
  let c : Chart p := {
    G := π.range
    label := π.rangeRestrict
    onto := π.rangeRestrict_surjective
    lc := resolved.isLocallyConstant (F := F) (fun _ _ e => Subtype.ext e) }
  exact ⟨c, fun x y e => h x y (congrArg Subtype.val e), fun x y e => h' x y (congrArg Subtype.val e)⟩

def groupAt (c : Chart p) (u : ℝ) : Subgroup c.G :=
  (inert.upper p u).map c.label

lemma isUpper (c : Chart p) : Herbrand.IsUpper c.groupAt :=
  inert.upper_isUpper c.label c.lc

lemma tame (c : Chart p) (h : u ≤ 0) : c.groupAt u = ⊤ := by
  unfold groupAt
  rw [inert.upper_nonpos h]
  exact Subgroup.map_top_of_surjective _ c.onto

/-- In the same coset at u. -/
def Near (u : ℝ) (i j : c.G) : Prop :=
  i⁻¹ * j ∈ c.groupAt u

lemma Near.refl (i : c.G) : Near u i i := by simp [Near]

lemma Near.symm (h : Near u i j) : Near u j i := by
  simpa [Near] using (c.groupAt u).inv_mem h

lemma Near.trans (h : Near u i j) (h' : Near u j l) : Near u i l := by
  simpa [Near, mul_assoc] using (c.groupAt u).mul_mem h h'

lemma Near.anti (h : Near u i j) (le : v ≤ u) : Near v i j :=
  c.isUpper.anti le h

/-- Last common upper parameter (off diagonal). -/
def fork (i j : c.G) : ℝ :=
  sSup {u | Near u i j}

lemma near_zero (i j : c.G) : Near 0 i j := by
  rw [Near, tame c le_rfl]; trivial

lemma near_iff (ne : i ≠ j) : Near u i j ↔ u ≤ fork i j := by
  have h : BddAbove {u | Near u i j} := by
    obtain ⟨v, hv⟩ := c.isUpper.eventually_bot.exists
    refine ⟨v, fun w hw => le_of_not_ge fun le => ne ?_⟩
    exact inv_mul_eq_one.mp (hv.le ((show Near w i j from hw).anti le))
  refine ⟨fun hn => le_csSup h hn, fun le => Near.anti ?_ le⟩
  obtain ⟨w, hw, eq⟩ := c.isUpper.locally_left (fork i j)
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup ⟨0, near_zero i j⟩ hw
  rw [Near, ← eq v ⟨hv', le_csSup h hv⟩]
  exact hv

def Club (s : Set c.G) (u : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, Near u i j

structure Split (s t : Set c.G) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  near : ∀ i ∈ s, ∀ j ∈ t, Near u i j
  far : ∀ i ∈ s, ∀ j ∈ t, ∀ v > u, ¬ Near v i j

lemma Split.symm (h : Split s t u) : Split t s u :=
  ⟨h.nonneg, fun _ hi _ hj => (h.near _ hj _ hi).symm,
    fun _ hi _ hj _ hv n => h.far _ hj _ hi _ hv n.symm⟩

lemma Split.apart (h : Split s t u) (hi : i ∈ s) (hi' : i ∈ t) : False :=
  h.far _ hi _ hi' (u + 1) (by linarith) (.refl _)

lemma Club.subset (h : Club s u) (ts : t ⊆ s) : Club t u :=
  fun _ hi _ hj => h _ (ts hi) _ (ts hj)

lemma split_at_fork (hs : Club s r) (ht : Club t r)
    (hi : i ∈ s) (hj : j ∈ t) (ne : ¬ Near r i j) :
    Split s t (fork i j) ∧ fork i j < r := by
  have n : i ≠ j := by rintro rfl; exact ne (.refl _)
  have lt : fork i j < r := lt_of_not_ge (ne ∘ (near_iff n).mpr)
  refine ⟨⟨(near_iff n).mp (near_zero _ _), ?_, ?_⟩, lt⟩
  · exact fun _ ha _ hb => ((hs _ ha _ hi).anti lt.le).trans
      (((near_iff n).mpr le_rfl).trans ((ht _ hj _ hb).anti lt.le))
  · intro a ha b hb v hv h
    refine (lt_min hv lt).not_ge ((near_iff n).mp ?_)
    exact ((hs _ hi _ ha).anti (min_le_right ..)).trans
      ((h.anti (min_le_left ..)).trans ((ht _ hb _ hj).anti (min_le_right ..)))

/-- Integrand: index of upper group in inertia. -/
def density (c : Chart p) (u : ℝ) : ℝ :=
  Nat.card c.G / (Nat.card (c.groupAt u) : ℝ)

/-- Similarity height at u. -/
def k (c : Chart p) (u : ℝ) : ℝ := ∫ v in Ioc (-1) u, c.density v

lemma k_mono (c : Chart p) : Monotone c.k := fun _ _ h =>
  setIntegral_mono_set
    (c.isUpper.integrableOn_Ioc (fun S => Nat.card c.G / (Nat.card S : ℝ)) _ _)
    (ae_of_all _ (by intro; dsimp; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (ae_of_all _ (Ioc_subset_Ioc_right h))

lemma k_zero (c : Chart p) : c.k 0 = 1 := by
  calc
    _ = ∫ _ in Ioc (-1 : ℝ) 0, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hv => by
        rw [density, c.tame hv.2, Subgroup.card_top, div_self]
        exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    _ = _ := by simp

lemma k_lower (c : Chart p) (h : 0 ≤ u) : 1 ≤ c.k u := by
  rw [← c.k_zero]
  exact c.k_mono h

/-- All similarities at least K. -/
def Cluster (s : Set c.G) (K : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → K ≤ c.k (fork i j)

lemma Club.cluster (h : Club s u) : Cluster s (c.k u) :=
  fun _ hi _ hj n => c.k_mono ((near_iff n).mp (h _ hi _ hj))

/-- Split at a shallowest fork (binary; the second side may
split again there). -/
lemma Cluster.divide {K : ℝ} (h : Cluster s K) (hn : s.Nontrivial) :
    ∃ u, K ≤ c.k u ∧ Club s u ∧ ∃ t, t ⊂ s ∧ s \ t ⊂ s ∧ Split t (s \ t) u := by
  let R := {p : c.G × c.G | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}
  have : R.Nonempty := by
    obtain ⟨i, hi, j, hj, n⟩ := hn
    exact ⟨(i, j), hi, hj, n⟩
  obtain ⟨⟨i, j⟩, ⟨hi, hj, n⟩, m⟩ := R.exists_min_image (fun p => fork p.1 p.2) R.toFinite this
  let u := fork i j
  have h' : Club s u := by
    intro a ha b hb
    by_cases e : a = b
    · exact e ▸ Near.refl _
    · exact (near_iff e).mpr (m (a, b) ⟨ha, hb, e⟩)
  let t := {l | l ∈ s ∧ ∃ v > u, Near v i l}
  refine ⟨u, h _ hi _ hj n, h', t,
    ⟨fun _ => And.left, fun sub => ?_⟩,
    ⟨sdiff_subset, fun sub => ?_⟩,
    (near_iff n).mp (near_zero _ _), (fun _ ha _ hb => h' _ ha.1 _ hb.1), ?_⟩
  · obtain ⟨v, hv, nv⟩ := (sub hj).2
    exact hv.not_ge ((near_iff n).mp nv)
  · obtain ⟨v, hv⟩ := exists_gt u
    exact (sub hi).2 ⟨hi, v, hv, .refl _⟩
  · rintro a ⟨_, w, hw, nw⟩ b hb v hv nv
    exact hb.2 ⟨hb.1, min w v, lt_min hw hv,
      (nw.anti (min_le_left ..)).trans (nv.anti (min_le_right ..))⟩

/-- Profile over a set of labels. -/
structure On (s : Set c.G) (f : Prof p) : Prop where
  nn : 0 ≤ f
  read : c.reads f
  supp : ∀ x, f x ≠ 0 → c.label x ∈ s

variable {x : inert p}

lemma On.avg (hf : On s f) (h : ∀ j ∈ s, Near u (c.label x) j) :
    avg u f x = c.density u * wd f := by
  let := Fintype.ofFinite c.G
  choose rep hrep using c.onto
  let F := f ∘ rep
  have hc y : f y = F (c.label y) := hf.read _ _ (hrep _).symm
  rw [← avg_nonpos le_rfl f x,
    avg_calc c.label u (c.groupAt u) rfl f F hc,
    avg_calc c.label 0 (c.groupAt 0) rfl f F hc,
    Law.expect_eq, Law.expect_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_eq_mul, smul_eq_mul]
  by_cases z : F (c.label x * i) = 0
  · simp [z]
  · have hi : i ∈ c.groupAt u := by
      have hx := h _ (hf.supp _ z)
      simpa [hrep, Near] using hx
    rw [Law.subgroup_apply, _root_.ite_eq_left hi, c.tame le_rfl, Law.subgroup_apply, _root_.ite_eq_left (by trivial),
      Subgroup.card_top, density]
    have : (Nat.card c.G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp

lemma On.cost (hf : On s f) (h : ∀ j ∈ s, Near u (c.label x) j) :
    clipped u x f = c.k u * wd f := by
  rw [k, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hv =>
    hf.avg (fun j hj => (h j hj).anti hv.2)

lemma Split.vanish (h : Split s t u) (hx : c.label x ∈ s) (hg : On t g) (lt : u < v) :
    avg v g x = 0 := by
  have z (b : inert.upper p v) : g (x * b.val) = 0 := by
    by_contra n
    refine h.far _ hx _ (hg.supp _ n) _ lt ?_
    rw [Near, map_mul, inv_mul_cancel_left]
    exact ⟨_, b.prop, rfl⟩
  simp [avg_apply, z]

lemma Split.cost (h : Split s t u) (hx : c.label x ∈ s) (hg : On t g) (le : u ≤ r) :
    clipped r x g = c.k u * wd g := by
  rw [← hg.cost (h.near _ hx)]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right le) (fun _ hv =>
      h.vanish hx hg (lt_of_not_ge fun ge => hv.2 ⟨hv.1.1, ge⟩))

lemma Split.price (h : Split s t u) (hx : c.label x ∈ s) (hg : On t g) :
    peek g x = c.k u * wd g := by
  have z : g x = 0 := by_contra fun n => h.apart hx (hg.supp _ n)
  rw [peek_eq, ← hg.cost (h.near _ hx)]
  simp only [z, sub_zero]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun _ hv =>
      h.vanish hx hg (lt_of_not_ge fun ge => hv.2 ⟨hv.1, ge⟩))

lemma Split.fairway (h : Split s t u) (hf : On s f) (hg : On t g) :
    (urn p).Fairway f g (c.k u) := by
  refine ⟨⟨fun x => ?_, fun n => (h.symm.price (hg.supp _ n) hf).le,
    fun n => (h.price (hf.supp _ n) hg).le⟩, ?_⟩
  · by_contra! a
    exact h.apart (hf.supp _ a.1) (hg.supp _ a.2)
  · change tip f g = c.k u * wd f * wd g
    rw [tip_eq_wd, mul_right_comm, ← smul_eq_mul (a := c.k u * wd g), ← map_smul]
    congr 1
    ext x
    change f x * peek g x = c.k u * wd g * f x
    by_cases z : f x = 0
    · simp [z]
    · rw [h.price (hf.supp _ z) hg, mul_comm]

lemma On.smul (hf : On s f) {a : ℝ} (ha : 0 ≤ a) : On s (a • f) :=
  ⟨smul_nonneg ha hf.nn, fun x y e => congrArg (a * ·) (hf.read x y e),
    fun x n => hf.supp x (fun z => n (by simp [z]))⟩

lemma Split.spring (h : Split s t u) (hf : On s f) (hg : On t g) :
    (urn p).Spring f g (c.k u) :=
  ⟨hf.nn, hg.nn, c.k_lower h.nonneg, map_add wd _ _,
    fun _ ha => h.fairway hf (hg.smul ha.1), fun _ ha => h.symm.fairway hg (hf.smul ha.1)⟩

lemma Split.gain (h : Split s t u) (hf : On s f) (hg : On t g) (le : u ≤ r) :
    (urn p).Gain f g (c.k r) (c.k u * wd g) :=
  .contact hf.nn hg.nn (c.k_lower h.nonneg) (c.k_mono le) (h.fairway hf hg)

lemma Split.cable (h : Split s t u) (hf : On s f) (hg : On t g) (le : u ≤ r) :
    (urn p).Cable f g (c.k r) (c.k u * wd g) :=
  .contact hf.nn hg.nn (c.k_lower h.nonneg) (c.k_mono le) (h.fairway hf hg)

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Venation
