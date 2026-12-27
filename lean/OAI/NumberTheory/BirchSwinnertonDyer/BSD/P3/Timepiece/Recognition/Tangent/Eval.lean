module
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Reading a bounded series on the open disk

Over a not necessarily complete nonarchimedean field F.
Instead of a total evaluation map, use a synthetic-division relation;
on compact coefficient disks in subfields we can prove existence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent


open PowerSeries
open IsUltrametricDist
variable {F : Type*} [NormedField F] {ι : Type*}
  {f g : PowerSeries F} {x y t : F}

/-- Coefficients integral. -/
def Light (f : F⟦X⟧) := ∀ n, ‖coeff n f‖ ≤ 1

lemma light_const (h : ‖x‖ ≤ 1) : Light (C x) := by
  intro n
  rw [coeff_C]; split
  · exact h
  · simp

lemma light_X : Light (X : F⟦X⟧) := fun n => by rw [coeff_X]; split <;> simp

lemma light_zero : Light (0 : F⟦X⟧) := fun _ => by simp

lemma light_one : Light (1 : F⟦X⟧) := by rw [← map_one C]; exact light_const (by simp)

lemma Light.neg (hf : Light f) : Light (-f) := fun n => by simpa using hf n

section
variable [IsUltrametricDist F]

lemma Light.add (hf : Light f) (hg : Light g) : Light (f + g) := fun n => by
  rw [map_add]
  exact (norm_add_le_max ..).trans (max_le (hf n) (hg n))

lemma Light.sub (hf : Light f) (hg : Light g) : Light (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Light.mul (hf : Light f) (hg : Light g) : Light (f * g) := fun n => by
  rw [coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => ?_
  rw [norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hf _)) (hg _)

lemma Light.pow (hf : Light f) (n : ℕ) : Light (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact light_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

end

/-- Substitution at a series with zero constant, as a ring hom here. -/
def plug {a : F⟦X⟧} (ha : constantCoeff a = 0) : F⟦X⟧ →+* F⟦X⟧ :=
  (substAlgHom (R := F) (HasSubst.of_constantCoeff_zero' ha)).toRingHom

section
variable {a : PowerSeries F} (ha : constantCoeff a = 0)

lemma plug_eq (f : F⟦X⟧) : plug ha f = subst a f :=
  congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero' ha)) _

lemma plug_X : plug ha X = a := by
  rw [plug_eq]
  exact subst_X (HasSubst.of_constantCoeff_zero' ha)

lemma plug_C (x : F) : plug ha (C x) = C x := by
  rw [plug_eq]
  exact subst_C _

lemma plug_cc (f : F⟦X⟧) : constantCoeff (plug ha f) = constantCoeff f := by
  have : constantCoeff (plug ha (f - C (constantCoeff f))) = 0 := by
    rw [plug_eq]
    exact constantCoeff_subst_eq_zero ha _ (by simp)
  simpa [plug_C, sub_eq_zero] using this

lemma map_plug {σ : F →+* F} (h : map σ a = a) (f : F⟦X⟧) :
    map σ (plug ha f) = plug ha (map σ f) := by
  rw [plug_eq, plug_eq]
  have H := map_subst (h := σ) (HasSubst.of_constantCoeff_zero' ha) f
  change MvPowerSeries.map σ a = a at h
  rw [h] at H
  exact H

lemma Light.plug [IsUltrametricDist F] (hf : Light f) (h : Light a) : Light (plug ha f) := by
  intro n
  have ha' := HasSubst.of_constantCoeff_zero' ha
  rw [plug_eq, coeff_subst' ha', finsum_eq_sum _ (coeff_subst_finite' ha' _ _)]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hf _)) (h.pow d n)

end

/-- Evaluate on the open disk, with a bounded quotient in the remainder formula. -/
structure Readout (t : F) (f : F⟦X⟧) (x : F) : Prop where
  disk : ‖t‖ < 1
  bound : ‖x‖ ≤ 1
  div : ∃ g, Light g ∧ f = C x + (X - C t) * g

lemma read_const (ht : ‖t‖ < 1) (hx : ‖x‖ ≤ 1) : Readout t (C x) x :=
  ⟨ht, hx, 0, light_zero, by simp⟩

lemma read_one (ht : ‖t‖ < 1) : Readout t 1 1 :=
  by simpa using read_const ht (x := 1) (by simp)

lemma read_X (ht : ‖t‖ < 1) : Readout t X t :=
  ⟨ht, ht.le, 1, light_one, by ring⟩

lemma Readout.image {F' : Type*} [NormedField F'] (hf : Readout t f x)
    (σ : F →+* F') (h : ∀ x, ‖σ x‖ = ‖x‖) :
    Readout (σ t) (map σ f) (σ x) := by
  obtain ⟨g, hg, e⟩ := hf.div
  refine ⟨(h _).trans_lt hf.disk, (h _).trans_le hf.bound, map σ g, fun n => ?_, ?_⟩
  · rw [coeff_map, h]; exact hg n
  · rw [e, map_add, map_mul, map_sub, map_C, map_C, map_X]

section
variable [IsUltrametricDist F]

lemma Readout.light (hf : Readout t f x) : Light f := by
  obtain ⟨g, hg, e⟩ := hf.div
  rw [e]
  exact (light_const hf.bound).add ((light_X.sub (light_const hf.disk.le)).mul hg)

lemma Readout.sub (hf : Readout t f x) (hg : Readout t g y) :
    Readout t (f - g) (x - y) := by
  obtain ⟨u, hu, eu⟩ := hf.div
  obtain ⟨v, hv, ev⟩ := hg.div
  refine ⟨hf.disk, ?_, u - v, hu.sub hv, ?_⟩
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le hf.bound (by rw [norm_neg]; exact hg.bound))
  · rw [eu, ev, map_sub]; ring

lemma Readout.mul (hf : Readout t f x) (hg : Readout t g y) :
    Readout t (f * g) (x * y) := by
  obtain ⟨u, hu, eu⟩ := hf.div
  obtain ⟨v, hv, ev⟩ := hg.div
  refine ⟨hf.disk, ?_, u * g + C x * v,
    (hu.mul hg.light).add ((light_const hf.bound).mul hv), ?_⟩
  · rw [norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hf.bound) hg.bound
  · rw [eu, ev, map_mul]; ring

lemma read_prod {a : ι → F⟦X⟧} {z : ι → F} (ht : ‖t‖ < 1)
    (h : ∀ i, Readout t (a i) (z i)) (s : Finset ι) :
    Readout t (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using read_one ht
  | cons i s _ ih => simpa using (h i).mul ih

lemma Readout.chain (hf : Readout y f x) (hg : Readout t g y)
    (h₀ : constantCoeff g = 0) : Readout t (plug h₀ f) x := by
  obtain ⟨u, hu, eu⟩ := hf.div
  obtain ⟨v, hv, ev⟩ := hg.div
  refine ⟨hg.disk, hf.bound, v * plug h₀ u, hv.mul (hu.plug h₀ hg.light), ?_⟩
  rw [eu, map_add, plug_C, map_mul, map_sub, plug_X, plug_C]
  have : g - C y = (X - C t) * v := by rw [ev]; ring
  rw [this, mul_assoc]

end

/-- Equivalent digit recursion, with integral remainders. -/
lemma read_iff : Readout t f x ↔ ‖t‖ < 1 ∧ ∃ u : ℕ → F, u 0 = x ∧ (∀ n, ‖u n‖ ≤ 1) ∧
    ∀ n, u n = coeff n f + t * u (n+1) := by
  constructor
  · rintro ⟨ht, hx, g, hg, rfl⟩
    refine ⟨ht, fun | 0 => x | n+1 => coeff n g, rfl, ?_, ?_⟩
    · rintro (_|n)
      · exact hx
      · exact hg _
    rintro (_|n)
    · simp [coeff_zero_eq_constantCoeff]
    · rw [sub_mul, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul]; simp
  · rintro ⟨ht, u, rfl, hu, e⟩
    refine ⟨ht, hu 0, mk (fun n => u (n+1)), fun n => ?_, ?_⟩
    · simpa using hu (n+1)
    ext n
    rw [sub_mul, map_add, map_sub, coeff_C_mul, coeff_mk]
    cases n with
    | zero =>
      have := e 0
      rw [this, coeff_zero_eq_constantCoeff]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_mk, e (n+1)]
      simp

lemma Readout.low {n : ℕ} (h : Readout t f x) (h₀ : ∀ i < n, coeff i f = 0) :
    ∃ y, ‖y‖ ≤ 1 ∧ x = t^n * y ∧ ‖y - coeff n f‖ < 1 := by
  obtain ⟨ht, u, rfl, hu, e⟩ := read_iff.mp h
  refine ⟨u n, hu n, ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (fun i hi => h₀ _ (by omega)), e n, h₀ n (by omega), zero_add, pow_succ, mul_assoc]
  · rw [e n, add_sub_cancel_left, norm_mul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (hu _))).trans_lt ht

section
variable [IsUltrametricDist F]

lemma Readout.leading {n : ℕ} (h : Readout t f x)
    (h₀ : ∀ i < n, coeff i f = 0) (h₁ : ‖coeff n f‖ = 1) : ‖x‖ = ‖t‖^n := by
  obtain ⟨y, _, rfl, hy⟩ := h.low h₀
  suffices ‖y‖ = 1 by rw [norm_mul, norm_pow, this, mul_one]
  rw [sub_eq_add_neg] at hy
  have : ‖- coeff n f‖ = 1 := by rw [norm_neg, h₁]
  exact (norm_eq_of_add_norm_lt_max (hy.trans_le (this.ge.trans (le_max_right ..)))).trans this

lemma Readout.unique (hx : Readout t f x) (hy : Readout t f y) : x = y := by
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hx.disk
  obtain ⟨z, hz, hz', _⟩ := (hx.sub hy).low (n := n) (by simp)
  rw [hz', norm_mul, norm_pow] at hn'
  exact hn'.not_ge (mul_le_of_le_one_right (by positivity) hz)

lemma light_of_bounded (ht : ‖t‖ < 1) (hb : BddAbove (Set.range fun n => ‖coeff n f‖))
    (h : Light ((X - C t) * f)) : Light f := by
  let M := ⨆ n, ‖coeff n f‖
  have leM (n) : ‖coeff n f‖ ≤ M := le_ciSup hb n
  suffices w : M ≤ max 1 (‖t‖ * M) by
    intro n
    refine (leM n).trans ?_
    by_contra! hn
    exact w.not_gt (max_lt hn (mul_lt_of_lt_one_left (by positivity) ht))
  refine ciSup_le fun n => ?_
  have : coeff n f = coeff (n+1) ((X - C t) * f) + t * coeff (n+1) f := by
    rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, sub_add_cancel]
  rw [this]
  refine (norm_add_le_max ..).trans (max_le_max (h _) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (leM _) (norm_nonneg _)

omit [IsUltrametricDist F] in
lemma Readout.zero_div (h : Readout t f 0) :
    ∃ g, Light g ∧ f = (X - C t) * g := by simpa using h.div

lemma read_next (hne : x ≠ y) (hf : Light f) (h : Readout y ((X - C x) * f) 0) :
    Readout y f 0 := by
  obtain ⟨g, hg, he⟩ := h.zero_div
  let q := C ((x-y)⁻¹) * (f - g)
  have eq : f = (X - C y) * q := calc
    _ = C ((x-y)⁻¹) * (C (x-y) * f) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul]
    _ = C ((x-y)⁻¹) * ((X - C y) * f - (X - C x) * f) := by rw [map_sub]; ring
    _ = _ := by rw [he]; dsimp [q]; ring
  refine ⟨h.disk, by simp, q, light_of_bounded h.disk ?_ (eq ▸ hf), by simpa using eq⟩
  refine ⟨‖(x-y)⁻¹‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp [q]
  rw [coeff_C_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf.sub hg _)

/-- Synthetic division on that disk, iterated at distinct roots. -/
lemma split_many {a : ι → F} (ha : Function.Injective a) (hf : Light f) {s : Finset ι}
    (h : ∀ i ∈ s, Readout (a i) f 0) :
    ∃ g, Light g ∧ f = (∏ i ∈ s, (X - C (a i))) * g := by
  induction s using Finset.cons_induction generalizing f with
  | empty => exact ⟨f, hf, by simp⟩
  | cons i s hi ih =>
    obtain ⟨g, hg, rfl⟩ := (h i (by simp)).zero_div
    have hh (j : ι) (hj : j ∈ s) : Readout (a j) g 0 :=
      read_next (ha.ne (fun (e : i = j) => hi (e ▸ hj))) hg (h j (by simp [hj]))
    obtain ⟨q, hq, rfl⟩ := ih hg hh
    exact ⟨q, hq, by rw [Finset.prod_cons, mul_assoc]⟩

end

open Filter Topology

lemma ulimit {α β : Type*} [TopologicalSpace β] (u : Ultrafilter α) {s : Set β}
    (hs : IsCompact s) {f : α → β} (hf : ∀ᶠ i in (u : Filter α), f i ∈ s) :
    ∃ x ∈ s, Tendsto f (u : Filter α) (𝓝 x) :=
  hs.ultrafilter_le_nhds' (u.map f) hf

lemma exists_read [IsUltrametricDist F] {M : Subfield F}
    (hc : IsCompact {x : F | x ∈ M ∧ ‖x‖ ≤ 1})
    (ht : ‖t‖ < 1) (ht' : t ∈ M) (h : ∀ n, coeff n f ∈ M) (hf : Light f) :
    ∃ x ∈ M, Readout t f x := by
  let v : ℕ → ℕ → F := Nat.rec (fun _ => 0) (fun _ a n => coeff n f + t * a (n+1))
  have hv (k n : ℕ) : v k n ∈ M ∧ ‖v k n‖ ≤ 1 := by
    induction k generalizing n with
    | zero => simp [v]
    | succ k ih =>
      change coeff n f + t * v k (n+1) ∈ M ∧ ‖coeff n f + t * v k (n+1)‖ ≤ 1
      refine ⟨M.add_mem (h _) (M.mul_mem ht' (ih _).1), ?_⟩
      refine (norm_add_le_max ..).trans (max_le (hf n) ?_)
      rw [norm_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ht.le) (ih _).2
  let u := Ultrafilter.of (atTop : Filter ℕ)
  choose x hx lim using fun n =>
    ulimit u hc (f := fun k => v (k-n) n) (Eventually.of_forall fun _ => hv _ _)
  refine ⟨_, (hx 0).1, read_iff.mpr ⟨ht, x, rfl, fun n => (hx n).2, fun n => ?_⟩⟩
  apply tendsto_nhds_unique (lim n)
  refine (tendsto_const_nhds.add ((lim (n+1)).const_mul t)).congr' ?_
  apply (Ultrafilter.of_le _)
  change ∀ᶠ k in atTop, coeff n f + t * v (k - (n+1)) (n+1) = v (k-n) n
  filter_upwards [eventually_gt_atTop n] with k hk
  rw [show k-n = k - (n+1) + 1 by omega]

lemma exists_expand {M : Subfield F} {D : F → Prop} (ht : ‖t‖ < 1)
    (h : ∀ a : F, a ∈ M → ‖a‖ ≤ 1 → ∃ c b, D c ∧ a = c + t*b ∧ b ∈ M ∧ ‖b‖ ≤ 1)
    (hx : x ∈ M) (hx' : ‖x‖ ≤ 1) :
    ∃ f, (∀ n, D (coeff n f)) ∧ Readout t f x := by
  let S := {a : F // a ∈ M ∧ ‖a‖ ≤ 1}
  choose c b hc hb rest using fun a : S => h _ a.2.1 a.2.2
  let v : ℕ → S := Nat.rec ⟨x, hx, hx'⟩ (fun _ a => ⟨b a, rest a⟩)
  refine ⟨mk (fun n => c (v n)), ?_, read_iff.mpr ?_⟩
  · intro n
    rw [coeff_mk]
    exact hc _
  · refine ⟨ht, fun n => (v n).1, rfl, fun n => (v n).2.2, fun n => ?_⟩
    rw [coeff_mk]
    exact hb _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
