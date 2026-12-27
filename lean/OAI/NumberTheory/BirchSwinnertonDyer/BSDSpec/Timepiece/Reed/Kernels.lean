module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Stratum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tree

/-!
# Limit and independence of vanishing kernels

By the single-axis tree calculation, the steep cuts for any fixed
order decrease, and we know the size of the limiting subobject.
We also get the Chinese remainder property directly for steep cuts,
so also at the limit.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning} {i j : L.Index}

open Stack Stratum
open scoped NNReal

variable {μ : M} {a b : Center (Cp p)} {s r t : ℝ}

/-! ## Decreasing limit -/

private lemma steeper (τ : Tuning) {w : M → ℝ} (hw : 0 < w μ)
    (h : t ≤ r) (hc : ↑(max t 0) ≤ chord p a b) (s : ℝ) :
    bill τ w {steep μ a r s, steep μ b t s} = bill τ w {steep μ a r s} := by
  unfold steep
  have h' : max t 0 ≤ max r 0 := max_le_max h le_rfl
  rw [bill_pair _ hw _ _ _ _ (by simpa only [min_eq_right h']), bill_one _ hw]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only
  rw [mul_comm x, ← mul_sub, mul_comm x, ← mul_sub, ← max_assoc]
  apply max_eq_left
  rcases le_total 0 (s - x) with hx | hx
  · exact (mul_le_mul_of_nonneg_right h' hx).trans (le_max_right ..)
  · exact (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) hx).trans (le_max_left ..)

namespace Tuned
variable (hk : Tuned τ S)
include hk

lemma raw_steeper (i μ) (a : Center (Cp p)) {r t : ℝ} (h : t ≤ r) (s) :
    S.raw i {steep μ a r s} = S.raw i {steep μ a r s, steep μ a t s} :=
  (hk.raw_same (by simp)
    (steeper τ (S.width_pos μ) h (by rw [chord_self]; exact le_top) s).le i).symm

lemma cut_steeper (h : t ≤ r) (hc : ↑(max t 0) ≤ chord p a b) :
    S.cut i (steep μ a r s) ≤ S.cut i (steep μ b t s) :=
  hk.cut_le (steeper τ (S.width_pos μ) h hc s).le i

lemma vanish_le (i μ a r s) : S.vanish i μ a s ≤ S.cut i (steep μ a r s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact iInf_le_of_le n (hk.cut_steeper hn.le (by simp [chord_self]))

lemma tendsto_steep (i μ a s) :
    Tendsto (fun r => S.cut i (steep μ a r s)) atTop (𝓝 (S.vanish i μ a s)) := by
  rw [show S.vanish i μ a s = ⨅ r, S.cut i (steep μ a r s) from le_antisymm
    (le_iInf fun r => hk.vanish_le i μ a r s) (le_iInf fun n => iInf_le _ (n : ℝ))]
  exact tendsto_atTop_iInf fun _ _ h => hk.cut_steeper h (by simp [chord_self])

lemma vanish_anti (i μ a) : Antitone (S.vanish i μ a) :=
  fun _ _ h => iInf_mono fun _ => by
    apply hk.cut_cost (by rfl)
    exact mul_le_mul_of_nonneg_left h (le_max_right ..)

omit hk in
lemma steep_nonneg (μ : M) (a : Center (Cp p)) (hr : 0 ≤ r) (s) :
    steep μ a r s = oneTest μ ⟨a, r, hr⟩ (r*s) := by simp only [steep, max_eq_left hr]

lemma vanish_size (i a) (hs : 0 ≤ s) (hs' : s ≤ S.width μ) :
    size (S.vanish i μ a s) = len (W.V i) * ((S.width μ - s) / S.width μ) := by
  have h : Tendsto (fun r : ℝ≥0 => (r : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  apply tendsto_nhds_unique ((continuous_size.tendsto _).comp ((hk.tendsto_steep i μ a s).comp h))
  rw [W.length, sub_div, div_self (S.width_pos μ).ne', mul_assoc (W.weight * _)]
  refine Tendsto.congr' (Eventually.of_forall fun r => ?_)
    ((tendsto_bill_steep τ (S.width_pos μ) a hs hs' i.dur_zero_le).const_mul _)
  dsimp only [Function.comp_apply]
  rw [← hk.raw_single, hk.size_raw, steep_nonneg μ a r.coe_nonneg]

lemma vanish_zero (i μ a) : S.vanish i μ a 0 = ⊤ := by
  apply eq_of_le_of_size_eq le_top
  have h := S.width_pos μ
  rw [hk.vanish_size i a le_rfl h.le, sub_zero, div_self h.ne', mul_one, size_top]

lemma vanish_width (i μ a) : S.vanish i μ a (S.width μ) = ⊥ := by
  rw [← size_eq_zero, hk.vanish_size i a (S.width_pos μ).le le_rfl, sub_self, zero_div, mul_zero]

lemma vanish_clip (i μ a s) : S.vanish i μ a (clip (S.width μ) s) = S.vanish i μ a s := by
  have pos := (S.width_pos μ).le
  rcases le_total s 0 with h | h
  · rw [clip, min_eq_right (h.trans pos), max_eq_left h]
    exact (hk.vanish_anti i μ a h).antisymm (by rw [hk.vanish_zero]; exact le_top)
  rcases le_total s (S.width μ) with g | g
  · rw [clip_fix h g]
  · rw [clip, min_eq_left g, max_eq_right pos]
    exact le_antisymm (by rw [hk.vanish_width]; exact bot_le) (hk.vanish_anti i μ a g)

lemma vanish_size' (i μ a s) :
    size (S.vanish i μ a s) = len (W.V i) * ((S.width μ - clip (S.width μ) s) / S.width μ) := by
  rw [← hk.vanish_clip, hk.vanish_size i a (clip_lb ..) (clip_ub (S.width_pos μ).le s)]

lemma vanish_lower (h : j ≤ i) (μ a s) :
    (S.vanish i μ a s).push (W.lower h) ≤ S.vanish j μ a s :=
  le_iInf fun n => (Subobject.push_mono _ (hk.vanish_le i μ a n s)).trans ((hk.cut _).lower h)

/-! ## Continuity -/

lemma vanish_inverse (i μ) (a : Center (Cp p)) (ha : ‖a.z‖ = 1) (s) :
    S.vanish i μ ⟨!a.rev, a.z⁻¹, by simp [ha]⟩ s = S.vanish i μ a s := by
  refine eq_of_le_of_size_eq (iInf_mono fun n => hk.cut_steeper le_rfl ?_) ?_
  · rw [chord_comm, chord_inverse a ha]
    exact le_top
  · rw [hk.vanish_size', hk.vanish_size']

lemma continuous_vanish (i μ a) : Continuous (S.vanish i μ a) := by
  have c : Continuous (fun s => size (S.vanish i μ a s)) := by
    simp_rw [hk.vanish_size', clip]
    fun_prop
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine (tendsto_iff_dist_tendsto_zero.mp (c.tendsto s)).congr (fun x => ?_)
  have aux {X Y : Subobject (W.V i)} (h : Y ≤ X) : dist (size X) (size Y) = dist X Y := by
    rw [Real.dist_eq, dist_eq_size_sub h, abs_of_nonneg (sub_nonneg.mpr (size_mono h))]
  rcases le_total x s with h | h
  · exact aux (hk.vanish_anti i μ a h)
  · exact (dist_comm ..).trans ((aux (hk.vanish_anti i μ a h)).trans (dist_comm ..))

omit hk in
private lemma deep {ι : Type*} {l : Filter ι} {f : ι → Cp p} (hf : Tendsto f l (𝓝 0))
    (r : ℝ) : ∀ᶠ i in l, ↑r ≤ valp p (f i) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  let u := (↑p : Cp p) ^ n
  have hu : valp p u = ↑(n : ℝ) := by
    rw [AddValuation.map_pow, valp_p]
    simp
  have pos : 0 < ‖u‖ := norm_pos_iff.mpr ((valp_lt_top p).mp (by simp [hu]))
  filter_upwards [hf.norm.eventually (gt_mem_nhds (show _ < ‖u‖ by simpa using pos))] with i hi
  exact (WithTop.coe_le_coe.mpr hn.le).trans (hu ▸ (valp_le_valp_iff p).mpr hi.le)

lemma tendsto_vanish {ι : Type*} {l : Filter ι} (i μ)
    {b : ι → Center (Cp p)} (he : ∀ᶠ x in l, (b x).rev = a.rev)
    (hc : Tendsto (fun x => (b x).z) l (𝓝 a.z)) (s) :
    Tendsto (fun x => S.vanish i μ (b x) s) l (𝓝 (S.vanish i μ a s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp (hk.tendsto_steep i μ a s) _ (half_pos hε)).exists
  have ht : Tendsto (fun x => (b x).z - a.z) l (𝓝 0) := by simpa using hc.sub_const a.z
  filter_upwards [he, deep ht (max r 0)] with x hx hd
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ hr).trans_eq (add_halves ε))
  rw [dist_eq_size_sub (hk.vanish_le ..), hk.vanish_size'] at hr
  have h : S.vanish i μ (b x) s ≤ S.cut i (steep μ a r s) :=
    (hk.vanish_le i μ (b x) r s).trans (hk.cut_steeper le_rfl (by rwa [chord_same hx]))
  rwa [dist_comm, dist_eq_size_sub h, hk.vanish_size']

end Tuned

/-! ## Chinese remainder: billing -/

namespace Vanishing

abbrev Orders (p : Nat.Primes) := List (Center (Cp p) × ℝ)

variable {xs : Orders p}

def total (xs : Orders p) := (xs.map Prod.snd).sum

@[simp] lemma total_nil : total ([] : Orders p) = 0 := rfl
@[simp] lemma total_cons : total ((a, s) :: xs) = s + total xs := rfl

def Apart (a : Center (Cp p)) (xs : Orders p) :=
  ∀ x ∈ xs, chord p a x.1 = 0

@[simp] lemma apart_cons : Apart a ((b, s) :: xs) ↔ chord p a b = 0 ∧ Apart a xs := by
  simp [Apart]
@[simp] lemma apart_nil : Apart a [] := by simp [Apart]

def Clean (xs : Orders p) := (∀ x ∈ xs, 0 ≤ x.2) ∧
  xs.Pairwise (fun x y => chord p x.1 y.1 = 0)

@[simp] lemma clean_cons : Clean ((a, s) :: xs) ↔ 0 ≤ s ∧ Apart a xs ∧ Clean xs := by
  simp [Clean, Apart]
  tauto
@[simp] lemma clean_nil : Clean ([] : Orders p) := by simp [Clean]

lemma Clean.nonneg (h : Clean xs) : 0 ≤ total xs := by
  unfold total
  refine List.sum_nonneg ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h.1 y hy

def checks (μ : M) (r : ℝ) : Orders p → Finset (Test (Cp p) M)
  | [] => ∅
  | (a, s) :: xs => insert (steep μ a r s) (checks μ r xs)

lemma gain_zero (a : Center (Cp p)) (b : Ball (Cp p))
    (hc : chord p a b.center = 0) : gain a b = 0 := by
  apply WithTop.coe_injective
  rw [coe_gain, hc, WithTop.coe_zero, min_eq_right]
  exact WithTop.coe_le_coe.mpr b.nonneg

lemma Apart.surcharge_checks (μ : M) (r t) (h : Apart a xs) :
    (checks μ r xs).image (surcharge μ a t) = checks μ r xs := by
  induction xs with
  | nil => simp [checks]
  | cons x xs ih =>
    obtain ⟨b, s⟩ := x
    obtain ⟨hc, h⟩ := apart_cons.mp h
    rw [checks, Finset.image_insert, ih h]
    congr 1
    rw [steep, surcharge_one, gain_zero _ _ hc, mul_zero, add_zero]

variable {w : M → ℝ}

/-- After all other tests have been imposed, a new test at a fresh reduction
still bills for a full reading; inductively peel off powers. -/
private lemma total_ge (τ : Tuning) (r) (ht : 0 < t)
    (h : Clean xs) (ha : Apart a xs) (le : t + total xs ≤ w μ) :
    max r 0 * t ^ 2 / 2 ≤
      w μ * (bill τ w (checks μ r ((a, t) :: xs)) - bill τ w (checks μ r xs)) := by
  induction xs generalizing w with
  | nil =>
    simp only [total_nil, add_zero] at le
    rw [checks, checks, checks, Finset.insert_empty, bill_empty, sub_zero]
    exact (mul_bill_one τ (ht.trans_le le) ⟨a, max r 0, le_max_right ..⟩ ht.le le).symm.le

  | cons x xs ih =>
    obtain ⟨b, s⟩ := x
    obtain ⟨hs, hb, h⟩ := clean_cons.mp h
    obtain ⟨hc, ha⟩ := apart_cons.mp ha
    rw [total_cons] at le
    have lt : s < w μ := by linarith [h.nonneg]
    have hp := hs.trans_lt lt
    have sub : checks μ r xs ⊆ checks μ r ((a, t)::xs) := Finset.subset_insert ..
    have price := mul_le_mul_of_nonneg_left (bill_after τ b hs lt r sub) hp.le
    have hb' : Apart b ((a, t)::xs) := apart_cons.mpr ⟨(chord_comm ..).trans hc, hb⟩
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne', hb'.surcharge_checks, hb.surcharge_checks] at price
    refine (ih (w := reduced w μ s) h ha (by rw [reduced_self]; linarith)).trans ?_
    simp only [reduced_self, checks]
    rw [Finset.insert_comm]
    exact price

lemma bill_new (τ : Tuning) (hw : 0 < w μ) (r) (ht : 0 ≤ t)
    (h : Clean xs) (ha : Apart a xs) (le : t + total xs ≤ w μ) :
    bill τ w {steep μ a r t} ≤
      bill τ w (insert (steep μ a r t) (checks μ r xs)) - bill τ w (checks μ r xs) := by
  apply le_of_mul_le_mul_left _ hw
  have hle : t ≤ w μ := by linarith [h.nonneg]
  refine (mul_bill_one τ hw ⟨a, max r 0, le_max_right ..⟩ ht hle).le.trans ?_
  rcases ht.eq_or_lt with rfl | ht
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact mul_nonneg hw.le (sub_nonneg.mpr (bill_mono _ _ (Finset.subset_insert ..)))
  · exact total_ge τ r ht h ha le

end Vanishing

/-! ## Chinese remainder: independence -/

open Vanishing

def Stack.multi (S : Stack (Cp p) M W) (i : L.Index) (μ : M) :
    Orders p → Subobject (W.V i)
  | [] => ⊤
  | (a, s) :: xs => S.vanish i μ a s ⊓ S.multi i μ xs

namespace Tuned

variable (hk : Tuned τ S) {xs : Orders p}
include hk

lemma fills {T F} (h : bill τ S.width {T} ≤
    bill τ S.width (insert T F) - bill τ S.width F) (i) :
    S.cut i T ⊔ S.strict i F = ⊤ := by
  obtain ⟨j, e, same, hi⟩ := high_exists i (insert T F)
  obtain ⟨ht, hf⟩ := high_insert.mp hi
  replace ht := high_singleton.mpr ht
  have eq : S.strict j {T} ⊔ S.strict j F = ⊤ := by
    have inf : S.strict j {T} ⊓ S.strict j F = S.strict j (insert T F) := by
      simp [strict]
    apply eq_of_le_of_size_le le_top
    rw [size_top, eq_sub_of_add_eq' (size_inf_add_size_sup ..), inf,
      hk.strict_size ht, hk.strict_size hf, hk.strict_size hi]
    have hn := mul_nonneg W.weight_pos.le (Nat.cast_nonneg (α := ℝ) j.m)
    linarith only [mul_le_mul_of_nonneg_left h hn]
  have le : S.raw i F ≤ S.strict i F :=
    Finset.le_inf fun U u =>
      (S.raw_anti i (Finset.singleton_subset_iff.mpr u)).trans_eq (hk.raw_single ..)
  apply top_unique
  rw [← hk.raw_single]
  apply le_trans _ (sup_le_sup le_rfl le)
  rw [hk.raw_eq _ e same ht, hk.raw_eq _ e same hf, ← Subobject.push_sup,
    eq, Subobject.push_top, Subobject.image_eq_top_iff.mpr (W.epi e)]

lemma tendsto_checks (i μ xs) :
    Tendsto (fun r => S.strict i (checks μ r xs)) atTop (𝓝 (S.multi i μ xs)) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons x xs ih =>
    obtain ⟨a, s⟩ := x
    simp only [multi, checks, strict, Finset.inf_insert]
    exact (hk.tendsto_steep i μ a s).inf_nhds ih

lemma new_fills (i) (ht : 0 ≤ t) (h : Clean xs) (ha : Apart a xs)
    (le : t + total xs ≤ S.width μ) :
    S.vanish i μ a t ⊔ S.multi i μ xs = ⊤ :=
  tendsto_nhds_unique ((hk.tendsto_steep ..).sup_nhds (hk.tendsto_checks ..))
    (tendsto_const_nhds.congr fun r =>
      (hk.fills (bill_new τ (S.width_pos μ) r ht h ha le) i).symm)

lemma multi_size (i) (h : Clean xs) (le : total xs ≤ S.width μ) :
    size (S.multi i μ xs) = len (W.V i) * ((S.width μ - total xs) / S.width μ) := by
  have ne := (S.width_pos μ).ne'
  induction xs with
  | nil => simp [multi, ne]
  | cons x xs ih =>
    obtain ⟨a, t⟩ := x
    obtain ⟨ht, ha, h⟩ := clean_cons.mp h
    rw [total_cons] at le
    rw [multi, eq_sub_of_add_eq (size_inf_add_size_sup ..), hk.new_fills i ht h ha le, size_top,
      ih h ((le_add_of_nonneg_left ht).trans le), hk.vanish_size i a ht
        ((le_add_of_nonneg_right h.nonneg).trans le), total_cons]
    field_simp
    ring

lemma multi_full (i) (h : Clean xs) (he : total xs = S.width μ) :
    S.multi i μ xs = ⊥ := by
  rw [← size_eq_zero, hk.multi_size i h he.le, he, sub_self, zero_div, mul_zero]

lemma new_compl (i) (ht : 0 ≤ t) (h : Clean xs) (ha : Apart a xs)
    (he : t + total xs = S.width μ) :
    IsCompl (S.multi i μ xs) (S.vanish i μ a t) :=
  IsCompl.symm
  ⟨disjoint_iff.mpr (hk.multi_full i (clean_cons.mpr ⟨ht, ha, h⟩) he),
    codisjoint_iff.mpr (hk.new_fills i ht h ha he.le)⟩

variable {J : Band} {b : Bool}

private def polesOf (p : Nat.Primes) (b : Bool) (w : ℝ) (J : Band) : Orders p :=
  [(.zero b, J.fst), (.zero (!b), w - J.snd)]

omit hk in
private lemma clean_poles {w : ℝ} (h : In w J) : Clean (polesOf p b w J) := by
  simp only [polesOf, clean_cons, apart_cons]
  exact ⟨h.1, ⟨chord_flip _, apart_nil⟩, sub_nonneg.mpr h.2, apart_nil, clean_nil⟩

omit hk in
private lemma total_poles (w : ℝ) : total (polesOf p b w J) = w - J.length := by
  simp [polesOf, NonemptyInterval.length]
  ring

omit hk in
private lemma band_poles :
    S.band i μ b J = S.multi i μ (polesOf p b (S.width μ) J) := by
  simp [band, polesOf, multi]

lemma band_size (i b) (h : In (S.width μ) J) :
    size (S.band i μ b J) = len (W.V i) * (J.length / S.width μ) := by
  rw [band_poles, hk.multi_size i (clean_poles h), total_poles, sub_sub_cancel]
  rw [total_poles]; exact sub_le_self _ J.length_nonneg

omit hk in
private lemma separated {c d : Center (Cp p)} (h : c.rev = d.rev)
    (h' : ‖c.z - d.z‖ = 1) : chord p c d = 0 := by
  rw [chord_same h]
  simpa using (valp_eq_valp_iff p).mpr (h'.trans (norm_one (α := Cp p)).symm)

lemma band_prefix (i μ b) (h : J.fst = 0) :
    S.band i μ b J = S.vanish i μ (.zero (!b)) (S.width μ - J.snd) := by
  rw [band, h, hk.vanish_zero, top_inf_eq]

lemma band_compl (i b) {c : Cp p} (h : Taylor (S.width μ) J c) :
    IsCompl (S.band i μ b J) (S.vanish i μ ⟨b, c, h.2.1⟩ J.length) := by
  let a : Center (Cp p) := ⟨b, c, h.2.1⟩
  rcases h.2.2 with hz | hu
  · let xs : Orders p := [(.zero (!b), S.width μ - J.snd)]
    have hx : Clean xs := clean_cons.mpr ⟨sub_nonneg.mpr h.1.2, apart_nil, clean_nil⟩
    have ha : Apart a xs := apart_cons.mpr ⟨chord_flip _, apart_nil⟩
    rw [hk.band_prefix i μ b hz]
    have he : J.length + total xs = S.width μ := by simp [xs, NonemptyInterval.length, hz]
    simpa [xs, multi] using hk.new_compl i J.length_nonneg hx ha he
  · rw [band_poles]
    refine hk.new_compl i J.length_nonneg (clean_poles h.1) ?_ (by simp [total_poles])
    refine apart_cons.mpr ⟨separated rfl ?_, apart_cons.mpr ⟨chord_flip a, apart_nil⟩⟩
    simpa [Center.zero]

omit hk in
private lemma mem_multi {x : El (W.V i)}
    (h : ∀ y ∈ xs, x ∈ S.vanish i μ y.1 y.2) : x ∈ S.multi i μ xs := by
  induction xs with
  | nil => simp [multi]
  | cons y xs ih =>
    exact mem_inf.mpr ⟨h y (by simp), ih (fun _ hy => h _ (by simp [hy]))⟩

lemma crt_prefix {ι : Type} [Fintype ι] (i μ b) (c : ι → Cp p) (d : ι → ℝ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hsep : Pairwise (fun j k => ‖c j - c k‖ = 1))
    (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ S.width μ)
    (x : El (W.V i)) (hx : x ∈ S.band i μ b (left (S.width μ) (∑ j, d j)))
    (hv : ∀ j, x ∈ S.vanish i μ ⟨b, c j, hc j⟩ (d j)) :
    x = 0 := by
  let xs : Orders p := Finset.univ.toList.map (fun j => (⟨b, c j, hc j⟩, d j))
  have h : Clean xs := by
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.Pairwise.imp ?_
      Finset.univ.nodup_toList)⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
      exact hd j
    · exact fun e => separated (by rfl) (hsep e)
  have ha : Apart (.zero (!b)) xs := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact (chord_comm ..).trans (chord_flip _)

  have sum : total xs = ∑ j, d j := by
    simp [xs, total, Finset.sum_map_toList, Function.comp_def]
  have ht := sub_nonneg.mpr hs
  have he := hk.multi_full (μ := μ) i (clean_cons.mpr ⟨ht, ha, h⟩) (by simp [sum])
  rw [hk.band_prefix i μ b rfl] at hx
  change x ∈ S.vanish i μ _ (S.width μ - clip _ _) at hx
  rw [clip_fix (sum ▸ h.nonneg) hs] at hx
  apply (FM.mem_bot x).mp
  rw [← he]
  refine mem_inf.mpr ⟨hx, mem_multi (fun y hy => ?_)⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
  exact hv j

end Tuned
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
