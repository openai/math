module

public import OAI.NumberTheory.Langlands.BLine.HarmMax

/-! # Dirichlet interpolation on boxes -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] {x : BLine K}

namespace Box

variable (b : Box K)

theorem rad_lt (hx : x ∈ b.set) (hne : x ≠ b.outer.g) :
    x.rad < b.outer.r :=
  lt_of_not_ge fun h => hne (eq_gauss h hx.1)

/-- Distinct poles indexed by non-top vertices give independent functions. -/
private theorem independent {ι : Type*} (s : Finset ι)
    (d : ι → Disk K) (hd : ∀ i ∈ s, d i ∈ b.holes)
    (hne : ∀ i ∈ s, (d i).g ≠ b.outer.g)
    (hinj : InjOn (fun i => (d i).g) s)
    (m : ι → ℝ) (c : ℝ)
    (he : ∀ x ∈ b.set, c + ∑ i ∈ s, m i * Real.log (x (d i).c) = 0) :
    c = 0 ∧ ∀ i ∈ s, m i = 0 := by
  classical
  suffices ∀ i ∈ s, m i = 0 by
    refine ⟨?_, this⟩
    have h := he _ b.outer_mem
    rwa [Finset.sum_eq_zero (by intros; rw [this _ ‹_›, zero_mul]), add_zero] at h
  by_contra! h
  have h' : (s.filter fun i => m i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hi'⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hi'⟩⟩
  obtain ⟨i, hi', hmin⟩ := Finset.exists_min_image _ (fun i => (d i).r) h'
  obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi'
  let x := (d i).g
  have hx : x ∈ b.set := b.hole_mem (hd i hi)
  have hr : x.rad = (d i).r := (d i).rad_g
  have hout := hr.symm.trans_lt (b.rad_lt hx (hne i hi))
  have hsmall : ∀ᶠ r in 𝓝 (d i).r, ∀ j ∈ s, j ≠ i → m j ≠ 0 → r ≤ x (d j).c := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    intro j hj hji hjm
    apply ge_mem_nhds
    by_contra! hlt
    have hmin := hmin j (Finset.mem_filter.mpr ⟨hj, hjm⟩)
    have hrad : (d j).r ≤ x.rad := (hx.2 _ (hd j hj)).trans (hlt.trans hr.ge)
    exact hji (hinj hj hi (eq_gauss hrad (hlt.trans hmin)).symm)
  obtain ⟨r, hr', hrout, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi (d i).r)
      ((eventually_lt_nhds hout).and hsmall))).exists
  have eq := (he _ hx).trans (he _ (b.expand_mem hx hrout.le)).symm
  have eq := sub_eq_zero.mpr (add_left_cancel eq)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi] at eq
  · rw [expand_apply, show x (d i).c = _ from (d i).g_c, max_eq_right (le_of_lt hr')] at eq
    exact (Real.log_lt_log (d i).pos hr').ne (mul_left_cancel₀ hm (sub_eq_zero.mp eq))
  · intro j hj hji
    by_cases h : m j = 0
    · simp [h]
    rw [expand_apply, max_eq_left (hsmall j hj hji h), sub_self]

variable [IsAlgClosed K]

private theorem harmonic_log_sum {ι : Type*} (s : Finset ι)
    (d : ι → Disk K) (hd : ∀ i ∈ s, d i ∈ b.holes)
    (m : ι → ℝ) (c : ℝ) :
    ∃ f, HarmOn b.set f ∧ ∀ x ∈ b.set,
      extend f x = c + ∑ i ∈ s, m i * Real.log (x (d i).c) := by
  have hp (x) (hx : x ∈ b.set) (i) (hi : i ∈ s) :=
    (d i).pos.trans_le (hx.2 _ (hd i hi))
  refine ⟨fun z => c + ∑ i ∈ s, m i * Real.log (dist z (d i).c),
    fun x hx => (harmAt_const _).add (HarmAt.sum fun i hi =>
      (harmAt_log_dist (hp x hx i hi)).const_mul (m i)), ?_⟩
  intro x hx
  exact extend_eq_of_tendsto (tendsto_const_nhds.add (tendsto_finsetSum s fun i hi =>
    (tendsto_log_dist (hp x hx i hi)).const_mul (m i)))

theorem exists_interp_log (φ : BLine K → ℝ) :
    ∃ f, HarmOn b.set f ∧ (∀ x ∈ b.bd, extend f x = φ x) ∧
      ∃ (c : ℝ) (n : ℕ) (d : Fin n → Disk K) (m : Fin n → ℝ),
        (∀ i, d i ∈ b.holes) ∧
        ∀ x ∈ b.set, extend f x = c + ∑ i, m i * Real.log (x (d i).c) := by
  classical
  let p : b.bd := ⟨b.outer.g, b.mem_bd.mpr (Or.inl rfl)⟩
  let s := Finset.univ.erase p
  have hp (i : b.bd) (hi : i ∈ s) : i.val ≠ b.outer.g :=
    fun e => (Finset.mem_erase.mp hi).1 (Subtype.ext e)
  have : Nonempty (Disk K) := ⟨b.outer⟩
  choose! d hd he using fun (i : b.bd) (hi : i ∈ s) =>
    (b.mem_bd.mp i.2).resolve_left (hp i hi)
  let L : (b.bd → ℝ) →ₗ[ℝ] b.bd → ℝ :=
    { toFun := fun m x => m p + ∑ i ∈ s, m i * Real.log (x.1 (d i).c)
      map_add' := by
        intro f g; ext
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact add_add_add_comm ..
      map_smul' := by
        intro c f; ext
        simp [mul_add, Finset.mul_sum, mul_assoc] }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨f, hf, hf'⟩ := b.harmonic_log_sum s d hd m (m p)
    have eq := hf.box_eq (harmOn_const 0) (fun x hx => by
      rw [hf' x (b.bd_subset hx), extend_const]; exact congrFun hm ⟨x, hx⟩)
    obtain ⟨h0, h1⟩ := b.independent s d hd
      (fun i hi => (he i hi).trans_ne (hp i hi))
      (fun i hi j hj h => Subtype.ext ((he i hi).symm.trans (h.trans (he j hj))))
      m (m p) (fun x hx => by rw [← hf' x hx, eq x hx, extend_const])
    funext i
    by_cases h : i = p
    · exact h.symm ▸ h0
    exact h1 i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  obtain ⟨m, hm⟩ := LinearMap.injective_iff_surjective.mp hL (fun x => φ x.val)
  obtain ⟨f, hf, hf'⟩ := b.harmonic_log_sum s d hd m (m p)
  let e := (Fintype.equivFin s).symm
  refine ⟨f, hf, fun x hx => (hf' x (b.bd_subset hx)).trans (congrFun hm ⟨x, hx⟩), m p, _,
    fun i => d (e i).1, fun i => m (e i).1, fun i => hd _ (e i).2, ?_⟩
  intro x hx
  rw [hf' x hx, ← Finset.sum_attach]
  exact congrArg (m p + ·) (e.sum_comp (fun i => m i.1 * Real.log (x (d i.1).c))).symm

/-- A harmonic function interpolating boundary values. -/
def interp (φ : BLine K → ℝ) : K → ℝ :=
  (b.exists_interp_log φ).choose

theorem harmOn_interp (φ : BLine K → ℝ) : HarmOn b.set (b.interp φ) :=
  (b.exists_interp_log φ).choose_spec.1

theorem extend_interp_of_mem_bd (φ : BLine K → ℝ) (hx : x ∈ b.bd) :
    extend (b.interp φ) x = φ x :=
  (b.exists_interp_log φ).choose_spec.2.1 x hx

open Classical

def delta (y : BLine K) : K → ℝ :=
  if y ∈ b.bd then b.interp (fun z => if z = y then 1 else 0) else fun _ => 0

theorem harmOn_delta (y : BLine K) : HarmOn b.set (b.delta y) := by
  unfold delta
  split
  · exact b.harmOn_interp _
  · exact harmOn_const _

/-- Harmonic measure of the boundary vertex y, seen from x. -/
def weight (x y : BLine K) : ℝ :=
  extend (b.delta y) x

variable {y : BLine K}

theorem weight_of_mem_bd [Decidable (x = y)] (hx : x ∈ b.bd) :
    b.weight x y = if x = y then 1 else 0 := by
  unfold weight delta
  split
  · rw [extend_interp_of_mem_bd _ _ hx]
    congr
  · rw [extend_const, ite_eq_right (by rintro rfl; contradiction)]

theorem weight_of_notMem_bd (x : BLine K) (hy : y ∉ b.bd) : b.weight x y = 0 := by
  simp [weight, delta, hy]

theorem continuousAt_weight (hx : x ∈ b.set) (y : BLine K) :
    ContinuousAt (fun z => b.weight z y) x :=
  (b.harmOn_delta y x hx).continuousAt

theorem weight_nonneg (hx : x ∈ b.set) (y : BLine K) : 0 ≤ b.weight x y := by
  rw [← extend_const 0 x]
  apply (harmOn_const _).box_le (b.harmOn_delta y) _ x hx
  intro z hz
  rw [extend_const, ← weight, b.weight_of_mem_bd hz]
  split <;> simp

end Box

variable [IsAlgClosed K] {b : Box K} {f : K → ℝ}

theorem HarmOn.exists_sum (hf : HarmOn b.set f) :
    ∃ (c : ℝ) (n : ℕ) (d : Fin n → Disk K) (m : Fin n → ℝ),
      (∀ i, d i ∈ b.holes) ∧
      ∀ x ∈ b.set, extend f x = c + ∑ i, m i * Real.log (x (d i).c) := by
  obtain ⟨g, hg, he, c, n, d, m, hd, hs⟩ := b.exists_interp_log (extend f)
  exact ⟨c, n, d, m, hd, fun x hx => (hg.box_eq hf he x hx).symm.trans (hs x hx)⟩

theorem HarmOn.extend_eq_sum (hf : HarmOn b.set f) (hx : x ∈ b.set) :
    extend f x = ∑ y ∈ b.bd, b.weight x y * extend f y := by
  classical
  let g (z : K) := ∑ y ∈ b.bd, extend f y * b.delta y z
  have hg : HarmOn b.set g := HarmOn.sum (fun y _ => (b.harmOn_delta y).const_mul (extend f y))
  have eq (x) (hx : x ∈ b.set) :
      extend g x = ∑ y ∈ b.bd, b.weight x y * extend f y := by
    unfold g
    rw [HarmAt.extend_sum (fun y _ => (b.harmOn_delta y x hx).const_mul (extend f y))]
    exact Finset.sum_congr rfl fun y _ =>
      ((b.harmOn_delta y x hx).extend_const_mul _).trans (mul_comm _ _)
  rw [← eq x hx]
  apply hf.box_eq hg _ x hx
  intro y hy
  rw [eq y (b.bd_subset hy)]
  simp [b.weight_of_mem_bd hy, ite_mul, hy]

namespace Box

variable (b)

theorem sum_weight (hx : x ∈ b.set) : ∑ y ∈ b.bd, b.weight x y = 1 := by
  simpa using ((harmOn_const 1).extend_eq_sum hx).symm

theorem extend_interp (φ : BLine K → ℝ) (hx : x ∈ b.set) :
    extend (b.interp φ) x = ∑ y ∈ b.bd, b.weight x y * φ y := by
  rw [(b.harmOn_interp φ).extend_eq_sum hx]
  apply Finset.sum_congr rfl
  intro y hy
  rw [b.extend_interp_of_mem_bd φ hy]

theorem log_eq_sum {a : K} (h : pt a ∉ b.set) (hx : x ∈ b.set) :
    Real.log (x a) = ∑ y ∈ b.bd, b.weight x y * Real.log (y a) := by
  have hp (x) (hx : x ∈ b.set) : 0 < x a :=
    (x.nonneg _).lt_of_ne (fun e => h (eq_pt_iff.mpr e.symm ▸ hx))
  rw [← extend_log_dist (hp x hx), (harmOn_log_dist h).extend_eq_sum hx]
  apply Finset.sum_congr rfl
  intro y hy
  rw [extend_log_dist (hp y (b.bd_subset hy))]

end Box

end OAI.NumberTheory.Langlands.BLine
