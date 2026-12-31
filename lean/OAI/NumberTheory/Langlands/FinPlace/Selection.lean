module

public import OAI.NumberTheory.Langlands.FinPlace.Place
public import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
public import OAI.NumberTheory.Langlands.PhaseData.Thinning

/-!
# Regular selections from coarse labels

Constructing the high sides of P7. The shape and circle of a selected row are
already decided in a coarse quotient. Selection stays regular after left translation
by any element of the decomposition group. The `Thins` and `ContactLE` laws are
compatible with translation too.
-/

public section

namespace OAI.NumberTheory.Langlands.FinPlace

open Langlands

open Langlands.PhaseData

section Pickets

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-- Nonempty, at most one per decomposition orbit. -/
structure Pickets (S : Finset Gal(K/ℚ)) : Prop where
  nonempty : S.Nonempty
  eq_of_mem {g h} : g ∈ S → h ∈ S → g * h⁻¹ ∈ v.decomp ℚ → g = h

lemma pickets_singleton (g) : v.Pickets {g} where
  nonempty := Finset.singleton_nonempty _
  eq_of_mem hx hy _ := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

variable {v} {S T : Finset Gal(K/ℚ)} {g h d : Gal(K/ℚ)}

lemma Pickets.leftMul (hs : v.Pickets S) (hd : d ∈ v.decomp ℚ) : v.Pickets (S.leftMul d) where
  nonempty := (Finset.leftMul_nonempty ..).mpr hs.nonempty
  eq_of_mem hx' hy' h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_leftMul.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_leftMul.mp hy'
    rw [mul_inv_rev, ← mul_assoc, mul_assoc d x] at h
    rw [hs.eq_of_mem hx hy ((Subgroup.mem_normalizer_iff.mp
      (Subgroup.le_normalizer hd) _).mpr h)]

variable [IsGalois ℚ K]

lemma row_mem_support :
    v.row g ∈ v.phaseData.support S ↔ ∃ h ∈ S, g * h⁻¹ ∈ v.decomp ℚ := by
  rw [PhaseData.mem_support]
  simp [phaseData_rel]

lemma disjoint_support :
    Disjoint (v.phaseData.support S) (v.phaseData.support T) ↔
      ∀ g ∈ S, ∀ h ∈ T, g * h⁻¹ ∉ v.decomp ℚ := by
  rw [Set.disjoint_left]
  constructor
  · exact fun hd g hg h hh he => hd (v.phaseData.row_mem_support hg)
      (row_mem_support.mpr ⟨h, hh, he⟩)
  · rintro hd _ ⟨g, hg, he⟩ ⟨h, hh, he'⟩
    exact hd g hg h hh (v.phaseData_rel.mp (he.symm.trans he'))

lemma support_singleton_disjoint :
    Disjoint (v.phaseData.support {g}) (v.phaseData.support {h}) ↔ g * h⁻¹ ∉ v.decomp ℚ := by
  rw [disjoint_support]; simp

lemma exists_disjoint_singleton (hD : v.decomp ℚ ≠ ⊤) (g) :
    ∃ x, Disjoint (v.phaseData.support {g}) (v.phaseData.support {x}) := by
  have : ∃ d, d ∉ v.decomp ℚ := by
    by_contra! h
    exact hD (top_unique fun _ _ => h _)
  obtain ⟨d, hd⟩ := this
  exact ⟨d⁻¹ * g, support_singleton_disjoint.mpr (by simpa using hd)⟩

lemma Pickets.eq_of_rel (hs : v.Pickets S) (hg : g ∈ S) (hh : h ∈ S)
    (hr : v.phaseData.Rel (v.row g) (v.row h)) : g = h :=
  hs.eq_of_mem hg hh (v.phaseData_rel.mp hr)

lemma Pickets.eq_of_row (hs : v.Pickets S) (hg : g ∈ S) (hh : h ∈ S)
    (hr : v.row g = v.row h) : g = h :=
  hs.eq_of_rel hg hh (by rw [hr])

variable (v)

omit [IsGalois ℚ K] in
private lemma coset_eq : (QuotientGroup.mk g⁻¹ : _ ⧸ v.decomp ℚ) = QuotientGroup.mk h⁻¹ ↔
    g * h⁻¹ ∈ v.decomp ℚ := by rw [QuotientGroup.eq, inv_inv]

lemma exists_pickets :
    ∃ S, v.Pickets S ∧ v.phaseData.support S = Set.univ := by
  let rep (r : _ ⧸ v.decomp ℚ) := (Quotient.out r)⁻¹
  have hs r : QuotientGroup.mk (rep r)⁻¹ = r := by
    dsimp only [rep]; rw [inv_inv]; exact Quotient.out_eq _
  let S := (Set.finite_range rep).toFinset
  have hm (g) : g ∈ S ↔ g ∈ Set.range rep := Set.Finite.mem_toFinset _
  have hr (r) : rep r ∈ S := (hm _).mpr ⟨_, rfl⟩
  refine ⟨S, ⟨⟨_, hr (QuotientGroup.mk 1)⟩, ?_⟩, Set.eq_univ_of_forall ?_⟩
  · intro g h hg hh he
    obtain ⟨r, rfl⟩ := (hm _).mp hg
    obtain ⟨s, rfl⟩ := (hm _).mp hh
    rw [← v.coset_eq, hs, hs] at he
    rw [he]
  · intro r
    obtain ⟨g, rfl⟩ := v.row_surjective r
    exact row_mem_support.mpr ⟨_, hr (QuotientGroup.mk g⁻¹),
      (v.coset_eq).mp (hs _).symm⟩

variable {v}

lemma Pickets.card (hs : v.Pickets S) (hf : v.phaseData.support S = Set.univ) :
    S.card = (v.decomp ℚ).index := by
  have hb : Function.Bijective (fun g : S => (QuotientGroup.mk g.val⁻¹ : _ ⧸ v.decomp ℚ)) := by
    refine ⟨fun g h he => Subtype.ext
      (hs.eq_of_mem g.property h.property ((v.coset_eq).mp he)), fun r => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    obtain ⟨x, hx, he⟩ := row_mem_support.mp
      (show v.row g⁻¹ ∈ v.phaseData.support S by rw [hf]; trivial)
    rw [← v.coset_eq, inv_inv] at he
    exact ⟨⟨x, hx⟩, he.symm⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective _ hb)]
  rfl

end Pickets

section Lift

open Langlands.GField

variable {K₀ K : GField} (v : FinPlace K) (h : K₀ ≤ K)
variable (S T : Finset K₀.G)

lemma nonempty_fiber_lifts (r : v.Row) :
    (v.phaseData.fiber (lifts h S) r).Nonempty ↔
      ((v.below h).phaseData.fiber S (r.below h)).Nonempty := by
  simp only [Finset.Nonempty, mem_fiber, mem_lifts]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, hg, (v.row_below ..).symm⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨g, hr, rfl⟩ := (r.exists_res ..).mpr he
    exact ⟨g, hx, hr⟩

lemma mem_support_lifts (r : v.Row) :
    r ∈ v.phaseData.support (lifts h S) ↔ (r.below h) ∈ (v.below h).phaseData.support S := by
  rw [mem_support_iff_fiber, mem_support_iff_fiber]
  refine exists_congr fun i => ?_
  rw [nonempty_fiber_lifts, phaseData_step, phaseData_step, Row.step_zpow_below]

variable {S T}

lemma disjoint_support_lifts
    (hd : Disjoint ((v.below h).phaseData.support S) ((v.below h).phaseData.support T)) :
    Disjoint (v.phaseData.support (lifts h S)) (v.phaseData.support (lifts h T)) :=
  Set.disjoint_left.mpr fun _ hs ht =>
    Set.disjoint_left.mp hd ((v.mem_support_lifts ..).mp hs) ((v.mem_support_lifts ..).mp ht)

variable {g k : K.G}

lemma res_eq_of_rel (hs : (v.below h).Pickets S)
    (hg : g ∈ lifts h S) (hk : k ∈ lifts h S)
    (hr : v.phaseData.Rel (v.row g) (v.row k)) : res h g = res h k := by
  refine hs.eq_of_mem (mem_lifts.mp hg) (mem_lifts.mp hk) ?_
  rw [← map_inv, ← map_mul]
  exact v.res_decomp h (v.phaseData_rel.mp hr)

lemma row_eq_iff_inertiaKer (hs : (v.below h).Pickets S)
    (hg : g ∈ lifts h S) (hk : k ∈ lifts h S) :
    v.row g = v.row k ↔ g * k⁻¹ ∈ v.inertiaKer h := by
  rw [inertiaKer_iff, iff_self_and]
  exact fun hr => v.res_eq_of_rel h hs hg hk (by rw [hr])

lemma coe_fiber_lifts (hs : (v.below h).Pickets S) (hg : g ∈ lifts h S) :
    (v.phaseData.fiber (lifts h S) (v.row g) : Set K.G) =
      {k | v.row k = v.row g ∧ res h k = res h g} := by
  ext k
  rw [Finset.mem_coe, mem_fiber, phaseData_row, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hk, hr⟩ => ⟨hr, v.res_eq_of_rel h hs hk hg (by rw [hr])⟩, ?_⟩
  rintro ⟨hr, he⟩
  rw [mem_lifts, he]
  exact ⟨mem_lifts.mp hg, hr⟩

lemma regular_lifts (hs : (v.below h).Pickets S) :
    v.phaseData.Regular (lifts h S) ((v.below h).inertiaDeg ℚ) (v.relE h) where
  nonempty := (lifts_nonempty ..).mpr hs.nonempty
  f_pos := (v.below h).inertiaDeg_pos ℚ
  count := by
    rintro _ ⟨g, hg⟩
    obtain ⟨hm, rfl⟩ := mem_fiber.mp hg
    rw [phaseData_row, ← Set.ncard_coe_finset, v.coe_fiber_lifts h hs hm,
      ← Nat.card_coe_set_eq]
    exact v.card_row_fiber h (v.row_below ..).symm
  step := by
    intro r hr i
    rw [nonempty_fiber_lifts, phaseData_step, Row.step_zpow_below,
      ← step_period _ (r.below h)]
    rw [nonempty_fiber_lifts] at hr
    refine ⟨?_, fun he => by rwa [he]⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hr
    obtain ⟨hy, hy'⟩ := mem_fiber.mp hy
    obtain ⟨hx, hx'⟩ := mem_fiber.mp hx
    rw [phaseData_row] at hx' hy'
    have eq : x = y := hs.eq_of_rel hx hy ⟨i, by rw [hx', hy', phaseData_step]⟩
    exact hy'.symm.trans (eq ▸ hx')

lemma exists_thinning (hs : (v.below h).Pickets S) {b}
    (hb : v.phaseData.ContactLE (lifts h S) b) {j} (hj : j ≤ v.relE h) :
    ∃ T, v.phaseData.Thins (lifts h S) T j ∧ v.phaseData.ContactLE T (2 * j * b / v.relE h) :=
  (v.regular_lifts h hs).exists_thins v.phaseData_valid hb hj

lemma card_thinning (hs : (v.below h).Pickets S) {j} {U}
    (hu : v.phaseData.Thins (lifts h S) U j) :
    (U.card : ℝ) / K.d = S.card / (K₀.d : ℝ) * (j / v.relE h) := by
  have hc := hu.card (v.regular_lifts h hs)
  rw [div_mul_div_comm,
    div_eq_div_iff
      (Nat.cast_ne_zero.mpr K.d_pos.ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr K₀.d_pos.ne') (Nat.cast_ne_zero.mpr (v.relE_pos h).ne'))]
  exact_mod_cast show U.card * (K₀.d * v.relE h) = S.card * j * K.d from by
    rw [mul_comm K₀.d, ← mul_assoc, hc, mul_right_comm, card_lifts, mul_right_comm]

end Lift

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {S T : Finset Gal(K/ℚ)}
variable {d : Gal(K/ℚ)} {i : ℤ} {f k : ℕ}

lemma fiber_leftMul (hd : v.IsFrobPow d i) (S) (r) :
    v.phaseData.fiber (S.leftMul d) r =
      (v.phaseData.fiber S ((v.step ^ i) r)).leftMul d := by
  ext g
  rw [mem_fiber, Finset.mem_leftMul', Finset.mem_leftMul', mem_fiber, phaseData_row, hd.inv.row_mul,
    neg_neg, Equiv.apply_eq_iff_eq]

lemma support_leftMul (hd : d ∈ v.decomp ℚ) (S) :
    v.phaseData.support (S.leftMul d) = v.phaseData.support S := by
  ext r
  obtain ⟨g, rfl⟩ := v.row_surjective r
  rw [row_mem_support, row_mem_support, Equiv.exists_congr_left (Equiv.mulLeft d).symm]
  refine exists_congr fun x => ?_
  rw [Equiv.symm_symm, Equiv.coe_mulLeft, Finset.mul_mem_leftMul, mul_inv_rev, ← mul_assoc,
    (v.decomp ℚ).mul_mem_cancel_right ((v.decomp ℚ).inv_mem hd)]

lemma regular_leftMul (hd : d ∈ v.decomp ℚ) (hs : v.phaseData.Regular S f k) :
    v.phaseData.Regular (S.leftMul d) f k := by
  obtain ⟨i, hi⟩ := exists_isFrobPow.mpr hd
  refine ⟨(Finset.leftMul_nonempty ..).mpr hs.nonempty, hs.f_pos, ?_, ?_⟩
  · intro r
    rw [fiber_leftMul hi, Finset.leftMul_nonempty, Finset.card_leftMul]
    exact hs.count
  · intro r hr j
    rw [fiber_leftMul hi, Finset.leftMul_nonempty] at hr ⊢
    rw [phaseData_step, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply]
    exact hs.step hr j

lemma thins_leftMul (hd : d ∈ v.decomp ℚ) (ht : v.phaseData.Thins S T k) :
    v.phaseData.Thins (S.leftMul d) (T.leftMul d) k := by
  obtain ⟨i, hi⟩ := exists_isFrobPow.mpr hd
  refine ⟨Finset.leftMul_mono _ ht.subset, ?_⟩
  intro r
  rw [fiber_leftMul hi, fiber_leftMul hi, Finset.leftMul_nonempty, Finset.card_leftMul]
  exact ht.count

lemma contactLE_leftMul (hd : d ∈ v.decomp ℚ) {b} (hb : v.phaseData.ContactLE S b) :
    v.phaseData.ContactLE (S.leftMul d) b := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_leftMul.mp hg
  rw [Finset.sum_leftMul]
  exact le_trans (Finset.sum_le_sum (fun y _ => le_of_eq (v.contact_mul_left hd x y))) (hb x hx)

end OAI.NumberTheory.Langlands.FinPlace
