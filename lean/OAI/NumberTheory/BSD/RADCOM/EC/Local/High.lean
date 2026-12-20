module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter
open scoped Finset

section
open Classical

/-- An eventual condition: on arbitrary finite grids of sufficiently
divisible shifts, the number of exceptions is bounded independently
of the grid, once translated by a large sufficiently divisible integer. -/
private def highOften (A : Set ℕ) : Prop :=
  ∃ d C : ℕ, 0 < d ∧ ∀ s : Finset ℕ, (∀ x ∈ s, d ∣ x) →
    ∀ᶠ N in divFilter, #{x ∈ s | N + x ∉ A} ≤ C

public def highFilter : Filter ℕ where
  sets := {A | highOften A}
  univ_sets := ⟨1,0,one_pos,by simp⟩
  sets_of_superset := by
    rintro A B ⟨d,C,hd,h⟩ hsub
    refine ⟨d,C,hd,fun s hs => ?_⟩
    filter_upwards [h s hs] with N hN
    refine le_trans ?_ hN
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hx hy => hx (hsub hy)))
  inter_sets := by
    rintro A B ⟨d,C,hd,h⟩ ⟨e,D,he,g⟩
    refine ⟨d*e,C+D,mul_pos hd he,fun s hs => ?_⟩
    filter_upwards [h s fun x hx => dvd_of_mul_right_dvd (hs x hx),
      g s fun x hx => dvd_of_mul_left_dvd (hs x hx)] with N hN gN
    refine le_trans ?_ (add_le_add hN gN)
    refine le_trans ?_ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro x
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff]
    tauto

public theorem highFilter.le_div : highFilter ≤ divFilter := by
  rintro A ⟨d,hd,h⟩
  refine ⟨d,0,hd,fun s hs => ?_⟩
  filter_upwards [divFilter.eventually_pos, divFilter.eventually_dvd hd] with N hN hD
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x hx hn => hn (h _ (Nat.add_pos_left hN _) (dvd_add hD (hs x hx)))

public theorem highFilter.le_atTop : highFilter ≤ atTop := highFilter.le_div.trans divFilter.le_atTop

public instance : highFilter.NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨d,C,hd,h⟩
  let f : ℕ ↪ ℕ := ⟨fun x => d*x, fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h⟩
  specialize h ((Finset.range (C+1)).map f) (by
    intro x hx; obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx; exact dvd_mul_right d y)
  obtain ⟨N,hN⟩ := h.exists
  simp at hN

private theorem high_pair (d : ℕ) (hd : 0 < d) (P : ℕ → Prop)
    (h : ∀ x y, d ∣ x → d ∣ y → x ≠ y → ∀ᶠ N in divFilter, P (N+x) ∨ P (N+y)) :
    ∀ᶠ N in highFilter, P N := by
  refine ⟨d,1,hd,fun s hs => ?_⟩
  have e : ∀ᶠ N in divFilter, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P (N+x) ∨ P (N+y) := by
    refine (eventually_all_finset _).mpr fun x hx => ?_
    refine (eventually_all_finset _).mpr fun y hy => ?_
    rcases eq_or_ne x y with rfl|hne
    · simp
    · simpa [hne] using h x y (hs x hx) (hs y hy) hne
  filter_upwards [e] with N hN
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,nx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,ny⟩ := Finset.mem_filter.mp hy
  by_contra ne
  exact ny ((hN x hx y hy ne).resolve_left nx)

end

namespace Curve

variable (E : Curve) {F : NF} {r : RP}

public section

@[expose] def shift (V : E.Point KB) (q : ℚ) (N : ℕ) : E.Point KB :=
  ⌊q * N⌋ • V

theorem shift_rational {V} (h : V ∈ E.rational F) (q N) : E.shift V q N ∈ E.rational F :=
  (E.rational F).zsmul_mem h _

theorem floor_eq_of_den_dvd {q : ℚ} {N : ℕ} (h : q.den ∣ N) :
    (⌊q * N⌋ : ℚ) = q * N := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
    ← Int.cast_natCast k, ← Int.cast_mul, Int.floor_intCast]

theorem high_floor (q : ℚ) :
    ∀ᶠ (N : ℕ) in highFilter, (⌊q * N⌋ : ℚ) = q * N :=
  (divFilter.eventually_dvd q.den_pos).filter_mono highFilter.le_div
    |>.mono (fun _ => floor_eq_of_den_dvd)

@[simp] theorem shift_zero (V N) : E.shift V 0 N = 0 := by simp [shift]

@[simp] theorem shift_one (V N) : E.shift V 1 N = N • V := by simp [shift]

theorem high_shift_sub (V q q') :
    ∀ᶠ N in highFilter, E.shift V q N - E.shift V q' N = E.shift V (q-q') N := by
  filter_upwards [high_floor q, high_floor q', high_floor (q-q')] with N h h' h''
  have : (⌊q * N⌋ : ℚ) - ⌊q' * N⌋ = ⌊(q-q') * N⌋ := by rw [h,h',h'',sub_mul]
  have e : ⌊q * N⌋ - ⌊q' * N⌋ = ⌊(q-q') * N⌋ := by exact_mod_cast this
  rw [shift, shift, shift, ← sub_smul, e]

theorem high_shift_zsmul (V q) (m : ℤ) :
    ∀ᶠ N in highFilter, m • E.shift V q N = E.shift V (m*q) N := by
  filter_upwards [high_floor q, high_floor (m*q)] with N h h'
  have : (m : ℚ) * ⌊q * N⌋ = ⌊(m*q) * N⌋ := by rw [h,h',mul_assoc]
  have e : m * ⌊q * N⌋ = ⌊(m*q) * N⌋ := by exact_mod_cast this
  rw [shift, shift, ← mul_smul, e]

theorem high_height (V R : E.Point KB) (q : ℚ) :
    Tendsto (fun N => E.height (R + E.shift V q N) / (N:ℝ)^2)
      highFilter (nhds ((q:ℝ)^2 * E.height V)) := by
  let c := E.quadratic_height.diff R V
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) highFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left highFilter.le_atTop
  have ha := tendsto_const_nhds (x := (q:ℝ)^2 * E.height V) (f := highFilter)
    |>.add ((tendsto_const_nhds (x := (q:ℝ)*c)).div_atTop hN)
    |>.add ((tendsto_const_nhds (x := E.height R)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN))
  rw [add_zero,add_zero] at ha
  refine ha.congr' ?_
  filter_upwards [high_floor q, hN.eventually (eventually_gt_atTop 0)] with N h hn
  have e : (⌊q*N⌋ : ℝ) = q*(N:ℝ) := by exact_mod_cast h
  have d : E.height (R + E.shift V q N) -
      E.height R - E.height (E.shift V q N) = q*(N:ℝ) * c := by
    rw [← E.quadratic_height.diff_apply, shift, map_zsmul, zsmul_eq_mul, e]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, shift, height_zsmul, e] at d
  rw [shift, d, Function.comp_apply]
  field_simp
  ring

theorem high_ne {V} (hV : 0 < E.height V) (R) {q : ℚ} (hq : q ≠ 0) :
    ∀ᶠ N in highFilter, R + E.shift V q N ≠ 0 := by
  filter_upwards [(E.high_height V R q).eventually
    (lt_mem_nhds (show 0 < (q:ℝ)^2 * E.height V by positivity))] with N hN
  intro h
  simp [h] at hN

end

private theorem shift_add_of_den {q : ℚ} {x : ℕ} (h : q.den ∣ x) (V N) :
    E.shift V q (N+x) = E.shift V q N + E.shift V q x := by
  unfold shift
  rw [Nat.cast_add, mul_add]
  conv_lhs => rw [← floor_eq_of_den_dvd h]
  rw [Int.floor_add_intCast, add_smul]

public theorem high_local (v : Abs r) {V} (hV : 0 < E.height V)
    (R) (q : ℚ) :
    ∀ᶠ N in highFilter, E.contact v (R + E.shift V q N) ≤ (N:ℝ) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) divFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left divFilter.le_atTop
  rcases eq_or_ne q 0 with rfl|hq
  · simpa using ((hN.eventually (eventually_ge_atTop (E.contact v R))).filter_mono
      highFilter.le_div)
  apply high_pair q.den q.den_pos
  intro x y hx hy hne
  have hn : ⌊q*x⌋ - ⌊q*y⌋ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact hne (Nat.cast_injective (R := ℚ) (mul_left_cancel₀ hq
      (by rw [← floor_eq_of_den_dvd hx, ← floor_eq_of_den_dvd hy, e])))
  have hp : 0 < E.height (E.shift V q x - E.shift V q y) := by
    rw [shift, shift, ← sub_smul, height_zsmul]
    positivity
  have hD : E.shift V q x - E.shift V q y ≠ 0 := fun e => by simp [e] at hp
  obtain ⟨C,hC⟩ := E.contact_sep v hD
  filter_upwards [hN.eventually (eventually_ge_atTop C)] with N h
  specialize hC (R + E.shift V q (N+x)) (R + E.shift V q (N+y))
    (by rw [E.shift_add_of_den hx, E.shift_add_of_den hy]; abel)
  exact (min_le_iff.mp (hC.trans h)).imp
    (fun h => h.trans (by simp)) (fun h => h.trans (by simp))

public theorem high_local_all (r : RP) {V} (hV : 0 < E.height V)
    (R) (q : ℚ) :
    ∀ᶠ N in highFilter, ∀ v : Abs r, E.contact v (R + E.shift V q N) ≤ (N:ℝ) := by
  let F := E.pointField R ⊔ E.pointField V
  have hR : R ∈ E.rational F := E.pointField_le.mp le_sup_left
  have hV' : V ∈ E.rational F := E.pointField_le.mp le_sup_right
  have e : ∀ᶠ N in highFilter, ∀ v : Sector F r,
      E.contact v.lift (R + E.shift V q N) ≤ (N:ℝ) :=
    eventually_all.mpr fun v => E.high_local v.lift hV R q
  filter_upwards [e] with N hN v
  rw [← E.contact_congr ((E.rational F).add_mem hR (E.shift_rational hV' q N))
    ((v.restr F).restr_lift)]
  exact hN _

private theorem contactBill_le_univ (P U) :
    E.contactBill P U ≤ E.contactBill P Set.univ := fun r v => by
  rw [contactBill_univ, contactBill_apply]
  split_ifs
  · exact le_rfl
  · exact E.contact_nonneg ..

private theorem omitted_bound {U : Set RP} (hU : U ∈ cofinite)
    {V} (hV : 0 < E.height V) (R q) :
    ∃ C : ℝ, ∀ᶠ N in highFilter,
      let P := R + E.shift V q N
      (E.contactBill P Set.univ).deg ≤ (E.contactBill P U).deg + N * C := by
  have hs : Uᶜ.Finite := hU
  let d : Bill := ∑ r ∈ hs.toFinset, Bill.atRP r
  have d0 : 0 ≤ d := Finset.sum_nonneg (fun _ _ => Bill.atRP_nonneg _)
  refine ⟨d.deg, ?_⟩
  have e : ∀ᶠ N in highFilter, ∀ r ∈ Uᶜ, ∀ v : Abs r,
      E.contact v (R + E.shift V q N) ≤ (N:ℝ) :=
    (eventually_all_finite hs).mpr fun r _ => E.high_local_all r hV R q
  filter_upwards [e] with N h
  dsimp only
  rw [← Bill.deg_smul, ← Bill.deg_add]
  apply Bill.deg_mono
  intro r v
  rw [Bill.add_apply, Bill.smul_apply, smul_eq_mul, contactBill_univ, contactBill_apply]
  split_ifs with hr
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (d0 v))
  · rw [zero_add]
    exact (h r hr v).trans (le_mul_of_one_le_right (by positivity) (by
      have hle : Bill.atRP r ≤ d := Finset.single_le_sum (fun x _ => Bill.atRP_nonneg x)
        (hs.mem_toFinset.mpr hr)
      simpa using hle v))

private theorem high_N :
    Tendsto (fun N : ℕ => (N : ℝ)) highFilter atTop :=
  tendsto_natCast_atTop_atTop.mono_left highFilter.le_atTop

private theorem high_contact_univ (V R : E.Point KB) (q : ℚ) :
    Tendsto (fun N => (E.contactBill (R + E.shift V q N) Set.univ).deg / (N:ℝ)^2)
      highFilter (nhds ((q:ℝ)^2 * E.height V)) := by
  obtain ⟨C,hC⟩ := E.height_contact
  have h : Tendsto (fun N : ℕ => C / (N:ℝ)^2) highFilter (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp high_N)
  have e := E.high_height V R q
  have l := e.sub h
  have u := e.add h
  rw [sub_zero] at l; rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro N; dsimp only; rw [← sub_div]
    exact div_le_div_of_nonneg_right (by
      linarith [(abs_le.mp (hC (R + E.shift V q N))).1]) (sq_nonneg _)
  · intro N; dsimp only; rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith [(abs_le.mp (hC (R + E.shift V q N))).2]) (sq_nonneg _)

/-- Contact-degree asymptotics even after any fixed finite deletions. -/
public theorem high_contact {U : Set RP} (hU : U ∈ cofinite)
    (V R : E.Point KB) (q : ℚ) :
    Tendsto (fun N => (E.contactBill (R + E.shift V q N) U).deg / (N:ℝ)^2)
      highFilter (nhds ((q:ℝ)^2 * E.height V)) := by
  have hu := E.high_contact_univ V R q
  have hi (N : ℕ) (P) :=
    div_le_div_of_nonneg_right (Bill.deg_mono (E.contactBill_le_univ P U))
      (sq_nonneg (N:ℝ))
  rcases (E.height_nonneg V).eq_or_lt with h|h
  · rw [← h, mul_zero] at hu ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun N => div_nonneg (Bill.deg_nonneg (E.contactBill_nonneg ..)) (sq_nonneg _))
      (fun N => hi N _)
  obtain ⟨C,hC⟩ := E.omitted_bound hU h R q
  have l := hu.sub ((tendsto_const_nhds (x := C)).div_atTop high_N)
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l hu ?_ (.of_forall fun N => hi N _)
  filter_upwards [hC, high_N.eventually (eventually_gt_atTop 0)] with N hN hn
  dsimp only at hN
  rw [sub_le_iff_le_add]
  field_simp
  exact hN

end Curve
end OAI.NumberTheory.BSD.RADCOM
