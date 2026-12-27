module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.GroveAPI

/-!
# Bills

Normalize literal valuation colength by the scale and the box
size. Along any divisible ultrafilter of scales we bill any
finite family of tests at that limiting rate.

Padding: the choice of tuple doesn't matter (polynomial slicing).
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge
open BSD.P3.Jump (vLength)
open Filter Topology
open scoped ENNReal Classical

variable {p : Nat.Primes} {M I : Type} [Fintype I]
variable {F G : Finset (Test (Cp p) M)}

namespace Lens

open BSD.P3.Jump (vLength_pi vLength_valModule vLength_mono vLength_le_detect)

/-- Intersection lattice at absolute valuation thresholds. -/
@[expose] def plate (a : I → M) (n : I → ℕ) (F : Finset (Test (Cp p) M))
    (r : Test (Cp p) M → ℝ) : Lat p n :=
  ballLat p n 0 ⊓ F.inf (fun T => testLat n (T.balls ∘ a) (r T))

variable {a : I → M} {n : I → ℕ} {r : Test (Cp p) M → ℝ}

theorem mem_plate {x} : x ∈ plate a n F r ↔
    x ∈ ballLat p n 0 ∧ ∀ T ∈ F, x ∈ testLat n (T.balls ∘ a) (r T) := by
  simp [plate, Finset.inf_eq_iInf]

theorem plate_le : plate a n F r ≤ ballLat p n 0 := inf_le_left

theorem plate_anti (h : F ⊆ G) : plate a n G r ≤ plate a n F r :=
  inf_le_inf le_rfl (Finset.inf_mono h)

theorem thru {d : ℝ} (hd : 0 ≤ d) (h : ∀ T ∈ F, r T ≤ d) :
    ballLat p n d ≤ plate a n F r :=
  le_inf (ballLat_anti hd)
    (Finset.le_inf fun T ht => (ballLat_anti (h T ht)).trans ballLat_le_testLat)

theorem full {d : ℝ} (hd : 0 ≤ d) :
    vLength p (ballLat p n d) (ballLat p n 0) =
      Nat.card (Box n) * ENNReal.ofReal d := by
  rw [ballLat, ballLat, vLength_pi]
  · simp [vLength_valModule p hd, Nat.card_eq_fintype_card]
  · exact fun _ => P3.Jump.valModule_anti p hd

theorem exists_cap {α : Type*} (F : Finset α) (r : α → ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ T ∈ F, r T ≤ d := by
  obtain ⟨d, h⟩ := (F.finite_toSet.image r).bddAbove
  exact ⟨max d 0, le_max_right _ _, fun T ht => (h ⟨T, ht, rfl⟩).trans (le_max_left ..)⟩

theorem finite_plate :
    vLength p (plate a n F r) (ballLat p n 0) < ⊤ := by
  obtain ⟨d, hd, h⟩ := exists_cap F r
  apply lt_of_le_of_lt (vLength_mono p (thru hd h) plate_le le_rfl)
  rw [full hd]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top

theorem box_pos (n : I → ℕ) : 0 < (Nat.card (Box n) : ℝ) := by
  exact_mod_cast Nat.card_pos

@[expose] def fee (a : I → M) (n : I → ℕ) (F : Finset (Test (Cp p) M))
    (r : Test (Cp p) M → ℝ) (k : ℝ) : ℝ :=
  (vLength p (plate a n F r) (ballLat p n 0)).toReal / (k * Nat.card (Box n))

variable {k : ℝ}

theorem fee_nonneg (hk : 0 ≤ k) : 0 ≤ fee a n F r k :=
  div_nonneg ENNReal.toReal_nonneg (mul_nonneg hk (box_pos n).le)

theorem fee_le {d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (h : ∀ T ∈ F, r T ≤ k * d) :
    fee a n F r k ≤ d := by
  apply (div_le_iff₀ (mul_pos hk (box_pos n))).mpr
  have nn := mul_nonneg hk.le hd
  have le := vLength_mono p (thru (a := a) (n := n) nn h) plate_le le_rfl
  rw [full nn] at le
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) le).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal nn]
  ring

theorem fee_le_fee (hk : 0 ≤ k) (h : plate a n F r ≤ plate a n G r) :
    fee a n G r k ≤ fee a n F r k :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono finite_plate.ne (vLength_mono p h plate_le le_rfl))
    (mul_nonneg hk (box_pos n).le)

/-- Tail. -/
theorem fee_flat {d : ℝ} (hd : 0 ≤ d) (hk : 0 < k) (h : plate a n F r = ballLat p n (k * d)) :
    fee a n F r k = d := by
  apply (div_eq_iff (mul_pos hk (box_pos n)).ne').mpr
  have nn := mul_nonneg hk.le hd
  rw [h, full nn, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal nn]
  ring

/-- Padding independence. -/
theorem fee_pad {J : Type} [Fintype J] (g : J → I) (hg : Function.Injective g)
    (ha : Function.Injective a) (h : ∀ T ∈ F, T.On (a ∘ g)) :
    fee a n F r k = fee (a ∘ g) (n ∘ g) F r k := by
  obtain ⟨σ, _, f, num, test⟩ := pad_poly p n g hg
  have supp T (ht : T ∈ F) : {i | (T.balls ∘ a) i ≠ .unit} ⊆ Set.range g := by
    intro i hi
    obtain ⟨j, hj⟩ := h T ht (show T.balls (a i) ≠ _ from hi)
    exact ⟨j, ha hj⟩
  let X := plate (a ∘ g) (n ∘ g) F r
  let Y := ballLat p (n ∘ g) 0
  let Z := Submodule.pi (Set.univ : Set σ) (fun _ => X)
  let W := Submodule.pi (Set.univ : Set σ) (fun _ => Y)
  have zw : Z ≤ W := Submodule.pi_mono fun _ _ => plate_le
  have base x : x ∈ ballLat p n 0 ↔ f x ∈ W := by
    change _ ↔ ∀ k, k ∈ Set.univ → f x k ∈ ballLat p (n ∘ g) 0
    simpa [testLat_unit, Function.comp_def] using
      test (fun _ => .unit) (by simp) 0 x
  have cut x : x ∈ plate a n F r ↔ f x ∈ Z := by
    rw [mem_plate]
    constructor
    · rintro ⟨hx, hx'⟩ k _
      exact mem_plate.mpr ⟨(base x).mp hx k trivial, fun T ht =>
        (test _ (supp T ht) _ _).mp (hx' T ht) k⟩
    · intro hx
      exact ⟨(base x).mpr (zw hx), fun T ht =>
        (test _ (supp T ht) _ _).mpr (fun k => (mem_plate.mp (hx k trivial)).2 T ht)⟩
  have eq : vLength p (plate a n F r) (ballLat p n 0) = vLength p Z W := by
    apply le_antisymm
    · exact vLength_le_detect p (f.toLinearMap.restrictScalars _) plate_le zw
        (fun x => (base x).mp) (fun x _ => (cut x).mpr)
    · exact P3.Jump.vLength_le_lift p (f.toLinearMap.restrictScalars _) zw plate_le
        (fun x => (cut x).mp) (by
          intro y hy; obtain ⟨x, rfl⟩ := f.surjective y
          exact ⟨x, (base x).mpr hy, by change f x - f x ∈ Z; simp⟩)
  have pos : (Nat.card σ : ℝ) ≠ 0 := by
    have := box_pos n
    rw [num, Nat.cast_mul] at this
    exact left_ne_zero_of_mul this.ne'
  unfold fee
  rw [eq, vLength_pi p (fun _ => plate_le), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card, num,
    Nat.cast_mul, mul_left_comm k, mul_div_mul_left _ _ pos]

private def support (F : Finset (Test (Cp p) M)) := ⋃ T ∈ F, {μ | T.balls μ ≠ .unit}

private instance instSupp (F : Finset (Test (Cp p) M)) : Fintype (support F) :=
  (F.finite_toSet.biUnion (fun T _ => T.finite)).fintype

private theorem footprint (F : Finset (Test (Cp p) M)) :
    ∀ T ∈ F, T.On (Subtype.val : support F → M) :=
  fun T ht μ h => ⟨⟨μ, Set.mem_iUnion₂.mpr ⟨T, ht, h⟩⟩, rfl⟩

end Lens

open Lens

theorem cover_exists (F : Finset (Test (Cp p) M)) :
    ∃ (I : Type) (_ : Fintype I) (a : I → M),
      Function.Injective a ∧ ∀ T ∈ F, T.On a :=
  ⟨support F, inferInstance, Subtype.val, Subtype.val_injective, footprint F⟩

/-- Choose scales arbitrarily divisible. -/
structure Tuning where
  u : Ultrafilter ℕ
  large : (u : Filter ℕ) ≤ Filter.atTop
  dvd (n : ℕ) : 0 < n → ∀ᶠ k in (u : Filter ℕ), n ∣ k

@[expose] def deg (w : M → ℝ) (a : I → M) (k : ℕ) (i : I) : ℕ :=
  ⌊(k : ℝ) * w (a i)⌋₊

/-- At scale k, canonical degrees from widths and (unrounded) thresholds from costs. -/
@[expose] def page (w : M → ℝ) (a : I → M) (k : ℕ) (F : Finset (Test (Cp p) M)) :
    Lat p (deg w a k) :=
  plate a (deg w a k) F (fun T => (k : ℝ) * T.cost)

/-- Limit of normalized colengths in *any* tuple; see `tendsto_bill`. -/
def bill (τ : Tuning) (w : M → ℝ) (F : Finset (Test (Cp p) M)) : ℝ :=
  limUnder (τ.u : Filter ℕ) fun k =>
    let a := (Subtype.val : support F → M)
    fee a (deg w a k) F (fun T => (k : ℝ) * T.cost) k

variable (τ : Tuning) (w : M → ℝ) (a : I → M)

theorem mem_page {w : M → ℝ} {a : I → M} {k x} :
    x ∈ page w a k F ↔ x ∈ ballLat p _ 0 ∧
      ∀ T ∈ F, x ∈ testLat _ (T.balls ∘ a) ((k : ℝ) * T.cost) := mem_plate

theorem page_le_cube (k) (F : Finset (Test (Cp p) M)) :
    page w a k F ≤ ballLat p _ 0 := plate_le

theorem page_length_lt_top (k) (F : Finset (Test (Cp p) M)) :
    vLength p (page w a k F) (ballLat p _ 0) < ⊤ := finite_plate

theorem Tuning.pos : ∀ᶠ k in (τ.u : Filter ℕ), 0 < ((k : ℕ) : ℝ) :=
  (eventually_gt_atTop (0 : ℕ)).filter_mono τ.large |>.mono fun _ => Nat.cast_pos.mpr

theorem Lens.tendsto_fee (ha : Function.Injective a) (hF : ∀ T ∈ F, T.On a) :
    Tendsto (fun k : ℕ => fee a (deg w a k) F (fun T => (k : ℝ) * T.cost) k)
      (τ.u : Filter ℕ) (𝓝 (bill τ w F)) := by
  obtain ⟨g, ge⟩ : ∃ g : support F → I, a ∘ g = Subtype.val := by
    have h (x : support F) : ∃ i, a i = x.val := by
      obtain ⟨T, ht, hc⟩ := Set.mem_iUnion₂.mp x.property
      exact hF T ht hc
    choose g ge using h
    exact ⟨g, funext ge⟩
  have fg : Function.Injective (a ∘ g) := ge.symm ▸ Subtype.val_injective
  have rwfee (k : ℕ) (r : Test (Cp p) M → ℝ) :
      fee a (deg w a k) F r k =
        fee (Subtype.val : support F → M) (deg w Subtype.val k) F r k := by
    rw [← ge]
    exact fee_pad g fg.of_comp ha (by rw [ge]; exact footprint F)
  unfold bill
  simp_rw [← rwfee]
  apply tendsto_nhds_limUnder
  obtain ⟨d, hd, h⟩ := exists_cap F Test.cost
  refine (isCompact_iff_ultrafilter_le_nhds.mp (isCompact_Icc (a := 0) (b := d))
    (τ.u.map fun k => fee a (deg w a k) F (fun T => (k : ℝ) * T.cost) k) ?_).imp
    (fun _ h => h.2)
  apply le_principal_iff.mpr
  rw [Ultrafilter.coe_map, mem_map']
  filter_upwards [τ.pos] with k hk
  exact ⟨fee_nonneg hk.le, fee_le hk hd fun T ht => mul_le_mul_of_nonneg_left (h T ht) hk.le⟩

theorem tendsto_bill (ha : Function.Injective a) (hF : ∀ T ∈ F, T.On a) :
    Tendsto (fun k : ℕ =>
      (vLength p (page w a k F) (ballLat p _ 0)).toReal /
        ((k : ℝ) * Nat.card (Box (deg w a k))))
      (τ.u : Filter ℕ) (𝓝 (bill τ w F)) := tendsto_fee τ w a ha hF

theorem bill_contra (ha : Function.Injective a) (hF : ∀ T ∈ F, T.On a) (hG : ∀ T ∈ G, T.On a)
    (h : ∀ᶠ k in (τ.u : Filter ℕ), page w a k F ≤ page w a k G) :
    bill τ w G ≤ bill τ w F :=
  le_of_tendsto_of_tendsto (tendsto_fee τ w a ha hG) (tendsto_fee τ w a ha hF)
    (h.mono fun _ => fee_le_fee (by positivity))

theorem bill_mono : Monotone (bill (p := p) τ w) := by
  intro F G h
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists G
  exact bill_contra τ w a ha hc (fun T ht => hc T (h ht)) (Eventually.of_forall fun _ => plate_anti h)

theorem bill_congr_width {w w' : M → ℝ} (h : ∀ T ∈ F, ∀ μ, T.balls μ ≠ .unit → w μ = w' μ) :
    bill τ w F = bill τ w' F := by
  have hug k : deg w (Subtype.val : support F → M) k = deg w' Subtype.val k := by
    funext i
    obtain ⟨T, ht, hc⟩ := Set.mem_iUnion₂.mp i.property
    rw [deg, deg, h T ht _ hc]
  simp only [bill, hug]

theorem bill_insert_free (F : Finset (Test (Cp p) M)) {T} (h : T.cost ≤ 0) :
    bill τ w (insert T F) = bill τ w F := by
  refine le_antisymm ?_ (bill_mono τ w (Finset.subset_insert ..))
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists (insert T F)
  refine bill_contra τ w a ha (fun U hu => hc U (Finset.mem_insert_of_mem hu)) hc
    (Eventually.of_forall fun k => ?_)
  intro x hx
  obtain ⟨h₀, hx⟩ := mem_page.mp hx
  apply mem_page.mpr
  refine ⟨h₀, fun U hu => ?_⟩
  rcases Finset.mem_insert.mp hu with eq | hu
  · subst U
    exact ballLat_le_testLat
      (ballLat_anti (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) h₀)
  exact hx U hu

theorem Lens.fee_tail {a : I → M} {n : I → ℕ} {d k : ℝ} (hk : 0 < k)
    (h : ∀ T ∈ F, T.cost ≤ d) :
    fee a n (insert (.tail d) F) (fun T => k * T.cost) k = max d 0 := by
  apply fee_flat (le_max_right ..) hk
  apply le_antisymm
  · rcases le_total d 0 with hd | hd
    · rw [max_eq_right hd, mul_zero]; exact plate_le
    rw [max_eq_left hd]
    intro x hx
    have := (mem_plate.mp hx).2 (.tail d) (Finset.mem_insert_self ..)
    rwa [← testLat_unit]
  · refine thru (mul_nonneg hk.le (le_max_right ..)) (fun T ht =>
      mul_le_mul_of_nonneg_left (le_max_of_le_left ?_) hk.le)
    rcases Finset.mem_insert.mp ht with eq | ht
    · subst T; exact le_rfl
    exact h T ht

theorem bill_insert_tail {d : ℝ} (h : ∀ T ∈ F, T.cost ≤ d) :
    bill τ w (insert (.tail d) F) = max d 0 := by
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists (insert (.tail d) F)
  apply tendsto_nhds_unique (tendsto_fee τ w a ha hc)
  apply tendsto_const_nhds.congr'
  filter_upwards [τ.pos] with k hk
  exact (fee_tail hk h).symm

theorem bill_tail (d : ℝ) : bill (p := p) τ w {.tail d} = max d 0 :=
  bill_insert_tail (F := ∅) τ w (by simp)

@[simp] theorem bill_empty : bill (p := p) τ w ∅ = 0 := by
  rw [← bill_insert_free τ w _ (T := .tail 0) le_rfl, bill_insert_tail τ w (by simp)]
  norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
