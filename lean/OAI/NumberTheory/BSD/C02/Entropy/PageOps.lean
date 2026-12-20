module

public import OAI.NumberTheory.BSD.C02.Entropy.BookOps

/-!
# Loss and specialization operations on pages

* `P.cost_map_le`, `P.cost_comap_le`: map/comap do not increase cost.
* `P.map_gap`, `P.loss`: defect estimate in gap and cost form.
* `P.spec_surjective_of_surjective`, `P.spec_comap_of_surjective`:
  kernel compatibility and cost isometries of quotient arrows.
* `P.reflect_map_le`: testing at one place and arbitrarily large durations.

These apply even without assuming values quasi (junk maps are zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Pages

open ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.Ent HeckeWeil.AR

variable {s : HeckeWeil.Ent.Scale} {ι : Type} {ν : ι → ℝ}
variable (P : Pages s ν) {A B : Reg s}

theorem cost_action (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) ≤
    P.cost X + P.cost Y := by
  simpa using P.loss_le f X Y ∅ 0

theorem cost_map_le (f : Value A B) (X : P.G.Cut B) :
    P.cost ((P.G.map f).map X) ≤ P.cost X := by
  have h := P.cost_action f X ⊥
  rw [bot_sup_eq, cost_bot, add_zero] at h
  exact (le_add_of_nonneg_left (P.cost_nonneg _)).trans h

theorem cost_comap_le (f : Value A B) (Y : P.G.Cut A) :
    P.cost ((P.G.map f).comap Y) ≤ P.cost Y := by
  have h := P.cost_action f ⊤ Y
  rw [top_inf_eq, cost_top, zero_add] at h
  exact (le_add_of_nonneg_right (P.cost_nonneg _)).trans h

theorem cost_map_eq {f : Value A B} (h : Function.Injective (P.G.map f))
    (X : P.G.Cut B) :
    P.cost ((P.G.map f).map X) = P.cost X :=
  le_antisymm (P.cost_map_le ..) <| by
    simpa only [Hom.comap_map_of_injective h] using P.cost_comap_le f ((P.G.map f).map X)

theorem cost_comap_eq {f : Value A B} (h : Function.Surjective (P.G.map f))
    (Y : P.G.Cut A) :
    P.cost ((P.G.map f).comap Y) = P.cost Y :=
  le_antisymm (P.cost_comap_le ..) <| by
    simpa only [Hom.map_comap_of_surjective h] using P.cost_map_le f ((P.G.map f).comap Y)

theorem cost_submod (X Y : P.G.Cut A) :
    P.cost (X ⊓ Y) + P.cost (X ⊔ Y) ≤ P.cost X + P.cost Y := by
  simpa [Book.map_id, sup_comm] using P.cost_action (Value.id _) X Y

theorem cost_sup_le (X Y : P.G.Cut A) :
    P.cost (X ⊔ Y) ≤ P.cost X + P.cost Y :=
  (le_add_of_nonneg_left (P.cost_nonneg _)).trans (P.cost_submod X Y)

theorem cost_inf_le (X Y : P.G.Cut A) :
    P.cost (X ⊓ Y) ≤ P.cost X + P.cost Y :=
  (le_add_of_nonneg_right (P.cost_nonneg _)).trans (P.cost_submod X Y)

variable (v : ι) (d : ℝ)

@[simp] theorem spec_bot (A : Reg s) : P.spec v d (⊥ : P.G.Cut A) = ⊥ :=
  (eq_of_len_eq bot_le (by simp [P.len_spec])).symm

@[simp] theorem spec_top (A : Reg s) : P.spec v d (⊤ : P.G.Cut A) = ⊤ :=
  eq_of_len_eq le_top (by simp [P.len_spec, P.vol, P.vol_L])

@[simp] theorem spec_prod (X : P.G.Cut A) (Y : P.G.Cut B) :
    P.spec v d (P.G.prod X Y) = (P.L v d).prod (P.spec v d X) (P.spec v d Y) := by
  symm
  refine eq_of_len_eq ?_ (by simp [P.len_spec, mul_add])
  exact sup_le
    ((P.map_spec_le ..).trans (P.spec_mono v d le_sup_left))
    ((P.map_spec_le ..).trans (P.spec_mono v d le_sup_right))

theorem spec_map_le (f : Value A B) {X : P.G.Cut B} {Y : P.G.Cut A}
    (h : (P.G.map f).map X ≤ Y) :
    ((P.L v d).map f).map (P.spec v d X) ≤ P.spec v d Y :=
  (P.map_spec_le ..).trans (P.spec_mono _ _ h)

theorem spec_comap_le (f : Value A B) (Y : P.G.Cut A) :
    P.spec v d ((P.G.map f).comap Y) ≤ ((P.L v d).map f).comap (P.spec v d Y) :=
  (((P.L v d).map f).gc _ _).mp
    (P.spec_map_le _ _ f (((P.G.map f).gc _ _).mpr le_rfl))

theorem gap_spec_le (X Y : P.G.Cut A) :
    gap (P.spec v d X) (P.spec v d Y) ≤ max d 0 * gap X Y := by
  rw [gap, gap, mul_sub, ← P.len_spec v, ← P.len_spec v]
  exact sub_le_sub_left (len_mono (le_inf
    (P.spec_mono _ _ inf_le_left) (P.spec_mono _ _ inf_le_right))) _

theorem dist_spec_le (X Y : P.G.Cut A) :
    dist (P.spec v d X) (P.spec v d Y) ≤ max d 0 * dist X Y := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (P.gap_spec_le ..) (P.gap_spec_le ..)

theorem continuous_spec (A : Reg s) : Continuous (P.spec (A := A) v d) :=
  have : LipschitzWith ⟨max d 0, le_max_right ..⟩ (P.spec (A := A) v d) :=
    LipschitzWith.of_dist_le_mul (P.dist_spec_le v d)
  this.continuous

/-- Excess local intersection, i.e., the reduction kernel loss. -/
def loss (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) : ℝ :=
  len (P.spec v d X ⊓ ((P.L v d).map f).comap (P.spec v d Y)) -
    max d 0 * len (X ⊓ (P.G.map f).comap Y)

theorem loss_nonneg (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    0 ≤ P.loss v d f X Y := by
  rw [loss, ← P.len_spec v, sub_nonneg]
  exact len_mono (le_inf (P.spec_mono _ _ inf_le_left)
    ((P.spec_mono _ _ inf_le_right).trans (P.spec_comap_le ..)))

theorem loss_eval (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    P.loss v d f X Y = max d 0 * gap ((P.G.map f).map X) Y -
      gap (((P.L v d).map f).map (P.spec v d X)) (P.spec v d Y) := by
  rw [Hom.gap_map, Hom.gap_map, gap, gap, len_spec, loss]
  ring

theorem loss_le_one (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) +
      ↑(ν v * P.loss v d f X Y) ≤ P.cost X + P.cost Y := by
  simpa only [Finset.sum_singleton, loss] using P.loss_le f X Y {v} (fun _ ↦ d)

theorem loss_le_cost (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    ↑(ν v * P.loss v d f X Y) ≤ P.cost X + P.cost Y :=
  (le_add_of_nonneg_left (add_nonneg (P.cost_nonneg _) (P.cost_nonneg _))).trans
    (P.loss_le_one ..)

variable {v}

theorem map_gap (hv : 0 < ν v) (f : Value A B) {X : P.G.Cut B} {Y : P.G.Cut A} {x y : ℝ}
    (hx : P.cost X ≤ ↑x) (hy : P.cost Y ≤ ↑y) :
    max d 0 * gap ((P.G.map f).map X) Y ≤
      gap (((P.L v d).map f).map (P.spec v d X)) (P.spec v d Y) + (x + y) / ν v := by
  rw [← sub_le_iff_le_add', ← loss_eval, le_div_iff₀' hv, ← WithTop.coe_le_coe, WithTop.coe_add]
  exact (P.loss_le_cost ..).trans (add_le_add hx hy)

theorem reflect_map_le (hv : 0 < ν v) (f : Value A B) {X : P.G.Cut B} {Y : P.G.Cut A}
    (hx : P.cost X ≠ ⊤) (hy : P.cost Y ≠ ⊤)
    (h : ∀ d, 0 < d → ((P.L v d).map f).map (P.spec v d X) ≤ P.spec v d Y) :
    (P.G.map f).map X ≤ Y := by
  by_contra hn
  have hp : 0 < gap ((P.G.map f).map X) Y := (gap_nonneg ..).lt_of_ne <|
    Ne.symm (mt gap_eq_zero.mp hn)
  lift P.cost X to ℝ using hx with x hx'
  lift P.cost Y to ℝ using hy with y hy'
  obtain ⟨d,hd⟩ := exists_gt (max 0 ((x+y) / ν v / gap ((P.G.map f).map X) Y))
  obtain ⟨hd,hgt⟩ := max_lt_iff.mp hd
  have hl := P.map_gap d hv f hx'.ge hy'.ge
  rw [max_eq_left hd.le, gap_eq_zero.mpr (h d hd), zero_add] at hl
  exact hgt.not_ge ((le_div_iff₀ hp).mpr hl)

theorem len_map_spec_of_free (hv : 0 < ν v) (f : Value A B) {X : P.G.Cut B}
    (hx : P.cost X = 0) :
    len (((P.L v d).map f).map (P.spec v d X)) = max d 0 * len ((P.G.map f).map X) := by
  suffices P.loss v d f X ⊥ = 0 by
    symm
    simpa [loss_eval, gap, sub_eq_zero] using this
  apply le_antisymm _ (P.loss_nonneg ..)
  have h := P.loss_le_cost v d f X ⊥
  rw [hx, cost_bot, zero_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
  exact nonpos_of_mul_nonpos_right h hv

theorem spec_map_of_free (hv : 0 < ν v) (f : Value A B) {X : P.G.Cut B}
    (hx : P.cost X = 0) :
    P.spec v d ((P.G.map f).map X) = ((P.L v d).map f).map (P.spec v d X) :=
  (eq_of_len_eq (P.map_spec_le ..) (by
    rw [len_spec, P.len_map_spec_of_free d hv f hx])).symm

theorem spec_range (hv : 0 < ν v) (f : Value A B) :
    P.spec v d (P.G.map f).range = ((P.L v d).map f).range := by
  rw [Hom.range, P.spec_map_of_free d hv f (P.cost_top _), spec_top]
  rfl

theorem spec_ker (hv : 0 < ν v) (f : Value A B) :
    P.spec v d (P.G.map f).ker = ((P.L v d).map f).ker := by
  apply eq_of_len_eq
  · have h := P.spec_comap_le v d f ⊥
    rw [spec_bot] at h
    exact h
  · have h := P.len_map_spec_of_free d hv f (P.cost_top _)
    rw [Hom.len_map, Hom.len_map, gap, gap, len_spec, spec_top, top_inf_eq, top_inf_eq,
      mul_sub, sub_right_inj] at h
    exact (P.len_spec ..).trans h.symm

theorem spec_injective_of_injective (hv : 0 < ν v) {f : Value A B}
    (h : Function.Injective (P.G.map f)) :
    Function.Injective ((P.L v d).map f) :=
  Hom.ker_eq_bot.mp <| by rw [← P.spec_ker d hv, Hom.ker_eq_bot.mpr h, spec_bot]

theorem spec_surjective_of_surjective (hv : 0 < ν v) {f : Value A B}
    (h : Function.Surjective (P.G.map f)) :
    Function.Surjective ((P.L v d).map f) :=
  Hom.range_eq_top.mp <| by rw [← P.spec_range d hv, Hom.range_eq_top.mpr h, spec_top]

theorem spec_map_of_ker_le (hv : 0 < ν v) (f : Value A B) {X : P.G.Cut B}
    (hX : (P.G.map f).ker ≤ X) :
    P.spec v d ((P.G.map f).map X) = ((P.L v d).map f).map (P.spec v d X) := by
  symm
  refine eq_of_len_eq (P.map_spec_le ..) ?_
  rw [len_spec, Hom.len_map, Hom.len_map, gap, gap, ← P.spec_ker d hv,
    inf_eq_right.mpr hX, inf_eq_right.mpr (P.spec_mono v d hX),
    len_spec, len_spec, mul_sub]

theorem spec_map_of_injective (hv : 0 < ν v) {f : Value A B}
    (h : Function.Injective (P.G.map f)) (X : P.G.Cut B) :
    P.spec v d ((P.G.map f).map X) = ((P.L v d).map f).map (P.spec v d X) :=
  P.spec_map_of_ker_le d hv f ((Hom.ker_eq_bot.mpr h).le.trans bot_le)

theorem spec_comap_of_surjective (hv : 0 < ν v) {f : Value A B}
    (h : Function.Surjective (P.G.map f)) (Y : P.G.Cut A) :
    P.spec v d ((P.G.map f).comap Y) = ((P.L v d).map f).comap (P.spec v d Y) := by
  have hk : (P.G.map f).ker ≤ (P.G.map f).comap Y := (P.G.map f).comap_mono bot_le
  have e := P.spec_map_of_ker_le d hv f hk
  rw [Hom.map_comap_of_surjective h] at e
  rw [e, Hom.comap_map, ← P.spec_ker d hv]
  exact (sup_eq_right.mpr (P.spec_mono v d hk)).symm

end OAI.NumberTheory.BSD.C02.Pages
