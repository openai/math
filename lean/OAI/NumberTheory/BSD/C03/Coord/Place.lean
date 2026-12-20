module

public import OAI.NumberTheory.BSD.C03.Coord.Twist
public import OAI.NumberTheory.BSD.C03.Place.Line
public import OAI.NumberTheory.BSD.C03.Form.Join
import OAI.NumberTheory.BSD.C03.Form.Embed
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Budget lines and places

`c.hasPlaces` (not a global instance) installs the bare places of `c`.
They are monoidal. The map from budgets to lines preserves joins and
meets, and is an order embedding. Disjoint regions yield coprime ideals
on the unit. Twisting away from a region preserves its reductions.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

theorem BarePlace.line_join_iff (v w : A.BarePlace) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (v.line (-s)).join (w.line (-t)) = A.unit.form ↔
    v.ideal s A.unit.obj ⊔ w.ideal t A.unit.obj = ⊤ := by
  have hl := v.shift_le (neg_nonpos.mpr hs) A.unit.form
  have hm := w.shift_le (neg_nonpos.mpr ht) A.unit.form
  have e := v.observe_shift_neg_max s A.unit
  rw [max_eq_left hs] at e
  have f := w.observe_shift_neg_max t A.unit
  rw [max_eq_left ht] at f
  rw [line, line, ← Bundle.observe_inj (Form.join_le hl hm) le_rfl,
    Bundle.observe_join hl hm, Bundle.observe_form, e, f]

namespace Coord
open Lit

variable {Ω : Amb} (c : A.Coord Ω)

theorem close_line (d e : Budget Ω) : (c.line d).Close (c.line e) :=
  ⟨c.line (d ⊔ e), c.line_mono le_sup_left, c.line_mono le_sup_right⟩

theorem join_line_zero {d e : Budget Ω} (h : d ⊔ e = 0) :
    (c.line d).join (c.line e) = A.unit.form := by
  have hd : c.line d ≤ A.unit.form := (c.line_mono (le_sup_left.trans_eq h)).trans_eq c.line_zero
  have he : c.line e ≤ A.unit.form := (c.line_mono (le_sup_right.trans_eq h)).trans_eq c.line_zero
  obtain ⟨f, g, hf, hg, p⟩ := c.line_join h
  have ef := f.observe_eq_range (.refl A.G.unit) hf
  erw [Form.transport_refl, Form.bundle_form] at ef
  have eg := g.observe_eq_range (.refl A.G.unit) hg
  erw [Form.transport_refl, Form.bundle_form] at eg
  apply (Bundle.observe_inj (B := A.unit) (Form.join_le hd he) le_rfl).mp
  rw [Bundle.observe_join (B := A.unit) hd he, ef, eg, p, Bundle.observe_form]

theorem line_sup (d e : Budget Ω) :
    c.line (d ⊔ e) = (c.line d).join (c.line e) := by
  apply le_antisymm _ (Form.join_le (c.line_mono le_sup_left) (c.line_mono le_sup_right))
  rw [← c.twist_le_twist (-(d ⊔ e))]
  rw [← c.line_add, neg_add_cancel, c.line_zero]
  have h : (d - (d ⊔ e)) ⊔ (e - (d ⊔ e)) = 0 := by rw [← sup_sub, sub_self]
  rw [← c.join_line_zero h]
  apply Form.join_le
  · rw [sub_eq_add_neg, add_comm, c.line_add, c.twist_le_twist]
    exact (c.close_line d e).le_join_left
  · rw [sub_eq_add_neg, add_comm, c.line_add, c.twist_le_twist]
    exact (c.close_line d e).le_join_right

theorem line_inf (d e : Budget Ω) :
    c.line (d ⊓ e) = (c.line d).meet (c.line e) := by
  refine Form.eq_of_le_of_mass_le ((c.close_line d e).le_meet_iff.mpr
    ⟨c.line_mono inf_le_left, c.line_mono inf_le_right⟩) ?_
  apply le_of_eq
  apply add_right_cancel (b := ((c.line d).join (c.line e)).mass)
  rw [(c.close_line d e).mass_val, ← c.line_sup, c.mass_line, c.mass_line, c.mass_line,
    c.mass_line, ← Budget.degree_add, ← Budget.degree_add, inf_add_sup]

@[simp] theorem line_le_line {d e : Budget Ω} :
    c.line d ≤ c.line e ↔ d ≤ e := by
  refine ⟨fun h => ?_, fun h => c.line_mono h⟩
  by_contra he
  have lt : e < d ⊔ e := lt_of_le_not_ge le_sup_right (fun p => he (le_sup_left.trans p))
  have le : c.line (d ⊔ e) ≤ c.line e := (c.line_sup d e).trans_le (Form.join_le h le_rfl)
  have p := Form.mass_mono le
  rw [c.mass_line, c.mass_line] at p
  exact (Budget.degree_strictMono lt).not_ge p

@[simp] theorem line_inj {d e : Budget Ω} :
    c.line d = c.line e ↔ d = e := by
  rw [le_antisymm_iff, c.line_le_line, c.line_le_line, ← le_antisymm_iff]

theorem hasPlaces : c.HasPlaces where
  exists_place r := by
    let v : A.PlaceLine := {
      n := r.budget.degree
      n_pos := Budget.degree_pos r.pos
      line := fun t => c.line (t • r.budget)
      zero := by rw [zero_smul, c.line_zero]
      add := fun s t => by rw [add_smul, c.line_add]
      mass := fun t => by rw [c.mass_line, Budget.degree_smul, mul_comm]
      mono := fun _ _ h => c.line_mono (smul_le_smul_of_nonneg_right h r.nonneg)
    }
    exact ⟨v.place, rfl, fun _ _ _ => rfl⟩

section
variable [c.HasPlaces]

instance (r : Region Ω) : (c.here r).IsMonoidal :=
  (c.here r).isMonoidal_of_shift_eq _ (fun t _ => c.shift_here r t)

theorem line_here (r : Region Ω) (t : ℝ) :
    (c.here r).line t = c.line (t • r.budget) := by
  rw [BarePlace.line, c.shift_here, Form.twist_unit]

theorem ideal_join_here {r q : Region Ω} (h : ∀ w, w ∈ r → w ∉ q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (c.here r).ideal s A.unit.obj ⊔ (c.here q).ideal t A.unit.obj = ⊤ := by
  rw [← BarePlace.line_join_iff _ _ hs ht, line_here, line_here]
  apply c.join_line_zero
  ext w
  rw [Budget.sup_apply, Budget.smul_apply, Budget.smul_apply, Budget.zero_apply]
  by_cases hw : w ∈ r
  · rw [Region.budget_mem hw, Region.budget_notMem (h w hw), mul_one, mul_zero,
      sup_eq_right.mpr (neg_nonpos.mpr hs)]
  · rw [Region.budget_notMem hw, mul_zero, sup_eq_left.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (show 0 ≤ q.budget w from q.nonneg w))]

end

/-! ## Joint surjectivity for twists -/

variable {d e : Budget Ω}

theorem ofTw_obj (hd : d ≤ 0) (B : A.Bundle) (a : (c.line d).bundle ⟶ᵦ A.unit)
    (ha : a.fiber = A.G.unit.id) :
    (c.ofTw hd B).obj = B.obj.unitLeft.hom ∘ₒ a.obj ⊗ₕ B.obj.id := by
  have E : c.ofTw hd B ∘ᵦ ((c.line d).twIso B).hom =
      B.unitLeft.hom ∘ᵦ a ⊗ₕᵦ B.id := by
    apply Bundle.Hom.ext_fiber
    change B.fiber.id ∘ₒ B.fiber.unitLeft.hom =
      B.fiber.unitLeft.hom ∘ₒ a.fiber ⊗ₕ B.fiber.id
    rw [ha]
    exact (unitLeft_nat B.fiber.id).symm
  exact congrArg Bundle.Hom.obj E

theorem joint_ofTw (hd : d ≤ 0) (he : e ≤ 0) (h : d ⊔ e = 0) (B : A.Bundle) :
    (c.ofTw hd B).obj.range ⊔ (c.ofTw he B).obj.range = ⊤ := by
  obtain ⟨a, b, ha, hb, H⟩ := c.line_join h
  rw [c.ofTw_obj hd B a ha, c.ofTw_obj he B b hb, Hom.range_comp, Hom.range_comp,
    ← Hom.map_sup, Hom.range_tens, Hom.range_tens, Hom.range_id, ← Cut.sup_tens,
    H, Cut.top_tens_top, Hom.map_top, Iso.range_hom]

theorem range_ofTw (hd : d ≤ 0) (B : A.Bundle) :
    (c.ofTw hd B).obj.range = B.observe ((c.line d).twist B.form) := by
  have h := (c.ofTw hd B).observe_eq_range (.refl B.fiber) rfl
  erw [Form.transport_refl, form_tw] at h
  exact h.symm

/-! ## Twisting away -/

open Function

variable [c.HasPlaces] {r : Region Ω} {B D : A.Bundle}

omit [A.Tensor] in
private theorem red_bijective (v : A.BarePlace) (t : ℝ) (f : B ⟶ᵦ D)
    (h : f.obj.range ⊔ v.ideal t D.obj = ⊤) (hr : B.rank = D.rank) :
    Bijective ((v.red t).map f.obj) := by
  have hs : Surjective ((v.red t).map f.obj) := by
    have e := congrArg (v.proj t D.obj).map h
    have m : (v.proj t D.obj).map (v.proj t D.obj).ker = ⊥ :=
      bot_unique (((v.proj t D.obj).gc _ _).mpr le_rfl)
    rw [← v.ker_proj, Hom.map_sup, m, sup_bot_eq, Hom.map_top,
      Hom.range_eq_top.mpr (v.proj_surjective t D.obj),
      ← Hom.range_comp, ← v.red_map_comp_proj, Hom.range_comp,
      Hom.range_eq_top.mpr (v.proj_surjective t B.obj), Hom.map_top] at e
    exact Hom.range_eq_top.mp e
  refine ⟨A.injective_of_degree hs (by rw [v.vol_red, v.vol_red]) ?_, hs⟩
  change A.degree (v.R t B) ≤ A.degree (v.R t D)
  rw [v.degree_R, v.degree_R, hr]

theorem bijective_red_of_away (hd : d ≤ 0) (hr : ∀ w ∈ r, d w = 0)
    (f : B ⟶ᵦ D) (e : B.fiber ≅ₒ D.fiber)
    (he : f.fiber = e.hom) (hf : B.form.transport e = (c.line d).twist D.form)
    (t : ℝ) :
    Bijective (((c.here r).red t).map f.obj) := by
  apply red_bijective _ _ _ _ e.vol_eq
  have hn : -max t 0 ≤ 0 := neg_nonpos.mpr (le_max_right ..)
  have hn' : (-max t 0) • r.budget ≤ 0 :=
    smul_nonpos_of_nonpos_of_nonneg hn r.nonneg
  rw [← f.observe_eq_range e he, hf, ← c.range_ofTw hd,
    ← (c.here r).observe_shift_neg_max, shift_here, ← c.range_ofTw hn']
  apply c.joint_ofTw
  ext w
  rw [Budget.sup_apply, Budget.smul_apply, Budget.zero_apply]
  by_cases hw : w ∈ r
  · rw [hr w hw, Region.budget_mem hw, mul_one, sup_eq_left.mpr hn]
  · rw [Region.budget_notMem hw, mul_zero, sup_eq_right.mpr (show d w ≤ 0 from hd w)]

theorem bijective_red_ofTw (hd : d ≤ 0) (hr : ∀ w ∈ r, d w = 0)
    (t : ℝ) (B : A.Bundle) :
    Bijective (((c.here r).red t).map (c.ofTw hd B).obj) :=
  c.bijective_red_of_away hd hr (c.ofTw hd B) (.refl B.fiber) rfl
    (by erw [Form.transport_refl, form_tw]) t

theorem bijective_red_toTw (hd : 0 ≤ d) (hr : ∀ w ∈ r, d w = 0)
    (t : ℝ) (B : A.Bundle) :
    Bijective (((c.here r).red t).map (c.toTw hd B).obj) :=
  c.bijective_red_of_away (neg_nonpos.mpr hd)
    (fun w hw => by rw [Budget.neg_apply, hr w hw, neg_zero])
    (c.toTw hd B) (.refl B.fiber) rfl (by erw [Form.transport_refl, form_tw, twist_neg_twist]) t

theorem bijective_red_twUp (h : d ≤ e) (hr : ∀ w ∈ r, d w = e w)
    (t : ℝ) (B : A.Bundle) :
    Bijective (((c.here r).red t).map (c.twUp h B).obj) :=
  c.bijective_red_of_away (sub_nonpos.mpr h)
    (fun w hw => by rw [Budget.sub_apply, hr w hw, sub_self])
    (c.twUp h B) (.refl B.fiber) rfl (by erw [Form.transport_refl, form_tw, form_tw,
      ← Form.twist_assoc, ← c.line_add, sub_add_cancel]) t

end Coord
end OAI.NumberTheory.BSD.AC
