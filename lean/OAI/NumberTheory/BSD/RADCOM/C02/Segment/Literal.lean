module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active
import OAI.NumberTheory.HeckeWeil.AR.Rayed

/-!
# Permanence of literal rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA

variable (H : Hall) {i j k : Slots}

/-- A stack of scalar rays is diagonal. -/
lemma diag_pack (k i : Slots) (u : k.prod i → ℝ) :
    H.diag (k.prod i) u = H.pack k i (fun a => H.diag i (fun b => u (a, b))) :=
  ((Face.pack _ _ (fun _ => H.faces _)).perm _).ext
    (Face.pack _ _ (fun _ => (Face.pack _ _ (fun _ => H.faces _)).perm _))
    (fun _ _ => Prod.forall)

lemma diag_const (i : Slots) (c : ℝ) : H.diag i (fun _ => c) = anchor c := by
  change H.perm _ (H.pack _ _ _) = _
  rw [pack_anchor, (H.permRow _).anchor_eq]

lemma diag_perm (u : i → ℝ) (e : i ≃ j) :
    H.perm e (H.diag i u) = H.diag j (fun a => u (e.symm a)) := by
  apply (((Face.pack _ _ (fun _ => H.faces _)).perm _).perm _).ext
    ((Face.pack _ _ (fun _ => H.faces _)).perm _)
  intro n v
  let S (a : i) := H.shape (i := .of Unit) (anchor (u a)) n
  change (∀ a, (fun _ => v (e a)) ∈ S a) ↔ (∀ b, (fun _ => v b) ∈ S (e.symm b))
  exact ⟨fun h b => by simpa using h (e.symm b), fun h a => by simpa using h (e a)⟩
lemma diag_shift (i : Slots) (u : i → ℝ) (s : ℝ) :
    shift (H.diag i u) s = H.diag i (fun a => u a + s) := by
  simp [diag, ← H.perm_shift, ← H.stack_shift, anchor, shift_shift]

abbrev rename (e : i ≃ j) (g : i.GLQ) : j.GLQ :=
  ((relabel ℚ e.symm).trans g).trans (relabel ℚ e)

lemma perm_mix (e : i ≃ j) (g : i.GLQ) (x : H.Pt i) :
    H.perm e (H.mix g x) = H.mix (rename e g) (H.perm e x) := by
  apply (((H.faces x).mix_map g).perm_map e).eq (((H.faces x).perm_map e).mix_map _)
  intro n
  simp only [rename, LinearEquiv.coe_trans, expand_comp, expand_relabel]
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show relabel _ e.symm (relabel _ e v) = v from funext fun a => by simp]

variable {H}

lemma RowMap.ray {f : H.Pt i → H.Pt j} (hf : RowMap f)
    {x} (hx : IsRay x) : IsRay (fun t => f (x t)) := by
  intro s t hs ht
  rw [hf.dist_eq, hf.dist_eq]
  exact hx hs ht

namespace Literal
variable {x : ℝ → H.Pt i}

lemma perm (hx : H.Literal i x) (e : i ≃ j) :
    H.Literal j (fun t => H.perm e (x t)) := by
  obtain ⟨ray, u, g, C, h⟩ := hx
  refine ⟨(H.permRow e).ray ray, fun a => u (e.symm a), rename e g, C, fun t ht => ?_⟩
  have p := h t ht
  change dist _ (H.mix _ _) ≤ _ at p
  rwa [← (H.permRow e).dist_eq, perm_mix, diag_perm] at p

lemma cross (hx : H.Literal i x) (k : Slots) :
    H.Literal (i.prod k) (fun t => H.cross k (x t)) := by
  obtain ⟨ray, u, g, C, h⟩ := hx
  refine ⟨(H.crossRow k).ray ray, fun p => u p.1, extendGL i k g, C, fun t ht => ?_⟩
  have p := h t ht
  change dist _ (H.mix _ _) ≤ _ at p
  rw [← (H.crossRow k).dist_eq, ← act_cross] at p
  have eq : H.cross k (H.diag i (fun a => t * u a)) =
      H.diag (i.prod k) (fun a => t * u a.1) := by
    simpa only [diag_pack] using!
      H.diag_perm (i := k.prod i) (j := i.prod k) (fun a => t * u a.2)
        (Equiv.prodComm ..)
  rwa [eq] at p

lemma rep (hx : H.Literal i x) (k : Slots) :
    H.Literal (k.prod i) (fun t => H.rep k (x t)) := by
  have f := (hx.cross k).perm (j := k.prod i) (Equiv.prodComm ..).symm
  convert f using 1
  funext t
  exact (H.perm_symm (j := i.prod k) (Equiv.prodComm ..) (H.rep k (x t))).symm

lemma mix (hx : H.Literal i x) (g : i.GLQ) :
    H.Literal i (fun t => H.mix g (x t)) := by
  obtain ⟨ray, u, h, C, f⟩ := hx
  refine ⟨(H.mixRow g).ray ray, u, h.trans g, C, fun t ht => ?_⟩
  change dist _ (H.mix _ _) ≤ _
  rw [mix_trans, (H.mixRow g).dist_eq]
  exact f t ht

lemma of_bounded (hx : H.Literal i x) {y : ℝ → H.Pt i} (hy : IsRay y)
    (D : ℝ) (h : ∀ t, 0 ≤ t → dist (y t) (x t) ≤ D) : H.Literal i y :=
  let ⟨_, u, g, C, f⟩ := hx
  ⟨hy, u, g, D+C, fun t ht => (dist_triangle ..).trans (add_le_add (h t ht) (f t ht))⟩

lemma scalar_shift (hx : H.Literal i x) (c : ℝ) :
    H.Literal i (fun t => shift (x t) (t*c)) := by
  obtain ⟨ray, u, g, C, h⟩ := hx
  refine ⟨isRay_of_radial (fun t _ s hs hst => ?_), fun a => u a + c, g, C, fun t ht => ?_⟩
  · rw [chord_shift, ray.chord_fraction hs hst, zero_mul, mul_zero, zero_add, ← mul_assoc,
      fraction_mul hs hst]
  · simp_rw [mul_add, ← diag_shift, H.mix_shift, dist_shift]
    exact h t ht

end Literal

lemma literal_stack (k i : Slots) (x : k → H.Pt i) (u : k → ℝ) :
    H.Literal _ (fun t => H.pack k i (fun a => shift (x a) (t*u a))) := by
  let M := dist (H.pack k i x) (H.pack k i (fun _ => 0))
  refine ⟨?_, fun p => u p.1, LinearEquiv.refl .., M, fun t _ => ?_⟩
  · intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow, sq_abs, pack, H.dist_stack, H.dist_stack,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [dist_shift_self, mul_pow, sq_abs]
    ring
  · change dist (H.pack _ _ _) (H.mix _ _) ≤ dist _ _
    rw [mix_refl, diag_pack]
    apply le_of_sq_le_sq _ dist_nonneg
    simp [diag_const, anchor, pack, H.dist_stack, dist_shift]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
