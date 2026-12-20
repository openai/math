module

public import OAI.NumberTheory.BSD.C04.Slot.Film

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof

variable {A : AC} {pr : Set Nat.Primes}

namespace Film

open scoped HeckeWeil.AR.DualLen
variable [A.Tensor] [A.TorsionComplete]
  {f : Film A pr} {I J : Band} {w u s t a b : ℝ}

/-- Scaled width and duration are sufficient for level t using I's denominator. -/
structure Fit (f : Film A pr) (I : Band) (w t : ℝ) : Prop where
  nn : 0 ≤ t
  width : t ≤ w
  duration : f.F I * t ≤ f.D

/-- Eval triangle of a band J. -/
abbrev W (f : Film A pr) (I : Band) (w : ℝ) (J : Band) :=
  tri (f.E w J) (f.Z w) (f.F I)

/-- Radix triangle. -/
abbrev N (f : Film A pr) (I : Band) (w : ℝ) :=
  tri (f.K w) (f.Z w) (f.F I)

namespace Fit

variable (g : f.Fit I w t)
include g

omit [A.TorsionComplete] in
theorem smaller (hs : 0 ≤ s) (h : s ≤ t) : f.Fit I w s :=
  ⟨hs, h.trans g.width, (mul_le_mul_of_nonneg_left h (f.F_pos I).le).trans g.duration⟩

omit [A.TorsionComplete] in
theorem wider (h : w ≤ u) : f.Fit I u t :=
  ⟨g.nn, g.width.trans h, g.duration⟩

omit [A.TorsionComplete] in
theorem duration_sub (ha : 0 ≤ a) : f.F I * (t-a) ≤ f.D :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ ha) (f.F_pos I).le).trans g.duration

theorem e (J : Band) : Triangle (f.E w J) (f.Z w) (f.r J) (f.F I) t :=
  (f.gridE w J).triangle (f.F_pos _).le g.nn g.width g.duration

theorem k : Triangle (f.K w) (f.Z w) (f.X.rho * f.P) (f.F I) t :=
  (f.gridK w).triangle (f.F_pos _).le g.nn g.width g.duration

theorem shift (hj : J = I.shift f.P) : f.W I w J t = f.W I w I t := by
  have hf := (f.F_pos I).le
  apply eq_of_len_eq
  · refine (g.e J).generated fun i hi hi' => le_tri.mpr fun j _ hj' => ?_
    rcases lt_or_ge i j with hij|hji
    · exact f.crossing (mul_nonneg hf (sub_nonneg.mpr hj'))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hij.le _) hf)
        (g.duration_sub hi.le) hi hij (hi'.trans g.width) hj (by apply le_of_eq; ring)
    · exact inf_le_right.trans ((f.Z_mono w
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hji _) hf)).trans le_sup_right)
  · rw [W, W, (g.e J).len_tri, (g.e I).len_tri, hj, r, r, Band.shift_ell]

/-- Motion of an age-capped eval triangle into a radix triangle. -/
theorem motion_cap (h : u ≤ w) (ha : 0 ≤ a) (hat : a ≤ t)
    (hu : s ≤ u)
    (hm : ∀ i j : ℝ, i ≤ a → 0 ≤ j → 0 < t-s+j-i →
      f.F I * (t-s+j-i) ≤ f.F J * (w-u+j-i)) :
    (f.R h).dmap (f.W I w J t ⊓ f.E w J a) ≤ f.N I u s := by
  have hf := (f.F_pos I).le
  apply Hom.dmap_le_iff_le_dcomap.mpr
  refine (g.e J).cap_le ha hat fun i hi ia => Hom.dmap_le_iff_le_dcomap.mp ?_
  apply le_tri.mpr
  intro j hj js
  apply f.motion h (mul_nonneg hf (sub_nonneg.mpr js)) (g.duration_sub hi.le)
    hi (ia.trans (hat.trans g.width)) hj (js.trans hu)
  intro hlt
  have hlt' := lt_of_mul_lt_mul_left hlt hf
  exact le_trans (by apply le_of_eq; ring) (hm i j ia hj (by linarith only [hlt']))

theorem motion (h : u ≤ w) (hf : f.F I ≤ f.F J)
    (hs : w-u = t-s) :
    (f.R h).dmap (f.W I w J t) ≤ f.N I u s := by
  rw [W, ← inf_eq_left.mpr (g.e J).tri_le]
  apply g.motion_cap h g.nn le_rfl (by linarith only [g.width, hs])
  intro i j _ _ hp
  rw [hs]
  exact mul_le_mul_of_nonneg_right hf hp.le

theorem compare (hf : f.F I ≤ f.F J) : f.W I w J t ≤ f.N I w t := by
  have he := g.motion le_rfl hf (s := t) (by ring)
  rwa [f.R_id, Hom.id_dmap] at he

/-- The I-component of the radix triangle. Compare all pieces of a
period starting with I to get equality with the corresponding eval
triangle on this support. -/
theorem recognize : f.W I w I t = f.N I w t ⊓ f.E w I w := by
  obtain ⟨s, hs, hi⟩ := Band.exists_parts_mem le_rfl
    (show I.hi ≤ I.lo + f.P from band_period I f.p)
  have he := f.E_indep (s := fun j : s => j.val)
    (fun i j h => hs.apart i.property j.property
      (fun e => h (Subtype.ext e))) I.lo (fun j => hs.bounds j.property)
    (g.nn.trans g.width) le_rfl
  refine component (x := fun j : s => f.E w j.val w) (i := ⟨I,hi⟩)
    (y := fun j => f.W I w j.val t) (w := f.N I w t)
    he ?_ ?_ (Finset.mem_univ (⟨I, hi⟩ : s))
  · intro j _
    exact le_inf (g.compare (f.F_mono (hs.bounds j.property).1))
      ((g.e j.val).tri_le.trans (f.E_mono _ _ g.width))
  · apply le_of_eq
    rw [N, g.k.len_tri]
    have he' : ∑ j : s, j.val.ell = f.P :=
      (Finset.sum_attach s Band.ell).trans (hs.sum_ell.trans (by ring))
    simp_rw [W, (g.e _).len_tri, r, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, he']

end Fit

omit [A.TorsionComplete] in
theorem double (hj : J = I.shift f.P) : 2 * f.F I ≤ f.F J := by
  have hp : 2 ≤ Real.exp f.P := by
    rw [P, exp_logp]
    exact_mod_cast f.p.val.property.two_le
  rw [hj, F, F, Band.shift_lower, ← mul_assoc f.P, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hp (f.F_pos I).le

namespace Fit

variable (g : f.Fit I u t)
include g

private theorem support (h : u ≤ w) :
    (f.R h).dmap (f.W I w I t) ≤ f.E u I u :=
  ((f.R h).dmap_mono ((g.wider h).e I).tri_le).trans
    ((f.motion_E h I t).trans (f.E_mono u I g.width))

theorem lower (h : u ≤ w) (hs : 0 ≤ s) (he : w-u = t-s) :
    (f.R h).dmap (f.W I w I t) ≤ f.W I u I s := by
  rw [(g.smaller hs (by linarith only [h, he])).recognize]
  exact le_inf ((g.wider h).motion h le_rfl he) (g.support h)

/-- Accelerated lowering for the other band's age-b cap. Lower by the
ordinary amount `w-u`, plus the excess of this amount over b. -/
theorem lower_more (h : u ≤ w) (hj : J = I.shift f.P)
    (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) (hbt : b ≤ t)
    (he : t-s ≤ (w-u) + (w-u-b)) :
    (f.R h).dmap (f.W I w I t ⊓ f.E w J b) ≤ f.W I u I s := by
  have gs := g.smaller hs hst
  rw [gs.recognize]
  refine le_inf ?_ (((f.R h).dmap_mono inf_le_left).trans (g.support h))
  rw [← (g.wider h).shift hj]
  apply (g.wider h).motion_cap h hb hbt gs.width
  intro i j hi hj' hpos
  have m : t-s+j-i ≤ 2 * (w-u+j-i) := by linarith only [hi, hj', he]
  calc
    _ ≤ f.F I * (2 * (w-u+j-i)) := mul_le_mul_of_nonneg_left m (f.F_pos I).le
    _ = 2 * f.F I * (w-u+j-i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (double hj) (by linarith only [m, hpos])

end Fit

variable (f)

/-- Radix kernel lower bound in a packet (without refinement). -/
theorem kernel_lower (h : u ≤ w) (hs : w-u = s)
    (ha : 0 ≤ a) (hu : a+s ≤ u)
    (hD : f.F I * (a+s) ≤ f.D) :
    f.r I * f.F I * s * a ≤ len (f.E w I a ⊓ (f.R h).dker) := by
  have has : a ≤ a+s := by linarith only [h, hs]
  let g : f.Fit I u (a+s) := ⟨ha.trans has, hu, hD⟩
  let W := f.W I w I (a+s)
  let Y := W ⊓ f.E w I a
  have hy : len Y = f.r I * f.F I * ((a+s)*a - a^2/2) :=
    ((g.wider h).e I).len_cap ha has
  have hm : (f.R h).dmap Y ≤ f.W I u I a :=
    ((f.R h).dmap_mono inf_le_left).trans (g.lower h ha (by rw [hs]; ring))
  have hb := (len_mono hm).trans_eq ((g.smaller ha has).e I).len_tri
  calc
    _ ≤ len (Y ⊓ (f.R h).dker) := by
      linarith only [hy, hb, (f.R h).drank Y]
    _ ≤ _ := len_mono (inf_le_inf inf_le_right le_rfl)

theorem overlap_estimate (hj : J = I.shift f.P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 2*(a+b) ≤ w)
    (hD : f.F I * (a+b) ≤ f.D)
    {η : ℝ} (hη : 0 < η) (n : ℕ) (hn : (n+1 : ℝ)*η = a) :
    gap (f.W I w I (a+b)) (f.E w I a ⊔ f.E w J b) ≤
      f.r I * f.F I * a * η + n * (f.r I * (f.avg I - f.F I) * (b+η) * a) := by
  let s := b + η
  have hs : 0 ≤ s := add_nonneg hb hη.le
  have m : s+a-η = a+b := by dsimp only [s]; ring
  have e : s = b + η := rfl
  have h := sub_le_self w hs
  have he : w - (w - s) = s := by ring
  have hu : a+b ≤ w-s := by
    linarith only [hw, m, hn, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hη.le]
  have g : f.Fit I (w-s) (a+b) := ⟨add_nonneg ha hb, hu, hD⟩
  have g' := g.wider h
  refine (g'.e I).overlap (K := (f.R h).dker) (f.r_nn I) (f.F_le_avg _)
    hη hs hn m ?_ ?_ ?_
  · change gap (f.W I w I (a+b)) _ ≤ _
    rw [← g'.shift hj, W, gap_eq, (g'.e J).len_tri,
      (g'.e J).len_cap hb (le_add_of_nonneg_left ha),
      r, r, hj, Band.shift_ell]
    apply le_of_eq; ring
  · intro y hy ya
    exact f.upper h I hy (by linarith only [hu, hb, ya]) he
  · intro x y hx he' hy
    have hxy : x ≤ y := by linarith only [he', hη]
    have gy := g.smaller (add_nonneg hs (hx.trans hxy)) hy
    have gx := gy.smaller (add_nonneg hs hx) (add_le_add le_rfl hxy)
    rw [← (f.R h).len_dmap, Hom.dmap_sup]
    apply le_trans (len_mono (b := f.W I (w-s) I x) _)
    · exact ((gx.smaller hx (le_add_of_nonneg_left hs)).e I).len_tri.le
    · refine sup_le (gx.lower h hx (by rw [he]; ring)) ?_
      exact gy.lower_more h hj hx (hxy.trans (le_add_of_nonneg_left hs))
        hb (by linarith only [hx, he', hη, e])
        (by linarith only [he', e, he])

end Film

end SlotProof
end OAI.NumberTheory.BSD
