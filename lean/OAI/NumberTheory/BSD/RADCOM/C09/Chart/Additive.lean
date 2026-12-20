module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Graph
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Shear
import Mathlib.Tactic.LinearCombination

/-!
# Additive calculus

Setting: a lawful chart (`hc : c.Law`).

* Rational and integral arrows are additive categories (up to not
  having zero objects if the shell doesn't contain them), inheriting
  biproducts from the ambient category.
* Rational is closed under inversion.
* Isometries have inverse, include structural arrows.
* Poles are subadditive.
* Integrality is equivalent to matching cuts by the shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet Sheet.Ob Sheet.Arr

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B C D : S.F}
    {f g : G.Arr}

theorem Rational.inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.Rational B A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, by wt, ?_⟩
  rw [← hf.on.map_plusSwap_graph hi]
  exact (hc.match_swap hf.ok_src hf.ok_tgt).map hc hf.reg

theorem Rational.pole_inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.pole B A f.inv = c.pole A B f + c.d B - c.d A := by
  rw [pole, ← hf.on.map_plusSwap_graph hi,
    (hc.match_swap hf.ok_src hf.ok_tgt).eq hf.reg, c.deg_graph]
  abel

namespace Isom
variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem inv : c.Isom B A f.inv := by
  have rat := hf.toRational
  have hi : c.Integral B A f.inv :=
    ⟨rat.inv hc hf.iso, by rw [rat.pole_inv hc hf.iso,
      hf.pole_eq, zero_add, hf.d_eq hc, sub_self]⟩
  exact hi.isom hc hf.iso.inv (hf.d_eq hc).ge

theorem comp (hg : c.Isom C A g) : c.Isom C B (f ⊚ g) :=
  (hf.toIntegral.comp hc hg.toIntegral).isom hc
    (hf.iso.comp hg.iso (hg.on.tgt.trans hf.on.src.symm))
    ((hf.d_eq hc).trans (hg.d_eq hc)).le

end Isom

theorem Integral.isom_of_inv (hf : c.Integral A B f) (hc : c.Law)
    (hi : f.Iso) (hi' : c.Integral B A f.inv) :
    c.Isom A B f :=
  hf.isom hc hi (hi'.d_le hc hi.inv)

namespace Law
variable (hc : c.Law)
include hc

theorem integral_zero (a : S.Ok A) (b : S.Ok B) :
    c.Integral A B ((S.η A).zero (S.η B)) := by
  have e : ((S.η A).zero (S.η B)).graph =
      (S.η A).box (S.η B) (S.η A).full ⊥ := by
    rwₒ [graph, src_zero, pair_zero_right, comp_id, tgt_id, im_inl]
  refine ⟨⟨a, b, by wt, e.symm ▸ hc.box (hc.full a) (hc.bot b)⟩, ?_⟩
  rw [pole, e, hc.deg_box (hc.full a) (hc.bot b), hc.deg_bot b, add_zero, d, sub_self]

theorem tight_zero (a : S.Ok A) (b : S.Ok B) :
    c.Tight A B ((S.η A).zero (S.η B)) :=
  ⟨hc.integral_zero a b, by rw [ker_zero, im_zero, hc.deg_bot b, add_zero]; rfl⟩

theorem integral_inl (a : S.Ok A) (b : S.Ok B) :
    c.Integral A (S.plus A B) ((S.η A).inl (S.η B)) := by
  simpa [pair_zero_right] using (hc.integral_id a).pair hc (hc.integral_zero a b)

theorem integral_inr (a : S.Ok A) (b : S.Ok B) :
    c.Integral B (S.plus A B) ((S.η A).inr (S.η B)) := by
  simpa [pair_zero_left] using (hc.integral_zero b a).pair hc (hc.integral_id b)

theorem integral_fst (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) A ((S.η A).fst (S.η B)) := by
  simpa [copair_zero_right] using (hc.integral_id a).copair hc (hc.integral_zero b a)

theorem integral_snd (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) B ((S.η A).snd (S.η B)) := by
  simpa [copair_zero_left] using (hc.integral_zero a b).copair hc (hc.integral_id b)

end Law

namespace Integral

/-- A split mono with integral retraction is tight. -/
theorem tight_section (hf : c.Integral A B f) (hc : c.Law)
    (hg : c.Integral B A g) (e : g ⊚ f = (S.η A).id) :
    c.Tight A B f := by
  apply hf.tight_mono hc (mono_of_left_inv (g := g) (by rw [e, hf.on.src]))
  have h := hg.deg_map hc (hf.im hc)
  rw [← im_comp, e, im_id, ← map_comap, ← ker_comp, e, ker_id, Arr.map_bot,
    hc.deg_bot hg.ok_src, zero_add] at h
  · exact h
  · exact hf.on.tgt.trans hg.on.src.symm

/-- A split epi with integral section is tight. -/
theorem tight_retraction (hg : c.Integral B A g) (hc : c.Law)
    (hf : c.Integral A B f) (e : g ⊚ f = (S.η A).id) :
    c.Tight B A g := by
  have := hf.on
  have := hg.on
  apply hg.tight_epi hc (epi_of_right_inv (g := f) (by rw [e, hg.on.tgt]))
  have m : f.Mono := mono_of_left_inv (g := g) (by rw [e, hf.on.src])
  have d := (hf.tight_section hc hg e).deg_im_mono hc m
  have join := comap_map g f.im
  rwₒ [← im_comp, e, im_id, comap_full, inf_eq_left.mpr (by wt),
    hg.on.src] at join
  have h := hc.supermod (hf.im hc) (hg.ker hc)
  rwₒ [← map_comap, ← ker_comp, e, ker_id, Arr.map_bot, hc.deg_bot hg.ok_src,
    zero_add, sup_comm, ← join, d, add_comm] at h
  exact h

end Integral

namespace Law
variable (hc : c.Law)
include hc

theorem tight_inl (a : S.Ok A) (b : S.Ok B) :
    c.Tight A (S.plus A B) ((S.η A).inl (S.η B)) :=
  (hc.integral_inl a b).tight_section hc (hc.integral_fst a b) (fst_inl ..)

theorem tight_inr (a : S.Ok A) (b : S.Ok B) :
    c.Tight B (S.plus A B) ((S.η A).inr (S.η B)) :=
  (hc.integral_inr a b).tight_section hc (hc.integral_snd a b) (snd_inr ..)

theorem tight_fst (a : S.Ok A) (b : S.Ok B) :
    c.Tight (S.plus A B) A ((S.η A).fst (S.η B)) :=
  (hc.integral_fst a b).tight_retraction hc (hc.integral_inl a b) (fst_inl ..)

theorem tight_snd (a : S.Ok A) (b : S.Ok B) :
    c.Tight (S.plus A B) B ((S.η A).snd (S.η B)) :=
  (hc.integral_snd a b).tight_retraction hc (hc.integral_inr a b) (snd_inr ..)

theorem isom_plusSwap (a : S.Ok A) (b : S.Ok B) :
    c.Isom (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B)) :=
  ((hc.integral_snd a b).pair hc (hc.integral_fst a b)).isom hc (iso_plusSwap ..)
    ((hc.match_swap a b).d_eq hc).le

theorem isom_plusAssoc (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.Isom (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C)) := by
  have h := hc.integral_fst (S.ok_plus a b) z
  have k := hc.integral_snd (S.ok_plus a b) z
  rw [S.eta_plus] at h k
  exact (((hc.integral_fst a b).comp hc h).pair hc
    (((hc.integral_snd a b).comp hc h).pair hc k)).isom hc (iso_plusAssoc ..)
      ((hc.match_assoc a b z).d_eq hc).le

end Law

namespace Rational

/-- Postcomposing with an integral map does not increase pole. -/
theorem pole_post (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral B C g) :
    c.pole A C (g ⊚ f) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, add_zero] using hg.pole_comp hc hf

/-- Precomposing with an integral map does not increase pole. -/
theorem pole_pre (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral C A g) :
    c.pole C B (f ⊚ g) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, zero_add] using hf.pole_comp hc hg.toRational

private theorem plus_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) (f ⊞ g) ∧
    c.pole (S.plus A C) (S.plus B D) (f ⊞ g) ≤ c.pole A B f + c.pole C D g := by
  rw [plus_eq_pair, hf.on.src, hg.on.src]
  have i := hc.integral_fst hf.ok_src hg.ok_src
  have j := hc.integral_snd hf.ok_src hg.ok_src
  obtain ⟨h, le⟩ := pair_aux hc (hf.comp hc i.toRational) (hg.comp hc j.toRational)
  exact ⟨h, le.trans (add_le_add (hf.pole_pre hc i) (hg.pole_pre hc j))⟩

theorem plus (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) (f ⊞ g) :=
  (hf.plus_aux hc hg).1

theorem pole_plus_le (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.pole (S.plus A C) (S.plus B D) (f ⊞ g) ≤ c.pole A B f + c.pole C D g :=
  (hf.plus_aux hc hg).2

private theorem add_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) ∧ c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g := by
  have i := hc.integral_id hf.ok_tgt
  have j := i.copair hc i
  have e : (S.η B).id.copair (S.η B).id ⊚ f.pair g = f + g := by
    have := hf.on
    have := hg.on
    rwₒ [copair_pair, id_comp, id_comp]
  rw [← e]
  obtain ⟨h, le⟩ := pair_aux hc hf hg
  exact ⟨j.toRational.comp hc h, (h.pole_post hc j).trans le⟩

theorem add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) :=
  (hf.add_aux hc hg).1

theorem pole_add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g :=
  (hf.add_aux hc hg).2

end Rational

namespace Integral

theorem plus (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral C D g) :
    c.Integral (S.plus A C) (S.plus B D) (f ⊞ g) := by
  obtain ⟨h, le⟩ := hf.toRational.plus_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem add (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A B g) :
    c.Integral A B (f + g) := by
  obtain ⟨h, le⟩ := hf.toRational.add_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem shear (hf : c.Integral A B f) (hc : c.Law) :
    c.Isom (S.plus A B) (S.plus A B) f.shear := by
  suffices h : c.Integral (S.plus A B) (S.plus A B) f.shear from
    h.isom hc f.iso_shear le_rfl
  rw [Arr.shear, hf.on.src, hf.on.tgt]
  exact (hc.integral_fst hf.ok_src hf.ok_tgt).pair hc (hf.copair hc (hc.integral_id hf.ok_tgt))

end Integral

theorem Law.integral_of_shear (hc : c.Law) (a : S.Ok A) (b : S.Ok B)
    (on : f :ₒ S.η A ⟶ S.η B)
    (h : c.Match (S.plus A B) (S.plus A B) f.shear) :
    c.Integral A B f := by
  have src := hc.box (hc.full a) (hc.bot b)
  have δ := h.eq src
  have tgt := h.map hc src
  rw [on.map_shear] at δ tgt
  exact ⟨⟨a,b,on,tgt⟩, by
    rw [pole, δ, hc.deg_box (hc.full a) (hc.bot b),
      hc.deg_bot b, add_zero, d, sub_self]⟩

theorem Integral.neg (hf : c.Integral A B f) (hc : c.Law) : c.Integral A B (-f) := by
  apply hc.integral_of_shear hf.ok_src hf.ok_tgt
  · have := hf.on
    wt
  · rw [← inv_shear]
    exact ((hf.shear hc).inv hc).toMatch hc

theorem Integral.sub (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A B g) :
    c.Integral A B (f - g) :=
  hf.add hc (hg.neg hc)

namespace Rational

private theorem neg_aux (hf : c.Rational A B f) (hc : c.Law) :
    c.Rational A B (-f) ∧ c.pole A B (-f) ≤ c.pole A B f := by
  have i := (hc.integral_id hf.ok_tgt).neg hc
  have e : (-(S.η B).id) ⊚ f = -f := by
    rw [Arr.neg_comp, id_comp hf.on.tgt]
  rw [← e]
  exact ⟨i.toRational.comp hc hf, hf.pole_post hc i⟩

theorem neg (hf : c.Rational A B f) (hc : c.Law) : c.Rational A B (-f) :=
  (hf.neg_aux hc).1

theorem pole_neg (hf : c.Rational A B f) (hc : c.Law) :
    c.pole A B (-f) = c.pole A B f := by
  have h := ((hf.neg hc).neg_aux hc).2
  have e : - -f = f := Arr.ext rfl rfl fun x => neg_neg _
  rw [e] at h
  exact (hf.neg_aux hc).2.antisymm h

theorem sub (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f - g) :=
  hf.add hc (hg.neg hc)

theorem pole_sub (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.pole A B (f - g) ≤ c.pole A B f + c.pole A B g :=
  (hf.pole_add hc (hg.neg hc)).trans_eq (congrArg _ (hg.pole_neg hc))

end Rational

theorem Tight.plus (hf : c.Tight A B f) (hc : c.Law) (hg : c.Tight C D g) :
    c.Tight (S.plus A C) (S.plus B D) (f ⊞ g) := by
  refine ⟨hf.toIntegral.plus hc hg.toIntegral, ?_⟩
  rw [ker_plus, im_plus, hf.on.src, hf.on.tgt, hg.on.src, hg.on.tgt,
    hc.deg_box (hf.ker hc) (hg.ker hc), hc.deg_box (hf.im hc) (hg.im hc),
    hc.d_plus hf.ok_src hg.ok_src,
    add_add_add_comm, hf.deg_ker_im, hg.deg_ker_im]

theorem Isom.plus (hf : c.Isom A B f) (hc : c.Law) (hg : c.Isom C D g) :
    c.Isom (S.plus A C) (S.plus B D) (f ⊞ g) :=
  ⟨hf.toTight.plus hc hg.toTight, hf.iso.plus hg.iso⟩

end OAI.NumberTheory.BSD.RADCOM.Chart
