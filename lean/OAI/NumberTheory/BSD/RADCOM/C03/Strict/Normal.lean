module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Aligned

/-!
# Normalized links preserve operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

open Strict
attribute [local wt] Strict.roof_tgt
-- Disambiguate Coh.roof
local notation "ρ" => Strict.roof

theorem Normal.mul_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal (l.src * m.src) (l * m) := by
  apply normal (by wt) (h.aligned.mul k.aligned)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt * m.tgt) := by
    rw [← Map.Link.tgt_mul,← P.link_bundle,Map.Link.src_mul]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [roof_mul nb]
  refine ⟨n * n',by wt,a.mul a',?_⟩
  rwₒ [Map.Link.arr_mul,e,e', Map.Link.tgt_mul,roof_mul nb']

theorem Normal.plus_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal (l.src ⊞ m.src) (l ⊞ m) := by
  apply normal (by wt) (h.aligned.plus k.aligned)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [roof_plus]
  refine ⟨n ⊞ n',by wt,a.plus a',?_⟩
  rwₒ [Map.Link.arr_plus,e,e', Map.Link.tgt_plus,roof_plus]


theorem Normal.tag_src (h : P.Normal l.src l) (r : ℝ) :
    P.Normal (l.src.tag r) (l.tag r) := by
  apply normal (by wt) (h.aligned.tag r)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (ρ l.tgt).src := by simpa using congrArg Arr.src e
  have u := (roof_tag l.src r).1
  have v := (roof_tag l.tgt r).1
  refine ⟨n.tag r,by wt,a.tag r,?_⟩
  rw [Map.Link.tgt_tag]
  have g := congrArg (n.arr (l.tag r)) (roof_tag l.src r).2
  rwₒ [Map.Link.arr_comp _ (n.tag r),Map.Link.arr_enter_of,
    Map.Link.arr_comp _ l,e,Map.Link.arr_enter,
    ← (roof_tag l.tgt r).2,t] at g
  exact (epi_enter ..).cancel (by wt) (by wt) g

theorem Normal.quot_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.quot U) (l.quot U) := by
  apply normal (by wt) (h.aligned.quot u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.quot (l.cut U)) := by
    rwₒ [← Map.Link.tgt_quot,← P.link_bundle,Map.Link.src_quot]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  rw [roof_quot u nb]
  refine ⟨n,by wt,a,?_⟩
  rwₒ [Map.Link.arr_comp _ l,e,Map.Link.arr_proj,Map.Link.tgt_quot,roof_quot _ nb']


theorem Normal.sub_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.sub U) (l.sub U) := by
  apply normal (by wt) (h.aligned.sub u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.sub (l.cut U)) := by
    rwₒ [← Map.Link.tgt_sub,← P.link_bundle,Map.Link.src_sub]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (ρ l.tgt).src := by simpa using congrArg Arr.src e
  have z := congrArg Arr.src (roof_sub u nb)
  rw [src_comp,src_comp,src_incl] at z
  refine ⟨n.sub ((ρ l.src).comap U),by wt,a.sub (by wt),?_⟩
  rwₒ [Map.Link.tgt_sub]
  have g := congrArg ((n.sub ((ρ l.src).comap U)).arr l) (roof_sub u nb)
  rwₒ [Map.Link.arr_comp _ (l.sub U),Map.Link.arr_incl,
    Map.Link.arr_comp _ n,Map.Link.arr_incl_of,Map.Link.cut_comap _ l,e,t,
    ← roof_sub _ nb'] at g
  exact (mono_incl ..).cancel (by wt) (by wt) g


variable (P) (A B : W.C.Ob)

theorem normal_src : P.Normal (P.link A).src (P.link A) := by
  rw [src_link]
  exact P.normal_link A

theorem link_zero : P.link 0 = 0 :=
  P.eq_link_bundle (by wt) P.aligned_zero W.bundle_zero

theorem link_one : P.link 1 = 1 :=
  P.eq_link_bundle (by wt) P.aligned_one W.bundle_one

theorem link_mul : P.link (A * B) = P.link A * P.link B := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).mul_src (P.normal_src B)

theorem link_plus : P.link (A ⊞ B) = P.link A ⊞ P.link B := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).plus_src (P.normal_src B)

theorem link_tag (r) : P.link (A.tag r) = (P.link A).tag r := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).tag_src r

theorem link_sub {U} (u : U ≤ A.full) : P.link (A.sub U) = (P.link A).sub U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).sub_src (U := U) (by wt)

theorem link_quot {U} (u : U ≤ A.full) : P.link (A.quot U) = (P.link A).quot U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).quot_src (U := U) (by wt)

end Adjustment
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
