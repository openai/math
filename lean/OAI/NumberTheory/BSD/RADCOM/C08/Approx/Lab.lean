module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CylinderFacts
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Ring
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Spec
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Arr
import Mathlib.Tactic.Linarith

/-!
# Realizing the local rank rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

/-- Additional hypotheses for the approximate commutation lemma. -/
class Ready (C : Sheet) [C.Tensor] [C.Length] : Prop where
  split : SplitEpi C
  scale : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r
  rational : Nonempty (ℚ →+* (1 : C.Ob).End)

omit [C.Rectangle] in
private lemma spectator_lift [C.Ab] [Ready C] {f g : C.Arr}
    (e : f.tgt = g.tgt) (h : g.im ≤ f.im) :
    ∃ (S : C.Ob), 0 < S.rk ∧
      ∃ m, (m :ₒ g.src * S ⟶ f.src * S) ∧ f * S.id ⊚ m = g * S.id := by
  let i := f.tgt.incl f.im
  have ti : i.tgt = f.tgt := tgt_incl ..
  have mi : i.Mono := mono_incl ..
  have ii : f.im = i.im := (im_incl (by wt)).symm
  have ef := comp_into mi ti.symm ii.le
  have eg := comp_into mi (ti.trans e).symm (h.trans ii.le)
  obtain ⟨S,p,s,ts,hs⟩ := Ready.split (f.into i) (epi_into mi ti.symm ii)
  refine ⟨S,p, s ⊚ (g.into i) * S.id, by wt, ?_⟩
  conv_lhs => lhs; lhs; rw [← ef]
  rwₒ [comp_mul_id, comp_assoc, ← comp_assoc _ s, hs, id_comp, ← comp_mul_id, eg]

omit [C.Tensor] [C.Length] [C.Rectangle] in
private lemma projection {f p s : C.Arr}
    (t : f.tgt = p.src) (h : f.im = p.ker)
    (ts : s :ₒ p.tgt ⟶ p.src) (hs : p ⊚ s = p.tgt.id) :
    ∃ g, (g :ₒ f.tgt ⟶ f.tgt) ∧ g.im ≤ f.im ∧ g ⊚ f = f := by
  refine ⟨f.tgt.id - s ⊚ p, by wt, ?_, ?_⟩
  · rw [h]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_ker.mpr ⟨by wt, by rwₒ [sub_apply, map_sub, apply_id, comp_apply, ← comp_apply, hs,
      id_apply, sub_self]⟩
  · refine Arr.ext (by wt) (by wt) (fun x => ?_)
    have zero := (mem_ker.mp (h.le (f.apply_mem_im x))).2
    rwₒ [comp_apply, sub_apply, comp_apply, zero, map_zero, sub_zero, id_apply]

variable [C.Ab] [C.FlatRects] [C.ProductLength] [Ready C]

omit [C.ProductLength] in
private lemma spectator_proj (f : C.Arr) :
    ∃ (S : C.Ob), 0 < S.rk ∧ ∃ g : C.Arr,
      (g :ₒ (f * S.id).tgt ⟶ (f * S.id).tgt) ∧
      g.im ≤ (f * S.id).im ∧ g ⊚ f * S.id = f * S.id := by
  obtain ⟨S,h,s,ts,hs⟩ := Ready.split (f.tgt.proj f.im) (epi_proj ..)
  refine ⟨S,h, projection (s := s) (p := f.tgt.proj f.im * S.id) (by wt) ?_ (by wt) (by rw [hs]; congr 1; wt)⟩
  rwₒ [im_mul, im_id, ker_mul_id, ker_proj]

private lemma spectator_regular {X : C.Ob} (f : X.End) :
    ∃ S : C.Ob, 0 < S.rk ∧ let a := (Slot.right X S).op f; ∃ b, a*b*a = a := by
  obtain ⟨S,sp,g,t,h,m⟩ := spectator_proj f.arr
  obtain ⟨T,tp,b,u,k⟩ := spectator_lift t.tgt.symm h
  refine ⟨S*T, by rw [rk_mul]; exact mul_pos sp tp, ⟨b,by wt⟩, Hom.ext ?_⟩
  change (f.arr * (S*T).id ⊚ b) ⊚ f.arr * (S*T).id = f.arr * (S*T).id
  rwₒ [Ob.id_mul, ← mul_assoc, k, ← comp_mul_id, m]

private lemma cyl_regular {s : Set ℕ} {x : Cyl C} (h : Cyl.Local s x) (hs : s.Nonempty) :
    ∃ y, Cyl.Local s y ∧ x*y*x = x := by
  obtain ⟨v,l,f,rfl⟩ := h
  obtain ⟨S,p,b,k⟩ := spectator_regular f
  obtain ⟨i,hi⟩ := hs
  obtain ⟨n,fresh⟩ := v.fresh S p i
  let w := Word.single (C := C) ⟨i,n,S,p⟩
  have d : Disjoint v.set w.set := by simpa [w]
  refine ⟨(v.join w d).cyl b, Cyl.local_cyl ?_ _, ?_⟩
  · rw [Word.colors_join]
    exact Set.union_subset l (by simpa [Word.colors,w])
  · rw [← Word.cyl_first d, ← map_mul, ← map_mul]
    exact congrArg _ k

section
omit [C.Tensor] [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [Ready C]

lemma nullity_end {X : C.Ob} (f g : X.End) :
    len (g*f).arr = len f.arr - len (f.arr.im ⊓ g.arr.ker) := by
  rwₒ [← len_im, Hom.arr_mul, im_comp, len_map, gap_eq, len_im]

private lemma ker_end {X : C.Ob} (f g x : X.End) (h : g * (f*x) = 0) :
    len (g*f).arr + len (f*x).arr ≤ len f.arr := by
  have k : (f*x).arr.im ≤ f.arr.im ⊓ g.arr.ker := by
    refine le_inf (im_comp_le_im ..) ?_
    rintro _ ⟨z,_,rfl⟩
    exact mem_ker.mpr ⟨by wt, by
      rw [← comp_apply, ← Hom.arr_mul, h]; rfl⟩
  rw [nullity_end, ← len_im (f*x).arr]
  linarith only [len_mono k]
end

variable [C.Ranked]

instance : Lab (Cyl C) where
  rk := Cyl.density
  rk_nn x := by
    obtain ⟨v,f,rfl⟩ := x.exists₁
    rw [Cyl.density_cyl]
    exact div_nonneg f.arr.len_nonneg v.pos.le
  rk_zero := by
    rw [← map_zero Word.nil.cyl, Cyl.density_cyl]; simp
  rk_one := by
    rw [← map_one Word.nil.cyl, Cyl.density_cyl, Hom.arr_one, len_id,
      div_self Word.nil.pos.ne']
  add_le x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_add, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (len_add_le ..) v.pos.le
  mul_le_l x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_left ..) v.pos.le
  mul_le_r x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_right ..) v.pos.le
  ker_le x y z h := by
    obtain ⟨v,f,g,k,rfl,rfl,rfl⟩ := x.exists₃ y z
    rw [← map_mul, ← map_mul, ← map_zero v.cyl] at h
    rw [← map_mul, ← map_mul, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (ker_end _ _ _ (v.cyl_injective h)) v.pos.le
  On := Cyl.Local
  on_univ := Cyl.local_univ
  on_zero _ := Cyl.local_nil Word.nil.has.zero_mem
  on_one _ := Cyl.local_nil Word.nil.has.one_mem
  on_sub := Cyl.Local.sub
  on_mul := Cyl.Local.mul
  on_mono := Cyl.Local.mono
  shrink := Cyl.Local.shrink
  pinv := by exact cyl_regular
  commute := Cyl.Local.commute
  independent := Cyl.Local.independent
  ren := Cyl.shifting
  rk_ren := Cyl.density_shift
  on_ren := Cyl.Local.move
  ren_eq := Cyl.Local.shift_eq
  ren_refl := Cyl.shift_refl
  ren_trans := Cyl.shift_trans

lemma Word.rk_cyl (v : Word C) (x) :
    Lab.rk (v.cyl x) = len x.arr / v.ob.rk :=
  Cyl.density_cyl ..

lemma Word.ren_cyl (σ : Equiv.Perm ℕ) (v : Word C) (x) :
    ren σ (v.cyl x) = (v.move σ).cyl x :=
  Cyl.shift_cyl ..

lemma Word.on_cyl (v : Word C) {s} (h : v.colors ⊆ s) (x) : Lab.On s (v.cyl x) :=
  Cyl.local_cyl h x

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
