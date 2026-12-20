module

import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C04.Slot.Sums
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

public import OAI.NumberTheory.BSD.C04.Slot.Coker
public import OAI.NumberTheory.BSD.C04.Slot.Nodes

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

section
variable {B D : A.Bundle}
section
variable (f : B ⟶ᵦ D) (v : A.BarePlace)

/-- Local loss on a cut. -/
def loc (U : B.Cut) (t : ℝ) :=
  A.dlen (v.sp t B U ⊓ (f.red v t).ker)

theorem gain_defect (hf : Bijective f.fiber) {U : B.Cut} (hu : B.Good U) (t : ℝ) :
    f.gain U - loc f v U t =
      A.dlen (f.obj.range.proj.map (D.sat (f.fiber.map U) ⊓ v.ideal t D.obj)) := by
  have hd := hu.map f
  have e : f.obj.range ⊓ D.sat (f.fiber.map U) = f.obj.map (B.sat U) := by
    rw [← Hom.map_comap, ← f.sat_comap hd, Hom.comap_map_of_injective hf.injective]
  have a := v.dlen_sp t hd
  rw [Hom.len_map_of_injective hf.injective, v.sp_eq, A.dlen_map, v.ker_proj] at a
  have m : (v.proj t D.obj).map (f.obj.map (B.sat U)) =
      (f.red v t).map (v.sp t B U) := by
    rw [v.sp_eq, ← Hom.comp_map, ← Hom.comp_map]
    rfl
  have b := congrArg A.dlen m
  rw [A.dlen_map, v.ker_proj,
    A.dlen_map_of_injective (f.injective_iff.mp hf.injective),
    A.dlen_map (f.red v t), v.dlen_sp t hu] at b
  rw [A.dlen_proj_map, inf_comm _ f.obj.range, ← inf_assoc, e,
    Bundle.Hom.gain, B.price_def, D.price_def, loc]
  linarith only [a, b]

theorem gain_defect_bounds (hf : Bijective f.fiber) {U : B.Cut} (hu : B.Good U) (t : ℝ) :
    f.gain U - loc f v U t ∈ Set.Icc 0 (A.dlen (v.ideal t (Q f))) := by
  rw [gain_defect f v hf hu]
  constructor
  · rw [← A.dlen_bot (X := Q f)]
    exact A.dlen_mono (vol_Q _ hf) bot_le
  · apply A.dlen_mono (vol_Q _ hf)
    exact (Hom.map_mono _ inf_le_right).trans (v.map_ideal_le _ _)

theorem gain_sub_gain_ge
    (hf : Bijective f.fiber) {lo : ℝ} (hl : f.red v lo = 0)
    {U W : B.Cut} (hu : B.Good U) (hw : B.Good W) (h : U ≤ W) :
    v.n * max lo 0 * (len W - len U) ≤ f.gain W - f.gain U := by
  have e : f.gain U - loc f v U lo ≤ f.gain W - loc f v W lo := by
    rw [gain_defect f v hf hu, gain_defect f v hf hw]
    exact A.dlen_mono (vol_Q _ hf) (Hom.map_mono _
      (inf_le_inf (D.sat_mono (hw.map f) (Hom.map_mono _ h)) le_rfl))
  rw [loc, loc, hl, Hom.ker_zero, inf_top_eq, inf_top_eq,
    v.dlen_sp _ hu, v.dlen_sp _ hw] at e
  rw [mul_sub]
  linarith only [e]

end

variable {f : B ⟶ᵦ D} {v : A.BarePlace}
section
variable (hf : f.Sharp v)
include hf

theorem tendsto_gain
    {U : B.Cut} (hu : B.Good U) :
    Tendsto (fun t => A.dlen (v.sp t B U ⊓ (f.red v t).ker)) atTop (nhds (f.gain U)) := by
  have h0 : Vanishes v (Q f) := (sharp_iff hf.bijective).mp hf
  have h := Tendsto.const_sub (f.gain U) h0
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · exact fun t => sub_le_comm.mp (gain_defect_bounds f v hf.bijective hu t).2
  · exact fun t => sub_nonneg.mp (gain_defect_bounds f v hf.bijective hu t).1

end
section
variable {lo hi : ℝ} (hf : f.Depth v lo hi)
include hf

theorem gain_eq
    {U : B.Cut} (hu : B.Good U) {t : ℝ} (ht : hi ≤ t) :
    f.gain U = A.dlen (v.sp t B U ⊓ (f.red v t).ker) := by
  have h := gain_defect_bounds f v hf.bijective hu t
  have k := (drop_eq_killed _ _ hf.bijective _).mp (drop_eq hf ht)
  rw [k.ideal_eq_bot, A.dlen_bot] at h
  exact sub_eq_zero.mp (h.2.antisymm h.1)

theorem gain_sub_gain_bounds
    {U W : B.Cut} (hu : B.Good U) (hw : B.Good W) (h : U ≤ W) :
    f.gain W - f.gain U ∈ Set.Icc
      (v.n * max lo 0 * (len W - len U))
      (v.n * hi * (len W - len U)) := by
  refine ⟨gain_sub_gain_ge f v hf.bijective hf.lo_zero hu hw h,?_⟩
  have e : v.sp hi B U ≤ v.sp hi B W := by
    rw [v.sp_eq, v.sp_eq]
    exact Hom.map_mono _ (B.sat_mono hw h)
  have g := A.dlen_mono (v.vol_R _ _) (Hom.map_mono (f.red v hi) e)
  rw [A.dlen_map, A.dlen_map, v.dlen_sp _ hu, v.dlen_sp _ hw,
    max_eq_left hf.hi_nonneg] at g
  rw [gain_eq hf hu le_rfl, gain_eq hf hw le_rfl, mul_sub]
  linarith only [g]

theorem gain_bounds
    {U : B.Cut} (hu : B.Good U) :
    f.gain U ∈ Set.Icc (v.n * max lo 0 * len U) (v.n * hi * len U) := by
  have e : f.gain ⊥ = 0 := by simp [Bundle.Hom.gain]
  simpa [e] using gain_sub_gain_bounds hf B.good_bot hu bot_le

end

theorem ker_sq {C : Stage} {X Y X' Y' : C.Obj} {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'}
    {i : X ⟶ₒ X'} {j : Y ⟶ₒ Y'}
    (h : j.comp f = g.comp i) (hj : Injective j) :
    f.ker = i.comap g.ker := by
  rw [← Hom.ker_comp, ← h, Hom.ker_comp, Hom.ker_eq_bot.mpr hj, Hom.comap_bot]

section prod
section
variable (hf : f.Sharp v)
include hf

theorem sharp_prod
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} (hg : g.Sharp v) :
    (f.prodMap g).Sharp v := by
  refine ⟨hf.bijective.prodMap hg.bijective,?_⟩
  rw [Bundle.mass_prod, Bundle.mass_prod, add_sub_add_comm]
  exact (hf.tendsto.add hg.tendsto).congr (fun t => (Bundle.Hom.drop_prodMap f g v t).symm)
end

variable {lo hi : ℝ} (hf : f.Depth v lo hi)
include hf

theorem depth_prod
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} (hg : g.Depth v lo hi) :
    (f.prodMap g).Depth v lo hi := by
  refine ⟨sharp_prod hf.toSharp hg.toSharp,hf.hi_nonneg,?_,?_⟩
  · exact v.red_prodMap_zero _ _ _ hf.lo_zero hg.lo_zero
  · rw [Bundle.Hom.drop_prodMap, hf.drop_hi, hg.drop_hi, Bundle.mass_prod, Bundle.mass_prod,
      add_sub_add_comm]

end prod

end
section pi

variable {ι : Type} {B D : ι → A.Bundle}
  (f : ∀ i, B i ⟶ᵦ D i) (v : A.BarePlace)

variable [Finite ι]

theorem sharp_pi
    (hf : ∀ i, (f i).Sharp v) :
    (Bundle.Hom.piMap f).Sharp v := by
  let := Fintype.ofFinite ι
  constructor
  · rw [Bundle.Hom.piMap_fiber]
    exact ⟨Hom.injective_piMap (fun i => (hf i).bijective.injective),
      Hom.surjective_piMap (fun i => (hf i).bijective.surjective)⟩
  · rw [Bundle.mass_pi, Bundle.mass_pi, ← Finset.sum_sub_distrib]
    exact (tendsto_finsetSum _ fun i _ => (hf i).tendsto).congr (fun t => (Bundle.Hom.drop_piMap f v t).symm)

theorem depth_pi
    {lo hi : ℝ} (hhi : 0 ≤ hi) (hf : ∀ i, (f i).Depth v lo hi) :
    (Bundle.Hom.piMap f).Depth v lo hi := by
  refine ⟨sharp_pi f v (fun i => (hf i).toSharp),hhi,?_,?_⟩
  · exact v.red_piMap_zero _ _ (fun i => (hf i).lo_zero)
  · let := Fintype.ofFinite ι
    rw [Bundle.Hom.drop_piMap, Bundle.mass_pi, Bundle.mass_pi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (hf i).drop_hi

end pi

section

variable {B D : A.Bundle} {f : B ⟶ᵦ D} {v : A.BarePlace}

theorem lo_iff (lo : ℝ) :
    f.obj.range ≤ v.ideal lo D.obj ↔
      B.form.Integral (v.shift (-max lo 0) D.form) f.fiber := by
  rw [← v.form_tw, Bundle.form_integral]
  have h := neg_nonpos.mpr (le_max_right lo 0)
  exact ((v.enterHom h D).integral_iff_range_le (v.enter_injective h D.free) f (by
    rw [v.enterHom_fiber]; rfl)).symm

theorem hi_iff (hf : Bijective f.fiber) {hi : ℝ} (hh : 0 ≤ hi)
    {i : D.fiber ⟶ₒ B.fiber} (he : f.fiber.comp i = D.fiber.id) :
    v.ideal hi D.obj ≤ f.obj.range ↔
      (v.shift (-hi) D.form).Integral B.form i := by
  rw [← v.form_tw, Bundle.form_integral, v.ideal_eq hh]
  exact (f.integral_iff_range_le (f.injective_iff.mp hf.injective)
    (v.enterHom (neg_nonpos.mpr hh) D) (by rw [v.enterHom_fiber]; exact he)).symm

variable {lo hi : ℝ} (hf : f.Depth v lo hi)
include hf

theorem loI : B.form.Integral (v.shift (-max lo 0) D.form) f.fiber :=
  (lo_iff lo).mp ((red_zero_iff _ _ _).mp hf.lo_zero)

theorem hiI {i : D.fiber ⟶ₒ B.fiber} (he : f.fiber.comp i = D.fiber.id) :
    (v.shift (-hi) D.form).Integral B.form i :=
  (hi_iff hf.bijective hf.hi_nonneg he).mp
    ((drop_eq_iff _ _ hf.bijective _).mp hf.drop_hi)

theorem integral_lo :
    ∃ g : B ⟶ᵦ v.tw (-max lo 0) D, g.fiber = f.fiber := by
  have h := loI hf
  rw [← v.form_tw, Bundle.form_integral] at h
  exact ⟨h.lift,rfl⟩

theorem integral_hi :
    ∃ g : v.tw (-hi) D ⟶ᵦ B, Bijective g.fiber ∧ f.fiber.comp g.fiber = D.fiber.id := by
  let e : B.fiber ≅ₒ D.fiber := ⟨f.fiber,hf.bijective⟩
  have he : f.fiber.comp e.symm.hom = D.fiber.id := Hom.ext e.apply_symm_apply
  have h := hiI hf he
  rw [← v.form_tw, Bundle.form_integral] at h
  exact ⟨h.lift,e.symm.bijective,he⟩

theorem comp
    {E : A.Bundle} {g : E ⟶ᵦ B} {l u : ℝ} (hg : g.Depth v l u) :
    (f ∘ᵦ g).Depth v (lo + l) (hi + u) := by
  have h : Bijective (f ∘ᵦ g).fiber := hf.bijective.comp hg.bijective
  have hh := add_nonneg hf.hi_nonneg hg.hi_nonneg
  rw [depth_iff _ _ h]
  refine ⟨hh,?_,?_⟩
  · obtain ⟨i,_,hi'⟩ := integral_hi hf
    obtain ⟨j,_,hj⟩ := integral_hi hg
    have he : (f ∘ᵦ g).fiber.comp (j.fiber.comp i.fiber) = D.fiber.id := by
      rw [Bundle.Hom.comp_fiber, Hom.assoc, ← Hom.assoc g.fiber, hj]
      exact hi'
    rw [hi_iff h hh he, neg_add_rev, v.shift_add]
    exact (hiI hg hj).comp (v.shift_integral _ (hiI hf hi'))
  · rw [lo_iff]
    have h' := (v.shift_integral (-max l 0) (loI hf)).comp (loI hg)
    rw [← v.shift_add] at h'
    have e : -max l 0 + -max lo 0 ≤ -max (lo+l) 0 := by grind
    exact (Form.le_def.mp (v.monotone_shift D.form e)).comp h'

end

section
variable {B D : A.Bundle} {f : B ⟶ᵦ D} {v : A.BarePlace}

theorem image_factor (hf : Injective f.fiber) :
    ∃ (I : A.Bundle) (i : B ⟶ᵦ I) (j : I ⟶ᵦ D),
      Bijective i.fiber ∧ Injective j.obj ∧ j.IsStrict ∧ j ∘ᵦ i = f := by
  let I := D.sub _ f.good_range
  let j := D.incl _ f.good_range
  let e := f.fiber.subIso hf rfl
  have hj : Injective j.obj := Cut.incl_injective _
  have he : j.fiber.comp e.hom = f.fiber := Hom.ext fun _ => rfl
  have hi : B.Integral I e.hom := by
    rw [j.integral_iff_range_le hj f he]
    unfold j
    rw [ D.incl_obj, Cut.range_incl]
    exact f.range_le_sat
  exact ⟨I,hi.lift,j,e.bijective,hj,D.isStrict_incl _,
    Bundle.Hom.ext_fiber he⟩

variable (hf : f.Sharp v)
include hf

theorem strict_prod {E : A.Bundle} {g : B ⟶ᵦ E} {w : A.BarePlace}
    (hg : g.Sharp w) (hc : v.coprime w) :
    Injective (f.prod g).obj ∧ (f.prod g).IsStrict := by
  have hi : Injective (f.prod g).fiber := fun _ _ h =>
    hf.bijective.injective (congrArg (D.fiber.fst E.fiber) h)
  refine ⟨(f.prod g).injective_iff.mp hi,?_⟩
  obtain ⟨I,i,j,hb,hj,hjs,he⟩ := image_factor hi
  have h₁ := of_factor hf (j := D.fst E ∘ᵦ j) hb (by
    rw [Bundle.Hom.comp_assoc, he]; exact Bundle.Hom.ext (Hom.ext fun _ => rfl))
  have h₂ := of_factor hg (j := D.snd E ∘ᵦ j) hb (by
    rw [Bundle.Hom.comp_assoc, he]; exact Bundle.Hom.ext (Hom.ext fun _ => rfl))
  have h := bijective_of_sharp h₁.1 h₂.1 hc
  rw [← he, i.isStrict_comp_of_surjective h.surjective]
  exact hjs

theorem integral_of_two
    {E K : A.Bundle} {g : B ⟶ᵦ E}
    {w : A.BarePlace} (hg : g.Sharp w) (hc : v.coprime w)
    {a : K.fiber ⟶ₒ B.fiber}
    (ha : K.Integral D (f.fiber.comp a))
    (hb : K.Integral E (g.fiber.comp a)) :
    K.Integral B a := by
  obtain ⟨hi,hs⟩ := strict_prod hf hg hc
  let k := ha.lift.prod hb.lift
  have he : (f.prod g).fiber.comp a = k.fiber := Hom.ext fun _ => rfl
  rw [(f.prod g).integral_iff_range_le hi k he, hs.range_le, ← he, Hom.range_comp]
  exact Hom.map_le_range _ _

end

end SlotProof
end OAI.NumberTheory.BSD
