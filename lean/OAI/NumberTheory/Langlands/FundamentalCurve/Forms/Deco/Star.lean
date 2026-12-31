module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DSym
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.ReductionExtension
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.DecMor
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! # Saturation of coefficients -/

@[expose] public section

noncomputable section

/-!
## Bounds on representatives

Paper 3, col:bound and col:profile. Instead of sums of pairs from a subring
we allow arbitrary terms over it: by `Trop.exists_abs_le_sum_pair` this is
equivalent in these inequalities.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Filter
open scoped Topology

variable {k : Type} [Field k] {R S A A' : CommAlgCat.{0} k}

/-- `col:profile` estimate relative to a subalgebra and a fixed extra allowance D. -/
def Estimate (d : Deco R) (ρ : A ⟶ d.Mer) (x : d.DSeq) (D : Trop k d.Mer) : Prop :=
  ∃ H : Trop k d.Mer, 0 ≤ H ∧ ∃ ε : ℕ → ℚ, 0 ≤ ε ∧
    Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0) ∧
    ∀ i, ∃ a, |x i| ≤ Trop.map ρ.hom a + ε i • H + D

variable {d : Deco R} {ρ : A ⟶ d.Mer} {x y : d.DSeq} {D E : Trop k d.Mer}

namespace Estimate

lemma zero : d.Estimate ρ 0 0 :=
  ⟨0,le_rfl,0,le_rfl,by simp,
    fun _ => ⟨0,by simp⟩⟩

lemma mono (hx : d.Estimate ρ x D) (h : |y| ≤ |x|) : d.Estimate ρ y D :=
  let ⟨_,hH,_,he,ht,hx⟩ := hx
  ⟨_,hH,_,he,ht,fun i => let ⟨_,hx⟩ := hx i; ⟨_, (h i).trans hx⟩⟩

lemma le (hx : d.Estimate ρ x D) (h : D ≤ E) : d.Estimate ρ x E :=
  let ⟨_,hH,_,he,ht,hx⟩ := hx
  ⟨_,hH,_,he,ht,fun i => let ⟨_,hx⟩ := hx i; ⟨_, hx.trans (by gcongr)⟩⟩

lemma add (hx : d.Estimate ρ x D) (hy : d.Estimate ρ y E) :
    d.Estimate ρ (x+y) (D+E) := by
  obtain ⟨H,hH,ε,he,hε,hx⟩ := hx
  obtain ⟨K,hK,δ,hd,hδ,hy⟩ := hy
  refine ⟨_, add_nonneg hH hK, _, add_nonneg he hd, ?_, fun i => ?_⟩
  · simpa only [Pi.add_apply, Rat.cast_add, add_zero] using hε.add hδ
  · obtain ⟨a,hx⟩ := hx i
    obtain ⟨b,hy⟩ := hy i
    refine ⟨a+b, (abs_add_le ..).trans ((add_le_add hx hy).trans ?_)⟩
    rw [map_add, add_add_add_comm, add_add_add_comm (Trop.map _ a)]
    rw [smul_add, Pi.add_apply]
    gcongr
    · exact le_add_of_nonneg_right (hd i)
    · exact le_add_of_nonneg_left (he i)

lemma scale_zero (hx : d.Estimate ρ x 0) {q : ℕ → ℚ} {c : ℝ}
    (hq : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 c)) :
    d.Estimate ρ (fun i => q i • x i) 0 := by
  obtain ⟨_,hH,ε,he,hε,hx⟩ := hx
  refine ⟨_,hH,fun i => |q i| * ε i, fun i => mul_nonneg (abs_nonneg _) (he i), ?_,
    fun i => ?_⟩
  · simpa only [Rat.cast_mul, Rat.cast_abs, mul_zero] using hq.abs.mul hε
  · obtain ⟨a,hx⟩ := hx i
    refine ⟨|q i| • a, (DPays.abs_smul_le ..).trans
      ((smul_le_smul_of_nonneg_left hx (abs_nonneg _)).trans ?_)⟩
    rw [add_zero, smul_add, map_smul, add_zero, smul_smul]

lemma widen (hx : d.Estimate ρ x D)
    {ρ' : A' ⟶ d.Mer} (f : A ⟶ A') (e : f ≫ ρ' = ρ) : d.Estimate ρ' x D := by
  subst ρ
  obtain ⟨_,hH,_,he,hε,hx⟩ := hx
  refine ⟨_,hH,_,he,hε,fun i => ?_⟩
  obtain ⟨a,hx⟩ := hx i
  exact ⟨Trop.map f.hom a, by rw [← Trop.map_comp]; exact hx⟩

lemma map (hx : d.Estimate ρ x D) {d' : Deco S} {f} (hf : d.Hom d' f)
    {ρ' : A' ⟶ d'.Mer} (g : A ⟶ A') (e : g ≫ ρ' = ρ ≫ hf.merMap) :
    d'.Estimate ρ' (hf.dSeq x) (Trop.map hf.merMap.hom D) := by
  apply widen _ g e
  obtain ⟨H,hH,_,he,hε,hx⟩ := hx
  have hh := Trop.map_mono hf.merMap.hom hH
  rw [map_zero] at hh
  refine ⟨_,hh,_,he,hε,fun i => ?_⟩
  obtain ⟨a,hx⟩ := hx i
  have := Trop.map_mono hf.merMap.hom hx
  rw [Trop.map_abs, map_add, map_add, map_smul, ← Trop.map_comp] at this
  exact ⟨a,this⟩

end Estimate

/-- Images admitting a representative bounded by coefficients from ρ. -/
def bounded (d : Deco R) (ρ : A ⟶ d.Mer) : Submodule ℝ d.DSym where
  carrier := {z | ∃ x, d.DOk x ∧ d.Estimate ρ x 0 ∧ d.dsym x = z}
  zero_mem' := ⟨0,.zero,.zero,d.dsym_zero⟩
  add_mem' := by
    rintro _ _ ⟨_,hx,hx',rfl⟩ ⟨_,hy,hy',rfl⟩
    exact ⟨_,hx.add hy,by simpa only [add_zero] using hx'.add hy',dsym_add hx hy⟩
  smul_mem' := by
    rintro c _ ⟨x,⟨e,hx⟩,hx',rfl⟩
    obtain ⟨q,hq⟩ := _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.exists_fast c e
    exact ⟨_,hx.ok.scale q,hx'.scale_zero hq.lim,dsym_fast hx hq⟩

lemma bounded_le {ρ' : A' ⟶ d.Mer} (f : A ⟶ A') (e : f ≫ ρ' = ρ) :
    d.bounded ρ ≤ d.bounded ρ' :=
  fun _ ⟨_,hx,hx',hh⟩ => ⟨_,hx,hx'.widen f e,hh⟩

lemma bounded_map {z} (hz : z ∈ d.bounded ρ) {d' : Deco S} {f} (hf : d.Hom d' f)
    {ρ' : A' ⟶ d'.Mer} (g : A ⟶ A') (e : g ≫ ρ' = ρ ≫ hf.merMap) :
    hf.dmap z ∈ d'.bounded ρ' := by
  obtain ⟨_,hx,hx',rfl⟩ := hz
  exact ⟨_,hx.map hf,by simpa only [map_zero] using hx'.map hf g e,(hf.dmap_dsym hx).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-! ## Solid bounds -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Filter
open scoped Topology

variable {k : Type} [Field k] {R S A A' : CommAlgCat.{0} k}

variable {d : Deco R} {ρ : A ⟶ d.Mer} {x x' y : d.DSeq}

lemma Hom.dSeq_dom {d' : Deco S} {f} (hf : d.Hom d' f) (hy : |y| ≤ |x|) :
    |hf.dSeq y| ≤ |hf.dSeq x| := by
  intro i
  change |Trop.map hf.merMap.hom (y i)| ≤ |Trop.map hf.merMap.hom (x i)|
  rw [← Trop.map_abs, ← Trop.map_abs]
  exact Trop.map_mono _ (hy i)

open Sites in
lemma dsym_mono_zero (hx : d.DOk x) (he : d.dsym x = 0) (hy : |y| ≤ |x|) :
    d.dsym y = 0 := by
  refine Locally.eqm (isSheaf_d k) ((dsym_zero_locally hx he).mono ?_)
  intro Y f hf
  rw [map_zero]
  exact ((arrow_hom f).dmap_dsym (hx.mono hy)).trans
    (hf.mono ((arrow_hom f).dSeq_dom hy)).dsym

lemma dsym_clip (hx : d.DOk x) (hx' : d.DOk x') (he : d.dsym x = d.dsym x')
    (hy : |y| ≤ |x|) :
    ∃ z, d.DOk z ∧ d.dsym y = d.dsym z ∧ |z| ≤ |x'| := by
  obtain ⟨z, hz, hh⟩ := exists_clip x' y
  refine ⟨z, hx'.mono hz, ?_, hz⟩
  rw [← sub_eq_zero, ← dsym_sub (hx.mono hy) (hx'.mono hz)]
  refine dsym_mono_zero (hx.sub hx') (by rw [dsym_sub hx hx', he, sub_self]) (hh.trans ?_)
  exact sup_le ((sub_le_sub_right hy _).trans
    ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))) (abs_nonneg _)

lemma bounded_solid (hx : d.DOk x) (hb : d.dsym x ∈ d.bounded ρ)
    (hy : |y| ≤ |x|) : d.dsym y ∈ d.bounded ρ := by
  obtain ⟨_,hx',hb,he⟩ := hb
  obtain ⟨z,hz,hy,h⟩ := dsym_clip hx hx' he.symm hy
  exact ⟨z,hz,hb.mono h,hy.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-! ## Saturation in the D symbols -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] {D : Display k} (U : Family D)

/-- Tropical coefficients on the display. -/
abbrev values := decPull (dSheaf k) U

/-- Solidity: suffices to test absolute domination of representatives when membership
is local (cf. `Deco.clip_iff`). -/
def Solid (S : VSub U.values) : Prop :=
  ∀ ⦃X x y⦄, (U.dec X).DOk x → (U.dec X).dsym x ∈ S.on X →
    |y| ≤ |x| → (U.dec X).dsym y ∈ S.on X

lemma Solid.close {U : Family D} {S : VSub U.values} (h : U.Solid S) : U.Solid S.close := by
  intro X x y hx hb hy
  refine (S.mem_close.mp hb).mono fun Y f hf => ?_
  have hz : (U.dec Y).dsym ((U.hom f).dSeq x) ∈ S.on Y :=
    (U.hom f).dmap_dsym hx ▸ (show (U.hom f).dmap _ ∈ _ from hf)
  change (U.hom f).dmap _ ∈ _
  rw [(U.hom f).dmap_dsym (hx.mono hy)]
  exact h (hx.map _) hz ((U.hom f).dSeq_dom hy)

/-- Before localization: bounds by ordinary coefficients. -/
def allVal : VSub U.values where
  on X := (U.dec X).bounded (U.dec X).mer
  res _ _ f _ h := bounded_map h (U.hom f) _ (U.hom f).mer_merMap.symm

/-- Before localization: bounds by power-bounded coefficients. -/
def pbVal : VSub U.values where
  on X := (U.dec X).bounded ((U.dec X).inc ≫ (U.dec X).mer)
  res _ _ f _ h := bounded_map h (U.hom f) (U.hom f).pbMap (by rw [
    ← Category.assoc, Hom.pbMap_inc, Category.assoc, Category.assoc, Hom.mer_merMap])

/-- All-coefficient ideal. -/
def plus : VSub U.values := U.allVal.close

/-- Bounded coefficient ideal. -/
def circle : VSub U.values := U.pbVal.close

lemma plus_local : U.plus.IsLocal := U.allVal.close_local

lemma circle_local : U.circle.IsLocal := U.pbVal.close_local

lemma plus_solid : U.Solid U.plus :=
  Solid.close (S := U.allVal) (fun _ _ _ => bounded_solid)

lemma circle_solid : U.Solid U.circle :=
  Solid.close (S := U.pbVal) (fun _ _ _ => bounded_solid)

lemma circle_le : U.circle ≤ U.plus :=
  fun _ _ hx => (U.pbVal.mem_close.mp hx).mono fun Y _ h =>
    bounded_le (U.dec Y).inc rfl h

/-- Saturated coefficient ideal. -/
structure Saturated (S : VSub U.values) : Prop where
  local_mem : S.IsLocal
  solid : U.Solid S
  circle : U.circle ≤ S
  plus : S ≤ U.plus
  vanish : S.NoGlobal U.plus

lemma saturated_plus : U.Saturated U.plus :=
  ⟨U.plus_local,U.plus_solid,U.circle_le,le_rfl,fun _ => id⟩

/-- The saturation (Paper 3 §18). -/
def star : VSub U.values where
  on X :=
    { carrier := {x | ∀ S, U.Saturated S → x ∈ S.on X}
      zero_mem' := fun S _ => (S.on _).zero_mem
      add_mem' := fun hx hy S h => (S.on _).add_mem (hx S h) (hy S h)
      smul_mem' := fun c _ hx S h => (S.on _).smul_mem c (hx S h) }
  res _ _ f _ hx S h := S.res f (hx S h)

lemma Saturated.least {U : Family D} {S : VSub U.values} (h : U.Saturated S) :
    U.star ≤ S := fun _ _ hx => hx S h

lemma saturated_star : U.Saturated U.star where
  local_mem _ _ hx S h := h.local_mem _ _ (hx.mono fun _ _ hy => hy S h)
  solid _ _ _ hx hb hy S h := h.solid hx (hb S h) hy
  circle _ _ hx _ h := h.circle _ hx
  plus := U.saturated_plus.least
  vanish r hr _ _ hx _ h := h.vanish (r.mono h.least) hr hx

lemma circle_star : U.circle ≤ U.star := U.saturated_star.circle

lemma star_plus : U.star ≤ U.plus := U.saturated_star.plus

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

/-! ## Functoriality of the saturation -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] {D : Display k} (U : Family D)

variable {U} {D' : Display k} {V : Family D'} {F : DisplayMap D' D}
variable (m : U.Mapping V F)

namespace Mapping

/-- Morphism on symbols. -/
abbrev values : VMor F U.values V.values := decMor _ m

variable [IsSite D] [IsSite D'] {X : D'.Test} {x : VAt U.values (F.obj X)}

lemma plus (hx : x ∈ U.plus.on (F.obj X)) : m.values.app X x ∈ V.plus.on X :=
  (Locally.comap F (U.allVal.mem_close.mp hx)).mono fun Y f hy => by
    rw [m.values.natural]
    exact bounded_map hy (m Y) _ (m Y).mer_merMap.symm

lemma circle (hx : x ∈ U.circle.on (F.obj X)) : m.values.app X x ∈ V.circle.on X :=
  (Locally.comap F (U.pbVal.mem_close.mp hx)).mono fun Y f hy => by
    rw [m.values.natural]
    exact bounded_map hy (m Y) (m Y).pbMap (by rw [
      ← Category.assoc, Hom.pbMap_inc, Category.assoc, Category.assoc, Hom.mer_merMap])

section
omit [IsSite D] [IsSite D']

/-- Inverse image of the target saturation restricted to plus. -/
def kernel : VSub U.values where
  on Y :=
    { carrier := {y | y ∈ U.plus.on Y ∧ ∀ ⦃X⦄ (f : F.obj X ⟶ Y),
        m.values.app X (resm U.values f y) ∈ V.star.on X}
      zero_mem' := ⟨(U.plus.on _).zero_mem, fun X f => by
        rw [map_zero,map_zero]; exact (V.star.on _).zero_mem⟩
      add_mem' := fun h h' => ⟨(U.plus.on _).add_mem h.1 h'.1, fun _ f => by
        rw [map_add,map_add]; exact (V.star.on _).add_mem (h.2 f) (h'.2 f)⟩
      smul_mem' := fun c _ h => ⟨(U.plus.on _).smul_mem c h.1, fun _ f => by
        rw [map_smul,map_smul]; exact (V.star.on _).smul_mem c (h.2 f)⟩ }
  res _ _ f _ h := ⟨U.plus.res f h.1, fun _ _ => by rw [← resm_comp_apply]; exact h.2 _⟩

lemma map_kernel (hx : x ∈ m.kernel.on (F.obj X)) : m.values.app X x ∈ V.star.on X := by
  simpa only [resm_id, LinearMap.id_apply] using hx.2 (𝟙 _)

lemma app_resm {Y} (f : F.obj X ⟶ Y) (y) :
    m.values.app X (resm U.values f y) = ((U.hom f).comp (m X)).dmap y :=
  ((U.hom f).dmap_comp (m X) y).symm

end

lemma saturated_kernel : U.Saturated m.kernel where
  local_mem Y y h := by
    refine ⟨U.plus_local _ _ (h.mono fun _ _ hx => hx.1), fun X f => ?_⟩
    refine V.saturated_star.local_mem _ _ (((h.pull f).comap F).mono fun _ _ hx => ?_)
    rw [m.values.natural, ← resm_comp_apply]
    exact m.map_kernel hx
  solid Y y z hy h hz := by
    refine ⟨U.plus_solid hy h.1 hz, fun X f => ?_⟩
    have h₁ := h.2 f
    let q := (U.hom f).comp (m X)
    rw [app_resm,q.dmap_dsym hy] at h₁
    rw [app_resm,q.dmap_dsym (hy.mono hz)]
    exact V.saturated_star.solid (hy.map q) h₁ (q.dSeq_dom hz)
  plus _ _ hy := hy.1
  circle _ _ hy := ⟨U.circle_le _ hy, fun _ f =>
    V.circle_star _ (m.circle (U.circle.res f hy))⟩
  vanish r hr _ _ hy := by
    refine ⟨hr hy, fun X f => ?_⟩
    let r' := r.map m.values V.star fun _ _ => m.map_kernel
    refine V.saturated_star.vanish r' ?_ ⟨_,r.res f hy,rfl⟩
    rintro _ _ ⟨_,hx,rfl⟩
    exact m.plus (hr hx)

lemma star (hx : x ∈ U.star.on (F.obj X)) : m.values.app X x ∈ V.star.on X :=
  m.map_kernel (m.saturated_kernel.least _ hx)

end Mapping

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
