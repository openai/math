module

public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.C05.GeoMark.Rename
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C05.GeoMark.PlacementOrder
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Reindex
import OAI.NumberTheory.BSD.C04.Herm.Block

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.GeoMark

open Filter MarkPlace
open RankCircuits.EC (Geo)
open scoped ComplexOrder

-- Performance (Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

variable {ι κ : Type} [Finite ι] [Finite κ]
  {E : Geo} {c : Color} {n : ℕ} {x y : MarkVal}

def ww (c : Color) (n : ℕ) (A : Herm ι ℚ) : Width :=
  (std ι c).put (scale n • A)

def OK (c : Color) (n : ℕ) (A : Herm ι ℚ) : Prop :=
  AGWidth false (ww c n A)

def ordSpace (E : Geo) (c : Color) (n : ℕ) (A : Herm ι ℚ) : Submodule Kalg MarkVal :=
  sections E false (ww c n A)

open Classical in
def vSpace (E : Geo) (c : Color) (n : ℕ) (A : Herm ι ℚ) : Submodule Kalg MarkVal :=
  if A.PD then ordSpace E c n A else ⊥

variable {A A' : Herm ι ℚ} {B : Herm κ ℚ}

section
variable (c) (n) (A A')

theorem ww_zero : ww c n (0 : Herm ι ℚ) = 0 := by simp [ww]
theorem ww_add : ww c n (A + A') = ww c n A + ww c n A' := by
  rw [ww,smul_add,put_add]; rfl
theorem ww_sub : ww c n (A - A') = ww c n A - ww c n A' := by
  rw [ww,smul_sub,put_sub]; rfl
theorem ww_in : (ww c n A).In (std ι c).scope := in_put ..
theorem ww_pad (e : ι ↪ κ) :
    ww c n (A.pad e) = ((std κ c).comp e).put (scale n • A) := by
  rw [ww, ← Herm.pad_smul,put_pad]
theorem ww_pd : (ww c n A).PD (std ι c).scope ↔ A.PD := by
  rw [ww,put_pd,Herm.pd_smul_iff (scale_pos n)]
theorem ok : ∀ᶠ n in atTop, OK c n A :=
  valid_scale (uniform_std ..) A

end

theorem v_pd (h : A.PD) : vSpace E c n A = ordSpace E c n A := ite_eq_left h

theorem v_le : vSpace E c n A ≤ ordSpace E c n A := by
  rw [vSpace]; split <;> simp

theorem pd_of_v (hx : x ∈ vSpace E c n A) (hx' : x ≠ 0) : A.PD := by
  by_contra h
  rw [vSpace,ite_eq_right h,Submodule.mem_bot] at hx
  exact hx' hx

theorem nonneg_ord [MarkRR] (hx : x ∈ ordSpace E c n A) (hx' : x ≠ 0) : 0 ≤ A := by
  have h : 0 ≤ ww c n A := nonneg_of_mem_sections hx hx'
  rw [ww,put_nonneg] at h
  have h' := smul_nonneg (inv_pos.mpr (scale_pos n)).le h
  rwa [inv_smul_smul₀ (scale_pos n).ne'] at h'

theorem v_vol [MarkRR] (h : OK c n A) :
    Module.finrank Kalg (vSpace E c n A) = scale n ^ Nat.card ι * A.delta := by
  by_cases ha : A.PD
  · have e := finrank_sections E (AGWidth.toRawWidth h) ((ww_pd ..).mpr ha)
    rw [v_pd ha, ← Herm.delta_smul (scale_pos n).le, (ha.smul (scale_pos n)).delta]
    change _ = ((std ι c).put (scale n • A)).det _ at e
    rw [det_put] at e
    exact_mod_cast e
  · rw [vSpace,ite_eq_right ha,Herm.delta_of_not ha]; simp

variable [MarkAPI]

theorem ord_in (hx : x ∈ ordSpace E c n A) : x.In (std ι c).scope :=
  in_of_mem_sections hx (ww_in ..)

theorem v_in (hx : x ∈ vSpace E c n A) : x.In (std ι c).scope :=
  ord_in (v_le hx)

theorem v_fin (E : Geo) (c : Color) (n : ℕ) (A : Herm ι ℚ) :
    Module.Finite Kalg (vSpace E c n A) := by
  rw [vSpace]
  by_cases ha : A.PD
  · rw [ite_eq_left ha]; exact finite_sections ..
  · rw [ite_eq_right ha]; infer_instance

theorem ord_mul (hx : x ∈ ordSpace E c n A) (hy : y ∈ ordSpace E c n A') :
    x * y ∈ ordSpace E c n (A+A') := by
  rw [ordSpace,ww_add]
  exact mul_mem_sections hx hy

theorem v_mul [MarkRR] (hx : x ∈ ordSpace E c n A) (hy : y ∈ vSpace E c n A') :
    x * y ∈ vSpace E c n (A'+A) := by
  by_cases h : x*y = 0
  · rw [h]; exact Submodule.zero_mem _
  rw [v_pd ((pd_of_v hy (right_ne_zero_of_mul h)).add_nonneg
    (nonneg_ord hx (left_ne_zero_of_mul h))),add_comm]
  exact ord_mul hx (v_le hy)

theorem ord_one (E : Geo) (c : Color) (n : ℕ) : 1 ∈ ordSpace E c n (0 : Herm ι ℚ) := by
  rw [ordSpace, ww_zero]
  exact one_mem_sections ..

theorem v_one (E : Geo) (c : Color) (n : ℕ) : 1 ∈ vSpace E c n (0 : Herm Empty ℚ) := by
  have hd : (0 : Herm Empty ℚ).PD := by
    rw [show (0 : Herm Empty ℚ) = 1 from Subsingleton.elim ..]
    exact Herm.pd_one
  rw [v_pd hd]
  exact ord_one ..

/-! ### Renaming, pairing -/

theorem rename_ord {p q : MarkPlace ι} (hp : p.Uniform c) (hq : q.Uniform c)
    (hx : x ∈ sections E false (p.put A)) :
    p.placeM q x ∈ sections E false (q.put A) := by
  have h := pullM_mem (hp.subst_finite_placeW hq)
    ((p.real_put A).pullOK (real_placeW p q)) hx
  rw [pullW_placeW] at h
  exact h

theorem shift_mem (e : ι ↪ κ) (hx : x ∈ ordSpace E c n A) :
    shift c e x ∈ ordSpace E c n (A.pad e) := by
  rw [ordSpace,ww_pad]
  exact rename_ord (uniform_std ..) ((uniform_std ..).comp e) hx

theorem shift_surj (e : ι ↪ κ) (hx : x ∈ ordSpace E c n (A.pad e)) :
    ∃ z ∈ ordSpace E c n A, shift c e z = x := by
  rw [ordSpace,ww_pad] at hx
  have hp := uniform_std ι c
  have hq := (uniform_std κ c).comp e
  exact ⟨_,rename_ord hq hp hx,hq.placeM_twice hp (in_of_mem_sections hx (in_put ..))⟩

theorem v_shift (e : ι ≃ κ) (hx : x ∈ vSpace E c n A) :
    shift c e.toEmbedding x ∈ vSpace E c n (A.reindex e) := by
  by_cases h : x = 0
  · rw [h,map_zero]; exact Submodule.zero_mem _
  rw [v_pd (Herm.pd_reindex_iff.mpr (pd_of_v hx h)), ← Herm.pad_equiv]
  exact shift_mem _ (v_le hx)

theorem v_pair (hx : x ∈ vSpace E c n A) (hy : y ∈ vSpace E c n B) :
    pair c ι κ x y ∈ vSpace E c n (A.block B) := by
  by_cases h : x = 0
  · rw [pair,h,map_zero,zero_mul]; exact Submodule.zero_mem _
  by_cases k : y = 0
  · rw [pair,k,map_zero,mul_zero]; exact Submodule.zero_mem _
  rw [v_pd (Herm.pd_block_iff.mpr ⟨pd_of_v hx h,pd_of_v hy k⟩),Herm.block_eq_pad_add_pad]
  exact ord_mul (shift_mem _ (v_le hx)) (shift_mem _ (v_le hy))

theorem kunneth (E : Geo) (c : Color) (ha : A.PD) (hb : B.PD) :
    ∀ᶠ n in atTop, vSpace E c n (A.block B) ≤ Submodule.span Kalg
      (Set.image2 (pair c ι κ) (vSpace E c n A) (vSpace E c n B)) := by
  let l : ι ↪ ι ⊕ κ := .inl
  let r : κ ↪ ι ⊕ κ := .inr
  filter_upwards [ok c (A.pad l),ok c (B.pad r)] with n hu hv
  let p := std (ι ⊕ κ) c
  have hl : (ww c n (A.pad l)).In (p.comp l).scope := by rw [ww_pad]; exact in_put ..
  have hr : (ww c n (B.pad r)).In (p.comp r).scope := by rw [ww_pad]; exact in_put ..
  apply le_trans v_le
  rw [Herm.block_eq_pad_add_pad,ordSpace,ww_add,sections_add_of_disjoint E
      (AGWidth.toRawWidth hu) (AGWidth.toRawWidth hv) hl hr (scope_disjoint p)]
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  obtain ⟨x,hx,rfl⟩ := shift_surj l hx
  obtain ⟨y,hy,rfl⟩ := shift_surj r hy
  apply Submodule.subset_span
  exact ⟨x,show x ∈ vSpace E c n A by rwa [v_pd ha],
    y,show y ∈ vSpace E c n B by rwa [v_pd hb],rfl⟩

/-! ### Cover -/

omit [MarkAPI] in
theorem cover [MarkRR] (E : Geo) (c : Color) {A B D : Herm ι ℚ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : (D-A-B).PD) :
    ∀ᶠ n in atTop, ∀ {u v : MarkVal}, NoBase u v →
      u ∈ ordSpace E c n A → v ∈ ordSpace E c n B →
      ∀ z ∈ vSpace E c n D, ∃ x ∈ vSpace E c n (D-A), ∃ y ∈ vSpace E c n (D-B),
        z = u*x + v*y := by
  have hda : (D-A).PD := sub_add_cancel (D-A) B ▸ hd.add_nonneg hb
  have hdb : (D-B).PD := by
    rw [sub_right_comm] at hd
    simpa using hd.add_nonneg ha
  filter_upwards [ok c A,ok c B,ok c D] with n ha hb hD
  intro u v h hu hv z hz
  have hpd : (ww c n D - ww c n A - ww c n B).PD (std ι c).scope := by
    rwa [← ww_sub, ← ww_sub,ww_pd]
  obtain ⟨x,hx,y,hy,e⟩ := NoBase_surj (AGWidth.toRawWidth ha)
    (AGWidth.toRawWidth hb) (AGWidth.toRawWidth hD)
    h hu hv (ww_in ..) (ww_in ..) hpd (v_le hz)
  rw [v_pd hda,v_pd hdb]
  rw [← ww_sub] at hx hy
  exact ⟨x,hx,y,hy,e⟩

/-! ### Finite-level realization of marker labels -/

def evalMark (E : Geo) (c : Color) (n : ℕ) (ι : Type) [Finite ι] :
    (geoMarkAlg E c).Val →ₐ[Kalg] MarkVal :=
  (dilate c ι (level n)).comp (geoRaw E c).toAlgHom

omit [MarkAPI] in
theorem evalMark_eq (a : (geoMarkAlg E c).Lbl ι) :
    evalMark E c n ι a.val = dilate c ι (level n) ((std ι c).read a) := by
  rw [read_std]
  rfl

theorem evalMark_mem [GeoMarkAlg] (a : (geoMarkAlg E c).Lbl ι) :
    ∀ᶠ n in atTop, evalMark E c n ι a.val ∈ ordSpace E c n a.wt := by
  have hp := uniform_std ι c
  obtain ⟨d,hd⟩ := eventually_pullM_lev (hp.read_mem a) (in_put ..)
  filter_upwards [level_dvd d] with n hn
  have h := hd (level n) hn
  rw [hp.pullW_lev] at h
  rw [evalMark_eq]
  exact h

omit [MarkAPI] in
theorem evalMark_pad (a : (geoMarkAlg E c).Lbl ι) (e : ι ↪ κ) :
    evalMark E c n κ (a.pad e).val = shift c e (evalMark E c n ι a.val) := by
  have hp := uniform_std ι c
  have hq := uniform_std κ c
  rw [evalMark_eq,evalMark_eq,shift_dilate,hq.read_pad,shift,
    hp.placeM_read a (hq.comp e)]

theorem evalMark_cover [GeoMarkAlg] [MarkRR]
    {a b : (geoMarkAlg E c).Lbl ι} (h : a.Pencil b) (hd : (A - a.wt - b.wt).PD) :
    ∀ᶠ n in atTop, ∀ z ∈ vSpace E c n A,
      ∃ x ∈ vSpace E c n (A - a.wt), ∃ y ∈ vSpace E c n (A - b.wt),
        z = evalMark E c n ι a.val*x + evalMark E c n ι b.val*y := by
  filter_upwards [cover E c h.2.nonneg h.symm.2.nonneg hd, evalMark_mem a, evalMark_mem b]
    with n hcov ha hb
  exact hcov (NoBase.of_isCoprime (h.1.2.map (evalMark E c n ι).toRingHom)) ha hb

end OAI.NumberTheory.BSD.C05.GeoMark
