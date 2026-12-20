module
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Dictionary
public import OAI.NumberTheory.BSD.AG.Stage.Geo
public import OAI.NumberTheory.BSD.AG.Coh.GammaKunneth
public import OAI.NumberTheory.BSD.AG.Nary.Kunneth
import OAI.NumberTheory.BSD.AG.Stage.IsPi
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Marks.Algebra
import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.BSD.AG.Widths.Level

/-!
# Geometric properties of marker sections

Künneth for external products of marker sections. We pass both the
equivalence and the computation rule on pure tensors through the
encoding isomorphism, using that (for disjointly supported widths)
the combined stage is a product, and multiplication corresponds
to multiplication of sections after pulling along projections.

We also show the descent assertion for sections on the tower, and
complete the proof of `MarkAPI`.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.MarkConstruction

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

open RankCircuits.EC (Geo)
open scoped TensorProduct
local notation "k" => Kalg
local notation "ii" => Kalg.I

/-- Transfer a Künneth statement through equivalences. -/
private theorem transfer {K ι : Type} [Field K]
    {A : ι → Type*} {B : ι → Type*} {X : Type*} {Y : Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    [AddCommMonoid X] [AddCommMonoid Y]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    [Module K X] [Module K Y]
    {P : (∀ i, A i) → X → Prop} {Q : (∀ i, B i) → Y → Prop}
    (h : ∃ e : (⨂[K] i, A i) ≃ₗ[K] X, ∀ s, P s (e (PiTensorProduct.tprod K s)))
    (e : ∀ i, A i ≃ₗ[K] B i) (d : X ≃ₗ[K] Y)
    (hh : ∀ t x, P (fun i => (e i).symm (t i)) x → Q t (d x)) :
    ∃ e : (⨂[K] i, B i) ≃ₗ[K] Y, ∀ t, Q t (e (PiTensorProduct.tprod K t)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(PiTensorProduct.congr fun i => (e i).symm).trans (a.trans d), fun t => ?_⟩
  rw [LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, LinearEquiv.trans_apply]
  exact hh _ _ (ha _)

variable {E : Geo} {t : Bool} {I J D : Scope}
variable {U V W : Width}
variable [EncodeAPI]

private def via {L : Line (stage E k t I)} (h : HasWidth L U) :
    L.Γ ≃ₗ[k] sections E t U :=
  (encodeEquiv L).trans (LinearEquiv.ofEq _ _ h.realized_eq)

private theorem via_apply {L : Line (stage E k t I)} (h : HasWidth L U) (s : L.Γ) :
    (via h s).val = encode L s.val := by simp [via]

private theorem via_resize {L : Line (stage E k t I)} (h : HasWidth L U)
    (hi : I ⊆ D) (f : sections E t U) :
    encode (L.pull (stage.resize E k t D I))
      ((stage.resize E k t D I).val ((via h).symm f).val) = f.val := by
  rw [h.encode_resize (h.scope.mono hi) ((via h).symm f).property, ← via_apply h,
    LinearEquiv.apply_symm_apply]

section Kunneth

variable [stage.GradeAPI] [stage.GeoAPI]

local notation "proj" => stage.resize E k t D

private theorem via_kunneth₂ [GammaKunneth]
    (hd : FParts₂ I J D)
    {L : Line (stage E k t I)} {M : Line (stage E k t J)}
    (hl : HasWidth L U) (hm : HasWidth M V) :
    ∃ e : (sections E t U ⊗[k] sections E t V) ≃ₗ[k] sections E t (U + V),
      ∀ f g, (e (f ⊗ₜ[k] g)).val = f.val * g.val := by
  have hi := hd.left
  have hj := hd.right
  have prod := hd.isProd E k t
  have := stage.qcs E k t I
  have := stage.qcs E k t J
  obtain ⟨e,he⟩ := GammaKunneth.line k prod.left prod.right prod.cart L M
  have hw := (hl.resize (hl.scope.mono hi)).add (hm.resize (hm.scope.mono hj))
  refine ⟨(TensorProduct.congr (via hl).symm (via hm).symm).trans (e.trans (via hw)),
    fun f g => ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.trans_apply, via_apply, he, encode_mul,
    via_resize hl hi, via_resize hm hj]

private theorem via_kunneth [FiniteKunneth] {ι : Type} [Fintype ι]
    {J : ι → Scope} {W : ι → Width} {L : ∀ i, Line (stage E k t (J i))}
    (hd : FParts J D) (hl : ∀ i, HasWidth (L i) (W i)) :
    ∃ e : (⨂[k] i, sections E t (W i)) ≃ₗ[k] sections E t (∑ i, W i),
      ∀ f, (e (PiTensorProduct.tprod k f)).val = ∏ i, (f i).val := by
  have hj := hd.sub
  have : ∀ i, QCS (stage E k t (J i)) := fun _ => stage.qcs ..
  have hw : HasWidth (∑ i, (L i).pull (proj (J i))) (∑ i, W i) :=
    .sum fun i _ => (hl i).resize ((hl i).scope.mono (hj i))
  refine transfer
    (P := fun s x => x.val = ∏ i, (proj (J i)).val (s i).val)
    (Q := fun f y => y.val = ∏ i, (f i).val)
    ((hd.isPi E k t).lineKunneth L) (fun i => via (hl i)) (via hw)
    (fun f s hs => ?_)
  rw [via_apply, hs, encode_prod]
  exact Finset.prod_congr rfl fun i _ => via_resize (hl i) (hj i) (f i)

omit [EncodeAPI] [stage.GradeAPI] [stage.GeoAPI] in
private theorem mul_of_kunneth {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {P Q R : Submodule K A}
    (h : ∃ e : P ⊗[K] Q ≃ₗ[K] R, ∀ f g, (e (f ⊗ₜ[K] g)).val = f.val * g.val) :
    R = P * Q := by
  obtain ⟨e,he⟩ := h
  refine le_antisymm ?_ (Submodule.mul_le.mpr ?_)
  · have hs (t : P ⊗[K] Q) : (e t).val ∈ P * Q := by
      induction t using TensorProduct.inductionWithZero with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | tmul f g => rw [he]; exact Submodule.mul_mem_mul f.property g.property
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    intro x hx
    simpa using hs (e.symm ⟨x,hx⟩)
  · intro f hf g hg
    exact (he ⟨f,hf⟩ ⟨g,hg⟩) ▸ (e _).property

end Kunneth

/-! ## Descent from the tower

An encoded section on a tower has a width. By clearing denominators,
we can write the width as a pullback from some finite level d.
Thus the same is true of the line (up to rigidified isomorphism).

The section descends to some finite level d*e. This appears in the
marker algebra as pullback along the level (d*e) matrix to convert a
tower section to an ordinary one.
-/

section Descent

variable [stage.GradeAPI]

variable {f : MarkVal}

omit [EncodeAPI] in
private theorem lift_width (E : Geo) (hw : RawWidth true W) (hj : W.In J) :
    ∃ (d : ℕ+) (L : Line (stage E k false J)),
      HasWidth L (pullW (lev J d) W) ∧ HasWidth (L.pull (stage.proj E k J d)) W := by
  obtain ⟨d,hd⟩ := hw.eventually_lev.exists
  have hl := HasWidth.line E (hd J) (hj.in_pullW_lev ..)
  have ha : AGSubst true false (lev J (d:ℚ)⁻¹) :=
    AGSubst.lev.mode le_rfl (by decide)
  have up := hl.pull ha FMat.In.lev.2 .lev
  rw [stage.sub_lev_inv, pullW_pullW, lev_mul_inv _ (by positivity), hj.pullW_proj] at up
  exact ⟨d, _, hl, up⟩

variable [stage.GeoAPI]

private theorem descend_once (hf : f ∈ marks E W) (hj : W.In J) :
    ∃ d : ℕ+, pullM (lev J d) f ∈ sections E false (pullW (lev J d) W) := by
  by_cases hz : f = 0
  · exact ⟨1, by simp [hz]⟩
  obtain ⟨d,L,hl,up⟩ := lift_width E (raw_of_mem_sections hf hz) hj
  obtain ⟨s,hs,rfl⟩ := mem_realized.mp (up.mem_realized hf)
  obtain ⟨e,t,ht,rfl⟩ := stage.descend_section hs
  have he : HasWidth (L.pull (stage.step E k J e)) (pullW (lev J (d*e)) W) := by
    rw [← stage.sub_lev (u := ii), ← lev_mul_lev, pullW_mul]
    exact hl.pull .lev_natCast FMat.In.lev.2 .lev
  refine ⟨d*e, ?_⟩
  rw [← stage.step_comp_proj_mul d e, Line.pull_comp, encode_proj,
    pullM_pullM .lev .lev, lev_inv_mul _ (by positivity),
    (encode_in _ _).pullM_proj]
  push_cast
  exact he.encode_mem ht

private theorem descend (hf : f ∈ marks E W) (hj : W.In J) :
    ∃ d₀ : ℕ+, ∀ d : ℕ+, d₀ ∣ d →
      pullM (lev J d) f ∈ sections E false (pullW (lev J d) W) := by
  obtain ⟨d₀,h⟩ := descend_once hf hj
  refine ⟨d₀, ?_⟩
  rintro d ⟨m,rfl⟩
  push_cast
  rw [← lev_mul_lev, ← pullM_pullM .lev .lev, pullW_mul]
  exact marks_pull .lev_natCast .lev h

end Descent


variable [stage.GeoAPI]

/-! ## Domain and finiteness -/

private theorem marks_domain {f g : MarkVal}
    (hf : f ∈ sections E t U) (hg : g ∈ sections E t V)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨J,hu,hv⟩ := U.exists_in₂ V
  rw [← realized_line E (raw_of_mem_sections hf hf0) hu] at hf
  rw [← realized_line E (raw_of_mem_sections hg hg0) hv] at hg
  obtain ⟨s,hs,rfl⟩ := mem_realized.mp hf
  obtain ⟨z,hz,rfl⟩ := mem_realized.mp hg
  rw [← encode_mul]
  rw [Ne,encode_eq_zero hs] at hf0
  rw [Ne,encode_eq_zero hz] at hg0
  rw [Ne,encode_eq_zero (hs.mul hz)]
  exact stage.section_mul_ne_zero hs hz hf0 hg0

private theorem marks_finite (E : Geo) (W : Width) :
    Module.Finite k (sections E false W) := by
  by_cases hw : RawWidth false W
  · obtain ⟨J,hj⟩ := W.exists_in
    have := stage.finite_line (stage.line E ii false J W)
    exact Module.Finite.equiv (via (HasWidth.line E hw hj))
  · rw [sections_of_not_raw E hw]
    infer_instance

private theorem marks_countable (E : Geo) (t : Bool) (W : Width) :
    Countable (sections E t W) := by
  by_cases hw : RawWidth t W
  · obtain ⟨J,hj⟩ := W.exists_in
    have := stage.countable_line (stage.line E ii t J W)
    exact (via (HasWidth.line E hw hj)).surjective.countable
  · rw [sections_of_not_raw E hw]
    infer_instance

/-! ## Interface -/

public theorem markAPI [stage.GradeAPI] [GammaKunneth] [FiniteKunneth]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.NegAPI] : MarkAPI where
  sections_zero := marks_zero
  mul_mem_sections := marks_mul
  mul_ne_zero_sections := marks_domain
  in_of_mem_sections {_ _ _ _} hf {_} hj := marks_in hf hj
  sections_add_of_disjoint E {_ _ _} hu hv {_ _} hi hj hd :=
    mul_of_kunneth (via_kunneth₂ (.of_disjoint hd) (.line E hu hi) (.line E hv hj))
  pullM_mem {_ _ _ _ _} ha hok {_} hf := marks_pull ha hok hf
  eventually_pullM_lev {_ _ _} hf {_} hj := descend hf hj
  sections_le_marks := marks_le
  finite_sections := marks_finite
  countable_sections := marks_countable
  rowZ_mem E {_ _ _} hx hp := z_mem E hx hp
  rowX_mem E {_ _ _} hx := x_mem E hx
  rowY_mem E {_ _ _} hx hp := y_mem E hx hp
  rowZ_sq_mem E {_ _ _} hx := z_sq E hx
  rowY_sq_mem E {_ _ _} hx := y_sq E hx
  rowZY_mem E {_ _ _} hx := zy_mem E hx
  row_equation := equation
  rowZX_noBase := zx_free
  rowZY_noBase := zy_free
  rowZ_zero E c := (zero_row E c).1
  rowZ_apply_zero E c x := (row_origin E c x).1
  rowZ_neg E {_ _} hx := (neg_row E hx).1
  pullM_rowZ := pull_z
  rowX_zero E c := (zero_row E c).2.1
  rowX_apply_zero E c x := (row_origin E c x).2.1
  rowX_neg E {_ _} hx := (neg_row E hx).2.1
  pullM_rowX := pull_x
  rowY_zero E c := (zero_row E c).2.2
  rowY_apply_zero E c x := (row_origin E c x).2.2
  rowY_neg E {_ _} hx := (neg_row E hx).2.2
  pullM_rowY := pull_y
  rowZ_ne_zero := z_ne
  sections_kunneth₂ E {_ _ _} hu hv {_ _} hi hj hd :=
    via_kunneth₂ (.of_disjoint hd) (.line E hu hi) (.line E hv hj)
  sections_kunneth E {_ _} _ {_ _} hw hj hd :=
    via_kunneth (.of_pairwise hd) (fun i => .line E (hw i) (hj i))
  exists_row_pencil := row_pencil

end OAI.NumberTheory.BSD.AG.MarkConstruction
