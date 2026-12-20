module

public import OAI.NumberTheory.BSD.C07.Horiz.Launch
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C07.Horiz.Linear
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C12.Test.Neutral
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear

/-!
# Realizing the plain horizontal system

* Building the plain horizontal BLex (`Plant`).
* Linearity (`PlainLinear`).

## Building the plain horizontal BLex

Proof of `Plant`.

* We have grid data in the neutral category `N` from canonical
  books on all valid widths. On underlying generic fibers marker
  action is literal via `pluck`.
* Pencil left exactness holds on generic fibers by ordinary
  sections, hence in `N`. So this extends to a LexMod there.
* Push from `N` to bundles: the resulting BLex has the model
  property. Thus so does our fixed choice `plain`.
* Any such model is good in positive widths: it suffices to check
  short exactness on pencil steps there, which is numerically forced.
  (Ranks and degrees are additive; here given by a determinant
  and by zero, both affine along each coordinate.)
-/

noncomputable section
set_option autoImplicit false

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

namespace OAI.NumberTheory.BSD.Horiz
namespace PlantImpl

open Lit ShaFiniteness Stage Obj RankCircuits.EC
open scoped ComplexOrder

/-! ### Two exactness criteria -/

theorem short {A : AC} {X Y Z : A.C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.LExact g)
    (hr : X.vol + Z.vol = Y.vol) (hd : A.degree X + A.degree Z = A.degree Y) :
    f.Short g := by
  refine ⟨h.injective, h.exact, Hom.range_eq_top.mp (A.top_of_dlen ?_ ?_)⟩
  · have hk := Hom.len_ker_eq_sub g
    rw [← h.exact.range, ← hr, ← Hom.rk_eq, Hom.rk_of_injective h.injective, Hom.rk_eq] at hk
    linarith only [hk]
  · have hk := A.dlen_range_add_ker g
    rw [← h.exact.range, ← hd, A.dlen_range h.injective] at hk
    linarith only [hk]

theorem reflectLex {A : AC} {X Y Z : A.N.Obj}
    {f g : X ⟶ₒ Y} {f' g' : Y ⟶ₒ Z}
    (h : ((A.nG.map f).prod (A.nG.map g)).LExact ((A.nG.map f').desc (A.nG.map g'))) :
    (f.prod g).LExact (f'.desc g') := by
  refine ⟨h.1, A.clearCut_injective ?_⟩
  exact h.2

/-! ### Determinant -/

variable {J : Scope} {U V W D : Width}

theorem det_step (U : Width) (J : Scope) (i : Axis) :
    (U.det J).re + ((U + 2 • i.sq + 2 • i.sq).det J).re =
    ((U + 2 • i.sq).det J).re + ((U + 2 • i.sq).det J).re := by
  have e : (2 : ℤ) • FMat.outer i.row = (2 : ℕ) • i.sq := by
    rw [two_smul, two_smul]
  have h := (U + (2 : ℕ) • i.sq).det_outer_mid_smul (s := J) i.row (2 : ℤ)
  rw [e, add_sub_cancel_right, two_mul] at h
  rw [add_comm, ← Complex.add_re, h, Complex.add_re]

theorem pos_add (h : Pos J U) (hd : DiagonalWidthIn J D) : Pos J (U+D) :=
  ⟨h.toValid.add ⟨h.unif,hd.valid⟩, h.pd.add_psd hd.valid.2 (FMat.nonneg_iff.mp hd.nonneg)⟩

/-! ### Grid realization -/

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)

def grid (J : Scope) : LexMod.GridData A.N where
  obj W := (raw C E J W).nobj (C.neutral _)
  act U V s := (wrap _ _ (rawMul C E J U V (pluck s))).nhom (C.neutral _) (C.neutral _)

abbrev widths (J : Scope) := {W | Valid J W}

theorem gridWidths (h : UniformDiv J) : IsGrid J (widths J) := by
  have e : widths J = {W | GoodWidthIn J W} :=
    Set.ext fun _ => ⟨Valid.good, fun g => ⟨h,g⟩⟩
  rw [e]
  exact .all J

variable [PageAPI]

omit [PageAPI] in
theorem model_degree
    {F : BLex (widthChart E J) A} {r} (m : Model C E J F r)
    (h : Valid J W) : A.degree (F.over.eval W) = 0 :=
  (A.degree_iso ((r W).toIso (m.bijective W h)).obj).symm.trans (C.mass_obj _)

theorem model_vol
    {F : BLex (widthChart E J) A} {r} (m : Model C E J F r)
    (h : Pos J W) : (F.over.eval W).vol = (W.det J).re :=
  (Hom.vol_eq (m.bijective W h.toValid)).symm.trans <|
    (raw C E J W).vol_obj.trans <|
      (raw_rank C E h.toValid).trans (posDet_pd h.pd)

section
variable [OKAPI]

theorem grid_act (h : Step J U V D) {s} (hs : s ∈ marks E D) :
    A.nG.map ((grid C E J).act U V s) = rawMul C E J U V (pluck s) :=
  wrap_fiber (rawMul_integral_zero C h (h.valid.ok_pluck hs))

variable [MarkAPI]

theorem grid_laws (J : Scope) : (grid C E J).Laws E (widths J) where
  act_add hu hv hs ht := by
    apply A.nG.injective_map
    have h := Valid.step hu hv
    rw [grid_act C E h ((marks E _).add_mem hs ht), A.nG.map_add,
      grid_act C E h hs, grid_act C E h ht, map_add]
    exact rawMul_add C h (h.valid.ok_pluck hs) (h.valid.ok_pluck ht)
  act_one {U} hu := by
    apply A.nG.injective_map
    have ho : 1 ∈ marks E (U-U) := by rw [sub_self]; exact one_mem_sections ..
    rw [grid_act C E (Valid.step hu hu) ho, map_one, A.nG.map_id]
    exact rawMul_one C E hu
  act_mul hu hv hw ht hs := by
    apply A.nG.injective_map
    have h₁ := Valid.step hu hv
    have h₂ := Valid.step hv hw
    rw [A.nG.map_comp, grid_act C E h₂ ht, grid_act C E h₁ hs, mul_comm,
      grid_act C E (h₁.trans h₂) (mul_mem_sections hs ht), map_mul]
    exact (rawMul_comp C h₁ h₂ (h₁.valid.ok_pluck hs) (h₂.valid.ok_pluck ht)).symm

omit [PageAPI] [OKAPI] in
theorem pluck_markX (i : Axis) (n : ℕ+) : pluck (markX E i) n ≠ 0 := by
  intro h
  have e := pullM_pluck (M := 0) .zero (markX E i) n
  rw [h, map_zero] at e
  have f := congrFun e 0
  rw [pullM_apply, MarkPoint.sub_zero, markX_apply_zero] at f
  exact zero_ne_one f

theorem grid_lex [MarkRR] (W : Width) (h : Valid J W) (i : Axis) (hi : i ∈ J) :
    (grid C E J).StepLex E W i := by
  have hd : Valid J (2 • i.sq) := ⟨h.unif,(DiagonalWidthIn.step hi).valid⟩
  have h₁ := h.step_add hd
  have h₂ := h₁.tgt.step_add hd
  have hf : markZ E i ^ 2 ∈ marks E (2 • i.sq) := pow_mem_sections (markZ_mem ..) _
  have hg := markX_mem E true i
  apply reflectLex
  rw [grid_act C E h₁ hf, grid_act C E h₁ hg, grid_act C E h₂ hf,
    grid_act C E h₂ ((marks E _).neg_mem hg), map_neg]
  exact rawMul_lexact C h₁ h₂ (hd.ok_pluck hf) (hd.ok_pluck hg)
    (Filter.Eventually.of_forall (pluck_noBase ((markZX_noBase E i).pow_left _)))
    (Filter.Eventually.of_forall (pluck_markX E i))

end

theorem of_realization [OKAPI] {M : LexMod (widthChart E J) A.N}
    (r : (grid C E J).Realization (widths J) M) :
    ∃ t, Model C E J (BLex.ofNeutral M) t := by
  classical
  let t : Reading C E J (BLex.ofNeutral M) := fun W =>
    if h : Valid J W then (A.nbIso (r.eval W h).symm).hom else 0
  refine ⟨t, ?_, ?_⟩
  · intro W h
    rw [show t W = _ from dite_eq_left h]
    exact (A.nbIso (r.eval W h).symm).obj.bijective
  · intro U V hu hv s hs
    rw [show t U = _ from dite_eq_left hu, show t V = _ from dite_eq_left hv,
      ← grid_act C E (hu.step hv) hs]
    exact congrArg A.nG.map (r.naturality_symm hu hv hs).symm

open AG
variable [MarkAPI] [LexSiteAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI]

theorem model [MarkRR] [OKAPI] (h : UniformDiv J) :
    Model C E J (plain C E J) (launch C E J) := by
  obtain ⟨M, ⟨r⟩⟩ := (grid C E J).realize (gridWidths h) (grid_laws C E J) (grid_lex C E)
  exact plain_spec C E J ⟨_, of_realization C E r⟩

theorem model_good (h : UniformDiv J)
    {F : BLex (widthChart E J) A} {r} (m : Model C E J F r) : F.over.GoodPD := by
  intro W hw hp
  have h₀ : Pos J W := ⟨⟨h,hw⟩, hp⟩
  apply F.over.good_of_step hw
  intro D hd i hi
  have h₁ := pos_add h₀ hd
  have h₂ := pos_add h₁ (.step hi)
  have h₃ := pos_add h₂ (.step hi)
  refine short (F.over.lExact_step (W+D) hi) ?_ ?_
  · rw [vol_prod, model_vol C E m h₁, model_vol C E m h₂, model_vol C E m h₃]
    exact det_step _ J i
  · rw [A.degree_prod, model_degree C E m h₁.toValid, model_degree C E m h₂.toValid,
      model_degree C E m h₃.toValid]

end PlantImpl

open AG

public theorem plant [PageAPI] [MarkAPI] [MarkRR] [OKAPI] [LexSiteAPI]
    [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [Curve.CoordAPI] [Curve.ThetaAPI] :
    Plant where
  model := fun C E => fun h => PlantImpl.model C E h
  good := fun C E => fun h => PlantImpl.model_good C E h (PlantImpl.model C E h)

end OAI.NumberTheory.BSD.Horiz

/-!
## Linearity

Proof of `PlainLinear`. We compare scalar natural endomorphisms at
valid widths (hence everywhere by cogeneration). Scalar multiplication
in the domain is the action of a constant marker; this uses constant
scalar multiplication matrices on the canonical book.
-/

namespace OAI.NumberTheory.BSD.Horiz
open Lit ShaFiniteness Stage Filter RankCircuits.EC AG

theorem Book.IsBasis.scalar_mat {B : Book} {n : ℕ+} {T} (h : B.IsBasis n T) (a : Kalg) :
    B.mulMat B (pluck (a • 1)) n = Lit.Space.Mat.scalar B.space (fun _ => (a : ℂ)) n := by
  classical
  rw [Book.mulMat, Book.opMat]
  ext
  simp [Book.mat_entry, h.read_vec, Pi.single_apply]
  split <;> simp

variable [PageAPI] [OKAPI] (S : ArithSys) (E : Geo) {J : Scope} {U : Width}

theorem rawMul_scalar (h : Valid J U) (a : Kalg) (ha : a • 1 ∈ marks E (U - U)) :
    rawMul S.coord E J U U (pluck (a • 1)) = S.k.G.map (raw S.coord E J U).fiber a := by
  have hb := canon_good E h
  have hf := (h.sub h).ok_pluck ha
  exact (S.coord.map_congr_dlarge ((mul_page hb (h.step h) hf).good_mat hb)
    (hb.basis.mono fun n hn => hn.scalar_mat a)).trans (S.map_scalar _ a)

variable [Plant] [EncodeAPI] [stage.GradeAPI]

theorem action_scalar (h : Valid J U) (a : Kalg) :
    (plain S.coord E J).gen.act U U (a • 1) = S.k.G.map (obj S.coord E J U).fiber a := by
  have ha : a • 1 ∈ marks E (U - U) := by
    rw [← tagMarks_eq E h.good h.good]
    exact Submodule.smul_mem _ _ (one_mem_tagMarks ..)
  apply (Obj.Hom.cancel_right (launch_bijective' S.coord E h).2).mp
  rw [(Plant.model S.coord E h.unif).act _ _ h h _ ha, rawMul_scalar S E h a ha]
  exact S.k.G.comm _ _

variable [LexCogenAPI] [stage.SetupAPI]

public theorem plainLinear : PlainLinear where
  plain_isLinear := fun S E => fun h => by
    apply BLex.IsLinear.of_gen
    exact LexMod.isLinear_of_grid (PlantImpl.gridWidths h)
      (fun _ hw => action_scalar S E hw)

end OAI.NumberTheory.BSD.Horiz
