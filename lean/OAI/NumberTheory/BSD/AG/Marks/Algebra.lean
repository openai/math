module

public import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Marks.NoBase
import OAI.NumberTheory.BSD.AG.Curve.Lift
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Algebra and coordinates of marker sections

This file proves most of `MarkAPI` from `EncodeAPI`. It includes:

* Algebra structure, including pullback
* Membership and identities for explicit row sections
* Construction of rational-width pencils

Further results on the sections (Künneth, dimension, descent)
are proved separately.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.MarkConstruction

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC (Geo)
open FMat (outer vecMul rowAt)

local notation "k" => Kalg
local notation "k'" => LR.of Kalg
local notation "ii" => Kalg.I

section

variable {E : Geo} {s t : Bool} {U V W : Width} {I J : Scope} {f g : MarkVal}
variable [EncodeAPI]

public theorem marks_in (hf : f ∈ sections E t W) (hJ : W.In J) : f.In J := by
  by_cases h : f = 0
  · subst f; exact fun _ _ _ _ _ => rfl
  rw [← realized_line E (raw_of_mem_sections hf h) hJ] at hf
  obtain ⟨a, -, rfl⟩ := mem_realized.mp hf
  exact encode_in _ _

variable [stage.GradeAPI]

public theorem marks_zero (E : Geo) (t : Bool) : sections E t 0 = 1 := by
  rw [← (HasWidth.zero (E := E) (t := t) (J := ∅)).realized_eq]
  ext f
  rw [Submodule.mem_one]
  constructor
  · intro hf
    obtain ⟨g, -, rfl⟩ := mem_realized.mp hf
    refine ⟨g (stage.kOrigin E t ∅), ?_⟩
    funext p
    have h : p.eval E t ∅ = stage.kOrigin E t ∅ :=
      stage.ext (p.eval_base ..) fun _ hi => (Finset.notMem_empty _ hi).elim
    rw [encode_apply, map_zero, h]
    exact (one_mul _).symm
  · rintro ⟨c,rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_realized

public theorem marks_mul (hf : f ∈ sections E t U) (hg : g ∈ sections E t V) :
    f * g ∈ sections E t (U + V) := by
  by_cases h₁ : f = 0
  · simp [h₁]
  by_cases h₂ : g = 0
  · simp [h₂]
  obtain ⟨J,hu,hv⟩ := U.exists_in₂ V
  have hl := HasWidth.line E (raw_of_mem_sections hf h₁) hu
  have hm := HasWidth.line E (raw_of_mem_sections hg h₂) hv
  rw [← (hl.add hm).realized_eq]
  exact mul_mem_realized (hl.mem_realized hf) (hm.mem_realized hg)

private theorem marks_pow (hf : f ∈ sections E t W) (n : ℕ) :
    f ^ n ∈ sections E t (n • W) := by
  induction n with
  | zero =>
    rw [zero_smul, marks_zero, Submodule.mem_one, pow_zero]
    exact ⟨1, map_one _⟩
  | succ n ih => rw [pow_succ, succ_nsmul]; exact marks_mul ih hf

public theorem marks_pull {A : Width} (ha : AGSubst s t A) (hok : PullOK s t A W)
    (hf : f ∈ sections E t W) : pullM A f ∈ sections E s (pullW A W) := by
  by_cases hz : f = 0
  · simp [hz]
  obtain ⟨J,hj⟩ := W.exists_in
  obtain ⟨I,_,hi⟩ := A.exists_in
  have hl := HasWidth.line E (raw_of_mem_sections hf hz) hj
  rw [← (hl.pull ha hi hok).realized_eq]
  exact (EncodePull.sub E J ha hi).mem (hl.mem_realized hf)

public theorem marks_le (E : Geo) (t : Bool) (W : Width) :
    sections E t W ≤ marks E W := by
  intro f hf
  obtain ⟨J,hj⟩ := W.exists_in
  have ha : AGSubst true t (projW J) := AGSubst.proj.mode (by simp) le_rfl
  have h := marks_pull ha .proj hf
  rwa [(marks_in hf hj).pullM_proj, hj.pullW_proj] at h

end

/-! ## Row sections: membership -/

variable {t : Bool}

section

variable [EncodeAPI] [stage.GradeAPI] [Curve.ThetaAPI]
variable (E : Geo) {c : Color} {x : MarkRow}

public theorem z_mem (hx : AGRow t c x) (hp : PureRow t x) :
    rowZ E c x ∈ sections E t (outer x) := by
  rw [← encode_rowZ E hx subset_rfl]
  exact (HasWidth.row E hx subset_rfl hp).encode_mem (Curve.section_pull_Z _)

public theorem x_mem (hx : AGRow t c x) :
    rowX E c x ∈ sections E t (2 • outer x) := by
  rw [← encode_rowX E hx subset_rfl]
  exact (HasWidth.two_row E hx subset_rfl).encode_mem (Curve.section_pull_X _)

public theorem y_mem (hx : AGRow t c x) (hp : PureRow t x) :
    rowY E c x ∈ sections E t (3 • outer x) := by
  rw [← encode_rowY E hx subset_rfl]
  exact ((HasWidth.row E hx subset_rfl hp).nsmul 3).encode_mem (Curve.section_pull_Y _)

public theorem z_sq (hx : AGRow t c x) :
    rowZ E c x ^ 2 ∈ sections E t (2 • outer x) := by
  rw [← encode_rowZ E hx subset_rfl, ← encode_pow]
  exact (HasWidth.two_row E hx subset_rfl).encode_mem ((Curve.section_pull_Z _).pow 2)

public theorem y_sq (hx : AGRow t c x) :
    rowY E c x ^ 2 ∈ sections E t (6 • outer x) := by
  have h := (HasWidth.two_row E hx subset_rfl).nsmul 3
  rw [smul_smul, show 3*2 = 2*3 by rfl, ← smul_smul, smul_smul 3 2] at h
  rw [← encode_rowY E hx subset_rfl, ← encode_pow]
  exact h.encode_mem ((Curve.section_pull_Y _).pow 2)

public theorem zy_mem (hx : AGRow t c x) :
    rowZ E c x * rowY E c x ∈ sections E t (4 • outer x) := by
  have h := (HasWidth.two_row E hx subset_rfl).nsmul 2
  rw [smul_smul, smul_smul, show 2 * 2 = 3+1 by rfl, succ_nsmul'] at h
  rw [← encode_rowZ E hx subset_rfl, ← encode_rowY E hx subset_rfl, ← encode_mul]
  exact h.encode_mem ((Curve.section_pull_Z _).mul (Curve.section_pull_Y _))

end

/-! ## Pullback of rows -/

private theorem pull_onRow (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
    {A : Width} (ha : RatBlock A) (L : Line (Curve (c.geo E))) (s : Val (Curve (c.geo E))) :
    pullM A (onRow E c x L s) = onRow E c (vecMul x A) L s := by
  dsimp only [onRow]
  have hm : RatBlock (rowAt (rowAxis c) x) := hx.rowAt rfl
  rw [pullM_pullM hm ha, FMat.rowAt_mul]

public theorem pull_z (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
    {A : Width} (ha : RatBlock A) :
    pullM A (rowZ E c x) = rowZ E c (vecMul x A) := by
  rw [rowZ_seed, pull_onRow E hx ha, rowZ_seed]

public theorem pull_x (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
    {A : Width} (ha : RatBlock A) :
    pullM A (rowX E c x) = rowX E c (vecMul x A) := by
  rw [rowX_seed, pull_onRow E hx ha, rowX_seed]

public theorem pull_y (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
    {A : Width} (ha : RatBlock A) :
    pullM A (rowY E c x) = rowY E c (vecMul x A) := by
  rw [rowY_seed, pull_onRow E hx ha, rowY_seed]

variable [EncodeAPI]

/-! ## Coordinates -/

set_option backward.isDefEq.respectTransparency false in
private theorem from_axis (E : Geo) (c : Color) (x : MarkRow) :
    rowZ E c x = pullM (rowAt (rowAxis c) x) (markZ E (rowAxis c)) ∧
    rowX E c x = pullM (rowAt (rowAxis c) x) (markX E (rowAxis c)) ∧
    rowY E c x = pullM (rowAt (rowAxis c) x) (markY E (rowAxis c)) := by
  have hi := Finset.mem_singleton_self (rowAxis c)
  rw [← encode_markZ E false hi, ← encode_markX E false hi, ← encode_markY E false hi,
    rowZ_seed, rowX_seed, rowY_seed]
  dsimp only [onRow]
  rw [Line.nsmul_pull, Line.nsmul_pull]
  exact ⟨rfl, rfl, rfl⟩

variable [Curve.CoordAPI]

private theorem row_raw (E : Geo) (c : Color) (x : MarkRow) (p : MarkPoint) :
    Curve.IsRaw (c.geo E) (rowZ E c x p) (rowX E c x p) (rowY E c x p) := by
  obtain ⟨hz,hx,hy⟩ := from_axis E c x
  let q := p.sub (rowAt (rowAxis c) x)
  obtain ⟨u,uz,ux,uy⟩ := mark_coords E false (Finset.mem_singleton_self (rowAxis c)) q
  rw [hz,hx,hy]
  let i := rowAxis c
  refine (Curve.coord (stage.coord E k false {i} i (q.eval E false {i}))).raw.rescale ?_
  exact Curve.Rescale.symm ⟨u.val,u.isUnit,uz,ux,uy⟩

public theorem equation (E : Geo) (c : Color) (x : MarkRow) :
    rowY E c x ^ 2 = rowX E c x ^ 3 + (c.geo E).a * rowX E c x * rowZ E c x ^ 4 +
      (c.geo E).b * rowZ E c x ^ 6 := by
  funext p
  exact (row_raw E c x p).equation

public theorem zx_free (E : Geo) (c : Color) (x : MarkRow) :
    NoBase (rowZ E c x) (rowX E c x) :=
  fun p => (row_raw E c x p).cover.imp IsUnit.ne_zero IsUnit.ne_zero

public theorem zy_free (E : Geo) (c : Color) (x : MarkRow) :
    NoBase (rowZ E c x) (rowY E c x) :=
  fun p => or_iff_not_imp_left.mpr fun h =>
    ((row_raw E c x p).isUnit_y (mt IsUnit.ne_zero h)).ne_zero

private theorem axis_origin (E : Geo) (i : Axis) :
    markZ E i 0 = 0 ∧ markX E i 0 = 1 ∧ markY E i 0 = -1 := by
  have hi := Finset.mem_singleton_self i
  have horigin : stage.kOrigin E false {i} =
      stage.origin E k false {i} (R := k') (RingHom.id k) := rfl
  rw [← encode_markZ E false hi, ← encode_markX E false hi, ← encode_markY E false hi]
  simp [encode_apply_zero, horigin]

public theorem row_origin (E : Geo) (c : Color) (x : MarkRow) :
    rowZ E c x 0 = 0 ∧ rowX E c x 0 = 1 ∧ rowY E c x 0 = -1 := by
  obtain ⟨hz,hx,hy⟩ := from_axis E c x
  simpa only [hz, hx, hy, pullM_apply, MarkPoint.sub_zero] using axis_origin E (rowAxis c)

public theorem zero_row (E : Geo) (c : Color) :
    rowZ E c 0 = 0 ∧ rowX E c 0 = 1 ∧ rowY E c 0 = -1 := by
  have h : AGRow false c 0 := .zero
  rw [← encode_rowZ E h subset_rfl, ← encode_rowX E h subset_rfl,
    ← encode_rowY E h subset_rfl, stage.row_zero, Curve.θ_pull_zero]
  refine ⟨?_, ?_, ?_⟩
  all_goals funext p; simp [encode_apply]

/-! ## Inversion

The rigidified inversion law is odd on Z and even on X,Y.
-/

section

omit [Curve.CoordAPI] in
private theorem encode_pow_transport {E : Geo} {J : Scope} {L M : Line (stage E k t J)}
    (e : Line.Iso L M) (h : e.val (stage.kOrigin E t J) = 1)
    (f : Val (stage E k t J)) (n : ℕ) :
    encode (n • M) (e.val ^ n * f) = encode (n • L) f := by
  -- Use the nth power isomorphism.
  let d : Line.Iso (n • L) (n • M) :=
    ⟨e.unit ^ n, by
      rw [← smul_sub, Units.val_pow_eq_pow_val]
      exact e.isSection.pow n⟩
  have he : d.val = e.val ^ n := Units.val_pow_eq_pow_val e.unit n
  rw [← he, encode_iso d, he, Val.pow_apply, h, one_pow]
  exact one_smul _ _

variable [Curve.ThetaAPI] [Curve.NegAPI]

private theorem neg_axis_row (E : Geo) (i : Axis) :
    rowZ E i.color (-i.row) = -markZ E i ∧
    rowX E i.color (-i.row) = markX E i ∧
    rowY E i.color (-i.row) = markY E i := by
  let J : Scope := {i}
  let f := stage.coord E k false J i
  have hi : i ∈ J := Finset.mem_singleton_self i
  obtain ⟨e,hz,hx,hy,-,he⟩ := Curve.exists_neg_iso f
  have he₀ : e.val (stage.kOrigin E false J) = 1 := by
    have horigin : f (stage.kOrigin E false J) = 0 :=
      stage.coord_origin (R := k') (RingHom.id k)
    exact (he _).2 (by simp [horigin])
  have hr : AGRow false i.color i.row := i.agRow
  have hj : (-i.row).support ⊆ J := by simp [J]
  rw [← encode_rowZ E hr.neg hj, ← encode_rowX E hr.neg hj, ← encode_rowY E hr.neg hj,
    ← encode_markZ E false hi, ← encode_markX E false hi, ← encode_markY E false hi,
    stage.row_neg hr, stage.row_axis]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_neg, ← hz, encode_iso e, he₀]
    exact (one_smul _ _).symm
  · rw [← hx, encode_pow_transport e he₀]
  · rw [← hy, encode_pow_transport e he₀]

public theorem neg_row (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x) :
    rowZ E c (-x) = -rowZ E c x ∧
    rowX E c (-x) = rowX E c x ∧
    rowY E c (-x) = rowY E c x := by
  let i := rowAxis c
  have ha : RatBlock (rowAt i x) := hx.rowAt rfl
  have hi : RatRow c (-i.row) := (i.agRow (t := false)).neg.toRatRow
  have hv : vecMul (-i.row) (rowAt i x) = -x := by
    rw [FMat.vecMul_rowAt, Finsupp.neg_apply, Axis.row_self, neg_smul, one_smul]
  obtain ⟨hz,hx,hy⟩ := from_axis E c x
  obtain ⟨zn,xn,yn⟩ := neg_axis_row E i
  rw [hz, hx, hy, ← hv, ← pull_z E hi ha, ← pull_x E hi ha, ← pull_y E hi ha]
  change rowZ E c _ = _ at zn
  change rowX E c _ = _ at xn
  change rowY E c _ = _ at yn
  rw [zn,xn,yn,map_neg]
  exact ⟨rfl,rfl,rfl⟩

end

/-! ## Nonvanishing -/

omit [EncodeAPI] in
private theorem exists_finite_point (E : Geo) :
    ∃ q : Curve E k', Curve.Z E q = 1 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (E.b : k) (n := 2) (by decide)
  have hc : Curve.IsCoord E 1 0 y := .affine (by rw [hy]; simp)
  exact ⟨_, (Curve.coords_mk (R := k') hc).1⟩

private theorem markZ_ne (E : Geo) (i : Axis) : markZ E i ≠ 0 := by
  obtain ⟨q,hq⟩ := exists_finite_point (i.color.geo E)
  let x := stage.axis E k i (RingHom.id k,q)
  obtain ⟨p,hp⟩ := eval_surj x rfl
  obtain ⟨u,hu,_⟩ := mark_coords E false (Finset.mem_singleton_self i) p
  intro h
  rw [h, Pi.zero_apply, hp, show stage.coord E k false {i} i x = q from stage.coord_axis _,
    hq, mul_one] at hu
  exact u.ne_zero hu.symm

omit [EncodeAPI] [Curve.CoordAPI] in
private theorem row_right_inverse {c : Color} {x : MarkRow}
    (hx : RatRow c x) (hne : x ≠ 0) :
    ∃ A : Width, RatBlock A ∧ vecMul x A = (rowAxis c).row := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (Finsupp.ext h)
  have hc : i.color = c := by
    by_contra h
    exact hi (hx.cross h)
  have hr : RatRow c (rowAxis c).row := ((rowAxis c).agRow (t := false)).toRatRow
  have hr' : RatRow c ((x i)⁻¹ • (rowAxis c).row) :=
    hr.csmul (QI.inv_mem (hx.rat i)) (fun h => by simp [hx.real h i])
  exact ⟨_, hr'.rowAt hc, by rw [FMat.vecMul_rowAt, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩

public theorem z_ne (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
    (hne : x ≠ 0) : rowZ E c x ≠ 0 := by
  obtain ⟨A,ha,h⟩ := row_right_inverse hx hne
  intro hz
  apply markZ_ne E (rowAxis c)
  change rowZ E c _ = _
  rw [← h, ← pull_z E hx ha, hz, map_zero]

/-! ## Pencils -/

omit [EncodeAPI] [Curve.CoordAPI] in
private theorem exists_scale {r : ℚ} (hr : 0 < r) :
    ∃ (n : ℕ) (q : ℚ), r = n * (2 * q ^ 2) := by
  have he : (r.num.toNat : ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.le)
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨r.num.toNat * (2 * r.den), (2 * r.den)⁻¹, r.num_div_den.symm.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, he]
  field_simp

public theorem row_pencil [Curve.ThetaAPI] [stage.GradeAPI]
    (E : Geo) {c : Color} {x : MarkRow} (hx : GoodRow c x)
    {r : ℚ} (hr : 0 < r) :
    ∃ f ∈ marks E (r • outer x), ∃ g ∈ marks E (r • outer x), NoBase f g := by
  obtain ⟨n,q,rfl⟩ := exists_scale hr
  let y := q • x
  have hy : AGRow true c y := (hx.qsmul q).toAGRow
  have he : (n * (2 * q ^ 2)) • outer x = n • 2 • outer y := by
    dsimp only [y]
    rw [FMat.outer_smul_of_trivial, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
      two_smul ℚ, two_smul ℕ]
  rw [he]
  exact ⟨_, marks_pow (z_sq E hy) n, _, marks_pow (x_mem E hy) n,
    ((zx_free E c y).pow_left 2).pow n n⟩

end OAI.NumberTheory.BSD.AG.MarkConstruction
