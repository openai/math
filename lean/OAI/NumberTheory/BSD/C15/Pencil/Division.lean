module

public import OAI.NumberTheory.BSD.C15.Pencil.Divisibility
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Divisibility

Work geometrically on the curve, then encode.

For example, let d and n be the denominator and numerator sections on the curve.
On a good base space S, given two relative points x,y, the section
d(x)·n(y)−n(x)·d(y) is divisible by Z(x−y), i.e., there is a residual section.
Indeed the universal expression d(−)·n(y)−n(−)·d(y) vanishes along y. Use Cartier
division and specialize at x. Then encode the residual section too.

For a torsion point, use the same argument with y the torsion point constant.
Here we also raise to a power: Z(x−y) raised to the power, after a line isomorphism,
encodes to the corresponding pmark.
-/

noncomputable section
open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.BSD.AG

namespace OAI.NumberTheory.BSD.C15.PK.Weier

-- Keep the elaborator from speculatively searching for a module over ℂ
-- when instance search asks for a Kalg-module.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

section

variable {S : Space} {L M N : Line S} {s q : Val S}

/-- q divides s, with residual section in the difference line. -/
private def Division (L : Line S) (s : Val S) (M : Line S) (q : Val S) :=
  ∃ u, (L-M).Section u ∧ s = q*u

private lemma Division.pow (h : Division L s M q) (n : ℕ) :
    Division (n • L) (s^n) (n • M) (q^n) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u^n, smul_sub n L M ▸ hu.pow n, mul_pow ..⟩

private lemma Division.iso (h : Division L s M q) (f : M.Iso N) :
    Division L s N (f.val*q) := by
  obtain ⟨u,hu,rfl⟩ := h
  have hv := hu.mul f.symm.isSection
  rw [sub_add_sub_cancel] at hv
  exact ⟨_, hv, by rw [mul_comm u, mul_mul_mul_comm f.val, f.val_mul_symm, one_mul]⟩

private lemma combo [Curve.DivisorAPI] [Curve.CoordAPI]
    {E : Geo} (hS : Curve.GoodOn E S)
    {T : Line (Curve E)} {f g : Val (Curve E)} {a b : Val S}
    (x y : Hom S (Curve E))
    (hf : T.Section f) (hg : T.Section g) (ha : L.Section a) (hb : L.Section b)
    (hy : y.val f * a - y.val g * b = 0) :
    Division (T.pull x + L) (x.val f * a - x.val g * b)
      ((Curve.θ E).pull (x-y)) ((x-y).val (Curve.Z E)) := by
  let p := Hom.fst S (Curve E)
  let r := Hom.snd S (Curve E)
  have ht := ((hf.pull r).mul (ha.pull p)).sub ((hg.pull r).mul (hb.pull p))
  obtain ⟨u,hu,he⟩ := Curve.divide_point hS y ht (by exact hy)
  have hv := hu.pull (Curve.graph x)
  rw [Line.sub_pull, Line.add_pull, Curve.pointLine_graph] at hv
  exact ⟨_, hv, congrArg (Curve.graph x).val he⟩

end

variable {E : Geo} {J : Scope} {i j : Axis}

private lemma Division.toPK [EncodeAPI] [stage.GradeAPI]
    {L M : Line (stage E Kalg false J)}
    {s q : Val (stage E Kalg false J)}
    {U V : Width} (h : Division L s M q)
    (hL : HasWidth L U) (hM : HasWidth M V) (hp : V ≤ U) :
    ∃ g, (sectionsPK E J none).Sec (U-V) g ∧
      encode L s = encode M q * g := by
  obtain ⟨u,hu,rfl⟩ := h
  have hw := hL.sub hM
  exact ⟨_, secPK_none hw.raw hw.scope (sub_nonneg.mpr hp) (hw.encode_mem hu),
    by rw [← encode_mul, add_sub_cancel]⟩

variable (c : Weier)

private def line (E : Geo) := c.degree • Curve.θ E

private def den (E : Geo) : Val (Curve E) := Curve.Z E ^ c.degree

private def num (E : Geo) : Val (Curve E) :=
  match c with
  | .X => Curve.X E
  | .Y => Curve.Y E

private lemma den_sec [Curve.ThetaAPI] : (c.line E).Section (c.den E) :=
  (Curve.section_Z E).pow _

private lemma num_sec [Curve.ThetaAPI] : (c.line E).Section (c.num E) := by
  cases c
  · exact Curve.section_X E
  · exact Curve.section_Y E

private lemma two_sq_le (i : Axis) : 2 • i.sq ≤ c.weight i :=
  nsmul_le_nsmul_left (FMat.outer_nonneg _) (by cases c <;> decide)

private lemma diff_le (i j : Axis) :
    FMat.outer (i.row - j.row) ≤ c.weight i + c.weight j := by
  apply le_trans _ (add_le_add (c.two_sq_le i) (c.two_sq_le j))
  rw [← smul_add, two_smul, outer_sub]
  have h := FMat.outer_nonneg (i.row + j.row)
  rw [outer_add] at h
  rw [sub_le_iff_le_add, add_assoc]
  exact le_add_of_nonneg_right h

private def row (E : Geo) (J : Scope) (v : MarkRow) : Hom (stage E Kalg false J) (Curve E) :=
  stage.row E Kalg.I false J .E v

private lemma row_ok (he : i.color = .E) : AGRow false .E i.row :=
  he ▸ i.agRow

private lemma row_width [stage.GradeAPI] (E : Geo) (hi : i ∈ J) (he : i.color = .E) :
    HasWidth ((Curve.θ E).pull (row E J i.row)) i.sq :=
  HasWidth.row E (row_ok he) (Axis.support_row_subset hi) i.pureRow

private lemma width [stage.GradeAPI] (E : Geo) (hi : i ∈ J) (he : i.color = .E) :
    HasWidth ((c.line E).pull (row E J i.row)) (c.weight i) := by
  rw [line, Line.nsmul_pull]
  exact (row_width E hi he).nsmul _

private lemma encode_den [EncodeAPI] (E : Geo) (hi : i ∈ J) (he : i.color = .E) :
    encode ((c.line E).pull (row E J i.row)) ((row E J i.row).val (c.den E))
      = c.pencil E i 0 := by
  rw [line, Line.nsmul_pull, den, map_pow, encode_pow, pencil_zero]
  unfold markZ
  rw [he, ← encode_rowZ E (row_ok he) (Axis.support_row_subset hi)]
  rfl

private lemma encode_num [EncodeAPI] (E : Geo) (hi : i ∈ J) (he : i.color = .E) :
    encode ((c.line E).pull (row E J i.row)) ((row E J i.row).val (c.num E))
      = c.pencil E i 1 := by
  rw [line, Line.nsmul_pull]
  cases c
  · rw [pencil_X_one, markX, he]
    exact encode_rowX E (row_ok he) (Axis.support_row_subset hi)
  · rw [pencil_Y_one, markY, he]
    exact encode_rowY E (row_ok he) (Axis.support_row_subset hi)

private theorem diagonal [EncodeAPI] [stage.GradeAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.DivisorAPI] (E : Geo)
    (hi : i ∈ J) (hj : j ∈ J) (hie : i.color = .E) (hje : j.color = .E) :
    ∃ g, (sectionsPK E J none).Sec
        (c.weight i + c.weight j - FMat.outer (i.row - j.row)) g ∧
      bracket (c.pencil E i) (c.pencil E j) = rowZ E .E (i.row - j.row) * g := by
  let y := row E J j.row
  have h := combo (Curve.good_over E Kalg _) (row E J i.row) y
    (c.den_sec) (c.num_sec) (c.num_sec.pull y) (c.den_sec.pull y)
    (sub_eq_zero.mpr (mul_comm ..))
  unfold y at h
  have e : row E J i.row - row E J j.row = row E J (i.row - j.row) :=
    (stage.row_sub (row_ok hie) (row_ok hje)).symm
  rw [e] at h

  have hd := (row_ok hie).sub (row_ok hje)
  have hdJ := (Finsupp.support_sub (f := i.row) (g := j.row)).trans
    (Finset.union_subset (Axis.support_row_subset hi) (Axis.support_row_subset hj))
  obtain ⟨g,hg,he⟩ := h.toPK ((c.width E hi hie).add (c.width E hj hje))
    (HasWidth.row E hd hdJ hd.toBlockRow.pureRow_E) (c.diff_le i j)
  rw [map_sub, encode_mul, encode_mul, c.encode_den E hi hie, c.encode_num E hj hje,
    c.encode_num E hi hie, c.encode_den E hj hje] at he
  refine ⟨g,hg,?_⟩
  rw [← encode_rowZ E hd hdJ]
  exact he

private def pt (J : Scope) (P : ShaFiniteness.Algebraic E) :
    Hom (stage E Kalg false J) (Curve E) :=
  (test (Curve.ofPtAt E ShaFiniteness.alg P)).comp (base Kalg _)

private lemma den_zero [Curve.CoordAPI] :
    (pt J (0 : ShaFiniteness.Algebraic E)).val (c.den E) = 0 := by
  have e : Curve.ofPtAt E ShaFiniteness.alg 0 = 0 := by
    rw [Curve.ofPtAt_def (ShaFiniteness.Defined E ShaFiniteness.alg).zero_mem]
    exact map_zero (Curve.ofDefined E ShaFiniteness.alg)
  have ep : pt J (0 : ShaFiniteness.Algebraic E) = 0 := by
    rw [pt]
    change (test (Curve.ofPtAt E ShaFiniteness.alg 0)).comp _ = _
    have ez : test (0 : Curve E (LR.of ShaFiniteness.alg)) = 0 :=
      test_ext _ _ (test_id _)
    rw [e, ez]
    rfl
  rw [ep, den, map_pow]
  have : ((0 : Hom (stage E Kalg false J) (Curve E)).val (Curve.Z E)) = 0 := by
    exact Val.ext _ _ fun _ => Curve.CoordAPI.Z_zero E
  rw [this, zero_pow c.degree_pos.ne']

private lemma affine_coords [Curve.CoordAPI] [Curve.PtAPI]
    {P : ShaFiniteness.Algebraic E} (hp : P ≠ 0) :
    Curve.Z E (Curve.ofPtAt E ShaFiniteness.alg P) = 1 ∧
    Curve.X E (Curve.ofPtAt E ShaFiniteness.alg P) = X.value P ∧
    Curve.Y E (Curve.ofPtAt E ShaFiniteness.alg P) = Y.value P := by
  obtain ⟨z,x,y⟩ := Curve.coords_ofPt E (P := P) (fun e => hp (Subtype.ext e))
  have e : (Curve E).map (S := .of ℂ) ShaFiniteness.alg.val.toRingHom (Curve.ofPtAt E ShaFiniteness.alg P)
      = Curve.ofPt E P := Curve.test_ofPtAt P.property
  obtain ⟨z',x',y'⟩ := Curve.coords_map (S := .of ℂ) (Curve.ofPtAt E ShaFiniteness.alg P)
    ShaFiniteness.alg.val.toRingHom
  rw [e, z] at z'
  rw [e, x] at x'
  rw [e, y] at y'
  exact ⟨Subtype.ext z'.symm, Subtype.ext x'.symm, Subtype.ext y'.symm⟩

private lemma affine [Curve.CoordAPI] [Curve.PtAPI]
    {P : ShaFiniteness.Algebraic E} (hp : P ≠ 0) :
    (pt J P).val (c.den E) = 1 ∧
    (pt J P).val (c.num E) = algebraMap Kalg (Val _) (c.value P) := by
  obtain ⟨z,x,y⟩ := affine_coords hp
  constructor
  · rw [den, map_pow]
    have hz : (pt J P).val (Curve.Z E) = 1 := by
      apply Val.ext
      intro R p
      have h := (Curve.coords_map (S := R) (Curve.ofPtAt E ShaFiniteness.alg P) p.1).1
      rw [z, map_one] at h
      exact h
    rw [hz, one_pow]
  · apply Val.ext
    intro R p
    obtain ⟨hx,hy⟩ := (Curve.coords_map (S := R) (Curve.ofPtAt E ShaFiniteness.alg P) p.1).2
    rw [x] at hx
    rw [y] at hy
    cases c
    · exact hx
    · exact hy

private theorem pt_div [EncodeAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.DivisorAPI]
    [Curve.PtAPI] (hi : i ∈ J) (he : i.color = .E) (P : ShaFiniteness.Algebraic E) :
    ∃ s, encode ((c.line E).pull (row E J i.row)) s = c.testAt E i P ∧
      Division ((c.line E).pull (row E J i.row)) s
        ((Curve.θ E).pull (row E J i.row - pt J P))
        ((row E J i.row - pt J P).val (Curve.Z E)) := by
  have hS := Curve.good_over E Kalg (stage E Kalg false J)
  by_cases hp : P = 0
  · subst P
    have h := combo hS (row E J i.row) (pt J 0) c.den_sec c.num_sec
      Line.Section.one (Line.section_zero _) (by rw [den_zero, zero_mul, mul_zero, sub_self])
    rw [add_zero, mul_one, mul_zero, sub_zero] at h
    exact ⟨_, by rw [testAt_zero, c.encode_den E hi he], h⟩
  · obtain ⟨d,n⟩ := c.affine (J := J) hp
    have h := combo hS (row E J i.row) (pt J P) c.num_sec c.den_sec
      Line.Section.one (Line.Section.one.smul (c.value P))
      (by rw [d, n, Algebra.smul_def, one_mul, sub_self])
    rw [add_zero, mul_one, mul_smul_comm, mul_one] at h
    exact ⟨_, by rw [testAt_affine _ _ _ hp, map_sub, map_smul, c.encode_num E hi he,
      c.encode_den E hi he], h⟩

private theorem packet [EncodeAPI] [stage.GradeAPI]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.DivisorAPI] [Curve.PtAPI] [PMarkAPI]
    (E : Geo) (hi : i ∈ J) (he : i.color = .E)
    (P : ShaFiniteness.Algebraic E) {n : ℕ} (hn : pmarkPeriod P ∣ n) :
    ∃ g, (sectionsPK E J none).Sec (n • c.weight i - n • i.sq) g ∧
      c.testAt E i P ^ n = pmark E .E i.row P n * g := by
  obtain ⟨s,hs,h⟩ := c.pt_div hi he P
  have hw := (row_width E hi he).nsmul n
  obtain ⟨f,hf⟩ := decode_pmark (row_ok he) hn (Axis.support_row_subset hi) hw.rel
  change (n • (Curve.θ E).pull (row E J i.row - pt J P)).Iso _ at f
  change decode _ _ = f.val * (row E J i.row - pt J P).val (Curve.Z E) ^ n at hf
  have h' := (h.pow n).iso f
  rw [← hf] at h'
  have hp : i.sq ≤ c.weight i :=
    le_trans (by rw [two_smul]; exact le_add_of_nonneg_right (FMat.outer_nonneg _))
      (c.two_sq_le i)
  have hpk := h'.toPK ((c.width E hi he).nsmul n) hw (nsmul_le_nsmul_right hp n)
  rwa [encode_decode (hw.mem_realized (pmark_mem E (row_ok he) hn)), encode_pow, hs] at hpk

public theorem divisibility [EncodeAPI] [stage.GradeAPI] [Curve.CoordAPI]
    [Curve.ThetaAPI] [Curve.DivisorAPI] [Curve.PtAPI] [PMarkAPI] :
    Divisibility where
  bracket_div c E _ _ _ := diagonal c E
  pmark_div c E _ _ := packet c E

end OAI.NumberTheory.BSD.C15.PK.Weier
