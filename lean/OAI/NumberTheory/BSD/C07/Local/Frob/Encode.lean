module
import OAI.NumberTheory.BSD.AG.Unary.CurveProof
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Widths.Restrict
public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.C07.Local.Frob.Restrict
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Marker coefficients for the Frobenius test

Encodings of integral unary sections. By dilation a single finite-level
datum represents all sufficiently divisible levels; and every divided
marker is covered after a scalar rescaling. Also encode the integral probe,
obtaining a pair of binary pencil tests and their products expressed in
unary integral markers.
-/

@[expose] public section
noncomputable section

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Curve Horiz
open RankCircuits.EC (Geo Weight)

abbrev tag (x : ℝ) : Axis := ⟨.E, true, x⟩

variable {E : Geo} {x : ℝ} {m : ℕ}

abbrev modelBase (E : Geo) (J : Scope) := stage.base E Kalg false J

abbrev coord (E : Geo) (J : Scope) (x : ℝ) :
    Hom (stage E Kalg false J) (Curve E) :=
  stage.coord E Kalg false J (tag x)

abbrev place (E : Geo) (J : Scope) (x : ℝ) :=
  (modelBase E J).pair (coord E J x)

abbrev single (E : Geo) (x : ℝ) :=
  place E {tag x} x

def pack (x : ℝ) (m : ℕ) (t : Raw E Kalg) : MarkVal :=
  encode (stage.uLine E Kalg (tag x) m) ((single E x).val t)

lemma pack_pow (x : ℝ) (m : ℕ) (t : Raw E Kalg) (n : ℕ) :
    pack x (n*m) (t^n) = pack x m t ^ n := by
  rw [pack, pack, stage.uLine, mul_smul, map_pow, encode_pow]

lemma pack_smul (x : ℝ) (m : ℕ) (t : Raw E Kalg) (c : Kalg) :
    pack x m (c • t) = c • pack x m t := by
  rw [pack, pack, ← map_smul]
  rfl

section
variable {t : Raw E Kalg}

lemma On.single_sec (ht : On t m) (x : ℝ) :
    (stage.uLine E Kalg (tag x) m).Section ((single E x).val t) := by
  rw [← stage.pull_θOver_coordBase]
  exact ht.pull _

variable [ToSAPI]

lemma On.mem_pack (ht : On t m) (x : ℝ) :
    pack x m t ∈ sections E false (m • (tag x).sq) := by
  rw [← realized_uLine]
  exact encode_mem (ht.single_sec x)

lemma On.toS (ht : On t m) (x : ℝ) :
    toS E (tag x) m (pack x m t) = Curve.toSF E Kalg t :=
  (toS_encode (ht.single_sec x)).trans (stage.toSF_coordBase E Kalg (tag x) t)

lemma exists_pack {s : MarkVal} (hs : s ∈ sections E false (m • (tag x).sq)) :
    ∃ t : Raw E Kalg, On t m ∧ pack x m t = s := by
  rw [← realized_uLine] at hs
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp hs
  have ht := hf.pull (stage.axis _ _ _)
  rw [stage.pull_uLine_axis] at ht
  refine ⟨_,ht, ?_⟩
  change encode _ (((stage.axis _ _ _).comp (stage.coordBase ..)).val f) = _
  rw [stage.axis_comp_coordBase_singleton]
  rfl

end

/-! ## Dilation -/

lemma pluck_project {s : MarkVal} {J : Scope} (h : s.In J) (d : ℕ+) :
    pluck s d = pullM (d.val • projW J) s := by
  rw [← pullM_pluck .proj, ← pluck_pullM .proj, h.pullM_proj]

lemma pack_dilate [CubeAPI] [EncodeAPI]
    (x : ℝ) (m n : ℕ) (t : Raw E Kalg) :
    pack x (m*n^2) (dilate m n t) =
      pullM (n • projW {tag x}) (pack x m t) := by
  let J : Scope := {tag x}
  let r := coord E J x
  let p := stage.mul E Kalg false J (n : ℤ)
  let e : ((stage.uLine E Kalg (tag x) m).pull p).Iso
      (stage.uLine E Kalg (tag x) (m*n^2)) :=
    ⟨Units.map r.val.toMonoidHom (scaleUnit E n) ^ m, by
      unfold p stage.uLine
      rw [Line.nsmul_pull, ← Line.pull_comp, stage.coord_comp_mul, natCast_zsmul]
      exact scale_pull r m n⟩
  have he : (e.val (stage.kOrigin E false J) : Kalg) = 1 := by
    have hz : r (stage.kOrigin E false J) = 0 :=
      stage.coord_origin (R := LR.of Kalg) (RingHom.id Kalg)
    change (scaleUnit E n).val (r (stage.kOrigin E false J)) ^ m = _
    rw [hz, (scale_spec E n).rigid, one_pow]
  have hv : (single E x).val (dilate m n t) = e.val * p.val ((single E x).val t) := by
    ext R q
    change dilate m n t (single E x q) =
      (scaleUnit E n).val (r q)^m * t (single E x (p q))
    rw [dilate_apply]
    have hq : r (p q) = n • r q := by
      unfold r p coord
      rw [stage.coord_mul, natCast_zsmul]
    change _ = _ * t (_, r (p q))
    rw [hq]
    rfl
  rw [pack, hv, encode_iso, he, one_smul, pack,
    ← encode_sub (AGSubst.proj.nsmul n) (FMat.In.proj.2.smul n), stage.sub_nsmul_projW]

/-! ## Integral models for divided markers -/

variable {A : ValuationSubring Kalg}

abbrev wrap (x : ℝ) (m : ℕ) (t : Raw E A) :=
  pack x m (extend A.subtype t)

lemma lift_integral [MonomialAPI] [ThetaAPI]
    {t : Raw E Kalg} (ht : On t m) (A : ValuationSubring Kalg) :
    ∃ (c : Kalg) (u : Raw E A), c ≠ 0 ∧ On u m ∧ extend A.subtype u = c • t := by
  let f := (monBasis E Kalg m).repr ⟨t,ht⟩
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (⇑f)
  choose a ha using hb
  refine ⟨A.subtype b, ∑ i, a i • monOver E (Spec A) m i, ?_, ?_, ?_⟩
  · intro h
    exact nonZeroDivisors.ne_zero b.property (Subtype.ext h)
  · exact (m • theta E A).sections.sum_mem fun i _ =>
      (section_monOver _ _ i.property).smul _
  · have he : ∑ i, f i • monOver E (Spec Kalg) m i = t := by
      rw [← monBasis_sum]
      unfold f
      rw [Module.Basis.sum_repr]
    conv => rhs; arg 2; rw [← he]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change algebraMap A Kalg (a i) • monOver E (Spec Kalg) m i = _
    rw [ha, ← mul_smul]
    rfl

lemma On.mem_wrap [ToSAPI] [MarkAPI] {t : Raw E A} (ht : On t m) (x : ℝ) :
    wrap x m t ∈ marks E (m • (tag x).sq) :=
  sections_le_marks _ _ _ ((ht.extend _).mem_pack x)

open Lit Filter

/-- An integral unary model for a multiplier. At each sufficiently divisible
level, the multiplier is encoded by a theta section whose affine restriction
is the given polynomial. -/
def Form (x : ℝ) (w : ℚ) (f : ℕ+ → MarkVal) (z : ℕ+ → Patch E A) : Prop :=
  ∀ᶠ D in dlarge, ∃ t : Raw E A, On t (powerNat w D) ∧
    Rep t (z D) ∧ wrap x (powerNat w D) t = f D

section
variable [CubeAPI] [EncodeAPI] [MonomialAPI] [Smooth E A]

lemma On.form {t : Raw E A} (ht : On t m) (x : ℝ) :
    Form x m (pluck (wrap x m t)) (fun D => poly (Frob.dilate m (D.val/1) t)) := by
  apply Eventually.of_forall
  intro D
  dsimp only
  rw [Rat.cast_natCast, powerNat_natCast, Nat.div_one]
  refine ⟨_,ht.dilate D,(ht.dilate D).rep,?_⟩
  rw [pluck_project (s:=wrap x m t) (J := {tag x}) (encode_in _ _), wrap, extend_dilate, K, pack_dilate]

lemma exists_form [MarkAPI] [ToSAPI] [ThetaAPI] [OKAPI]
    {s : MarkVal} {w : ℚ} (hw : 0 ≤ w)
    (hr : RawWidth true (w • (tag x).sq))
    (hs : s ∈ marks E (w • (tag x).sq)) :
    ∃ (c : Kalg) (z : ℕ+ → Patch E A), c ≠ 0 ∧ Form x w (pluck (c • s)) z := by
  obtain ⟨d,hd,hd'⟩ := ((ok_pluck hr hs).mem.and (eventually_powerNat_cast hw)).exists
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm _ w,
    ← hd', Nat.cast_smul_eq_nsmul] at hd
  obtain ⟨t,ht,e⟩ := exists_pack hd
  obtain ⟨c,u,hc,hu,eu⟩ := lift_integral ht A
  let m := powerNat w d
  let J : Scope := {tag x}
  have hcs : (c • s).In J :=
    in_of_mem_sections ((marks E _).smul_mem c hs)
      ((FMat.In.sq (Finset.mem_singleton_self _)).smul _)
  have hmark : pack x m (extend A.subtype u) = pullM (d.val • projW J) (c • s) := by
    rw [← pluck_project hcs, eu, pack_smul, e, map_smul, Pi.smul_apply]
  refine ⟨c,fun D => poly (dilate m (D.val/d.val) u), hc, ?_⟩
  unfold Form
  filter_upwards [dlarge_dvd d.pos, eventually_powerNat_cast hw] with D hdv hh

  let n := D.val/d.val
  have hn : d.val*n = D.val := Nat.mul_div_cancel' hdv
  have hp : powerNat w D = m*n^2 := by
    apply Nat.cast_injective (R:=ℚ)
    unfold m
    rw [Nat.cast_mul, hh, hd', mul_assoc, ← Nat.cast_mul, K, K, ← mul_pow, hn]
  rw [hp]
  refine ⟨_,hu.dilate n,(hu.dilate n).rep,?_⟩
  rw [wrap, extend_dilate, pack_dilate, hmark, pluck_project hcs,
    pullM_pullM (RatBlock.proj.nsmul _) (RatBlock.proj.nsmul _),
    smul_mul_assoc, mul_smul_comm, show projW J * projW J = _ from FMat.In.proj.1.proj_mul,
    ← mul_smul, hn]
end

/-! ## Encoding the probe -/

private lemma pack_resize [EncodeAPI] (m : ℕ) (t : Raw E Kalg)
    {J : Scope} (hx : tag x ∈ J) :
    encode (m • (θ E).pull (coord E J x)) ((place E J x).val t) = pack x m t := by
  let i := tag x
  let r := stage.resize E Kalg false J {i}
  have hi := Finset.mem_singleton_self i
  have hr : (coord E {i} x).comp r = coord E J x := stage.coord_comp_resize hi
  have hp : (single E x).comp r = place E J x := by
    rw [place, ← hr]
    rfl
  rw [← hp, ← hr, Line.pull_comp, ← Line.nsmul_pull]
  refine (encode_resize J _ ((single E x).val t)).trans ?_
  exact ((encode_in _ _).mono (Finset.singleton_subset_iff.mpr hx)).pullM_proj

def ray (b : Bool) (x y : ℝ) :=
  testSum b (tag x).row (tag y).row

lemma ray_row (b : Bool) (x y : ℝ) {t} :
    AGRow t .E (ray b x y) := by
  cases b
  · exact (tag x).agRow.sub (tag y).agRow
  · exact (tag x).agRow.add (tag y).agRow

lemma ray_support (b : Bool) (x y : ℝ) :
    (ray b x y).support ⊆ {tag x, tag y} := by
  have h : (tag x).row.support ∪ (tag y).row.support ⊆ {tag x, tag y} := by
    rw [Axis.support_row, Axis.support_row, Finset.singleton_union]
  cases b
  · exact Finsupp.support_sub.trans h
  · exact Finsupp.support_add.trans h

def diag (x y : ℝ) (a d : ℚ) : Width :=
  a • (tag x).sq + d • (tag y).sq

lemma diag_nat (x y : ℝ) (a d : ℕ) :
    diag x y a d = a • (tag x).sq + d • (tag y).sq := by
  rw [diag, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

lemma diag_add (x y : ℝ) (a d a' d' : ℚ) :
    diag x y a d + diag x y a' d' = diag x y (a+a') (d+d') := by
  rw [diag, diag, diag, add_smul, add_smul, add_add_add_comm]

def testWidth (b : Bool) (x y : ℝ) : Width :=
  (2 : ℕ) • FMat.outer (ray b x y)

private lemma ray_coord (E : Geo) (b : Bool) (J : Scope) (x y : ℝ) :
    (stage.row E Kalg.I false J .E (ray b x y) :
        Hom (stage E Kalg false J) (Curve E)) =
      testSum b (coord E J x) (coord E J y) := by
  rw [coord, coord, ← stage.row_axis (u:=Kalg.I), ← stage.row_axis (u:=Kalg.I)]
  cases b
  · exact stage.row_sub (tag x).agRow (tag y).agRow
  · exact stage.row_add (tag x).agRow (tag y).agRow

lemma Probe.marks [EncodeAPI] [stage.GradeAPI] [MarkAPI] {b : Bool}
    (P : Probe E A b) (x y : ℝ) :
    ∃ f g : Bool → MarkVal,
      (∀ j, f j ∈ marks E (testWidth b x y)) ∧
      (∀ i, g i ∈ marks E (diag x y 4 4 - testWidth b x y)) ∧
      ∀ i j, g i * f j =
        ∑ k, wrap x 4 (P.part i j k) * wrap y 4 (P.tail k) := by
  let J : Scope := {tag x, tag y}
  let X := coord E J x
  let Y := coord E J y
  let L := (2:ℕ) • (θ E).pull (testSum b X Y)
  let R := (4:ℕ) • (θ E).pull X
  let S := (4:ℕ) • (θ E).pull Y
  let u := (Spec.map A.subtype).comp (modelBase E J)
  let v := Probe.grid u X Y
  have hx : tag x ∈ J := by simp [J]
  have hy : tag y ∈ J := by simp [J]
  have hl : HasWidth L (testWidth b x y) := by
    unfold L X Y
    rw [← ray_coord]
    exact HasWidth.two_row E (ray_row ..) (ray_support ..)
  have hm : HasWidth (R+S) (diag x y 4 4) := by
    rw [show (4:ℚ) = (4:ℕ) by norm_num, diag_nat]
    exact ((HasWidth.coord E false hx).nsmul _).add ((HasWidth.coord E false hy).nsmul _)

  refine ⟨fun j => encode L (v.val (P.f j)), fun i => encode (R+S-L) (v.val (P.g i)),
    fun j => sections_le_marks _ _ _ (hl.encode_mem (P.grid_first u X Y j)),
    fun i => sections_le_marks _ _ _ ((hm.sub hl).encode_mem (P.grid_last u X Y i)),
    fun i j => ?_⟩
  rw [← encode_mul, sub_add_cancel, P.grid_split, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [encode_mul, wrap, wrap, ← pack_resize _ _ hx, ← pack_resize _ _ hy]

  rfl

/-! ## Ordinary unary expansions at complex points -/

variable [MonomialAPI] [CoordAPI] [PtAPI]

lemma Rep.sF {s : Raw E Kalg} {r : Patch E Kalg} (h : Rep s r) (hs : On s m) :
    toSF E Kalg s = ∑ i : Weight m, (algebraMap Kalg ℂ (Air.wtCoeff i r)) •
      (ShaFiniteness.basisS E m i).val := by
  rw [← h.expand hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, toSF_monOver]
  rfl

lemma Rep.expand_wrap [ToSAPI] [ThetaAPI] {t : Raw E A} {z : Patch E A}
    (h : Rep t z) (ht : On t m) (x : ℝ)
    {n k : ℕ} (hk : m+n=k) (j : Weight n) :
    ∑ i : Weight k,
      (algebraMap Kalg ℂ (A.subtype (Air.wtCoeff i (z * Air.mon j)))) •
        (ShaFiniteness.basisS E k i).val =
      toS E (tag x) m (wrap x m t) * (ShaFiniteness.basisS E n j).val := by
  subst k
  rw [wrap, (ht.extend _).toS x, ← toSF_monOver E Kalg j, ← map_mul,
    ((h.extend A.subtype).mul (Rep.monomial j)).sF
      ((ht.extend _).mul (section_monOver _ _ j.property))]
  simp only [← Air.wtCoeff_map A.subtype, map_mul, Air.map_mon]

end OAI.NumberTheory.BSD.C07.Frob
