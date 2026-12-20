module

public import OAI.NumberTheory.BSD.AG.PMark.Defs
import OAI.NumberTheory.BSD.AG.PMark.Local
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
import OAI.NumberTheory.BSD.AG.Metric.TurnBridge
import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.BSD.AG.WidthRR.API
import OAI.NumberTheory.BSD.AG.Jet.Koszul
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Space.QCS
import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.Widths.Scale

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Triangle

open RankCircuits.EC (Geo Pt)
open FMat Curve
open scoped ComplexOrder

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

/-! ### Raw geometry -/

variable {E : Geo}

private theorem powered_near [CoordAPI] [ThetaAPI] [GeometryAPI]
    {S : Space} (base : Hom S (Spec Kalg)) {x y z : Hom S (Curve E)}
    {m n k : ℕ} (a b : ℤ)
    (hz : m ≠ 0 → n ≠ 0 → z = a • x + b • y) (hk : m+n ≤ k) :
    Near (m • (θ E).pull x) (x.val (Z E) ^ m)
      (n • (θ E).pull y) (y.val (Z E) ^ n)
      (k • (θ E).pull z) (z.val (Z E) ^ k) := by
  rcases eq_or_ne m 0 with rfl|hm
  · refine ⟨⊤, fun _ _ _ _ _ => trivial, Comb.pull ?_ _⟩
    rw [zero_smul, pow_zero]
    exact ⟨_, by rw [sub_zero]; exact (section_pull_Z z).pow k,
      0, Line.section_zero _, by rw [one_mul, mul_zero, add_zero]⟩
  rcases eq_or_ne n 0 with rfl|hn
  · refine ⟨⊤, fun _ _ _ _ _ => trivial, Comb.pull ?_ _⟩
    rw [zero_smul, pow_zero]
    exact ⟨0, Line.section_zero _, _, by rw [sub_zero]; exact (section_pull_Z z).pow k,
      by rw [one_mul, mul_zero, zero_add]⟩
  have g := good_spec E Kalg
  have := GeometryAPI.qcs g
  have := GeometryAPI.qcs (g.prod (Curve E))
  exact near_curve (fun _ _ => QCS.affine_basis) base x y z a b (hz hm hn) hk

private def Factors {S : Space} (A : Line S) (a : Val S) (B : Line S) (b : Val S) : Prop :=
  ∃ u, (B-A).Section u ∧ b = a*u

private theorem powered_div [DivisorAPI] [CoordAPI] [ThetaAPI]
    {S : Space} (base : Hom S (Spec Kalg)) {x y : Hom S (Curve E)}
    (n : ℕ) (f : Hom (Curve.over E (Spec Kalg)) (Curve E))
    (h0 : f.comp (origin E (Spec Kalg)) = 0)
    (hy : n ≠ 0 → y = f.comp (base.pair x)) :
    Factors (n • (θ E).pull x) (x.val (Z E) ^ n)
      (n • (θ E).pull y) (y.val (Z E) ^ n) := by
  rcases eq_or_ne n 0 with rfl|hn
  · rw [zero_smul, pow_zero]
    exact ⟨_, by rw [sub_zero]; exact (section_pull_Z y).pow 0, by rw [one_mul]⟩
  have hz : (origin E (Spec Kalg)).val (f.val (Z E)) = 0 := by
    change (f.comp _).val (Z E) = 0
    rw [h0]
    ext
    exact Z_eq_zero.mpr rfl
  obtain ⟨u,hu,eq⟩ := divide_Z (good_spec E _) (section_pull_Z f) hz
  let j := base.pair x
  rw [hy hn]
  refine ⟨j.val u ^ n, ?_, ?_⟩
  · have := hu.pull j
    rw [Line.sub_pull] at this
    rw [← smul_sub]
    exact this.pow n
  · change j.val (f.val (Z E)) ^ n = _
    rw [eq, map_mul, mul_pow]
    rfl

private theorem Factors.change {S : Space} {A A' B B' : Line S} {a b : Val S}
    (h : Factors A a B b) (i : A.Iso A') (j : B.Iso B') :
    Factors A' (i.val*a) B' (j.val*b) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨(j.val*u)*i.symm.val, ?_, ?_⟩
  · simpa only [sub_add_sub_cancel] using (j.isSection.mul hu).mul i.symm.isSection
  · rw [mul_comm _ i.symm.val, mul_mul_mul_comm i.val, i.val_mul_symm, one_mul,
      mul_left_comm j.val]

/-! ### Transfer via width dictionary -/

variable {J : Scope}
local notation "X" => stage E Kalg false J

/-- Marker in width W represented up to line isomorphism
by the given geometric section. -/
private def Rep (W : Width) (m : MarkVal) (A : Line X) (a : Val X) : Prop :=
  A.Section a ∧ ∃ L : Line X, HasWidth L W ∧
    ∃ i : A.Iso L, encode L (i.val*a) = m

/-- Single-open containment extends globally in a positive window
(acyclicity of the overlap-cost residual). -/
private theorem window [stage.WidthRR]
    {A B C : Line X} {a b c : Val X} {W : Width}
    (h : HasWidth (C-A-B) W) (hp : W.PD J)
    (ha : A.Section a) (hb : B.Section b) (hc : C.Section c) (hn : Near A a B b C c) :
    Comb A a B b C c := by
  have ac : (C-A-B).Acyclic :=
    h.rel.iso.acyclic_iff.mpr (stage.line_acyclic E _ h.raw hp (.inl Kalg.I_sq))
  obtain ⟨U,hU,f,hf,g,hg,eq⟩ := hn
  rw [← Line.sub_pull] at hf hg
  have cov (p : Point X) (hp : IsField p.R) :
      a p.x = 0 → b p.x = 0 → p ∈ U := by
    let := hp.toField
    exact hU p.R p.x
  obtain ⟨f',g',hf',hg',eq'⟩ := koszul_open hc ha hb (ac 0) cov hf hg eq
  exact ⟨f',hf',g',hg',eq'⟩

private theorem encode_term {A B : Line X} (a u : Val X) :
    encode B (a*u) = encode A a * encode (B-A) u := by
  rw [← encode_mul, add_sub_cancel]

variable {U V T W : Width} {m n o : MarkVal} {A B C : Line (stage E Kalg false J)} {a b c : Val (stage E Kalg false J)}

section
variable [EncodeAPI] [stage.GradeAPI]

private theorem Rep.scaling (ha : Rep U m A a) (hb : Rep V n B b) (h : Factors A a B b) :
    ∃ r ∈ sections E false (V-U), n = m*r := by
  obtain ⟨-, A', hA, i, rfl⟩ := ha
  obtain ⟨-, B', hB, j, rfl⟩ := hb
  obtain ⟨u,hu,eq⟩ := h.change i j
  exact ⟨_, (hB.sub hA).encode_mem hu, by rw [eq]; exact encode_term ..⟩

private theorem Rep.triangle [stage.WidthRR]
    (ha : Rep U m A a) (hb : Rep V n B b) (hc : Rep T o C c)
    (h : Near A a B b C c)
    (hw : RawWidth false W) (hpd : (W - U - V).PD J)
    {r : MarkVal} (hr : r ∈ sections E false (W-T)) :
    ∃ r₁ ∈ sections E false (W-U), ∃ r₂ ∈ sections E false (W-V),
      o*r = m*r₁ + n*r₂ := by
  obtain ⟨ha, A', hA, i, rfl⟩ := ha
  obtain ⟨hb, B', hB, j, rfl⟩ := hb
  obtain ⟨hc, C', hC, k, rfl⟩ := hc
  let L := stage.line E Kalg.I false J W
  have hL : HasWidth L W := .line E hw (by
    simpa using (hpd.supp.add hB.scope).add hA.scope)
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp ((hL.sub hC).mem_realized hr)
  have hfc : L.Section (f*(k.val*c)) := by
    simpa using hf.mul (k.transport hc)
  obtain ⟨u,hu,v,hv,eq⟩ := window ((hL.sub hA).sub hB) hpd
    (i.transport ha) (j.transport hb) hfc
    (((h.change i j).times k.isSection).times hf)
  refine ⟨_, (hL.sub hA).encode_mem hu, _, (hL.sub hB).encode_mem hv, ?_⟩
  rw [← encode_term, ← encode_term, ← encode_term, ← map_add, ← eq, mul_comm f]

end

private theorem pmark_rep [EncodeAPI] [PMarkAPI] [ThetaAPI]
    {d : Color} {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : AGRow false d v) (hj : v.support ⊆ J) (hn : pmarkPeriod P ∣ n) :
    Rep (n • outer v) (pmark E d v P n)
      (n • (θ _).pull (pmarkRow E false J d v P))
      ((pmarkRow E false J d v P).val (Z _) ^ n) := by
  have hL := HasWidth.line E (hv.outer.nsmul n) ((In.outer hj).smul _)
  obtain ⟨i,eq⟩ := decode_pmark hv hn hj hL.rel
  exact ⟨(section_pull_Z _).pow _, _, hL, i, by
    rw [← eq]
    exact encode_decode (hL.mem_realized (pmark_mem E hv hn))⟩

/-! ### Row identities -/

private theorem defined_of_period {P : Pt} {n : ℕ} (hn : pmarkPeriod P ∣ n) (hn' : n ≠ 0) :
    P ∈ ShaFiniteness.Defined E ShaFiniteness.alg := by
  have : NeZero (addOrderOf P) :=
    ⟨(addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_pmarkPeriod hn (Nat.pos_of_ne_zero hn'))).ne'⟩
  exact ShaFiniteness.grid_algebraic E (addOrderOf P)
    (RankCircuits.EC.mem_grid.mpr (addOrderOf_nsmul_eq_zero P))

variable {P Q : Pt} {d : Color} {v w : MarkRow}

private theorem eval_def {R : LR} (x : X R) :
    pmarkRow E false J d v P x =
      stage.row E Kalg.I false J d v x -
        (Curve (d.geo E)).map x.1 (ofPtAt _ ShaFiniteness.alg P) := rfl

private theorem row_add (hv : AGRow false d v) (hw : AGRow false d w)
    (hP : P ∈ ShaFiniteness.Defined (d.geo E) ShaFiniteness.alg) (hQ : Q ∈ ShaFiniteness.Defined (d.geo E) ShaFiniteness.alg) :
    pmarkRow E false J d (v+w) (P+Q) =
      pmarkRow E false J d v P + pmarkRow E false J d w Q := by
  have hpq : ofPtAt (d.geo E) ShaFiniteness.alg (P+Q) =
      ofPtAt _ ShaFiniteness.alg P + ofPtAt _ ShaFiniteness.alg Q := by
    rw [ofPtAt_def ((ShaFiniteness.Defined _ _).add_mem hP hQ), ofPtAt_def hP, ofPtAt_def hQ,
      ← map_add]
    rfl
  apply Hom.ext
  intro R x
  rw [Hom.add_apply, eval_def, eval_def, eval_def, hpq, Space.map_add, stage.row_add hv hw,
    Hom.add_apply, add_sub_add_comm]

private theorem row_zsmul (hv : AGRow false d v)
    (hP : P ∈ ShaFiniteness.Defined (d.geo E) ShaFiniteness.alg) (a : ℤ) :
    pmarkRow E false J d (a • v) (a • P) = a • pmarkRow E false J d v P := by
  have hap : ofPtAt (d.geo E) ShaFiniteness.alg (a • P) = a • ofPtAt _ ShaFiniteness.alg P := by
    rw [ofPtAt_def ((ShaFiniteness.Defined _ _).zsmul_mem hP a), ofPtAt_def hP, ← map_zsmul]
    rfl
  apply Hom.ext
  intro R x
  rw [Hom.zsmul_apply, eval_def, eval_def, hap, Space.map_zsmul, stage.row_zsmul hv,
    Hom.zsmul_apply, smul_sub]

private theorem turn_through {R : LR} (f : Kalg →+* R) (p : Curve auxCurve (LR.of Kalg)) :
    (Curve auxCurve).map f (turn (LR.of Kalg) Kalg.I p) =
      turn R (f Kalg.I) ((Curve auxCurve).map f p) :=
  through_turn Kalg.I_sq p f

section
variable [PtAPI]

private theorem map_ofPtAt (hP : P ∈ ShaFiniteness.Defined auxCurve ShaFiniteness.alg) :
    (Curve auxCurve).map (S := LR.of ℂ) ShaFiniteness.alg.val.toRingHom (ofPtAt _ ShaFiniteness.alg P) =
      ofPt auxCurve P := test_ofPtAt hP

private theorem turn_ofPtAt [CoordAPI] [TurnAPI]
    (hP : P ∈ ShaFiniteness.Defined auxCurve ShaFiniteness.alg) (ht : turnPt P ∈ ShaFiniteness.Defined auxCurve ShaFiniteness.alg) :
    ofPtAt auxCurve ShaFiniteness.alg (turnPt P) = turn (LR.of Kalg) Kalg.I (ofPtAt _ ShaFiniteness.alg P) := by
  apply map_injective (S := LR.of ℂ) _ ShaFiniteness.alg.val.toRingHom.injective
  rw [turn_through, map_ofPtAt ht, map_ofPtAt hP]
  exact ofPt_turnPt _

private theorem row_turn [CoordAPI] [TurnAPI] (hv : AGRow false .M v)
    (hP : P ∈ ShaFiniteness.Defined auxCurve ShaFiniteness.alg) (ht : turnPt P ∈ ShaFiniteness.Defined auxCurve ShaFiniteness.alg)
    {R : LR} (x : X R) :
    pmarkRow E false J .M (Complex.I • v) (turnPt P) x =
      turn R (x.1 Kalg.I) (pmarkRow E false J .M v P x) := by
  rw [eval_def, eval_def, stage.row_I hv (.inl Kalg.I_sq),
    stage.rot_apply Kalg.I_sq]
  erw [turn_ofPtAt hP ht, turn_through, map_sub]
  rfl

end

private def twist : Hom (Curve.over auxCurve (Spec Kalg)) (Curve auxCurve) :=
  rot (algebraMap _ (O _) Kalg.I) (Hom.snd ..)

private theorem twist_apply {R : LR} (x : Curve.over auxCurve (Spec Kalg) R) :
    twist x = turn R (x.1 Kalg.I) x.2 :=
  rot_apply (u := algebraMap _ _ Kalg.I)
    (by rw [← map_pow, Kalg.I_sq, map_neg, map_one]) (Hom.snd ..) _

private theorem twist_zero : twist.comp (origin auxCurve (Spec Kalg)) = 0 := by
  apply Hom.ext
  intro R x
  rw [Hom.comp_apply, twist_apply, origin_apply, map_zero]
  rfl

/-! ### Assembly -/

variable [PMarkAPI] [EncodeAPI] [stage.GradeAPI]
variable [PtAPI] [CoordAPI] [TurnAPI] [ThetaAPI] [GeometryAPI] [DivisorAPI]

public theorem triangle [stage.WidthRR] : PMarkTriangle where
  pmark_scaling E _ v P n hv hn a := by
    apply (pmark_rep hv Finset.Subset.rfl hn).scaling
      (pmark_rep (hv.zsmul a) Finsupp.support_smul ((pmarkPeriod_zsmul_dvd P a).trans hn))
    apply powered_div (stage.base ..) n (a • Hom.snd ..)
    · exact Hom.ext _ _ fun _ => smul_zero a
    · intro hn'
      rw [row_zsmul hv (defined_of_period hn hn') a]
      exact Hom.ext _ _ fun _ => rfl
  pmark_turn E v P n hv hn := by
    have hn' := (pmarkPeriod_turn_dvd P).trans hn
    apply (pmark_rep hv Finset.Subset.rfl hn).scaling
      (pmark_rep hv.I_smul Finsupp.support_smul hn')
    apply powered_div (stage.base ..) n twist twist_zero
    intro h
    apply Hom.ext
    intro R x
    rw [row_turn hv (defined_of_period hn h) (defined_of_period hn' h)]
    exact (twist_apply (R := R) (x.1, pmarkRow E false v.support .M v P x)).symm
  pmark_triangle E d J _ _ _ _ _ _ _ _ _ _ h₁ h₂ hj₁ hj₂ hn₁ hn₂ hn a b hv hP hdepth hw hpd _ hr := by
    subst_vars
    refine Rep.triangle (pmark_rep h₁ hj₁ hn₁) (pmark_rep h₂ hj₂ hn₂)
      (pmark_rep ((h₁.zsmul a).add (h₂.zsmul b))
        (Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans hj₁) (Finsupp.support_smul.trans hj₂))) hn)
      ?_ hw hpd hr
    refine powered_near (stage.base ..) a b ?_ hdepth
    intro hn₁' hn₂'
    have hP₁ := defined_of_period (E := d.geo E) hn₁ hn₁'
    have hP₂ := defined_of_period (E := d.geo E) hn₂ hn₂'
    rw [row_add (h₁.zsmul a) (h₂.zsmul b) ((ShaFiniteness.Defined _ _).zsmul_mem hP₁ a)
      ((ShaFiniteness.Defined _ _).zsmul_mem hP₂ b), row_zsmul h₁ hP₁, row_zsmul h₂ hP₂]

end OAI.NumberTheory.BSD.AG.Triangle
