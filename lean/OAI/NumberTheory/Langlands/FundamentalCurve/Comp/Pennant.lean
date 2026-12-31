module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Harbor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Recognizing any frame sectors

They are the pennants of the compact orbit. For this only use
a tiny boxed slot. Its image goes into the indicated neutral
summand; infinitesimally this says a tangent kernel contains
the annihilator of that summand. Since proper, it cannot
simultaneously contain the annihilator for any other sector.
Now tangent equivariance forces the sector assignment.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open MeasureTheory.Langlands
open ArithmeticIntersections Arith Tower Tower.Level _root_.Filter _root_.Topology

variable [HaveLevelContact] [HaveCompactArc]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
  {a : ℝ} {t : Tape B.P a} {l : t.Label L.K}
  (hl : L.IsTape l) {r : Nat.Primes}

omit [HaveLevelContact] [HaveCompactArc] [T.Valid] in
private lemma of_clear (X : B.R.N) {k : (B.R.ofN X).Cut}
    (h : (B.R.ofN X).Clear k) :
    ∃ b : L.unary.pred X, L.D.sub.incl b = k ∧ L.constants.mem b := by
  obtain ⟨U,rfl⟩ := (B.R.exists_sub_nGen_iff X k).mpr h
  refine ⟨L.unary.map U.incl ⊤, ?_, L.constants.map _ L.constants.top⟩
  change (B.R.nGen.map U.incl).push ⊤ = _
  rw [Mor.push_top]
  rfl

include hl

private lemma le_tan {w : NNReal} (e : B.P.Eval r) {k : (t.T w).Cut} (h : (t.T w).Clear k)
    (f : Profile L.K)
    (wtn : ∀ᶠ d in 𝓝[>] (0 : ℝ), e.gap (B.P.sp r (-d) 0 _ k) (l.spKernel r w (-d) 0 f) = 0) :
    k ≤ L.tanKernel (L.compactPt (some r) e).pt l w f := by
  obtain ⟨b,rfl,hb⟩ := of_clear (L := L) (hl.wire w) h
  rw [hl.tanKernel_eq_residue]
  let x := L.compactPt (some r) e
  have a := @evalRead_tangent B (by infer_instance) T _ L _ _ (some r) e
  change b ≤ x.residue _
  rw [← a.fixed hb]
  apply a.term_le (.var b) (.var (hl.kernel w f)) id (V := L.unary.pred)
  filter_upwards [wtn] with d h
  rw [Tape.Label.spKernel, ← hl.onWires.incl_kernel] at h
  exact gap_eq_zero.mp (((e.Q (-d) 0).gap_app (X := (t.T w).inB) _ _).trans h)

section
variable [Fintype L.K]

omit [HaveCompactArc] in
/-- At this thickness the marked incidence is also an incidence for
the profile kernel since the slot fits locally. -/
public theorem thinKernel (hr : r ∈ t.uses) (I : Box a) (g : L.K)
    (w : I.age * logPrime r ≤ 1) (d : ℝ) :
    l.spKernel r 1 (-d) 0 (I.bar (measurableSet_singleton g)) =
      ((B.P.reduce r (-d) 0).map (t.ev I 1)).pull (l.spCell r I 1 (-d) 0 {g}ᶜ) := by
  rw [Tape.Label.spKernel, hl.label.kernel_fit hl.tape zero_le_one (Box.bar_le_profile _),
    hl.label.slot_bar_self hl.tape]
  exact hl.tape.places.sp_pull hr _ (hl.tape.evR_epic hr w (-d) 0) _

private lemma coherent (hr : r ∈ t.uses) {s : B.P.Eval r → L.K}
    {K} (h : Marks l s K)
    (z : L.Z) (e e' : B.P.Eval r)
    (u : z • L.compactPt (some r) e = L.compactPt (some r) e') :
    s e' = z.2 * s e := by
  have link (I : Box a) (w : I.age * logPrime r < 1) (g : L.K) (e) :
      K (g * s e) ≤ L.tanKernel (L.compactPt (some r) e).pt l 1
        (I.bar (measurableSet_singleton g)) := by
    apply le_tan hl (w := 1) e (h.clear _)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (mul_pos I.band.lower_pos (sub_pos.mpr w)))] with d p d'
    change e.gap (B.P.sp r (-d) 0 (t.T 1) (K _)) (l.spKernel r 1 _ _ _) = 0
    rw [thinKernel hl hr I g w.le]
    exact h.incident I e g (le_of_lt p) d'
  have la := hl.tape.pos
  have lr : 0 < logPrime r := Real.log_pos (by exact_mod_cast r.prop.one_lt)
  let I : Box a := ⟨⟨0,a,la,by simp⟩, 1 / 2 / logPrime r, by positivity⟩
  have w : I.age * logPrime r < 1 := by
    rw [show I.age = _ from rfl, div_mul_cancel₀ _ lr.ne']; norm_num
  let J : Box a := ⟨I.band.shift z.1.toAdd,I.age,I.pos⟩
  have g : (I.bar (measurableSet_singleton (1:L.K))).right z =
      J.bar (measurableSet_singleton z.2) := by
    ext y
    rw [Profile.right_apply]
    have h : ((y*z⁻¹).1.toAdd ∈ I.band.region ∧ (y*z⁻¹).2 ∈ ({1}:Set L.K)) ↔
        y.1.toAdd ∈ J.band.region ∧ y.2 ∈ ({z.2}:Set L.K) := by
      simp [FBand.region,J,← sub_eq_add_neg, lt_sub_iff_add_lt, mul_inv_eq_one]
    by_cases hy : y.1.toAdd ∈ J.band.region ∧ y.2 ∈ ({z.2}:Set L.K)
    · rw [Box.bar_mem _ _ (h.mpr hy), Box.bar_mem _ _ hy]
    · rw [Box.bar_notMem _ _ (h.not.mpr hy), Box.bar_notMem _ _ hy]
  have first := link I w 1 e'
  rw [one_mul, ←u, show (z • L.compactPt (some r) e).pt = z • (L.compactPt (some r) e).pt from rfl,
    hl.contactLaws.tanKernel_smul _ _ zero_le_one, g] at first
  by_contra ne
  have top := sup_le first (link J w z.2 e)
  rw [h.pairwise ne,top_le_iff] at top
  have a' := hl.contactLaws.codim 1 zero_le_one (J.bar (measurableSet_singleton z.2))
  rw [← hl.contactLaws.rk_tanKernel _ zero_le_one,top,Sb.rk_top,
    Box.mass_bar,haarProb_real_singleton] at a'
  exact (mul_pos hl.tape.mult_pos (lt_min zero_lt_one (mul_pos J.mass_pos
    (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))))).ne ((sub_self _).symm.trans a')

end

set_option backward.isDefEq.respectTransparency.types false in
omit hl in
public theorem Framing.pennant {q : LieQuotient T.K} [Fintype q.G]
    {s : B.P.Eval r → q.G} (h : Framing q s) :
    ∃ u : Harbor (lie q) r, s = u.sea := by
  obtain ⟨_,_,_,_,t,hr,h⟩ := h
  let : Fintype (lie q).K := inferInstanceAs (Fintype q.G)
  obtain ⟨e⟩ := (inferInstance : Nonempty (B.P.Eval r))
  let x := (lie q).compactPt (some r) e
  let z : (lie q).Z := (1,s e)
  let u : Harbor (lie q) r := {
    x := z⁻¹ • x
    label := (((x.label_eq _).mpr ⟨_,rfl⟩).symm).trans (label_compactPt ..)
    pure w a := by
      have k := coherent t hr h (z * w * z⁻¹) e e (by
        change _ • x = x
        rw [mul_smul,mul_smul,a,smul_inv_smul])
      change s e = s e * w.2 * (s e)⁻¹ * s e at k
      simpa [mul_assoc] using k.symm }
  refine ⟨u, ?_⟩
  funext d
  obtain ⟨w,b⟩ := u.exists_z (label_compactPt (some r) d)
  rw [coherent t hr h (w * z⁻¹) e d ((mul_smul ..).trans b)]
  simp [Harbor.sea, ← b, u.pennant_self, z,mul_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
