module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
# Constructing a calibration by smooth integration

Transport integration to compactly supported Betti, using the smooth
period isomorphism. Its normalization on the line follows from the
fundamental theorem of calculus, with the smooth period identified with
the change-of-coefficients image of our singular generator by relative
cohomology and the connecting map.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

open Function Set _root_.Topology Topology Filter Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y} (o : A.Orientation) (p : B.Orientation)

private lemma exists_flux :
    ∃ φ : CompactBetti X ℂ →ₗ[ℂ] ℂ, ∀ a, A.HoldsCompact a →
      φ (A.periodCompact a) = o.integral a := by
  choose rep hr he using A.periodCompact_rep
  let f : CompactBetti X ℂ → ℂ := fun x => o.integral (rep x)
  have key (x) (a) (ha : A.HoldsCompact a) (e : A.periodCompact a = x) :
      f x = o.integral a := by
    obtain ⟨b,hb,eb⟩ := (A.periodCompact_eq_zero_iff ((hr x).sub ha)).mp (by simp [e,he])
    exact sub_eq_zero.mp (by rw [← map_sub, ← eb, o.integral_d hb])
  have add (x y) : f (x+y) = f x + f y :=
    (key _ _ ((hr x).add (hr y)) (by simp [he])).trans (map_add _ _ _)
  have smul (z : ℂ) (x) : f (z • x) = z • f x :=
    (key _ _ ((hr x).smul z) (by simp [he])).trans (map_smul _ _ _)
  exact ⟨⟨⟨f,add⟩,smul⟩,fun a h => key _ a h rfl⟩

/-- Integration transported to Betti via periods. -/
def flux : CompactBetti X ℂ →ₗ[ℂ] ℂ := o.exists_flux.choose

lemma flux_period {a} (ha : A.HoldsCompact a) :
    o.flux (A.periodCompact a) = o.integral a :=
  o.exists_flux.choose_spec _ ha

lemma flux_per {a} (ha : A.dRCompact.Cycle a) :
    o.flux (A.perCompact (A.dRCompact.cl a ha)) = o.integral a.val.val := by
  rw [← periodCompact_val, o.flux_period (A.holdsK_val ha)]

private lemma flux_push {f : X → Y} (w : A.Window B f) (s : ℤ)
    (h : ∀ x, o.SignedAt p f x s) (a : CompactBetti X ℂ) :
    p.flux (bCompactPush w.openEmbedding ℂ a) = s • o.flux a := by
  obtain ⟨_,ha,rfl⟩ := A.periodCompact_rep a
  rw [← w.periodCompact_push ha, p.flux_period (w.push_holdsCompact ha),
    o.flux_period ha, o.integral_push_signed p w h ha.test, Int.cast_smul_eq_zsmul]

private lemma flux_seed [Subsingleton X] (x : X) :
    o.flux ((compactFull X ℂ).H (bOne X ℂ)) = 1 := by
  rw [← A.per_one, ← A.perCompact_full, DG.Hom.H_cl, flux_per,
    o.integral_subsingleton x]
  exact map_one _

private lemma flux_outer (a : CompactBetti X ℂ) (b : CompactBetti Y ℂ) :
    (o.prod p).flux ((compactOuter X Y ℂ).H a b) = o.flux a * p.flux b := by
  obtain ⟨x,rfl⟩ := A.perCompact_bijective.2 a
  obtain ⟨y,rfl⟩ := B.perCompact_bijective.2 b
  obtain ⟨x,hx,rfl⟩ := A.dRCompact.exists_cl x
  obtain ⟨y,hy,rfl⟩ := B.dRCompact.exists_cl y
  rw [← perCompact_outer,DG.Pair.H_cl,flux_per,flux_per,flux_per]
  exact o.integral_prod p (A.dRCompact_test x) (B.dRCompact_test y)

/-! ### Normalization on the line -/

private lemma eval_per (x : X) (a : A.dR) (ha : A.dR.Cycle a) :
    bAtPt x (A.per (A.dR.cl a ha)) = A.scalar a.val x := by
  have h := A.smooth_const A (c := x)
  have e : (A.dRPull A h).H (A.dR.cl a ha) = A.scalar a.val x • A.dR.cl 1 A.dR_cycle_one := by
    rw [DG.Hom.H_cl, ← DG.cl_smul]
    exact DG.cl_congr (A.dR_ext (A.pull_const A x a.val))
  have q := congrArg (fun y => bAtPt x (A.per y)) e
  simpa only [per_dRPull,bAtPt_bPull,per_smul,per_one,bAtPt_smul,bAtPt_bOne,smul_eq_mul,mul_one] using q

/-- If smooth and singular cochains have differentials supported
in s and agree in the complement's cohomology, compare differentials. -/
private lemma per_edgeboundary {s : Set Y} {i : X → Y}
    (hi : A.Smooth B i) (he : IsOpenEmbedding i) (hr : range i = sᶜ)
    (a : B.dR) (b : B.dRIn s) (e : B.dR.d a = b.val) (hb : (B.dRIn s).Cycle b)
    (u : Co Y ℂ) (v : CoIn s ℂ) (e' : (Co Y ℂ).d u = v.val) (hv : (CoIn s ℂ).Cycle v)
    (matchup : ∀ hx hy, A.per (A.dR.cl (A.dRPull B hi a) hx) =
      (Co X ℂ).cl (Sing.pull he.continuous ℂ u) hy) :
    B.perK _ ((B.dRIn s).cl b hb) = (CoIn s ℂ).cl v hv := by
  have hp : 𝓟 (range i) ≤ outside s := principal_mono.mpr hr.subset
  have hx : A.dR.Cycle (A.dRPull B hi a) := by
    rw [DG.Cycle,DG.Hom.d_apply₀,e]
    exact A.dRPull_dRKι_zero B hi hp b
  have hy : (Co X ℂ).Cycle (Sing.pull he.continuous ℂ u) := by
    rw [DG.Cycle,DG.Hom.d_apply₀,e']
    exact pull_kι_zero he.continuous hp v
  have Eq : (A.dRKRel B hi hp).H ((B.dRIn s).cl b hb) =
      -(A.dRPull B hi).fiberIn.H (A.dR.cl _ hx) := by
    rw [DG.Hom.H_cl,DG.Hom.H_cl, ← DG.cl_neg,DG.cl_eq]
    exact ⟨(a,0), by rw [dRKRel_apply]; ext <;> simp [e]⟩
  apply (show (kRel hi.continuous hp ℂ).QI from kRel_qi_open he hr ℂ).1
  rw [A.kRel_perK B hi hp,Eq,map_neg,perRel_fiberIn, matchup hx hy,
    kRel_d he.continuous hp u v e' hv hy]

private lemma flux_edge [T2Space X] {s : Set X} (hs : IsCompact s)
    (a : A.dR) (ha : A.dR.Deg 0 a) (h : A.supp (A.d a.val) ⊆ s)
    (u : Co X ℂ) (hu : (Co X ℂ).Deg 0 u)
    (matchup : ∀ x ∉ s, A.scalar a.val x = atPt x u)
    (v : CoIn s ℂ) (e : (Co X ℂ).d u = v.val) (hv : (CoIn s ℂ).Cycle v) :
    o.flux ((kCompact hs ℂ).H ((CoIn s ℂ).cl v hv)) = o.integral (A.d a.val) := by
  let b : A.dRIn s := ⟨A.dR.d a,A.mem_dRKSub_in.mpr h⟩
  have hb : (A.dRIn s).Cycle b := Subtype.ext (A.dR.d_d _)
  let U : TopologicalSpace.Opens X := ⟨sᶜ,hs.isClosed.isOpen_compl⟩
  let w := A.window_cut U
  rw [← per_edgeboundary w.smooth w.openEmbedding (Subtype.range_val) a b rfl hb u v e hv]
  · rw [kCompact, ← perK_incl, DG.Hom.H_cl]
    exact flux_per ..
  intro hx hy
  apply bAtPt_ext
  · exact (A.cut U).per.deg₀ (((A.cut U).dRPull A w.smooth).deg₀ ha |>.cl hx)
  · exact ((Sing.pull _ ℂ).deg₀ hu).cl hy
  intro x
  rw [eval_per,dRPull_val,scalar_pull,bAtPt_cl,atPt_pull]
  exact matchup x.val x.property

private abbrev inclZ := (Int.castRingHom ℂ).toAddMonoidHom

private lemma flux_line :
    Axis.line.room.flux ((kCoeff _ inclZ).H (pack (0:ℝ) ℤ Ray.spark)) = 1 := by
  obtain ⟨f,hf,h0,h1,hs,-,I⟩ := exists_paint (show (0:ℝ)<1 from zero_lt_one)
  let a : (Room ℝ).dR := ⟨(Room ℝ).fn f, fun x => (hf x).good_fn⟩
  let u := coeff ℝ inclZ Ray.step
  have H : ∀ x ∉ Icc (0:ℝ) 1, (Room ℝ).scalar a.val x = atPt x u := by
    intro x hx
    rw [show a.val = (Room ℝ).fn f from rfl, scalar_fn]
    by_cases h : 0 ≤ x
    · simp [u, inclZ, Ray.step, selector, h, h1 x (le_of_not_ge fun h' => hx ⟨h,h'⟩)]
    · simp [u, inclZ, Ray.step, selector, h, h0 x (le_of_not_ge h)]
  have h : {(0:ℝ)} ⊆ Icc 0 1 := by simp
  let v := kCoeff _ inclZ (kSubset h ℤ Ray.dStep)
  have hv : (CoIn _ ℂ).Cycle v :=
    (kCoeff _ inclZ).cycle ((kSubset h ℤ).cycle Ray.cycle_dStep)
  have t := (flux_edge Axis.line.room isCompact_Icc a ((Room ℝ).dR_deg.mpr (deg_fn ..)) hs
    u ((coeff ℝ inclZ).deg₀ (deg_selector _)) H v ((coeff ℝ inclZ).d_apply₀ _) hv).trans I
  rw [DG.Hom.H_cl] at t
  rw [Ray.spark,pack,DG.Hom.H_cl,DG.Hom.H_cl]
  exact t

private def j : CompactBetti X ℤ →+ ℂ :=
  o.flux.toAddMonoidHom.comp (kCoeff _ inclZ).H.toAddMonoidHom

private lemma j_apply (x) : o.j x = o.flux ((kCoeff _ inclZ).H x) := rfl

/-- The calibration via smooth integration. -/
def smoothCalibration : Calibration where
  J := j
  push {X Y} _ _ {A B} o p _ w s h _ := by
    have := B.metrizableSpace
    rw [j_apply,j_apply, ← bCompactPush_kCoeff]
    exact flux_push o p w s h _
  seed o x := by
    rw [j_apply,compactFull, ← kFull_bCoeff_H,bOne,bCoeff_bCnst,
      show inclZ 1 = 1 by simp [inclZ]]
    exact flux_seed o x
  line := flux_line
  outer o p a b := by
    rw [j_apply,j_apply,j_apply,compactOuter,compactOuterWith,
      kCoeff_kOuterWith_H _ .mul .mul inclZ inclZ inclZ (map_mul (Int.castRingHom ℂ))]
    exact flux_outer ..

lemma smoothCalibration_J (x) :
    smoothCalibration.J o x =
      o.flux ((kCoeff _ (Int.castRingHom ℂ).toAddMonoidHom).H x) := by
  exact j_apply o x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
