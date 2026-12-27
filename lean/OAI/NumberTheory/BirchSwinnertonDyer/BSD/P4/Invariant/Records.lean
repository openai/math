module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Booklet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.EntireBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charts.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SD.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFun
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.LapPos

/-!
# Invariant series: Euler formula and fixed-level comparison
-/

@[expose] public section
noncomputable section

/-! ## Costs uniform on flags -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory

open Spec P3 Paired Jensen Vol BSD.Bound Germ ArcCat
open scoped ENNReal

variable {C : Context} {s : ℤ → ℝ} {R R' : BundlePair C}

namespace Posture
variable (h : Posture C s R)

abbrev plane := h.pair.map (ofEntire ⊤)

end Posture

namespace Follows
variable {h : Posture C s R} {k : Posture C s R'}

private theorem cost (a : Follows h k) (z r) :
    PV.totalCost k.plane z r ≤ PV.totalCost h.plane z (r+1) := by
  simp only [Posture.plane, PV.totalCost_of_entire]
  exact a.joint z r

theorem bookmarks (a : Follows h k) (b : PV.Hyp h.plane) :
    PV.Hyp k.plane where
  column := PV.column_of_entire _
  bound t D hD := by
    obtain ⟨p,hp⟩ := b.bound t D hD
    refine ⟨p.comp (Growth.id + 1), fun r hr => ?_⟩
    rw [Growth.comp_apply,Growth.add_apply,Growth.id_apply,max_eq_right hr,Growth.one_apply]
    refine le_trans ?_ (hp (r+1) (by positivity))
    refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun m => mul_le_mul_right ?_ _
    simp only [Posture.plane, PV.expands_of_entire]
    rw [show ∀ x, -(r+1) - x = -r - x - 1 by intro; ring]
    exact a ..
  growth := by
    obtain ⟨p,hp⟩ := b.growth
    refine ⟨p.comp (Growth.id + 1), fun z r hr => (a.cost z r).trans ?_⟩
    rw [Growth.comp_apply,Growth.add_apply,Growth.id_apply,max_eq_right (by positivity),
      Growth.one_apply, add_assoc]
    exact hp z (r+1) (by positivity)
  decay := by
    obtain ⟨c,hc,p,hp⟩ := b.decay
    refine ⟨c,hc,p.comp (Growth.id + 1), fun z hz r hr => (a.cost z r).trans ?_⟩
    rw [Growth.comp_apply,Growth.add_apply,Growth.id_apply,max_eq_right hr,Growth.one_apply]
    exact hp z hz (r+1) (by positivity)

end Follows

theorem Ambient.hyp (h : Ambient C s R) : PV.Hyp h.posture.plane :=
  h.rapidBounds.hyp

namespace Datum.Booklet
open Common OpenPort Relative
open scoped TensorProduct

variable {B : Basin} {S : Finset Nat.Primes} {hs : Guarded S}
  {X : Primary} {hx : Entry S X}
  {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} {hb : tcomp b b = b}

variable (h : Booklet B hs hx hb s) (d : Datum B)

theorem hyp : PV.Hyp (h.posture d).plane :=
  (h.follows d).bookmarks h.ambient.hyp

theorem bounds : PV.Bounds (h.posture d).plane :=
  (h.hyp d).bounds

end Datum.Booklet

end BSD.P4.Invariant

/-! ## Reading -/

namespace BSD.P4.Invariant
open _root_.CategoryTheory CategoryTheory Limits Spec P3 Vol Depth Paired Relative

variable {C : Context} {s : ℤ → ℝ} {R : BundlePair C}
variable {i : Precision.Index}
open Germ Potential Charts

/-- Either of our disk realizations on fixed levels. -/
inductive Reads {P : Probe} [P.Saturated] :
    (Entire (Ban ℂ P) ⥤ (i.site P).RAb) → Prop
  | plain (D : Disk) : Reads (O i D)
  | pull {U : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
      (D : Disk) (hD : D.set ⊆ U) : Reads (lane hg i D hD)

theorem Posture.compare (h : Posture C s R)
    {H : Entire (Ban ℂ C.R.sat) ⥤ (i.site C.R.sat).RAb} [H.Additive]
    (hH : Reads H) (n : ℤ) :
    Nonempty ((readH H n).obj h.pair ≅ (readH (growth H) n).obj R) := by
  have e : Nonempty (HomotopyEquiv (h.pair.map H).complex (R.map (growth H)).complex) := by
    cases hH with
    | plain D => exact h.lift.fast_plain h.strict.nonneg h.ready i D
    | pull hg D hD => exact h.lift.fast h.strict.nonneg h.ready hg i D hD
  exact ⟨e.some.toHomologyIso n⟩

end BSD.P4.Invariant

namespace BSD.P4.Invariant.Posture

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3 Vol Depth Paired Relative Charts Potential Jensen Germ

variable {C : Context}
variable (i : Precision.Index) (D : Disk)
variable {s : ℤ → ℝ} {R : BundlePair C} (h : Posture C s R)
variable (hs : PV.Bounds h.plane)

include hs

theorem pull {U : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
    (hD : D.set ⊆ U) :
    Alternates (counts i (h.pair.map (lane hg i D hD)))
      ((potMass h.pivots).integral (countZeros g D)) := by
  have a := hs.length_pull hg i D hD
  rw [plane, PV.μ_of_entire] at a
  exact ⟨a.1, a.2.symm⟩

omit hs in
private theorem eval_eq :
    O (S := C.R.sat) i D = ArcCat.ofEntire ⊤ ⋙ PV.sheaf i D (PV.on_top D) := by
  exact Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (PV.sheaf_ofEntire i (PV.on_top D) f).symm)

omit hs in
private theorem o_eq :
    h.pair.map (O i D) = h.plane.map (PV.sheaf i D (PV.on_top D)) := by
  change _ = h.pair.map (ArcCat.ofEntire ⊤ ⋙ PV.sheaf i D (PV.on_top D))
  congr 1
  exact eval_eq i D

theorem disk :
    Alternates (counts i (h.pair.map (O i D))) ((potMass h.pivots).eval D.set) := by
  have a := hs.length i D
  rw [plane, PV.μ_of_entire] at a
  rw [o_eq]
  exact ⟨a.1, a.2.symm⟩

theorem mono (n : ℤ) :
    Mono ((h.pair.map (O i D)).blocks.p n) := by
  rw [o_eq]
  exact (PV.pivot _ (hs.nuclear n) ((hs.subharmonic n).riesz_univ (hs.proper n))
    (fun _ _ => rfl) i D (PV.on_top D)).1

omit hs in
theorem zero (n : ℤ) (hn : IsZero (R.R n)) : IsZero (h.pair.R n) := by
  rw [IsZero.iff_id_eq_zero]
  exact (Spec.SD.Play.id (p := Spec.SD.sd (R.R n) (s n))).eq Spec.SD.Play.zero (hn.eq_of_src _ _)

omit hs
variable {b : R ⟶ R} (hb : b ≫ b = b)

theorem projected
    (H : Entire (Ban ℂ C.R.sat) ⥤ (i.site C.R.sat).RAb) [H.Additive]
    (hH : Reads H) (n : ℤ)
    (h : Posture C s (R.mask b hb)) :
    counts i (h.pair.map H) n = erk ((readH (growth H) n).map b) := by
  rw [erk, Len.rk_eq_len_image]
  exact (LengthInf.std _).len_iso
    ((h.compare hH n).some ≪≫ (R.maskImageIso b hb (growth H) (std _) (std _) n))

theorem plots (h : Posture C s (R.mask b hb)) (hs : PV.Bounds h.plane) :
    Plots i b (pot h.pivots) := by
  refine ⟨hs.normalized_entire, _, hs.curvature_entire, fun D => ?_⟩
  exact (h.disk i D hs).congr fun n => h.projected i hb (O i D) (.plain D) n

end BSD.P4.Invariant.Posture

namespace BSD.P4.Invariant.Datum

open _root_.CategoryTheory CategoryTheory OpenPort Relative Common P3 Vol Paired
open scoped TensorProduct

open Jensen Potential Germ Charts Depth SharedCat _root_.HomologicalComplex HomologicalComplex

variable {B : Basin} (d : Datum B) {S : Finset Nat.Primes} (hs : Guarded S)
variable {X : Primary} (hx : Entry S X)
  {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} (hb : tcomp b b = b)

variable (i : Precision.Index)

include hb in
/-- The invariant potential computes projected disk Euler numbers. -/
theorem plots : Plots i (d.blade hs hx b) (d.phi X b S) := by
  obtain ⟨_, h⟩ := booklet B hs hx hb
  rw [h.formula]
  exact (h.posture d).plots i _ (h.bounds d)

namespace Booklet
variable {hs hx hb} {s : ℤ → ℝ} (h : Booklet B hs hx hb s)

/-- Section potential curvature, via the given linear schedule. -/
theorem curvature : HasCurvature (d.phi X b S) (potMass (h.pivots d)) := by
  rw [h.formula]
  exact (h.bounds d).curvature_entire

/-- Disk formula for the fixed-level recurrence, with substitution. -/
theorem substitution {U : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
    (D : Disk) (hD : D.set ⊆ U) :
    Alternates (counts i ((h.posture d).pair.map (lane hg i D hD)))
      ((potMass (h.pivots d)).integral (countZeros g D)) :=
  (h.posture d).pull i D (h.bounds d) hg hD

end Booklet

section
open Stars

variable (H : Entire (Ban ℂ B.R.P.up) ⥤ (i.site B.R.P.up).RAb) [H.Additive]

/-- Simultaneous limits presenting formal faces (opening all small stars). -/
abbrev Frames :=
  FaceLimit ((starsRoute B).stars ⋙ starsY d S hs ⟨X,hx⟩ ⋙ EntCat.complexify _ ⋙
    growth H ⋙ Pro.const)

theorem frames : Nonempty (d.Frames hs hx i H) :=
  FaceLimit.nonempty (.short _ (by norm_num))
    ((starsY_subdivision d S hs ⟨X,hx⟩ (EntCat.complexify _ ⋙ growth H ⋙ Pro.const)).rename _)

/-- Degreewise comparison of the fixed-level complex to formal cohomology
(no projector), taking limits and cohomology in Pro. -/
theorem framed {s : ℤ → ℝ} (h : Booklet B hs hx (whole_idem X) s)
    (hH : Reads H) (F : d.Frames hs hx i H) (n : ℤ) :
    Nonempty (((cube ℕ).cochain F.diagram).homology n ≅
      Pro.const.obj ((readH H n).obj (h.posture d).pair)) := by
  let J : (i.site B.R.P.up).RAb ⥤ _ := Pro.const
  let K := (d.folio hs hx).map (growth H)
  have e : Nonempty ((readH H n).obj (h.posture d).pair ≅ K.complex.homology n) := by
    exact ⟨((h.posture d).compare hH n).some ≪≫
      (readH (growth H) n).mapIso (eqToIso (d.leaf_one hs hx))⟩
  let u : J.obj (K.complex.homology n) ≅ (K.map J).complex.homology n :=
    (cohoThrough J (growth H) n).app _
  exact ⟨(starsY_compare d S hs ⟨X,hx⟩ (growth H ⋙ J) F n).some ≪≫
    u.symm ≪≫ J.mapIso e.some.symm⟩

end

end BSD.P4.Invariant.Datum

end OAI.NumberTheory.BirchSwinnertonDyer
