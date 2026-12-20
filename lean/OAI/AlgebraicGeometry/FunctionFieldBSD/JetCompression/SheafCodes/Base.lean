module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Nodes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Cuts

/-!
# The traveling module

Given a code scale `q` and a module `M` on the global thickening of D,
we take codes on various jets and restrict sections to them from the
traveling module, a twist on that same global thickening. The twist is by
`H^s` times a base twist `ξ`.

On jets the base twist pulls back to 1 *strictly*, thanks to the strict line
bundle formalism. Thus on stalks the maps of sections are literally restriction.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

variable {X Y : Scheme.{0}}

/-- Every line pulls back to 1 along a map constant on topological spaces. -/
lemma line_const (f : X ⟶ Y) (y : Y) (h : ∀ x, f x = y) (L : Y.Line) :
    f.lineMap L = 1 := by
  obtain ⟨s,hs,e⟩ := L.sheets.exists_regAt (x := y) 1
  have em : f.rawMap s = 1 := by
    funext x
    rw [Scheme.Hom.rawMap_apply, Pi.one_apply,
      show s (f x) = 1 by rw [h, e], map_one]
  refine LineBundle.ext_frame fun x => ⟨1, ?_, LineBundle.regAt_one ..⟩
  change (f.lineMap L).RegAt x 1
  rw [← em]
  exact (show L.RegAt (f x) s by rw [h]; exact hs).pull f x

def twistMap {f : X ⟶ Y} {M : Y.Mod} {N : X.Mod} (g : ModSh.Map f.map𝒪 M N)
    {A : Y.Line} {B : X.Line} (e : f.lineMap A = B) :
    ModSh.Map f.map𝒪 (M.twist A) (N.twist B) where
  stalk x := g x
  good := by subst B; exact (g.twist A).good

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation

open Carrier Coding

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}

abbrev proj (L : Dilation k d) (q : Setup d) := L.F.ι q.m ≫ L.π

abbrev moving (L : Dilation k d) (q : Setup d) (ξ : L.B.Line) :=
  L.F.HD q.m ^ q.s * (L.proj q).lineMap ξ

abbrev source (L : Dilation k d) (q : Setup d) (ξ : L.B.Line) (M : (L.F.D q.m).Mod) :=
  (M.twist (L.moving q ξ)).Sections

abbrev sourceModule (L : Dilation k d) (q : Setup d) (ξ : L.B.Line) (M : (L.F.D q.m).Mod) :
    Module k (L.source q ξ M) :=
  (M.twist (L.moving q ξ)).globModule (L.proj q ≫ L.β)

namespace Eval

variable {L : Dilation k d} {R : P.Path} (E : L.Eval R)

lemma eq_point {s : L.B} (h : ¬IsUnit (E.t s)) : s = E.point := by
  obtain ⟨s,rfl⟩ := (E.hyp.mem_range_iff s).mpr h
  exact congrArg E.b (Subsingleton.elim ..)

abbrev travelMap (q : Setup d) (j : ℕ) := BFlag.mapD (E.flag j) q.m

variable (q : Setup d) {j : ℕ}

lemma travelMap_sp :
    E.travelMap q j ≫ L.proj q ≫ L.β = (R.jetF j).ι q.m ≫ R.jetSp j := by
  rw [proj, Category.assoc, travelMap, BFlag.mapD_ι_assoc, E.jet_sp]

lemma travelCut (j : ℕ) : (E.travelMap q j).IsHypersurface ((L.proj q).rawMap (E.t ^ j)) := by
  rw [proj, Scheme.Hom.comp_rawMap, RingHom.comp_apply, map_pow]
  exact (E.cut j).pull (BFlag.isPullback_mapD (E.flag j) q.m).flip

lemma travelPoint (p : (R.jetF j).D q.m) :
    (E.travelMap q j ≫ L.proj q) p = E.point := by
  apply E.eq_point
  intro h
  rw [Scheme.Hom.comp_apply] at h
  exact (E.travelCut q j).nonunit p
    ((h.pow j).map ((L.proj q).mapOs (E.travelMap q j p)))

lemma line_moving (j : ℕ) (ξ : L.B.Line) :
    (E.travelMap q j).lineMap (L.moving q ξ) = (R.jetF j).HD q.m ^ q.s := by
  rw [moving, map_mul, map_pow, BFlag.carrier_HD,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    line_const _ E.point (E.travelPoint q), mul_one]

variable (M : (L.F.D q.m).Mod)

abbrev slice (j : ℕ) := M.pb (E.travelMap q j)

abbrev sliceCode (hj : 0 < j) := R.code q hj (E.slice q M j)

def approach (j : ℕ) (ξ : L.B.Line) :
    ModSh.Map (E.travelMap q j).map𝒪 (M.twist (L.moving q ξ))
      ((E.slice q M j).twist ((R.jetF j).HD q.m ^ q.s)) :=
  twistMap (M.unit _) (E.line_moving q j ξ)

lemma approachBC (j : ℕ) (ξ : L.B.Line) : (E.approach q M j ξ).IsBC :=
  M.isBC_unit _

def deliver (hj : 0 < j) (ξ : L.B.Line) :
    letI := L.sourceModule q ξ M
    L.source q ξ M →ₗ[k] (E.sliceCode q M hj).S :=
  (E.approach q M j ξ).sectionsOver (E.travelMap_sp q)

end Eval
end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation
