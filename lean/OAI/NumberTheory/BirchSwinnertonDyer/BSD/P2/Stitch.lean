module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxWide
import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Stitching over null seams

Suppose the wide scalar frame matches a scalar system, for some class of
null seams, on all wide twists with such seams. Then over the same seams
the global sections match the system on *arbitrary* twists. If a width is
negative both sides are zero: one by inertia; one by split inclusion
and matching, since we can increase exactly to width zero.

For families we only give the match at wide twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2
open Log

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A I : Type} {P S R : Type*} [Ring R]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
variable [Controls P] [Controls S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)
variable [Apart P] [Finite I] {D E : Twist I P S}

omit [Controls P] [Controls S] in
private theorem raise_to_zero [AtlasOf P] (hn : D.Null) (i : I) (h : D.width i ≤ 0) :
    ∃ E : Twist I P S, D ≤ E ∧ E.seam = D.seam ∧ E.Wide ∧ E.width i = 0 := by
  let p (j : I) := (atlas P).ray false (-D.width j)⁺
  let F := Twist.rectangle (S := S) p
  have wn (j : I) : (D + F).width j = D.width j + (-D.width j)⁺ := by
    simp [F,p]
  refine ⟨D + F, le_add_of_nonneg_right ?_, by simp [F], ?_, ?_⟩
  · exact Twist.rectangle_nonneg (fun j => map_nonneg _ (posPart_nonneg _))
  · have nul := hn.add (Twist.null_of_seam_eq_zero (D := F) rfl)
    rw [nul.wide_iff]
    intro j
    rw [wn]
    exact neg_le_iff_add_nonneg'.mp (le_posPart _)
  · rw [wn, posPart_eq_self.mpr (neg_nonneg.mpr h), add_neg_cancel]

variable {G H : Layout A P S r} {B : AxBlock A I}

/-- We can better a local twist over its seam within the sublayout H of
G. Nullity permits precise width certification. -/
structure AxBlock.Stitch (B : AxBlock A I) (G H : Layout A P S r)
    (D : Twist I P S) : Prop where
  null : D.Null
  onTw : G.On B.s (D.inflate r B.k)
  onHigh : ∀ E : Twist I P S, E.seam = D.seam → E.Wide → H.On B.s (E.inflate r B.k)

variable [ControlsMass P] [ControlsMass S] [ControlsFlip S]
variable {W} {V : ScalarCore G L M}
variable {f : H ≤ WideLayout A S hr} {g : H ≤ G}
variable (e : (W.restrict f).Eqv (V.restrict g))

section Point
variable [AtlasOf P] [SeamSite S] [W.Framed]

variable (W) in
theorem ScalarCore.isZero_Γ (B : AxBlock A I) (i : I) (hw : D.width i ≤ 0) :
    IsZero ((Γ (W.mat B)).obj D) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  have h := (W.frame_min B).toInertia.ge_one_of_width
    (D := D) (i := i) (by simpa using hw)
  have h₀ := (CochainComplex.isGE_iff _ _).mp h 0 (by decide)
  exact (h₀.isZero_homology).of_iso (Γzero (W.mat B) D).symm

namespace ScalarCore.Eqv

def stitchHigh (hw : D.Wide) (d : H.On B.s (D.inflate r B.k)) :
    (Γ (W.mat B)).obj D ≅ (reps _).obj (V.here (d.inc g)) :=
  let k := (reps _).mapIso (asIso (e.hereApp d))
  W.wideIso B hw ≪≫ k

variable (d : B.Stitch G H D)

include e in
theorem zeros (h : ¬ D.Wide) :
    IsZero ((Γ (W.mat B)).obj D) ∧ IsZero ((reps _).obj (V.here d.onTw)) := by
  have lt : ¬ ∀ i, 0 ≤ D.width i := d.null.wide_iff.not.mp h
  push Not at lt
  obtain ⟨i, hi⟩ := lt
  obtain ⟨E, he, hs, hw, hz⟩ := raise_to_zero d.null i hi.le
  have de := d.onHigh E hs hw
  refine ⟨W.isZero_Γ B i hi.le, IsZero.of_mono
    ((reps _).map (V.hereMap d.onTw (de.inc g) (Twist.inflate_mono _ _ he))) ?_⟩
  exact (W.isZero_Γ B i hz.le).of_iso (e.stitchHigh hw de).symm


/-- Comparison across the overlap extended by zero. -/
def stitch :
    (Γ (W.mat B)).obj D ≅ (reps _).obj (V.here d.onTw) := by
  classical
  exact if h : D.Wide then e.stitchHigh h (d.onHigh D rfl h)
    else (e.zeros d h).1.iso (e.zeros d h).2

theorem stitch_high (hw : D.Wide) :
    e.stitch d = e.stitchHigh hw (d.onHigh D rfl hw) := by
  unfold stitch; rw [_root_.dite_eq_left hw]

theorem stitch_naturality (d' : B.Stitch G H E) (i : D ≤ E) :
    (Γ (W.mat B)).map (homOfLE i) ≫ (e.stitch d').hom =
      (e.stitch d).hom ≫ (reps _).map (V.hereMap d.onTw d'.onTw (Twist.inflate_mono _ _ i)) := by
  by_cases h : D.Wide
  · by_cases h' : E.Wide
    · rw [stitch_high _ _ h, stitch_high _ _ h']
      simp only [stitchHigh, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
      rw [← Category.assoc, wideIso_naturality _ _ h h', Category.assoc, Category.assoc]
      congr 1
      have z := congrArg (reps _).map (e.hereApp_naturality (d.onHigh D rfl h)
        (d'.onHigh E rfl h') (Twist.inflate_mono _ _ i))
      rwa [Functor.map_comp, Functor.map_comp] at z
    · exact (e.zeros d' h').2.eq_of_tgt _ _
  · exact (e.zeros d h).1.eq_of_src _ _

end ScalarCore.Eqv
end Point

section
variable (B)
omit [IsOrderedAddMonoid P] [Apart P] [ControlsMass P] [ControlsMass S] [ControlsFlip S]

theorem AxBlock.stitchRect (hr : 0 ≤ mass r) (h : D.seam = 0) :
    B.Stitch (RectLayout A S r) (WideRectLayout A S hr) D where
  null := Twist.null_of_seam_eq_zero h
  onTw :=
    let u := Twist.live_inflate_subset r B.k D
    ⟨⟨(Set.finite_range _).subset u, by simp [h]⟩, u.trans B.range_subset⟩
  onHigh _ he hw :=
    (Twist.on_wideRect hr _ (he.trans h) hw.wideWith.le_width).enlarge B.range_subset

theorem AxBlock.stitchNull (hr : 0 ≤ mass r) (h : D.Null) :
    B.Stitch (NullLayout A S r) (WideNullLayout A S hr) D where
  null := h
  onTw :=
    let u := Twist.live_inflate_subset r B.k D
    ⟨⟨(Set.finite_range _).subset u, h.inflate _ _⟩, u.trans B.range_subset⟩
  onHigh E he hw := by
    have n : E.Null := by unfold Twist.Null; rw [he]; exact h
    have d := hw.on B hr
    exact ⟨⟨d.good.1, n.inflate _ _, d.good.2.wideWith.le_width⟩, d.span⟩

end

section Family
namespace ScalarCore.Eqv

variable [AtlasOf P] [ControlsAtlas P] {ι : Type} (b : Budget ι) (B : ι → AxBlock A I)
variable [SeamSite (Ctrl b.u S)] [W.Framed] {D E : Twist I (Ctrl b.u P) (Ctrl b.u S)}
variable (hw : D.Wide)
  (d : H.Fits b (fun i => (B i).s) (fun i => (D.eval i).inflate r (B i).k))

def fstitch :
    (Γ (W.fmat b B)).obj D ≅ (reps _).obj (V.obj (g.fits d)) :=
  let k := (reps _).mapIso (asIso (e.app d))
  W.fwideIso b B hw ≪≫ k

theorem fstitch_naturality (hw' : E.Wide)
    (d' : H.Fits b (fun i => (B i).s) (fun i => (E.eval i).inflate r (B i).k))
    (h : D ≤ E) :
    (Γ (W.fmat b B)).map (homOfLE h) ≫ (e.fstitch b B hw' d').hom =
      (e.fstitch b B hw d).hom ≫ (reps _).map (V.map (g.fits d) (g.fits d')
        (fun i => Twist.inflate_mono _ _ (Twist.le_iff_eval.mp h i))) := by
  simp only [fstitch, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, fwideIso_naturality _ _ _ hw hw', Category.assoc, Category.assoc]
  congr 1
  have z := congrArg (reps _).map (e.app_naturality d d'
    (fun i => Twist.inflate_mono _ _ (Twist.le_iff_eval.mp h i)))
  rwa [Functor.map_comp, Functor.map_comp] at z

end ScalarCore.Eqv
end Family
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
