import OAI.Geometry.Skein.CupCap.FlowHomotopy
import OAI.Geometry.Skein.CylinderMovie.EndRestrictions

/-!
Regular scalar profiles specify framings on cylinders and agree near the ends under stacking.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y}

abbrev render (a : DecoratedTangle e.signature) (b : ℝ × ℝ → ℝ) :
    Field (Ambient Y.cylinder) :=
  restrictDomain (pullFlow a.flat b)

abbrev stripFrame (a : DecoratedTangle e.signature) (g : ℝ → ℝ) :
    Field (TangleCategory.cylinder Y) :=
  gaugePull (TangleCategory.cylinder Y) bandIncl 1 (pullProfile a.flat g)

variable {g g' : ℝ → ℝ} {b b' : ℝ × ℝ → ℝ}

def foldLine (g : ℝ → ℝ) : (TangleCategory.cylinder Y).X → (infiniteCylinder Y).X :=
  Prod.map id g ∘ bandIncl

def foldSpace (b : ℝ × ℝ → ℝ) : (Ambient Y.cylinder).X → (infiniteCylinder Y).X :=
  Prod.map id b ∘ field

lemma foldLine_smoothAt (hg : ContDiff ℝ ∞ g) {z} :
    SmoothAt (TangleCategory.cylinder Y) (infiniteCylinder Y) (foldLine g) z :=
  (smoothAt_prodMap_id (smooth_line hg)).comp (bandIncl_here z).smoothAt

lemma foldSpace_smoothAt (hb : ContDiff ℝ ∞ b) {z} :
    SmoothAt (Ambient Y.cylinder) (infiniteCylinder Y) (foldSpace b) z :=
  (smoothAt_prodMap_id (smooth_pair hb)).comp (here_field z).smoothAt

variable (a : DecoratedTangle e.signature)

lemma stripFrame_eq (hg : ContDiff ℝ ∞ g) :
    stripFrame a g = gaugePull (TangleCategory.cylinder Y) (foldLine g) 1 a.flat.field :=
  funext fun z => pullField_comp (bandIncl_here z).smoothAt (smoothAt_prodMap_id (smooth_line hg)) _

lemma render_eq (hb : ContDiff ℝ ∞ b) :
    render a b = gaugePull (Ambient Y.cylinder) (foldSpace b) 1 a.flat.field :=
  funext fun z => pullField_comp (here_field z).smoothAt (smoothAt_prodMap_id (smooth_pair hb)) _

lemma look_render {m : ℕ} {M : OpenManifold m} {f : M.X → (Ambient Y.cylinder).X} {z}
    (hf : SmoothAt M (Ambient Y.cylinder) f z) (hb : ContDiff ℝ ∞ b) :
    gaugePull M f 1 (render a b) z =
      gaugePull M (foldSpace b ∘ f) 1 a.flat.field z := by
  rw [render_eq a hb]
  exact pullField_comp hf (foldSpace_smoothAt hb) _

lemma pause_stripFrame (hg : ContDiff ℝ ∞ g) :
    pause (stripFrame a g) = render a (g ∘ Prod.fst) := by
  rw [stripFrame_eq a hg, render_eq a (hg.comp contDiff_fst)]
  exact funext fun _ => pullField_comp smoothAt_fst (foldLine_smoothAt hg) _

lemma render_germ {z : (Ambient Y.cylinder).X}
    (h : b =ᶠ[𝓝 (z.1.2.val, bandTime z.2)] b') :
    render a b z = render a b' z :=
  restrictDomain_congr (pullParam_germ a.flat.field (z := field z) h)

lemma render_productNearSeam {z : (Ambient Y.cylinder).X} (p : Field Y.toOpenManifold)
    (hb : ContDiff ℝ ∞ b) (hp : ConstantNear a.flat.field (b (z.1.2.val, bandTime z.2)) p) :
    render a b z = pause (constantParam openBand p) z := by
  have h : pullFlow a.flat b (field z) = constantParam vecR2 p (field z) :=
    pullParam_constantDecoration (smooth_pair hb) hp
  exact (restrictDomain_congr h).trans
    (((pullField_comp (here_field z).smoothAt smoothAt_fst p)).trans
    (pullField_comp smoothAt_fst smoothAt_fst p).symm)

lemma stripFrame_productNearSeam {z : (TangleCategory.cylinder Y).X} (p : Field Y.toOpenManifold)
    (hg : ContDiff ℝ ∞ g) (hp : ConstantNear a.flat.field (g z.2.val) p) :
    stripFrame a g z = constantParam openBand p z := by
  have h : pullProfile a.flat g (bandIncl z) = constantParam straightR p (bandIncl z) :=
    pullParam_constantDecoration (smooth_line hg) hp
  exact (gaugePull_mono h).trans (pullField_comp (bandIncl_here z).smoothAt smoothAt_fst p)

lemma render_low {z : (Ambient Y.cylinder).X} (hb : ContDiff ℝ ∞ b)
    (hz : b (z.1.2.val, bandTime z.2) ≤ -1) :
    render a b z = pause (constantParam openBand e.src.field) z :=
  render_productNearSeam a _ hb (fun _ => a.flat.west _ hz)

lemma render_high {z : (Ambient Y.cylinder).X} (hb : ContDiff ℝ ∞ b)
    (hz : 1 ≤ b (z.1.2.val, bandTime z.2)) :
    render a b z = pause (constantParam openBand e.tgt.field) z :=
  render_productNearSeam a _ hb (fun _ => a.flat.east _ hz)

lemma stripFrame_low {z : (TangleCategory.cylinder Y).X} (hg : ContDiff ℝ ∞ g)
    (hz : g z.2.val ≤ -1) :
    stripFrame a g z = constantParam openBand e.src.field z :=
  stripFrame_productNearSeam a _ hg (fun _ => a.flat.west _ hz)

lemma stripFrame_high {z : (TangleCategory.cylinder Y).X} (hg : ContDiff ℝ ∞ g)
    (hz : 1 ≤ g z.2.val) :
    stripFrame a g z = constantParam openBand e.tgt.field z :=
  stripFrame_productNearSeam a _ hg (fun _ => a.flat.east _ hz)

lemma render_small :
    ∀ᶠ y in cocompact Y.X, ∀ b (x : Band) (t : OpenUnit), render a b ((y, x), t) = 0 :=
  a.flat.small.mono fun _ h _ _ _ =>
    pullField_blank (pullParam_blank (h _))

lemma stripFrame_negative :
    stripFrame a (fun _ => -1) = constantParam openBand e.src.field :=
  funext fun _ => stripFrame_low a contDiff_const le_rfl

lemma stripFrame_positive :
    stripFrame a (fun _ => 1) = constantParam openBand e.tgt.field :=
  funext fun _ => stripFrame_high a contDiff_const le_rfl

lemma stripFrame_sat {s : SmoothCutoff} (h : Covers s a.flat) :
    stripFrame a s.f = a.field := by
  rw [stripFrame, h.pullProfile_eq]
  exact congrArg DecoratedTangle.field a.flat_decoratedTangle

variable {A : Set ℝ}

lemma render_bottom {c} (hb : Flow b A) (hc : CupCap.Collar b c)
    {t} (ht : bandTime t < -c) (z : (TangleCategory.cylinder Y).X) :
    render a b (z, t) = pause (stripFrame a (fun x => b (x, -1))) (z, t) := by
  rw [pause_stripFrame a hb.initial.smooth]
  apply render_germ
  exact ((continuous_snd.continuousAt (x := (z.2.val, bandTime t))).eventually
    (eventually_le_nhds ht)).mono (fun _ h => (hc _ _).1 h)

lemma render_top {c} (hb : Flow b A) (hc : CupCap.Collar b c)
    {t} (ht : c < bandTime t) (z : (TangleCategory.cylinder Y).X) :
    render a b (z, t) = pause (stripFrame a (fun x => b (x, 1))) (z, t) := by
  rw [pause_stripFrame a hb.regular_at_one.smooth]
  apply render_germ

  exact ((continuous_snd.continuousAt (x := (z.2.val, bandTime t))).eventually
    (eventually_ge_nhds ht)).mono (fun _ h => (hc _ _).2 h)

lemma render_nearStart (hb : Flow b A) :
    ∀ᶠ t in startFilter, ∀ z,
      render a b (z, t) = pause (stripFrame a (fun x => b (x, -1))) (z, t) := by
  obtain ⟨c, hc, col⟩ := hb.collar
  exact (tendsto_bandTime_start.eventually
    (gt_mem_nhds (neg_lt_neg hc))).mono fun _ h => render_bottom a hb col h

lemma render_nearEnd (hb : Flow b A) :
    ∀ᶠ t in endFilter, ∀ z,
      render a b (z, t) = pause (stripFrame a (fun x => b (x, 1))) (z, t) := by
  obtain ⟨c, hc, col⟩ := hb.collar
  exact (tendsto_bandTime_finish.eventually (lt_mem_nhds hc)).mono
    fun _ h => render_top a hb col h

lemma render_regular {n : ℕ} {P : OpenManifold n} {s : Set P.X}
    {b : P.X → ℝ × ℝ → ℝ}
    (sm : Smoothly P s vecR2 straightR b) (hb : ∀ p ∈ s, Flow (b p)) :
    CompatibleFamily h P (Ambient Y.cylinder) s (fun _ => ambientWeight e.signature)
      (fun p => render a (b p)) := by
  intro z hz
  exact phaseAt_fixed (pullFlow_phaseFamily (.const a.flat) sm (fun p hp => (hb p hp).sub))
    hz (here_field z.2).smoothAt (here_field z.2).bij.2

lemma render_change {f : (Ambient Y.cylinder).X → (Ambient Y.cylinder).X} {z}
    (hf : SmoothAt (Ambient Y.cylinder) (Ambient Y.cylinder) f z)
    (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (e : foldSpace b ∘ f =ᶠ[𝓝 z] foldSpace b') :
    gaugePull (Ambient Y.cylinder) f 1 (render a b) z = render a b' z := by
  rw [look_render a hf hb, render_eq a hb']
  exact gaugePull_germ _ e rfl

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {A : Set ℝ} {f g : ℝ × ℝ → ℝ} {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature)

lemma stack_glue (hf : Flow f A) (hg : Flow g A) (j : ∀ x, f (x, 1) = g (x, -1)) (z) :
    ClosedAt z (render a g) (stripFrame a (fun x => f (x, 1))) (render a f)
      (render a (concat f g)) where
  low t := by
    apply render_change a (shiftTime_localDiffeo (lowerReg.regular t)).smoothAt
      (hf.concat hg j).smooth hf.smooth
    apply Eventually.of_forall
    intro w
    refine Prod.ext rfl ?_
    change concat f g (_, bandTime (TangleCategory.lower w.2)) = f (_, bandTime w.2)
    rw [concat_low (by dsimp [bandTime, TangleCategory.lower]; linarith [w.2.property.2])]
    dsimp [bandTime, TangleCategory.lower]
    ring_nf
  high t := by
    apply render_change a (shiftTime_localDiffeo (upperReg.regular t)).smoothAt
      (hf.concat hg j).smooth hg.smooth
    apply Eventually.of_forall
    intro w
    refine Prod.ext rfl ?_
    change concat f g (_, bandTime (TangleCategory.upper w.2)) = g (_, bandTime w.2)
    rw [concat_high (by dsimp [bandTime, TangleCategory.upper]; linarith [w.2.property.1]) (j _)]
    dsimp [bandTime, TangleCategory.upper]
    ring_nf
  seam := by
    refine Eq.trans ?_ (congrFun (pause_stripFrame a hf.regular_at_one.smooth) _).symm
    apply render_germ
    rw [show bandTime midTime = 0 by norm_num [bandTime, midTime]]
    obtain ⟨c, hc, col⟩ := hf.collar
    exact (concat_low_germ hf hg j le_rfl).trans
      (((continuous_snd.continuousAt (x := (_, 0))).eventually
        (eventually_ge_nhds (show (c-1)/2 < 0 by linarith))).mono
        fun _ h => (col _ _).2 (by linarith))

variable [HasMovieOperations]
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y z : DecoratedTangle b}

lemma stack_splice_sample (hf : Flow f A) (hg : Flow g A) (j : ∀ x, f (x, 1) = g (x, -1))
    {F : Movie K x y} {G : Movie K y z}
    {u : (TangleCategory.cylinder Y).X → (Inner M).X} {q} (hu : SmoothAt (TangleCategory.cylinder Y)
        (Inner M) u q)
    (hF : ∀ t, sample (TangleCategory.cylinder Y) u F.val.field (q, t) = render a f (q, t))
    (hG : ∀ t, sample (TangleCategory.cylinder Y) u G.val.field (q, t) = render a g (q, t)) (t) :
    sample (TangleCategory.cylinder Y) u (splice G F).val.field (q, t) = render a (concat f g)
      (q, t) := by
  have hm := (Movie.endCondition F).sample_finish hu
    ((render_nearEnd a hf).mono (fun t ht => (hF t).trans (ht q)))
  exact (((splice_spec G F).closedAt (u q)).pull hu).compare
    (stack_glue a hf hg j q) hG hm hF t

end

end OAI.Geometry.Skein.SeamNormalization
