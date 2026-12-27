module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows

/-!
# Plots of unary beads

At fixed specification, plots over all live axes with physical pool
support and budget zero, in the actual presentations chosen.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log _root_.CategoryTheory CategoryTheory

abbrev ShowsObj (C : Context) :=
  C.R.plot.ShowsObj (Budget.basic (0 : C.model.axes → ℝ))
    (fun x => C.R.palette.live (C.model.pool x))

abbrev Shows (C : Context) {X Y : C.model.axes → Raw C.R.A} (f : ∀ x, X x ⟶ Y x) :=
  C.R.plot.Shows (Budget.basic (0 : C.model.axes → ℝ))
    (fun x => C.R.palette.live (C.model.pool x)) f

namespace Spec

variable (s : Spec) (C : Context)

lemma shows_word (w) (τ : ℕ := 1) (L : Leg := 0) :
    ShowsObj C (fun x => (s.on C x).word w τ L) :=
  ((family C s).word_concrete w τ L).shows

lemma shows_S (τ : ℕ := 1) :
    ShowsObj C (fun x => (s.on C x).S τ) :=
  s.shows_word C 1 τ

lemma shows_D (V) (τ : ℕ := 1) :
    ShowsObj C (fun x => (s.on C x).D V τ) :=
  s.shows_word C (plus V s.hi) τ

lemma shows_L (V) (τ : ℕ := 1) :
    ShowsObj C (fun x => (s.on C x).L V τ) :=
  s.shows_word C (plus V s.lo) τ

lemma shows_N (V) (τ : ℕ := 1) :
    ShowsObj C (fun x => (s.on C x).N V τ) :=
  s.shows_word C (minus V s.hi) τ

lemma shows_H :
    ShowsObj C (fun x => (s.on C x).H) :=
  s.shows_word C 1 1 (-s.leg)

lemma shows_asc (V) (τ : ℕ := 1) :
    Shows C (fun x => (s.on C x).asc V τ) :=
  VP.Hom.shows ((family C s).asc V τ)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_pmap (V) (W) (f) (c) (τ : ℕ := 1) :
    Shows C (fun x => (s.on C x).pmap V W f c τ) :=
  VP.Hom.shows ((family C s).pmap V W f c τ)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_dmap (V) (W) (f) (τ : ℕ := 1) :
    Shows C (fun x => (s.on C x).dmap V W f τ) :=
  s.shows_pmap C V W f s.hi τ

lemma shows_lmap (V) (W) (f) (τ : ℕ := 1) :
    Shows C (fun x => (s.on C x).lmap V W f τ) :=
  s.shows_pmap C V W f s.lo τ

lemma shows_punit_hom (c) (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).punit c τ).hom) :=
  VP.Hom.shows (((family C s).punit c τ).hom)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_punit_inv (c) (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).punit c τ).inv) :=
  VP.Hom.shows (((family C s).punit c τ).inv)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_Dunit_hom (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).Dunit τ).hom) :=
  s.shows_punit_hom C s.hi τ

lemma shows_Dunit_inv (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).Dunit τ).inv) :=
  s.shows_punit_inv C s.hi τ

lemma shows_Lunit_hom (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).Lunit τ).hom) :=
  s.shows_punit_hom C s.lo τ

lemma shows_Lunit_inv (τ : ℕ := 1) :
    Shows C (fun x => ((s.on C x).Lunit τ).inv) :=
  s.shows_punit_inv C s.lo τ

lemma shows_F (V) :
    ShowsObj C (fun x => (s.on C x).F V) :=
  ((family C s).F_concrete V).shows

lemma shows_J (V) :
    ShowsObj C (fun x => (s.on C x).J V) :=
  ((family C s).J_concrete V).shows

lemma shows_incF (V) :
    Shows C (fun x => (s.on C x).incF V) :=
  VP.Hom.shows ((family C s).incF V)
    ((family C s).F_concrete _) ((family C s).word_concrete ..)

lemma shows_incJ (V) :
    Shows C (fun x => (s.on C x).incJ V) :=
  VP.Hom.shows ((family C s).incJ V)
    ((family C s).J_concrete _) ((family C s).word_concrete ..)

lemma shows_projF (V) :
    Shows C (fun x => (s.on C x).projF V) :=
  VP.Hom.shows ((family C s).projF V)
    ((family C s).word_concrete ..) ((family C s).F_concrete _)

lemma shows_projJ (V) :
    Shows C (fun x => (s.on C x).projJ V) :=
  VP.Hom.shows ((family C s).projJ V)
    ((family C s).word_concrete ..) ((family C s).J_concrete _)

lemma shows_lowerF (V) :
    Shows C (fun x => (s.on C x).lowerF V) :=
  VP.Hom.shows ((family C s).lowerF V)
    ((family C s).word_concrete ..) ((family C s).F_concrete _)

lemma shows_liftF (V) :
    Shows C (fun x => (s.on C x).liftF V) :=
  VP.Hom.shows ((family C s).liftF V)
    ((family C s).F_concrete _) ((family C s).word_concrete ..)

lemma shows_fmap (V) (W) (f) :
    Shows C (fun x => (s.on C x).fmap V W f) :=
  (s.shows_liftF C V).comp ((s.shows_lmap C V W f).comp (s.shows_lowerF C W))

lemma shows_jmap (V) (W) (f) :
    Shows C (fun x => (s.on C x).jmap V W f) :=
  (s.shows_incJ C V).comp ((s.shows_dmap C V W f).comp (s.shows_projJ C W))

lemma shows_shortWord (w) :
    Shows C (fun x => (s.on C x).shortWord w) :=
  VP.Hom.shows ((family C s).short w)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_shortS :
    Shows C (fun x => (s.on C x).shortS) :=
  s.shows_shortWord C 1

lemma shows_shortD (V) :
    Shows C (fun x => (s.on C x).shortD V) :=
  s.shows_shortWord C (plus V s.hi)

lemma shows_shortL (V) :
    Shows C (fun x => (s.on C x).shortL V) :=
  s.shows_shortWord C (plus V s.lo)

lemma shows_incH :
    Shows C (fun x => (s.on C x).incH) :=
  VP.Hom.shows ((family C s).inc 1)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_projH :
    Shows C (fun x => (s.on C x).projH) :=
  VP.Hom.shows ((family C s).proj 1)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

lemma shows_liftS :
    Shows C (fun x => (s.on C x).liftS) :=
  VP.Hom.shows ((family C s).lift 1)
    ((family C s).word_concrete ..) ((family C s).word_concrete ..)

end Spec

/-! ## Individual supports -/

variable {C : Context} (B : Bead C)

lemma word_over (w) (τ : ℕ := 1) (L : Leg := 0) :
    (B.word w τ L).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_word C w τ L).over B.x

lemma S_over (τ : ℕ := 1) :
    (B.S τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_S C τ).over B.x

lemma D_over (V) (τ : ℕ := 1) :
    (B.D V τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_D C V τ).over B.x

lemma L_over (V) (τ : ℕ := 1) :
    (B.L V τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_L C V τ).over B.x

lemma N_over (V) (τ : ℕ := 1) :
    (B.N V τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_N C V τ).over B.x

lemma H_over :
    (B.H).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_H C).over B.x

lemma asc_over (V) (τ : ℕ := 1) :
    (B.asc V τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_asc C V τ).over B.x

lemma pmap_over (V) (W) (f) (c) (τ : ℕ := 1) :
    (B.pmap V W f c τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_pmap C V W f c τ).over B.x

lemma dmap_over (V) (W) (f) (τ : ℕ := 1) :
    (B.dmap V W f τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_dmap C V W f τ).over B.x

lemma lmap_over (V) (W) (f) (τ : ℕ := 1) :
    (B.lmap V W f τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_lmap C V W f τ).over B.x

lemma punit_hom_over (c) (τ : ℕ := 1) :
    ((B.punit c τ).hom).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_punit_hom C c τ).over B.x

lemma punit_inv_over (c) (τ : ℕ := 1) :
    ((B.punit c τ).inv).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_punit_inv C c τ).over B.x

lemma Dunit_hom_over (τ : ℕ := 1) :
    ((B.Dunit τ).hom).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_Dunit_hom C τ).over B.x

lemma Dunit_inv_over (τ : ℕ := 1) :
    ((B.Dunit τ).inv).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_Dunit_inv C τ).over B.x

lemma Lunit_hom_over (τ : ℕ := 1) :
    ((B.Lunit τ).hom).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_Lunit_hom C τ).over B.x

lemma Lunit_inv_over (τ : ℕ := 1) :
    ((B.Lunit τ).inv).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_Lunit_inv C τ).over B.x

lemma F_over (V) :
    (B.F V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_F C V).over B.x

lemma J_over (V) :
    (B.J V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_J C V).over B.x

lemma incF_over (V) :
    (B.incF V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_incF C V).over B.x

lemma incJ_over (V) :
    (B.incJ V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_incJ C V).over B.x

lemma projF_over (V) :
    (B.projF V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_projF C V).over B.x

lemma projJ_over (V) :
    (B.projJ V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_projJ C V).over B.x

lemma lowerF_over (V) :
    (B.lowerF V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_lowerF C V).over B.x

lemma liftF_over (V) :
    (B.liftF V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_liftF C V).over B.x

lemma fmap_over (V) (W) (f) :
    (B.fmap V W f).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_fmap C V W f).over B.x

lemma jmap_over (V) (W) (f) :
    (B.jmap V W f).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_jmap C V W f).over B.x

lemma shortWord_over (w) :
    (B.shortWord w).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_shortWord C w).over B.x

lemma shortS_over :
    (B.shortS).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_shortS C).over B.x

lemma shortD_over (V) :
    (B.shortD V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_shortD C V).over B.x

lemma shortL_over (V) :
    (B.shortL V).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_shortL C V).over B.x

lemma incH_over :
    (B.incH).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_incH C).over B.x

lemma projH_over :
    (B.projH).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_projH C).over B.x

lemma liftS_over :
    (B.liftS).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_liftS C).over B.x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
