module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.AddAPI
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Maps on intervals

The predicate representing a map `b/a → d/c` lifts its graph. Namely, think:
a relation from elements upstairs in b (the domain) to elements upstairs in d,
where the image of a is c, so the value modulo c depends only on the input modulo a.

This file: define the conditions needed on the relation; prove basic image and
preimage calculus, especially **gap adjunction**, the key to projecting.
For the category reading one can take the canonical full lift of the graph.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Trim

open NumberTheory.Langlands

open scoped Ac

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} {i : B.Emb H} {X Y : W}

/-- Endpoints of an interval. -/
@[ext]
structure Span (B : WireSys W) (X : W) where
  lo : B.pred X
  hi : B.pred X
  ordered : lo ≤ hi

abbrev Span.Cut (p : Span B X) := RankIcc p.ordered

def Span.cell [B.Independent] (p : Span B X) (q : Span B Y) : Span B (X ⊗ₒ Y) where
  lo := (B.pair X Y).rect p.lo q.hi ⊔ (B.pair X Y).rect p.hi q.lo
  hi := (B.pair X Y).rect p.hi q.hi
  ordered := (B.pair X Y).cell_le p.ordered q.ordered

def Span.pair [B.Independent] (p : Span B X) (q : Span B Y) :
    IndepPair p.Cut q.Cut (p.cell q).Cut :=
  (B.pair X Y).slice p.ordered q.ordered

def Span.push (p : Span B X) (i : B.Emb H) : Span H X :=
  ⟨i p.lo, i p.hi, i.app_le_app.mpr p.ordered⟩

/-- The second span has endpoints exactly the images of the first's. -/
structure Align (i : B.Emb H) (p : Span B X) (p' : Span H X) : Prop where
  lo : i p.lo = p'.lo
  hi : i p.hi = p'.hi

variable {p : Span B X} {p' : Span H X} {q : Span B Y} {q' : Span H Y}

def Align.pane (hp : Align i p p') : Pane i X :=
  ⟨_, _, _, _, p.ordered, p'.ordered, hp.lo, hp.hi⟩

def Align.hom (hp : Align i p p') : RankHom p.Cut p'.Cut :=
  hp.pane.hom

theorem Align.cell [B.Independent] [H.Independent] (hp : Align i p p') (hq : Align i q q') :
    Align i (p.cell q) (p'.cell q') :=
  ⟨(hp.pane.cell hq.pane).mapLo, (hp.pane.cell hq.pane).mapHi⟩

theorem Span.align (p : Span B X) (i : B.Emb H) : Align i p (p.push i) :=
  ⟨rfl, rfl⟩

/-- Conditions satisfied by the graph's full lift (we need no separate
full-lift hypothesis). -/
structure Arrow (p : Span B X) (q : Span B Y) where
  rel : B.pred (bip X Y)
  dom : B.dom rel = p.hi
  ran : B.ran rel ≤ q.hi
  lo : B.image rel p.lo = q.lo

namespace Arrow

variable (f : Arrow p q)

/-- The same arrow upstairs. -/
def lift (hp : Align i p p') (hq : Align i q q') : Arrow p' q' where
  rel := i f.rel
  dom := by rw [← i.app_dom, f.dom, hp.hi]
  ran := by rw [← i.app_ran, ← hq.hi]; exact i.app_le_app.mpr f.ran
  lo := by rw [← hp.lo, ← i.app_image, f.lo, hq.lo]

private theorem mono_image : Monotone (B.image f.rel) :=
  fun _ _ h => B.map_mono _ (inf_le_inf le_rfl (B.pre_mono _ h))

def image (x : p.Cut) : q.Cut where
  val := B.image f.rel x.val
  lower := by exact f.lo.ge.trans (f.mono_image x.lower)
  upper := by exact (B.map_mono bip.snd inf_le_left).trans f.ran

private theorem le_reverse {x y} (hx : x ≤ p.hi) (h : B.image f.rel x ≤ y) :
    x ≤ B.map bip.fst (f.rel ⊓ B.pre bip.snd y) := by
  have hx' : x ≤ B.map bip.fst f.rel := hx.trans f.dom.ge
  calc
    _ = B.map bip.fst (f.rel ⊓ B.pre bip.fst x) :=
      ((B.map_inf_pre ..).trans (inf_eq_right.mpr hx')).symm
    _ ≤ _ := B.map_mono _ (le_inf inf_le_left (B.map_le_iff.mp h))

def pre (y : q.Cut) : p.Cut where
  val := B.map bip.fst (f.rel ⊓ B.pre bip.snd y.val)
  lower := by exact f.le_reverse p.ordered (f.lo.le.trans y.lower)
  upper := by exact (B.map_mono _ inf_le_left).trans f.dom.le

theorem gc : GaloisConnection f.image f.pre := by
  intro x y
  simp only [RankIcc.le_def, image, pre]
  refine ⟨f.le_reverse x.upper, fun h => (f.mono_image h).trans ?_⟩
  rw [RawPP.image, B.map_le_iff, B.pre_map]
  apply (inf_sup_le_assoc_of_le _ inf_le_left).trans
  refine sup_le (B.map_le_iff.mp ?_) inf_le_right
  exact (f.mono_image (show ⊥ ≤ p.lo from bot_le)).trans (f.lo.le.trans y.lower)

theorem mono : Monotone f.image := f.gc.monotone_l

theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot

private theorem gap_eq_val (x y : p.Cut) : gap x y = B.len.gap x.val y.val := by
  simp [gap, RankIcc.rk_eq, RawPP.Length.gap, RankPP.rk_eq]

theorem gap_image (x y : p.Cut) : gap (f.image x) (f.image y) ≤ gap x y := by
  rw [gap_eq_val, gap_eq_val]
  simp only [image, RawPP.image]
  refine (B.mono.gap_map ..).trans ?_
  rw [inf_comm, inf_comm f.rel]
  exact (B.mono.gap_inf_right ..).trans (B.mono.gap_pre ..)

theorem gap_pre (x y : q.Cut) : gap (f.pre x) (f.pre y) ≤ gap x y := by
  rw [gap_eq_val, gap_eq_val]
  simp only [pre]
  refine (B.mono.gap_map ..).trans ?_
  rw [inf_comm, inf_comm f.rel]
  exact (B.mono.gap_inf_right ..).trans (B.mono.gap_pre ..)

/-- Equality of the two ranks across the square. -/
theorem gap_adjunction (x : p.Cut) (y : q.Cut) :
    gap x (f.pre y) = gap (f.image x) y :=
  le_antisymm ((gap_mono_left (f.gc.le_u_l x) _).trans (f.gap_pre _ _))
    ((gap_anti_right (f.gc.l_u_le y) _).trans (f.gap_image _ _))

theorem continuous : Continuous f.image := by
  suffices LipschitzWith 1 f.image from this.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_rdist, dist_eq_rdist, NNReal.coe_one, one_mul]
  exact add_le_add (f.gap_image ..) (f.gap_image ..)

variable (hp : Align i p p') (hq : Align i q q')

theorem lift_image (x : p.Cut) : (f.lift hp hq).image (hp.hom x) = hq.hom (f.image x) :=
  RankIcc.ext (i.app_image f.rel x.val).symm

theorem lift_pre (y : q.Cut) : (f.lift hp hq).pre (hq.hom y) = hp.hom (f.pre y) := by
  refine RankIcc.ext ?_
  change _ = i (B.map bip.fst (f.rel ⊓ B.pre bip.snd y.val))
  rw [i.app_map, i.app_inf, i.app_pre]
  rfl

/-- Increases scores by at least d. -/
def Gain [B.Complete] (F : Score p.Cut) (G : Score q.Cut) (d : ℝ) : Prop :=
  ∀ t, f.image (F.ge t) ≤ G.ge (t + d)

end Arrow

end OAI.ArithmeticGeometry.Langlands.Viaduct.Trim
