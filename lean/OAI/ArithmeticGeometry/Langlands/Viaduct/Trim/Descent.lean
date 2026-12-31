module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Trim.Window
import OAI.ArithmeticGeometry.Langlands.Viaduct.Projection
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Descending score increases on maps

`Align.gain`: transfer of a lower bound on the score increase through
projection (on corresponding intervals in any two systems).
`Descender`: the data and compatibility properties we need for trim.
A descender follows at once from `Laminates` by using projection.
They can also be composed along a tower of systems.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Trim

open NumberTheory.Langlands

open scoped Ac

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} {i : B.Emb H} {X Y : W}
variable {p : Span B X} {p' : Span H X} {q : Span B Y} {q' : Span H Y}

theorem Align.rk_hom (hp : Align i p p') (x : p.Cut) : rk (hp.hom x) = rk x :=
  (hp.hom.rk_apply x).trans (one_mul _)

private theorem dominates {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {F : Score L} {G : Score M} (hF : F.L1) (hG : G.L1)
    (hr : rk (⊤ : L) = rk (⊤ : M)) {d : ℝ}
    (h : ∀ t, rk (F.ge t) ≤ rk (G.ge (t+d))) : F.mean + rk (⊤ : L) * d ≤ G.mean := by
  rw [← Score.mean_constant, ← Score.mean_add hF (Score.bounded_constant _).l2.l1,
    ← Score.addConst_eq_add]
  obtain ⟨i, e⟩ := Score.mean_by_layer (hF.addConst d)
  obtain ⟨j, e'⟩ := Score.mean_by_layer hG
  rw [e, e']
  refine MeasureTheory.integral_mono i j fun t => ?_
  rw [hr, Score.ge_addConst]
  exact sub_le_sub (by simpa using h (t-d)) le_rfl

variable [B.Complete] [H.Complete]

/-- Compare differences of objectives by comparing the induced
filtrations on the two intervals in the gap adjunction. -/
private theorem Arrow.transfer (f : Arrow p q)
    {F : Score p.Cut} {G : Score q.Cut} (hF : F.L1) (hG : G.L1)
    {d : ℝ} (h : f.Gain F G d) (t : ℝ) (x : p.Cut) (y : q.Cut) :
    let z := x ⊓ f.pre y
    let w := f.image x ⊔ y
    F.pair (.ind x) - t * rk x - (F.pair (.ind z) - t * rk z) ≤
      G.pair (.ind w) - (t+d) * rk w - (G.pair (.ind y) - (t+d) * rk y) := by
  intro z w
  have hr : rk x - rk z = rk w - rk y :=
    (f.gap_adjunction ..).trans (gap_eq ..)
  have hx : z ≤ x := inf_le_left
  have hy : y ≤ w := le_sup_right
  suffices (F.slice hx).mean + (rk x - rk z) * d ≤ (G.slice hy).mean by
    rw [Score.mean_slice hF, Score.mean_slice hG] at this
    linear_combination this - (t+d) * hr
  refine dominates (hF.slice hx) (hG.slice hy) hr fun s => ?_
  rw [Score.ge_slice, Score.ge_slice, RankIcc.rk_cut, RankIcc.rk_cut]
  calc
    _ = gap (F.ge s ⊓ x) (f.pre y) := by rw [gap, inf_assoc]
    _ = gap (f.image (F.ge s ⊓ x)) y := f.gap_adjunction ..
    _ ≤ gap (G.ge (s+d) ⊓ w) y :=
      gap_mono_left (le_inf ((f.mono inf_le_left).trans (h s))
        ((f.mono inf_le_right).trans le_sup_left)) _
    _ = _ := by rw [gap, inf_assoc, inf_eq_right.mpr hy]

namespace Align

variable (hp : Align i p p') (hq : Align i q q')

/-- Projection of a score in this interval. -/
def project (F : Score p'.Cut) : Score p.Cut :=
  bearing hp.hom F

/-- Projection preserves score increases. -/
theorem gain (f : Arrow p q)
    {F : Score p'.Cut} {G : Score q'.Cut} (hF : F.L1) (hG : G.L1)
    {d : ℝ} (h : (f.lift hp hq).Gain F G d) :
    f.Gain (hp.project F) (hq.project G) d := by
  intro t
  let x := (hp.project F).ge t
  let y := (hq.project G).ge (t+d)
  suffices Bearing.Best hq.hom G (t+d) (f.image x ⊔ y) from
    le_sup_left.trans (Bearing.greatest _ hG this)
  intro a
  have u := (f.lift hp hq).transfer hF hG h t (hp.hom x) (hq.hom y)
  dsimp only at u
  rw [f.lift_pre, f.lift_image, ← map_inf, ← map_sup] at u
  simp only [rk_hom] at u
  refine (Bearing.opt _ hG _ a).trans (sub_nonneg.mp ?_)
  exact (sub_nonneg.mpr (Bearing.opt hp.hom hF t (x ⊓ f.pre y))).trans u

end Align

variable [B.Independent] [H.Independent]

/-- A recipe for descending interval flags which preserves bounds, means,
addition of scores on products, and score increases (all for bounded flags). -/
structure Descender (i : B.Emb H) where
  lower {X : W} {p : Span B X} {p' : Span H X} (hp : Align i p p') (F : Score p'.Cut) :
    Score p.Cut
  bounds {X : W} {p : Span B X} {p' : Span H X} (hp : Align i p p')
    {F : Score p'.Cut} {a b : ℝ} :
    F.InRange a b → (lower hp F).InRange a b
  mean {X : W} {p : Span B X} {p' : Span H X} (hp : Align i p p')
    {F : Score p'.Cut} :
    F.Bounded → (lower hp F).mean = F.mean
  tensor {X Y : W} {p : Span B X} {p' : Span H X} {q : Span B Y} {q' : Span H Y}
    (hp : Align i p p') (hq : Align i q q')
    {F : Score p'.Cut} {G : Score q'.Cut} :
    F.Bounded → G.Bounded →
      lower (hp.cell hq) ((p'.pair q').tensor F G) =
        (p.pair q).tensor (lower hp F) (lower hq G)
  gain {X Y : W} {p : Span B X} {p' : Span H X} {q : Span B Y} {q' : Span H Y}
    (hp : Align i p p') (hq : Align i q q') (f : Arrow p q)
    {F : Score p'.Cut} {G : Score q'.Cut} {d : ℝ} :
    F.Bounded → G.Bounded → (f.lift hp hq).Gain F G d →
      f.Gain (lower hp F) (lower hq G) d

namespace Descender

theorem bounded (D : Descender i) (hp : Align i p p') {F : Score p'.Cut}
    (h : F.Bounded) : (D.lower hp F).Bounded := by
  obtain ⟨_, _, h⟩ := h
  exact (D.bounds hp h).bounded

theorem constant (D : Descender i) (hp : Align i p p') (c : ℝ) :
    D.lower hp (.constant c) = .constant c :=
  have h : (Score.constant (L := p'.Cut) c).InRange c c := ⟨le_rfl, le_rfl⟩
  le_antisymm (D.bounds hp h).2 (D.bounds hp h).1

/-- Use genuine projection when it commutes with tensor. -/
def projection (h : Laminates i) : Descender i where
  lower hp := hp.project
  bounds hp := by intro _ _ _ hF; exact Bearing.inRange hp.hom rfl hF
  mean hp := by intro _ hF; exact Bearing.mean hp.hom hF.l2.l1
  tensor hp hq := by intro _ _ hF hG; exact h hp.pane hq.pane hF hG
  gain hp hq f := by intro _ _ _ hF hG; exact hp.gain hq f hF.l2.l1 hG.l2.l1

theorem projection_lower (h : Laminates i) (hp : Align i p p') (F : Score p'.Cut) :
    (projection h).lower hp F = hp.pane.project F :=
  rfl

variable {M : WireSys W} [M.Complete] [M.Independent] {j : B.Emb M} {k : M.Emb H}
  (D : Descender j) (E : Descender k)

omit [B.Complete] [B.Independent] [M.Complete] [M.Independent] [H.Complete] [H.Independent] in
theorem secondAlign (hp : Align (k.comp j) p p') : Align k (p.push j) p' :=
  ⟨hp.lo, hp.hi⟩

def twice (hp : Align (k.comp j) p p') (F : Score p'.Cut) : Score p.Cut :=
  D.lower (p.align j) (E.lower (secondAlign hp) F)

theorem twice_eq (hp : Align (k.comp j) p p') (F : Score p'.Cut) {m : Span M X}
    (hl : Align j p m) (hr : Align k m p') :
    twice D E hp F = D.lower hl (E.lower hr F) := by
  obtain rfl : p.push j = m := Span.ext hl.lo hl.hi
  rfl

/-- Two successive descents give a descent. -/
def compose : Descender (k.comp j) where
  lower := twice D E
  bounds hp _ _ _ hF := D.bounds (Span.align _ _) (E.bounds (secondAlign hp) hF)
  mean hp _ hF :=
    (D.mean (Span.align _ _) (E.bounded (secondAlign hp) hF)).trans (E.mean (secondAlign hp) hF)
  tensor {X Y p p' q q'} hp hq _ _ hF hG := by
    rw [twice_eq D E _ _ ((p.align j).cell (q.align j))
        ((secondAlign hp).cell (secondAlign hq)), E.tensor (secondAlign hp) (secondAlign hq) hF hG]
    exact D.tensor (p.align _) (q.align _) (E.bounded (secondAlign hp) hF)
      (E.bounded (secondAlign hq) hG)
  gain hp hq f _ _ _ hF hG h := by
    apply D.gain (Span.align _ _) (Span.align _ _) f (E.bounded (secondAlign hp) hF)
      (E.bounded (secondAlign hq) hG)
    exact E.gain (secondAlign hp) (secondAlign hq) _ hF hG h

theorem compose_lower (hp : Align (k.comp j) p p') (F : Score p'.Cut) :
    (D.compose E).lower hp F = D.lower (p.align j) (E.lower (secondAlign hp) F) :=
  rfl

end Descender

end OAI.ArithmeticGeometry.Langlands.Viaduct.Trim
