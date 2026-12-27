module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Mean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Plane.ArenaOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.DiagLemmas

/-!
# Reading interface

A reading on the common tensor-product object uses blocks, each indexed
by a quotient on the incidence side and supplied a (clipped) flag on the
digit side. We record stability from output measurements (first and second
moments), and degree control from common sums as in P7 common prefixes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
open P2 SharedCat MeasureTheory

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (P : Plane X)

theorem cylY_isMap : Score.IsMap P.cylY := by
  refine Score.IsMap.of_continuous (OrderHomClass.mono _) ?_ (map_bot _) (map_top _)
  refine Isometry.continuous (Isometry.of_dist_eq fun x y => ?_)
  simp only [LengthLattice.dist_eq, ← map_sup, ← map_inf, P.cylY_size]

/-- Digit flag on the common object. -/
def raise (f : Score P.Y) : Score P.Z := f.map P.cylY (cylY_isMap P)

@[simp] lemma raise_level (f : Score P.Y) (t) : (raise P f).level t = P.cylY (f.level t) := rfl

@[simp] lemma raise_law (f : Score P.Y) : (raise P f).law = f.law := by
  apply Score.ext_real_Ici
  simp [Score.law_Ici]

theorem raise_l2 {f : Score P.Y} (hf : f.L2) : (raise P f).L2 := by
  rwa [Score.L2, raise_law]

theorem raise_add (f g : Score P.Y) : raise P (f + g) = raise P f + raise P g :=
  Score.map_add_of _ _ _ _ (map_inf _) (map_sup _)

@[simp] lemma raise_zero : raise P 0 = 0 := by simp [raise]

@[simp] lemma raise_scale (f : Score P.Y) (c) :
    raise P (f.scale c) = (raise P f).scale c := by simp [raise]

variable {I : Type} [Fintype I]

/-- Defect of the block map. -/
def deficit (K : I → X) : ℝ :=
  (∑ i, codim (K i)) - 1 + 2 * size (Finset.univ.inf K)

structure Mosaic where
  /-- Play the digit-side flags through the quotient blocks (cap above at h). -/
  play {I : Type} [Fintype I] (h : ℝ) (K : I → X) (f : I → Score P.Y) : Score P.Z
  levels {I : Type} [Fintype I] (h) (K : I → X) (f) (t) :
    (play h K f).level t =
      if t ≤ h then Finset.univ.inf (fun i => P.block (K i) ((f i).level t)) else ⊥
  trace {I : Type} [Fintype I] {h} (hh : 0 ≤ h) (K : I → X)
    {f : I → Score P.Y} (hf : ∀ i, Box h (f i)) :
    |(play h K f).trace - ∑ i, codim (K i) * (f i).trace| ≤ h * deficit K
  inner {I : Type} [Fintype I] {h} (hh : 0 ≤ h) (K : I → X)
    {f g : I → Score P.Y} (hf : ∀ i, Box h (f i)) (hg : ∀ i, Box h (g i)) :
    |(play h K f).inner (play h K g) - ∑ i, codim (K i) * (f i).inner (g i)| ≤
      3 * h ^ 2 * deficit K
  conserve {I : Type} [Fintype I] {h} (hh : 0 ≤ h) (K : I → X)
    {R D : Score P.Y} (hr : R.L2) (hd : D.L2)
    (hlo : R.shift (-h) ≤ D) (hhi : D ≤ R.shift h)
    {f : I → Score P.Y} (hf : ∀ i, Box h (f i)) (he : ∀ i, R + f i = D) (U : P.Z) :
    (raise P R).deg U + (play h K f).deg U ≤ (raise P D).deg U + 2 * h * deficit K

namespace Mosaic

variable {P} (m : Mosaic P) {h : ℝ} {K : I → X} {f : I → Score P.Y}

theorem box (hh : 0 ≤ h) (K : I → X) (hf : ∀ i, Box h (f i)) :
    Box h (m.play h K f) where
  lo := by
    rw [Score.const_le_iff, levels, _root_.ite_eq_left (neg_le_self hh)]
    simp [Score.level_top_of_le (hf _).lo le_rfl]
  hi := by
    intro t
    rw [levels, Score.level_const]
    split <;> simp

/-- In the mono case even above the cap the intersection is right. -/
theorem levels_eq (hk : Finset.univ.inf K = ⊥) (hf : ∀ i, Box h (f i)) (t) :
    (m.play h K f).level t = Finset.univ.inf fun i => P.block (K i) ((f i).level t) := by
  rcases le_or_gt t h with ht | ht
  · rw [m.levels, _root_.ite_eq_left ht]
  · rw [m.levels, _root_.ite_eq_right ht.not_ge]
    simp_rw [Score.level_bot_of_lt (hf _).hi ht]
    rw [← P.block_finset_inf_left, hk]
    simp

theorem play_const (hk : Finset.univ.inf K = ⊥) {g : Score P.Y} (hg : Box h g) :
    m.play h K (fun _ => g) = raise P g := by
  ext t
  rw [m.levels_eq hk (fun _ => hg), ← P.block_finset_inf_left, hk,
    P.block_bot_left, raise_level]

end Mosaic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
