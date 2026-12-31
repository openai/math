module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Index compatibility and pairing transfer along amplification
-/

@[expose] public section

noncomputable section
open Filter hiding map_bot map_top

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed

variable {o : OrdFrame} {F K : GField} {m : o.Axes} {h : F ≤ K}

section
open _root_.NumberField

/-- Matrix of a radix multiplication. -/
def factorMatrix (F : GField) (m : o.Axes) (i : Ix) : Mat F m m := by
  classical
  exact fun n => Matrix.diagonal (fun _ => (factor i n : 𝓞 F))

lemma extend_factorMatrix (i : Ix) :
    extend h (factorMatrix F m i) = factorMatrix K m i := by
  classical
  funext n
  apply Matrix.ext
  intro a b
  simp only [extend, Matrix.map_apply, factorMatrix, Matrix.diagonal_apply]
  split <;> simp

lemma row_factorMatrix (i : Ix) (U V : o.Width) :
    row U V (factorMatrix F m i) = rad F m U V i := by
  classical
  change arrow V U (matrix _) = arrow V U (scaleOp _)
  congr 1
  funext n
  apply AddMonoidHom.ext
  intro x
  funext a
  rw [matrix_apply, factorMatrix, Matrix.mulVec_diagonal, scaleOp_apply, Pi.smul_apply,
    nsmul_eq_mul]

lemma bound_factorMatrix {i : Ix} (hi : 0 ≤ i) :
    Bound (factorMatrix F m i) i.degree := by
  classical
  refine ⟨Gauge.ofWidth (widthOf o i hi), Eventually.of_forall fun n a b => ?_⟩
  change house (algebraMap (𝓞 F) F _) ≤ factor i n
  rw [factorMatrix, Matrix.diagonal_apply]
  split
  · rw [map_natCast]
    exact le_of_eq (by simpa using house_intCast (K := F) (factor i n))
  · simp [house]

end

namespace Machine.Album

private lemma map_positive {L N : Type}
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice N] [Ranked N] [CutOK N]
    (f : RankHom L N) (hf : 0 < f.scale) {g : ℝ → L} {k : ℝ → N}
    (h : ∀ t, f (g t) = k t) :
    f.mapScore (.ofPositive g) = .ofPositive k := by
  have he : (∀ᶠ t in atTop, g t = ⊥) ↔ (∀ᶠ t in atTop, k t = ⊥) := by
    refine eventually_congr (Eventually.of_forall fun t => ?_)
    simpa only [h, map_bot] using (f.injective hf).eq_iff (a := g t) (b := ⊥) |>.symm
  by_cases hg : ∀ᶠ t in atTop, g t = ⊥
  · rw [Score.ofPositive, dite_eq_left hg, Score.ofPositive, dite_eq_left (he.mp hg)]
    apply Score.ext_gt
    intro t
    simp [Score.gt_ofAntitone, f.map_iSup, apply_ite f, h]
  · rw [Score.ofPositive, dite_eq_right hg, Score.ofPositive, dite_eq_right (mt he.mpr hg), f.mapScore_zero]

variable {T : PlaceTower} {M : Machine o T} (a : M.Album h) {U W : o.Width} {i : Ix}

lemma pairs_rad (hi : 0 ≤ i) (hw : W.w + i.degree ≤ U.w) :
    (a.copy m U).Pairs (a.copy m W) (rad F m U W i) (rad K m U W i) := by
  rw [← row_factorMatrix, ← row_factorMatrix, ← extend_factorMatrix (h := h)]
  exact a.row ((bound_factorMatrix hi).mono (by linarith))

lemma scale_pos :
    0 < ((a.copy m W).map M.gen).up.scale := by
  rw [Series.scale]
  exact_mod_cast a.card_pos

lemma up_index (hi : 0 ≤ i) :
    ((a.copy m W).map M.gen).up (M.index F m W i) = M.index K m W i := by
  rcases le_total W.w i.degree with hw|hw
  · rw [M.index_top hi hw, M.index_top hi hw, map_top]
  let V := o.width (W.w - i.degree)
  have hp := a.pairs_rad (m := m) (U := W) (W := V) hi (by
    rw [show V.w = _ from width_w (sub_nonneg.mpr hw), sub_add_cancel])
  have e := (hp.map M.gen).pull ⊥
  rw [map_bot, Mor.pull_bot, Mor.pull_bot] at e
  exact e.symm

lemma up_ramp {f : Profile F.G} (hf : f.Step) :
    ((a.copy m W).map M.gen).up.mapScore ((M.reed F m W).ramp f) =
      (M.reed K m W).ramp (refineSlot h f) :=
  map_positive _ a.scale_pos fun _ => a.refine_slot (hf.smul _)

lemma up_weight (p : Nat.Primes) (t : ℝ) :
    ((a.copy m W).map M.gen).up.mapScore ((M.reed F m W).weight p t) =
      (M.reed K m W).weight p t :=
  map_positive _ a.scale_pos fun _ =>
    a.up_index (Finsupp.single_nonneg.mpr (le_max_right ..))

variable {R : Arith} [LengthComplete R.G] {x : Hub R}

/-- A Sync witness transports to any pairing accepting the amplified pairs. -/
lemma sync {P : ScorePair (M.Slab K m W) x.X.Cut} (hc : x.Covers K)
    (hs : (M.reed K m W).Sync (x.reed K) P)
    {Q : ScorePair (M.Slab F m W) x.X.Cut}
    (hp : ∀ s y, P.rel (((a.copy m W).map M.gen).up.mapScore s) y → Q.rel s y) :
    (M.reed F m W).Sync (x.reed F) Q where
  ramp {f} hf := by
    have e : (x.reed K).ramp (refineSlot h f) = (x.reed F).ramp f :=
      congrArg Score.ofPositive (funext fun t => hc h ((1 - t).toNNReal • f))
    apply hp
    rw [a.up_ramp hf, ← e]
    exact hs.ramp (step_refine hf)
  weight p t := by
    apply hp
    rw [a.up_weight]
    exact hs.weight p t

end Machine.Album
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
