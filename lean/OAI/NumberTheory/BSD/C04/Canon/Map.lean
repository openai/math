module
public import OAI.NumberTheory.BSD.C04.Canon.CA
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Presenting arithmetic on canonical flags

Transfer an arithmetic geometry along a length-preserving order isomorphism
of the underlying rank lattices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.Arith

open BSD.C02 BSD.C04 ShaFiniteness

variable {K : NF} (a : Arith.{1} K.wt)
variable {L : Type 1} [RankLat L] (e : RIso L a.L)

/-- The change of coordinates to native flags. -/
abbrev view : F L → a.X := push e

lemma view_ind (U : L) : a.view e (indic U) = ind (e U) :=
  e.toPush.push_ind (X := F L) (Y := a.X) U

lemma view_cut (f : F L) (t : ℝ) : cut (a.view e f) t = e (cut f t) :=
  e.toPush.cut_push (X := F L) (Y := a.X) f t

lemma view_zero : a.view e 0 = 0 := e.toPush.push_zero (X := F L) (Y := a.X)

lemma view_shift (f) (t : ℝ) : a.view e (shift f t) = shift (a.view e f) t :=
  e.toPush.push_shift (Y := a.X) _ _

lemma view_dil (t : ℝ) (f) : a.view e (dil t f) = dil t (a.view e f) :=
  e.toPush.push_dil (Y := a.X) _ _

lemma view_isometry : Isometry (a.view e) :=
  e.isometry_push (X := F L) (Y := a.X)

lemma view_surjective : Function.Surjective (a.view e) :=
  fun y => ⟨_, e.push_symm_push (X := F L) (Y := a.X) y⟩

lemma dist_view (f g) : dist (a.view e f) (a.view e g) = dist f g :=
  (a.view_isometry e).dist_eq _ _

lemma size_view (f) : size (a.view e f) = size f := by
  rw [size, ← a.view_zero e, dist_view]
  rfl

lemma pair_view (f g) : pair (a.view e f) (a.view e g) = pair f g := by
  simp only [pair, size_view, dist_view]

lemma aug_view (s z f x) :
    aug K.wt (fun v => a.R v ∘ a.view e) (a.h ∘ a.view e) s z f x =
    aug K.wt a.R a.h s z (a.view e f) (a.view e x) := by
  simp only [aug, reward, pair_view, charge, Function.comp_apply, view_dil]

lemma arithmetic_view :
    Arithmetic K.wt (fun v => a.R v ∘ a.view e) (a.h ∘ a.view e) where
  weights := a.arith.weights
  solar v := {
    size x := ((a.arith.solar v).size _).trans (a.size_view ..)
    dist_le x y := ((a.arith.solar v).dist_le ..).trans_eq (a.dist_view ..)
    shift x t := by simp only [Function.comp_apply, view_shift, (a.arith.solar v).shift]
  }
  nonneg x := a.arith.nonneg _
  anchor t := by
    simpa only [Function.comp_apply, anchor, view_shift, view_zero] using a.arith.anchor t
  homog t ht x := by simp only [Function.comp_apply, view_dil, a.arith.homog ht]
  lsc := a.arith.lsc.comp (a.view_isometry e).continuous
  aug_convex s z x y t := by
    have E : a.view e (chord x y t) = chord (a.view e x) (a.view e y) t :=
      e.embed.push_chord (Y := a.X) x y t
    simp only [aug_view, view_zero, E]
    exact a.arith.aug_convex ..
  mono v := (a.arith.mono v).comp e.toPush.push_mono
  aug_submod s z x y := by
    have i : a.view e (x ⊓ y) = a.view e x ⊓ a.view e y :=
      e.embed.push_inf (Y := a.X) _ _
    have j : a.view e (x ⊔ y) = a.view e x ⊔ a.view e y :=
      e.embed.push_sup (Y := a.X) _ _
    simp only [aug_view, view_zero, i, j]
    exact a.arith.aug_submod ..

/-- Canonical presentation of the arithmetic on a given rank lattice. -/
abbrev canon : CA K where
  L := L
  Y := a.Y
  R v := a.R v ∘ a.view e
  h := a.h ∘ a.view e
  arith := a.arithmetic_view e

lemma canon_h (f : F L) : (a.canon e).h f = a.h (a.view e f) := rfl

lemma canon_R (v) (f : F L) : (a.canon e).R v f = a.R v (a.view e f) := rfl

lemma canon_ht (U : L) : (a.canon e).ht U = a.ht (e U) :=
  congrArg a.h (a.view_ind e U)

lemma canon_spec (v) (U : L) (d) : (a.canon e).spec v U d = a.spec v (e U) d := by
  change a.R v (a.view e (dil d (indic U))) = a.R v (dil d (ind (e U)))
  rw [view_dil, view_ind]

lemma canon_opt (s) (f z : F L) :
    a.view e ((a.canon e).opt s f z) =
      hn (aug K.wt a.R a.h s (fun v => a.R v (a.view e z)) (a.view e f)) := by
  symm
  apply (a.arith.aug_cost ..).unique
  let y := fun v => a.R v (a.view e z)
  intro x'
  obtain ⟨x, rfl⟩ := a.view_surjective e x'
  simp only [objective, size_view, ← aug_view]
  exact ((a.canon e).arith.aug_cost s y f).isHN x

end OAI.NumberTheory.HeckeWeil.AR.Arith
