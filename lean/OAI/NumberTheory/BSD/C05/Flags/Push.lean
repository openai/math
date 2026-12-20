module

public import OAI.NumberTheory.BSD.C05.Flags.Basic

/-!
# Convenience API for pushing flags

Specializations of `OAI.NumberTheory.ShaFiniteness.Flags.Push` to `OAI.NumberTheory.ShaFiniteness.F`, to help elaboration.
Also more lemmas for `OAI.NumberTheory.ShaFiniteness.RIso`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open HeckeWeil.AR
open scoped unitInterval

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {c d : ℝ}

lemma pushF_id (x : F L) : pushF id x = x := push_id x

namespace Push

variable (p : Push c f)
include p

lemma cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  p.cut_push (X := F L) (Y := F M) x t

lemma pushF_mono : Monotone (pushF f : F L → F M) :=
  p.push_mono (X := F L) (Y := F M)

lemma pushF_zero : pushF f (0 : F L) = (0 : F M) :=
  p.push_zero (X := F L) (Y := F M)

lemma pushF_shift (x : F L) (s : ℝ) : pushF f (shift x s) = shift (pushF f x) s :=
  p.push_shift (X := F L) (Y := F M) x s

lemma pushF_anchor (s : ℝ) : pushF f (anchor s : F L) = (anchor s : F M) :=
  p.push_anchor (X := F L) (Y := F M) s

lemma pushF_ind (U : L) : pushF f (ind U : F L) = (ind (f U) : F M) :=
  p.push_ind (X := F L) (Y := F M) U

lemma pushF_dil (s : ℝ) (x : F L) : pushF f (dil s x) = dil s (pushF f x) :=
  p.push_dil (X := F L) (Y := F M) s x

lemma pushF_clip (x : F L) (a b : ℝ) : pushF f (clip x a b) = clip (pushF f x) a b :=
  p.push_clip (X := F L) (Y := F M) x a b

lemma gap_pushF_le (x y : F L) : gap (pushF f x) (pushF f y) ≤ c * gap x y :=
  p.gap_push_le (X := F L) (Y := F M) x y

lemma d1_pushF_le (x y : F L) : d1 (pushF f x) (pushF f y) ≤ c * d1 x y :=
  p.d1_push_le (X := F L) (Y := F M) x y

lemma call_pushF_le (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s ≤ c * call x y s :=
  p.call_push_le (X := F L) (Y := F M) x y s

lemma dist_pushF_sq_le (x y : F L) : dist (pushF f x) (pushF f y) ^ 2 ≤ c * dist x y ^ 2 :=
  p.dist_push_sq_le (X := F L) (Y := F M) x y

lemma size_pushF_sq_le (x : F L) : size (pushF f x) ^ 2 ≤ c * size x ^ 2 :=
  p.size_push_sq_le (X := F L) (Y := F M) x

lemma lipschitz_pushF : LipschitzWith (Real.sqrt c).toNNReal (pushF f : F L → F M) :=
  p.lipschitz_push (X := F L) (Y := F M)

lemma continuous_pushF : Continuous (pushF f : F L → F M) :=
  p.continuous_push (X := F L) (Y := F M)

lemma pushF_comp {g : M → N} (q : Push d g) (x : F L) :
    pushF (g ∘ f) x = (pushF g (pushF f x) : F N) :=
  p.push_comp (X := F L) (Y := F M) (Z := F N) q x

lemma pushF_chord {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) h t

lemma pushF_cadd {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) h

end Push

namespace Grade

variable (p : Grade c f)
include p

lemma marginal_pushF (x : F L) :
    displ 0 (pushF f x) = ENNReal.ofReal c • displ 0 x :=
  p.marginal_push (X := F L) (Y := F M) x

lemma len_pushF (x : F L) : len (pushF f x) = c * len x :=
  p.len_push (X := F L) (Y := F M) x

lemma size_pushF_sq (x : F L) : size (pushF f x) ^ 2 = c * size x ^ 2 :=
  p.size_push_sq (X := F L) (Y := F M) x

lemma le_pair_pushF (x y : F L) :
    c * pair x y ≤ pair (pushF f x) (pushF f y) :=
  p.le_pair_push (X := F L) (Y := F M) x y

lemma displ_pushF_of_dist {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push_of_dist (X := F L) (Y := F M) h

end Grade

namespace Embed

variable (p : Embed c f)
include p

lemma gap_pushF (x y : F L) :
    gap (pushF f x) (pushF f y) = c * gap x y :=
  p.gap_push (X := F L) (Y := F M) x y

lemma call_pushF (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s = c * call x y s :=
  p.call_push (X := F L) (Y := F M) x y s

lemma displ_pushF (x y : F L) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push (X := F L) (Y := F M) x y

lemma dist_pushF_sq (x y : F L) :
    dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2 :=
  p.dist_push_sq (X := F L) (Y := F M) x y

lemma pair_pushF (x y : F L) :
    pair (pushF f x) (pushF f y) = c * pair x y :=
  p.pair_push (X := F L) (Y := F M) x y

lemma pushF_chord (x y : F L) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) x y t

lemma pushF_cadd (x y : F L) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) x y

lemma pushF_inf (x y : F L) :
    pushF f (x ⊓ y) = (pushF f x) ⊓ pushF f y :=
  p.push_inf (X := F L) (Y := F M) x y

lemma pushF_sup (x y : F L) :
    pushF f (x ⊔ y) = (pushF f x) ⊔ pushF f y :=
  p.push_sup (X := F L) (Y := F M) x y

end Embed

namespace RIso

variable (e : RIso L M)

lemma isometry_pushF : Isometry (pushF e : F L → F M) :=
  e.isometry_push (X := F L) (Y := F M)

lemma symm_pushF_pushF (x : F L) : pushF e.symm (pushF e x) = x :=
  e.symm_push_push (X := F L) (Y := F M) x

lemma pushF_symm_pushF (y : F M) : pushF e (pushF e.symm y : F L) = y :=
  e.push_symm_push (X := F L) (Y := F M) y

lemma isometry : Isometry e :=
  Isometry.of_dist_eq fun x y => (e.embed.dist_eq x y).trans (one_mul _)

lemma gap_eq (x y : L) : gap (e x) (e y) = gap x y :=
  (e.embed.gap_eq _ _).trans (one_mul _)

lemma pushF_refl (x : F L) : pushF (refl L) x = x := pushF_id x

lemma pushF_trans (g : RIso M N) (x : F L) :
    pushF (e.trans g) x = pushF g (pushF e x) :=
  e.toPush.pushF_comp g.toPush x

lemma pushF_one (x : F L) : pushF (1 : RIso L L) x = x := pushF_id x

lemma pushF_mul (f g : RIso L L) (x : F L) :
    pushF (f * g) x = pushF f (pushF g x) :=
  g.pushF_trans f x

lemma pair_pushF (x y : F L) : pair (pushF e x) (pushF e y) = pair x y :=
  (e.embed.pair_pushF _ _).trans (one_mul _)

lemma gap_pushF (x y : F L) : gap (pushF e x) (pushF e y) = gap x y :=
  (e.embed.gap_pushF _ _).trans (one_mul _)

lemma len_pushF (x : F L) : len (pushF e x) = len x :=
  (e.embed.toGrade.len_pushF _).trans (one_mul _)

lemma size_pushF (x : F L) : size (pushF e x) = size x := by
  rw [size, size, ← e.toPush.pushF_zero, e.isometry_pushF.dist_eq]

end RIso

lemma Simple.pushF {x : F L} (hx : Simple x) (hf : Push c f) : Simple (pushF f x) := by
  rw [Simple, show cut (ShaFiniteness.pushF f x) = f ∘ cut x from funext (hf.cut_pushF x), Set.range_comp]
  exact Set.Finite.image _ hx

end OAI.NumberTheory.ShaFiniteness
