module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom

/-!
# Loom: stitching the tags
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable {p : Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X : Type} [Finite X]

variable {A : Space D} {t : ℕ}

structure Bind (x y : Patch (p.canvas w) A) (t : ℕ) : Prop where
  left : (prop x).Good
  right : (prop y).Good
  flip : (prop x).Move (.id _) (prop y) t
  flop : (prop y).Move (.id _) (prop x) t

variable (hv : (p.canvas w).Valid)
include hv

lemma seam {a b : State p.data A.abc} (h : Stitch p t a b)
    (ha : good A.port) (s : A.abc → ℝ) :
    Weave (frame (.of (p.canvas w) A s a)) (frame (.of (p.canvas w) A s b)) (.id A) t := by
  obtain ⟨tag,h⟩ := h
  let f (k) : Mat A A := fun x y => if tag x = k then Mat.id A x y else 0
  refine ⟨f,fun k => ?_,?_⟩
  · have e (x y) (h : f k x y ≠ 0) : x = y ∧ tag x = k := by
      simp only [f, Mat.id, Mat.jump] at h
      split_ifs at h <;> simp_all
    refine ⟨fun h g => (e _ _ h).1.symm.trans (e _ _ g).1,
      fun h g => (e _ _ h).1.trans (e _ _ g).1.symm, ?_, ?_⟩
    · intro x y
      change (p.canvas w).allows (f k x y) (s y - s x)
      simp only [f,Mat.id,Mat.jump]
      split_ifs
      · subst y
        rw [sub_self]
        exact hv.id ha
      · exact hv.zero ha ha _
      · exact hv.zero ha ha _


    · intro I _ l r hr
      have : r = l := funext fun i => (e _ _ (hr i)).1.symm
      subst r
      simp only [frame,Panel.state_of]
      exact h k l (fun i => (e _ _ (hr i)).2)
  · change Mat.id A = ∑ k, f k
    refine Mat.ext (fun x y => ?_)
    let F (k) : A.abc → A.abc → Mor A.port A.port := f k
    change _ = (∑ k, F k) x y
    rw [Finset.sum_apply,Finset.sum_apply]
    simp [F,f]


variable (c : (0,0) ∈ w) {L R : Space D}
include c

omit hv c in
@[implicit_reducible] def lay (f : Mat L A) (g : Mat A R) (s : L.abc → ℝ) (v : R.abc → ℝ)
    (a : State p.data L.abc) (d : State p.data R.abc) : Patch (p.canvas w) A :=
  ⟨.of _ _ s a,.of _ _ v d,f,g⟩

lemma bind {f : Mat L A} {g : Mat A R} {s : L.abc → ℝ} {v : R.abc → ℝ}
    {a b : State p.data L.abc} {d e : State p.data R.abc}
    (hs : Stitch p t a b) (ht : Stitch p t d e)
    (hb : Mosaic (p.canvas w).guard b) (he : Mosaic (p.canvas w).guard e)
    (h : (lay (w := w) f g s v a d).Good) :
    Bind (w := w) (lay f g s v a d) (lay f g s v b e) t := by
  have k : (lay (w := w) f g s v b e).Good :=
    ⟨⟨h.lower.port,by simp only [lay,Panel.state_of]; exact hb⟩,
     ⟨h.upper.port,by simp only [lay,Panel.state_of]; exact he⟩⟩
  have hL : good L.port := h.lower.port
  have hR : good R.port := h.upper.port
  refine ⟨⟨frame_good h.lower c,frame_good h.upper c⟩,⟨frame_good k.lower c,frame_good k.upper c⟩,
    ⟨⟨_,seam hv hs hL s,?_⟩,⟨_,seam hv ht hR v,?_⟩⟩,
    ⟨⟨_,seam hv hs.symm hL s,?_⟩,⟨_,seam hv ht.symm hR v,?_⟩⟩⟩
  all_goals
    first | exact (Mat.seq_id f).trans (Mat.id_seq f).symm
          | exact (Mat.id_seq g).trans (Mat.seq_id g).symm

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
