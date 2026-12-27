module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-!
# Representatives of operations

First bare states and tensor via permutation coherence. Then
projective gate action, where one must also check matrix identities.
-/

open Layout

theorem bare_exists_aux (f : ℕ → Core S.e A) :
    ∃ x : S.Space A, ∀ w : S.Layout, x.Rep w (fun n => f n ⊗ₛ w.seat n) := by
  let a (w : S.Layout) : w.Shot A := fun n => f n ⊗ₛ w.seat n
  have good (w v : S.Layout) : Tendsto (w.cross v (a w) (a v)) deep (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n => Eq.symm (dist_eq_zero.mpr ?_)
    dsimp only [pad', pad, a]
    dance
    intros; rfl
  obtain ⟨x,hx⟩ := Space.exists_rep_iff.mpr (good default default)
  exact ⟨x, fun w => (hx.cross_iff _ _).mp (good _ w)⟩

namespace Stabilize

variable {w v u t : S.Layout}

/-- Pairing respects comparison even between four different
spectator layouts. On a common register this is immediate from
triangle and tensor cancellation. -/
theorem cross_pairs (a : w.Shot A) (b : v.Shot B)
    (c : u.Shot A) (d : t.Shot B) (n) :
    (w.pair v).cross (u.pair t) (w.pairs v a b) (u.pairs t c d) n ≤
      w.cross u a c n + v.cross t b d n := by
  calc
    _ = dist (w.pad u a n ⊗ₛ v.pad t b n) (w.pad' u c n ⊗ₛ v.pad' t d n) := by
      unfold cross
      rw [← Core.dist_perm
        (((Reindex.refl (A*B)).mul (braid (w.slot n) (v.slot n) (u.slot n) (t.slot n))).trans
          (braid _ _ _ _))]
      congr 1
      · dsimp only [pad, pairs, pair]; dance; intros; rfl
      · dsimp only [pad', pad, pairs, pair]; dance; intros; rfl
    _ ≤ _ := by
      apply (dist_triangle _ (w.pad' u c n ⊗ₛ v.pad t b n) _).trans
      rw [Core.dist_ten_left, Core.dist_ten_right]
      exact le_rfl

end Stabilize

open Stabilize

theorem Space.ten_exists_aux (x : S.Space A) (y : S.Space B) :
    ∃ z : S.Space (A*B), ∀ w a v b, x.Rep w a → y.Rep v b →
      z.Rep (w.pair v) (w.pairs v a b) := by
  obtain ⟨w,a,ha⟩ := x.represented
  obtain ⟨v,b,hb⟩ := y.represented
  have cmp {u c t d} (hc : x.Rep u c) (hd : y.Rep t d) :
      Tendsto ((w.pair v).cross (u.pair t) (w.pairs v a b) (u.pairs t c d)) deep (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (cross_pairs a b c d)
    simpa using ((ha.cross_iff _ _).mpr hc).add ((hb.cross_iff _ _).mpr hd)
  obtain ⟨z,hz⟩ := exists_rep_iff.mpr (cmp ha hb)
  exact ⟨z, fun _ _ _ _ hc hd => (hz.cross_iff _ _).mp (cmp hc hd)⟩

namespace Stabilize

section Gate

variable {e : Env}

theorem act_natural (g : Gate e A B) (h : Gate e C D)
    (r : Reindex A C) (s : Reindex B D) (x : Core e A)
    (comm : ∀ i b a, h.mat i (s i b) (r i a) = g.mat i b a) :
    (r ◂ₛ x).act h = s ◂ₛ x.act g := by
  unfold Core.perm
  rw [← Core.act_trans, ← Core.act_trans]
  have : (Gate.perm r).trans h = g.trans (.perm s) := by
    apply Gate.ext
    ext i d a
    obtain ⟨b,rfl⟩ := (s i).surjective d
    simp [comm]
  rw [this]

theorem kron_id (A B : Slot) [Live A] [Live B] :
    (Gate.refl (e:=e) A).kron (.refl B) = .refl _ := by
  apply Gate.ext; simp

theorem pad_natural (g : Gate e A B) (x : Core e (A*C)) (y : Core e D) :
    ((.assoc A C D) ◂ₛ (x ⊗ₛ y)).act (g.kron (.refl _)) =
      (.assoc B C D) ◂ₛ (x.act (g.kron (.refl _)) ⊗ₛ y) := by
  rw [← kron_id C D]
  rw [act_natural ((g.kron (.refl C)).kron (.refl D)) _ _ (.assoc B C D)]
  · rw [Core.act_kron, Core.act_refl]
  · intros
    simp only [Gate.mat_kron, Mat.kron_apply, mul_assoc]
    rfl

theorem right_natural (g : Gate e A B) (x : Core e (A*C)) (r : Reindex C D) :
    ((Reindex.refl A).mul r ◂ₛ x).act (g.kron (.refl _)) =
      (Reindex.refl B).mul r ◂ₛ x.act (g.kron (.refl _)) := by
  apply act_natural
  intro i b a
  simp only [Gate.mat_kron, Gate.mat_refl, Mat.kron_apply, Mat.one_apply]
  classical
  change g.mat i b.1 a.1 * (1 : Matrix (D i) (D i) ℂ) (r i b.2) (r i a.2) = _
  simp [Matrix.one_apply]

end Gate

variable {w v : S.Layout}

def through (g : ℕ → Gate S.e A B) (a : w.Shot A) : w.Shot B :=
  fun n => (a n).act ((g n).kron (.refl _))

theorem cross_through (g : ℕ → Gate S.e A B) (a : w.Shot A) (b : v.Shot A) :
    w.cross v (through g a) (through g b) = w.cross v a b := by
  funext n
  symm
  unfold cross pad' pad
  rw [← Core.dist_act ((g n).kron (.refl _)), pad_natural, right_natural, pad_natural]
  rfl

end Stabilize

theorem Space.act_exists_aux (g : ℕ → Gate S.e A B) (x : S.Space A) :
    ∃ y : S.Space B, ∀ w a, x.Rep w a →
      y.Rep w (fun n => (a n).act ((g n).kron (.refl _))) := by
  obtain ⟨w,a,ha⟩ := x.represented
  have cmp {v b} (hb : x.Rep v b) :
      Tendsto (w.cross v (through g a) (through g b)) deep (𝓝 0) := by
    rw [cross_through]
    exact (ha.cross_iff _ _).mpr hb
  obtain ⟨y,hy⟩ := exists_rep_iff.mpr (cmp ha)
  exact ⟨y, fun _ _ hb => (hy.cross_iff _ _).mp (cmp hb)⟩

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
