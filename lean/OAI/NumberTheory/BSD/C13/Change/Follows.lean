module

public import OAI.NumberTheory.BSD.C13.Change.Rel
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Match along a sequence of isomorphisms
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C13

variable {C : Stage} [C.Full] {A B D E : C.Obj}

/-- The isomorphisms move `x` approximately to `y`. -/
def Follows (e : ℕ → A ≅ₒ B) (x : A.Cut) (y : B.Cut) : Prop :=
  Tendsto (fun n => (e n).hom.map x) atTop (𝓝 y)

@[reducible] def followsRel (e : ℕ → A ≅ₒ B) : RankRel A.Cut B.Cut :=
  let r := RankRel.ofLim atTop (fun n => ((e n).hom.rIso (e n).bijective).toOrderIso)
    1 zero_le_one (fun n x => (Hom.len_map_of_injective (e n).injective x).trans (one_mul _).symm)
  { r with scale := 1, rel := Follows e }

variable {e : ℕ → A ≅ₒ B} {e' : ℕ → D ≅ₒ E}
variable {x : A.Cut} {y : B.Cut} {x' : D.Cut} {y' : E.Cut}

theorem Follows.tendsto (h : Follows e x y) :
    Tendsto (fun n => (e n).hom.map x) atTop (𝓝 y) := h

theorem follows_const (f : A ≅ₒ B) (h : f.hom.map x = y) :
    Follows (fun _ => f) x y := by subst y; exact tendsto_const_nhds

theorem follows_refl (x : A.Cut) : Follows (fun _ => .refl A) x x :=
  follows_const _ (Hom.id_map _)

theorem Follows.len (h : Follows e x y) : len y = len x :=
  ((followsRel e).len h).trans (one_mul _)

theorem Follows.qlen (h : Follows e x y) : qlen y = qlen x :=
  ((followsRel e).qlen h).trans (one_mul _)

theorem follows_of_bound {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n, dist ((e n).hom.map x) y ≤ u n) :
    Follows e x y :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h hu)

theorem Follows.symm (h : Follows e x y) :
    Follows (fun n => (e n).symm) y x := by
  refine follows_of_bound (tendsto_iff_dist_tendsto_zero.mp h.tendsto) fun n => ?_
  rw [dist_comm]
  simpa only [Iso.symm_hom_map] using (e n).symm.hom.dist_map_le ((e n).hom.map x) y

theorem Follows.tendsto' (h : Follows e x y) {u : ℕ → A.Cut}
    (hu : Tendsto u atTop (𝓝 x)) : Tendsto (fun n => (e n).hom.map (u n)) atTop (𝓝 y) := by
  refine h.tendsto.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hu))
  rw [dist_comm]
  exact (e n).hom.dist_map_le _ _

theorem Follows.trans {e' : ℕ → B ≅ₒ D} (h : Follows e x y) (h' : Follows e' y x') :
    Follows (fun n => (e n).trans (e' n)) x x' := by
  unfold Follows
  simp_rw [Iso.trans_hom, Hom.comp_map]
  exact h'.tendsto' h.tendsto

theorem Follows.act {C' : Stage} [C'.Full] {D E : C'.Obj} {e' : ℕ → D ≅ₒ E}
    {f : A.Cut → D.Cut} {g : B.Cut → E.Cut}
    (h : Follows e x y) (hg : Continuous g)
    (hw : ∀ n, (e' n).hom.map (f x) = g ((e n).hom.map x)) :
    Follows e' (f x) (g y) :=
  ((hg.tendsto y).comp h.tendsto).congr (fun n => (hw n).symm)

variable {f : A ⟶ₒ D} {g : B ⟶ₒ E}

theorem Follows.map (h : Follows e x y)
    (w : ∀ n, Sq (e n).hom (e' n).hom f g) :
    Follows e' (f.map x) (g.map y) :=
  h.act g.continuous_map fun n => (w n).w_map _

theorem Follows.comap (h : Follows e' x' y')
    (w : ∀ n, Sq (e n).hom (e' n).hom f g) :
    Follows e (f.comap x') (g.comap y') :=
  h.act g.continuous_comap fun n =>
    Hom.map_comap_eq (e n).surjective (e' n).injective (w n).w.symm _

theorem follows_ker (w : ∀ n, Sq (e n).hom (e' n).hom f g) :
    Follows e f.ker g.ker :=
  Follows.comap (x' := ⊥) (y' := ⊥) (followsRel e').bot w

theorem follows_range (w : ∀ n, Sq (e n).hom (e' n).hom f g) :
    Follows e' f.range g.range :=
  Follows.map (x := ⊤) (y := ⊤) (followsRel e).top w

/-- Overlap estimate used for `M`. -/
theorem overlap (e : A ≅ₒ B) {s : D ⟶ₒ A} {t : D ⟶ₒ B} {z : D.Cut}
    (h : e.hom ∘ₒ s = t) (hi : Function.Injective t)
    (hs : s.map z ≤ x) (ht : t.map z ≤ y)
    (hx : qlen z ≤ qlen x) (hy : qlen z ≤ qlen y) :
    dist (e.hom.map x) y ≤ 2 * (A.vol - D.vol) := by
  have he : t.map z ≤ e.hom.map x := by
    rw [← h, Hom.comp_map]; exact e.hom.map_mono hs
  refine (dist_triangle_left _ _ (t.map z)).trans ?_
  rw [dist_rank_of_le he, dist_rank_of_le ht, Hom.len_map_of_injective hi,
    Hom.len_map_of_injective e.injective]
  change D.vol - len z ≤ A.vol - len x at hx
  change D.vol - len z ≤ B.vol - len y at hy
  linarith only [e.vol_eq, hx, hy]

end OAI.NumberTheory.BSD.C13
