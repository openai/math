module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Glyph
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
A term avoiding an edge bit has a density avoiding it too.

That is, there is a density-vector giving meet-ranks via inner
products with words, lying in the closed linear span of words
avoiding that bit.
-/

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

namespace Canvas

open NumberTheory.Langlands

variable (c : Canvas)

lemma plane_map {s t : Set Word} (f : c.H →L[ℝ] c.H)
    (h : ∀ u ∈ s, f (c.vec u) ∈ c.plane t) {x} (hx : x ∈ c.plane s) :
    f x ∈ c.plane t := by
  refine c.plane_ind hx (fun y => f y ∈ c.plane t) h (by simp) ?_ ?_
    ((c.plane_closed t).preimage f.continuous)
  · intro x y hx hy; rw [map_add]; exact (c.plane t).add_mem hx hy
  · intro a x hx; rw [map_smul]; exact (c.plane t).smul_mem _ hx

lemma plane_complete (s : Set Word) : CompleteSpace (c.plane s) :=
  (c.plane_closed s).completeSpace_coe

attribute [local instance] plane_complete

private lemma project {ν : Measure Pattern} (h : ν ≤ c.μ) :
    ∃ g ∈ c.plane Set.univ, ∀ u, ⟪g, c.vec u⟫ = ν.real (u.eval light) := by
  have : IsFiniteMeasure ν := ⟨(h _).trans_lt (measure_lt_top _ _)⟩
  let f : Pattern → ℝ := fun x => (ν.rnDeriv c.μ x).toReal
  have hf : MemLp f 2 c.μ := by
    refine MemLp.of_bound ((ν.measurable_rnDeriv c.μ).ennreal_toReal.aestronglyMeasurable) 1 ?_
    filter_upwards[Measure.rnDeriv_le_one_of_le h] with x hx
    simpa [f, abs_of_nonneg ENNReal.toReal_nonneg] using
      ENNReal.toReal_mono (by simp) (show ν.rnDeriv c.μ x ≤ 1 from hx)
  refine ⟨_, (c.plane Set.univ).starProjection_apply_mem (hf.toLp f), ?_⟩
  intro u
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (c.vec_mem (Set.mem_univ u)),
    real_inner_comm, vec, atom, dite_eq_left (word_meas u), L2.inner_indicatorConstLp_one,
    ← Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le h)]
  exact setIntegral_congr_ae (word_meas u) (hf.coeFn_toLp.mono fun x hx _ => hx)

private lemma row_symmetry (e : Edge)
    {g} (hg : g ∈ c.plane Set.univ)
    (inv : ∀ (i : Equiv.Perm ℕ) (u : Word),
       ⟪g, c.vec (u.paint (Prod.map i id))⟫ = ⟪g, c.vec u⟫) :
    g ∈ c.avoid e := by
  let i : ℕ ↪ ℕ := ⟨fun n => n + (e.1 + 1), by intro a b; simp⟩
  let j := Function.Embedding.refl ℕ
  let T := c.shift i j
  have hw (u : Word) : ⟪g, T (c.vec u)⟫ = ⟪g, c.vec u⟫ := by
    let s := u.inks.image Prod.fst
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : s → ℕ)
      (i ∘ Subtype.val) Subtype.val_injective (i.injective.comp Subtype.val_injective)
    have : u.paint (Prod.map π id) = u.paint (Prod.map i j) := by
      apply u.paint_congr
      intro e he
      exact Prod.ext (hπ ⟨e.1, Finset.mem_image_of_mem _ he⟩) rfl
    unfold T
    rw [c.shift_vec, ← this, inv]
  have hinner : ⟪g, T g⟫ = ⟪g, g⟫ := by
    refine c.plane_ind hg (fun x => ⟪g, T x⟫ = ⟪g, x⟫)
      (fun u _ => hw u) (by simp) ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    · intro x y hx hy; simp [inner_add_right, hx, hy]
    · intro a x hx; simp [inner_smul_right, hx]
  have eq : g = T g := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [sub_self, inner_sub_left, inner_sub_right, real_inner_comm g (T g), hinner, T.inner_map_map]
  rw [eq]
  refine c.plane_map T.toContinuousLinearMap ?_ hg
  intro u _
  change c.shift i j (c.vec u) ∈ _
  rw [c.shift_vec]
  apply c.vec_mem
  simp [free]
  intro a b _ h
  have : a + (e.1 + 1) = e.1 := congrArg Prod.fst h
  omega

lemma orth_plane {s : Set Word} {x y : c.H} (hy : y ∈ c.plane s)
    (h : ∀ u ∈ s, ⟪x, c.vec u⟫ = 0) :
    ⟪x, y⟫ = 0 := by
  refine c.plane_ind hy (fun z => ⟪x, z⟫ = 0)
    h (by simp) ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
  · intro a b ha hb; simp [inner_add_right, ha, hb]
  · intro r a ha; simp [inner_smul_right, ha]

/-- To mask by a word, project onto the closed span of intersections with that word. -/
def mask (v : Word) : c.H →L[ℝ] c.H :=
  (c.plane (Set.range fun u => .inf u v)).starProjection

lemma inner_mask (v : Word) (x y : c.H) : ⟪c.mask v x, y⟫ = ⟪x, c.mask v y⟫ :=
  Submodule.inner_starProjection_left_eq_right _ _ _

lemma mask_vec (v u : Word) : c.mask v (c.vec u) = c.vec (.inf u v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (c.vec_mem ⟨u, rfl⟩) ?_
  intro w hw
  apply c.orth_plane hw
  rintro _ ⟨z, rfl⟩
  rw [inner_sub_left, c.inner_vec, c.inner_vec, ← c.word, ← c.word]
  apply sub_eq_zero.mpr
  congr 1
  ext; simp; tauto

lemma mask_mem {e : Edge} {v} (hv : v ∈ free e)
    {x} (hx : x ∈ c.avoid e) : c.mask v x ∈ c.avoid e := by
  refine c.plane_map _ ?_ hx
  intro u hu
  rw [mask_vec]
  apply c.vec_mem
  simp [free] at hu hv ⊢
  exact ⟨hu, hv⟩

variable {d : Decoration} {η} (h : d.Fits c.r c.density η)
include h

private lemma panel_density (e : Edge) (p : Term) (hp : ∀ z, .inl z ∉ p.inks) :
    ∃ x ∈ c.avoid e, ∀ u, ⟪x, c.vec u⟫ = rk (d.form p ⊓ u.eval d.edge) := by
  obtain ⟨ν, le, hν⟩ := c.dominated h p
  obtain ⟨x, hx, hx'⟩ := c.project le
  refine ⟨x, c.row_symmetry e hx ?_, fun u => (hx' u).trans (hν u)⟩
  intro i u
  rw [hx', hx', hν, hν, Expr.eval_paint]
  let label := Sum.elim (d.edge ∘ Prod.map i id) d.panel
  have e1 : p.eval label = d.form p := by
    apply p.eval_congr_inks
    rintro (z|j) ht
    · exact (hp z ht).elim
    · rfl
  have hit : rk (p.eval label ⊓ (tile u).eval label) =
       rk (d.form p ⊓ d.form (tile u)) :=
     h.exchange i (.inf p (tile u))
  rw [e1, d.form_tile, tile, Expr.eval_paint] at hit
  exact hit

theorem term_density (e : Edge) (p : Term) (hp : .inl e ∉ p.inks) :
    ∃ x ∈ c.avoid e, ∀ u, ⟪x, c.vec u⟫ = rk (d.form p ⊓ u.eval d.edge) := by
  induction n : p.inks.card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h0 : ∀ z, .inl z ∉ p.inks
    · exact c.panel_density h e p h0
    push Not at h0
    obtain ⟨z, hz⟩ := h0
    have hz' : Expr.var z ∈ free e := by
      simp [free]
      rintro rfl; exact hp hz
    have step (b : Bool) := ih (patchAt z b p).inks.card (by
      rw [← n]
      exact (Finset.card_le_card (inks_patchAt z b p)).trans_lt
        (Finset.card_lt_card (Finset.erase_ssubset hz))) (patchAt z b p) (fun he =>
        hp (Finset.mem_of_mem_erase (inks_patchAt z b p he))) rfl
    obtain ⟨x, hx, hx'⟩ := step false
    obtain ⟨y, hy, hy'⟩ := step true
    have hw := c.mask_mem hz' ((c.avoid e).sub_mem hy hx)
    refine ⟨_, (c.avoid e).add_mem hx hw, ?_⟩
    intro u
    rw [inner_add_left, inner_mask, mask_vec, inner_sub_left, hy', hx', hx']
    have he := h.expand z p (tile u)
    rw [d.form_tile] at he
    rw [he]
    simp [inf_assoc]
    ring

end Canvas

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
