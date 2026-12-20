module

public import OAI.NumberTheory.BSD.Cat.Diag
public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.C13.Light.Defs
public import OAI.NumberTheory.BSD.Cat.Qlen
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

section

variable {S : LexChart} {C : Stage} {F : LexMod S C} {ι : Type*} {e : ι → F.Hom F}

lemma Diag.lex_app [Finite ι] (h : Diag e) (U : S.Obj) :
    Diag (fun i => (e i).app U) :=
  h.map {
    toFun := fun f => f.app U
    map_zero' := rfl
    map_add' _ _ := rfl
    map_one' := rfl
    map_mul' _ _ := rfl
  }

end

namespace C13

open Filter Topology
open scoped Quaternion
open RankCircuits.EC (Geo)
open AG

/-- Families of tiles and their phase representatives (one family per level).
No nesting or nonempty assumptions. -/
structure Tiles where
  α : ℕ → Type
  [fin : ∀ n, Fintype (α n)]
  rep (n : ℕ) : α n → ℍ
  tol : ℕ → ℝ
  tendsto_tol : Tendsto tol atTop (𝓝 0)

attribute [instance] Tiles.fin

variable {E : Geo} {J : Scope} {A : AC}
  {S : Split J} {F : BLex (widthChart E J) A}

/-- Finite systems of masks approximating phase and compatible with the meshes of a Light.
Loosely, if a tile and a mesh cell are farther apart than the tolerance,
they have no intersection. -/
structure Inlay (T : Tiles) (L : Light S F) where
  mask (n : ℕ) : T.α n → F.gen.Hom F.gen
  diag (n : ℕ) : Diag (mask n)
  preserve (n : ℕ) (i : T.α n) (j) :
    ((L.mesh n).flag j).toCut ≤ (mask n i).comap ((L.mesh n).flag j).toCut
  incidence (n : ℕ) (i : T.α n) (j) :
    T.tol n < dist (T.rep n i) ((L.mesh n).point j) →
    ((L.mesh n).flag j.succ).toCut ≤ (mask n i).comap ((L.mesh n).flag j.castSucc).toCut

namespace Inlay

variable {T : Tiles} {L : Light S F} (I : Inlay T L)

/-- A cut invariant under all masks. -/
def Stable (X : F.gen.Cut) : Prop := ∀ n i, X ≤ (I.mask n i).comap X

lemma stable_top : I.Stable ⊤ := fun _ _ _ => by simp

/-- Mesh-cell sums to mask sums, by a matrix of nonnegative coupled masses.
No bound on the number of indices or coherence across levels is needed. -/
private lemma tendsto_mask_sum
    {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {s : ∀ n, I n → ℍ} {t : ∀ n, J n → ℍ}
    {f : ℍ → ℝ} {p : ∀ n, I n → ℝ} {q : ∀ n, J n → ℝ} {tol : ℕ → ℝ} {x M : ℝ}
    (c : ∀ n, I n → J n → ℝ)
    (hf : Continuous f) (hs : ∃ C, ∀ n i, ‖s n i‖ ≤ C)
    (hc : ∀ n i j, 0 ≤ c n i j)
    (hrow : ∀ n i, ∑ j, c n i j = p n i)
    (hcol : ∀ n j, ∑ i, c n i j = q n j)
    (hmass : ∀ n, ∑ i, p n i = M)
    (htol : Tendsto tol atTop (𝓝 0))
    (hinc : ∀ n i j, tol n < dist (s n i) (t n j) → c n i j = 0)
    (h : Tendsto (fun n => ∑ i, f (s n i) * p n i) atTop (𝓝 x)) :
    Tendsto (fun n => ∑ j, f (t n j) * q n j) atTop (𝓝 x) := by
  obtain ⟨C, hs⟩ := hs
  refine h.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨e, pe, me⟩ : ∃ e, 0 < e ∧ e * M < ε := by
    obtain ⟨a, ma⟩ := exists_gt (max M 0)
    have p : 0 < a := (le_max_right _ _).trans_lt ma
    have pe := div_pos hε p
    refine ⟨ε/a, pe, ?_⟩
    exact lt_of_lt_of_eq
      (mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt ma) pe)
      (div_mul_cancel₀ ε p.ne')
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp
    ((isCompact_closedBall (0 : ℍ) C).uniformContinuousAt_of_continuousAt f
      (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity pe))
  filter_upwards [htol.eventually_lt_const hδ] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  simp only [← hrow, ← hcol, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => f (t n j) * c n i j)]
  apply lt_of_le_of_lt _ me
  rw [← hmass n, Finset.mul_sum]
  refine (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← hrow, Finset.mul_sum]
  refine (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hst : dist (s n i) (t n j) < δ
  · have hfe : dist (f (s n i)) (f (t n j)) < e :=
      hd hst (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hs n i))
    rw [Real.dist_eq, ← sub_mul, abs_mul, ← Real.dist_eq, abs_of_nonneg (hc ..)]
    exact mul_le_mul_of_nonneg_right hfe.le (hc ..)
  · simp [hinc n i j (hn.trans_le (not_lt.mp hst))]

private lemma tel {n : ℕ} (f : Fin (n+1) → ℝ) (h : f 0 = 0) :
    ∑ i, (f (Fin.succ i) - f i.castSucc) = f (Fin.last n) := by
  have k := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [h, zero_add] at k
  rw [Finset.sum_sub_distrib, k, add_sub_cancel_left]

section
open Obj

variable {C : Stage} {Y : C.Obj}

private lemma tendsto_mask_map {d : ℕ → ℕ}
    {e : ∀ n, T.α n → Y.End}
    (hd : ∀ n, Diag (e n))
    (g : ∀ n, Fin (d n + 1) → Y.Cut)
    (mono : ∀ n, Monotone (g n))
    {X : Y.Cut}
    (hx : ∀ n i, (e n i).Stable X)
    (h₀ : ∀ n, g n 0 = ⊥)
    (ht : ∀ n, g n (Fin.last _) = ⊤)
    (hg : ∀ n i j, (e n i).Stable (g n j))
    {s : ∀ n, Fin (d n) → ℍ}
    (inc : ∀ n i j, T.tol n < dist (T.rep n i) (s n j) →
      (e n i).map (g n j.succ) ≤ g n j.castSucc)
    (hs : ∃ c, ∀ n j, ‖s n j‖ ≤ c)
    {f : ℍ → ℝ} (hf : Continuous f)
    {x : ℝ}
    (h : Tendsto (fun n => ∑ j, f (s n j) *
      (len (X ⊓ g n j.succ) - len (X ⊓ g n j.castSucc))) atTop (𝓝 x)) :
    Tendsto (fun n => ∑ i, f (T.rep n i) * len ((e n i).map X))
      atTop (𝓝 x) := by
  let z n i j := len ((e n i).map (X ⊓ g n j))
  have gm n (j : Fin (d n)) : g n j.castSucc ≤ g n j.succ :=
    mono n Fin.castSucc_lt_succ.le
  refine tendsto_mask_sum (M := len X)
    (fun n j i => z n i j.succ - z n i j.castSucc)
    hf hs ?_ ?_ ?_ ?_ T.tendsto_tol ?_ h
  · exact fun n j i => sub_nonneg.mpr (len_mono
      ((e n i).map_mono (inf_le_inf_left X (gm n j))))
  · intro n j
    have ort : Ortho (e n) := ⟨(hd n).idem, fun h => (hd n).orth h⟩
    have kz k : ∑ i, z n i k = len (X ⊓ g n k) :=
      (ort.len_eq_sum (hd n).sum_univ (fun i => (hx n i).inf (hg n i k))).symm
    rw [Finset.sum_sub_distrib, kz, kz]
  · intro n i
    rw [tel (z n i) (by simp [z, h₀])]
    simp [z, ht]
  · intro n
    rw [tel (fun k => len (X ⊓ g n k)) (by simp [h₀]), ht, inf_top_eq]
  · intro n j i hfar
    rw [sub_eq_zero]
    have he := (hd n).idem i
    have km : (e n i).map (g n j.succ) = (e n i).map (g n j.castSucc) := by
      apply le_antisymm _ ((e n i).map_mono (gm n j))
      rw [Hom.map_eq_inf he (hg n i j.castSucc)]
      exact le_inf (inc n i j (by rwa [dist_comm])) ((e n i).map_le_range _)
    unfold z
    rw [Hom.map_inf he (hx n i) (hg ..), Hom.map_inf he (hx n i) (hg ..), km]

private lemma qlen_comap_eq_sub (e : Y.End) (he : e * e = e) (X : Y.Cut) (hx : e.Stable X) :
    qlen (e.comap X) = len (e.map ⊤) - len (e.map X) := by
  rw [← gap_top_left, ← e.gap_map, Hom.map_eq_inf he hx, Hom.map_top,
    inf_comm X, gap]

end

variable {X : F.gen.Cut}

lemma tendsto_mask (hx : I.Stable X) {W C : Width} {x : ℝ}
    (h : Tendsto (fun n => (L.mesh n).moment L.lamp X W C) atTop (𝓝 x)) :
    Tendsto (fun n => ∑ i, L.lamp.g (T.rep n i) C *
      len (((I.mask n i).app (widthTag E J W)).map (X.obj _))) atTop (𝓝 x) :=
  tendsto_mask_map (fun n => (I.diag n).lex_app _)
    (fun n j => ((L.mesh n).flag j).obj _)
    (fun n _ _ hj => (L.mesh n).mono hj _)
    (fun n i => (Obj.Hom.gc _ _ _).mpr (hx n i _))
    (fun n => by simp only [(L.mesh n).first]; rfl)
    (fun n => by simp only [(L.mesh n).last]; rfl)
    (fun n i j => (Obj.Hom.gc _ _ _).mpr (I.preserve n i j _))
    (fun n i j hij => (Obj.Hom.gc _ _ _).mpr (I.incidence n i j hij _))
    L.bounded (L.lamp.continuous_g _) h

/-- Read an energy on the masked quotient packet, from the individual
mesh energy laws for ambient and vanishing. -/
lemma tendsto_mask_qlen (hx : I.Stable X) {W C : Width} {x y : ℝ}
    (h : Tendsto (fun n => (L.mesh n).moment L.lamp X W C) atTop (𝓝 x))
    (h' : Tendsto (fun n => (L.mesh n).moment L.lamp ⊤ W C) atTop (𝓝 y)) :
    Tendsto (fun n => ∑ i, L.lamp.g (T.rep n i) C *
      qlen (((I.mask n i).comap X).obj (widthTag E J W))) atTop (𝓝 (y - x)) := by
  apply Tendsto.congr _ ((I.tendsto_mask I.stable_top h').sub (I.tendsto_mask hx h))
  intro n
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LexMod.Hom.comap_obj,
    qlen_comap_eq_sub _ (((I.diag n).lex_app _).idem i) _
      ((Obj.Hom.gc _ _ _).mpr (hx n i _)),
    LexMod.Cut.top_obj, mul_sub]

end Inlay
end C13
end OAI.NumberTheory.BSD
