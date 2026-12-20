module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Defs
public import OAI.NumberTheory.BSD.C11.C.Gauge.API
import OAI.NumberTheory.BSD.C11.C.Curve.Loom
import OAI.NumberTheory.BSD.C11.C.GrLim.API

/-!
# Matching ranks, and statement of the letter interpolation theorem

The matching equality yields ranks on finer events, either when the finer
event acts on the gauge, or with optimal detection (MDS) under a preservation
hypothesis. We can also squeeze the equality itself from one inclusion
using centering.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj HeckeWeil.AR Filter Function

/-- Reconstruction in a two-axis power. Inputs refer only to primitive paths;
we do require detection even on exactly as many arguments as the predicted degree,
once the ambient sample is large enough. -/
class Interpolate : Prop where
  letter
    {C₀ : ℕ → Stage} [∀ n, (C₀ n).Strict] {W₀ : ∀ n, (C₀ n).Obj}
    {C : Stage} [C.Strict] {W : C.Obj} {ℓ : Type} [Finite ℓ]
    {G₀ : ∀ n, Gauge (W₀ n) (Fin 2)}
    {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
    {g : GrLim W₀ W} {T : ℓ → Matrix (Fin 2) (Fin 2) ℤ} {e : ℓ → W.End}
    (initial : ∀ n, (G₀ n).Good (k₀ n)) (good : g.Good u k₀ k)
    (diag : Diag e) (stable : ∀ l, g.Stable (e l))
    (symm : ∀ l, (T l).IsSymm)
    (mean : ∀ i j, ∑ᶠ l, len (e l).range * T l i j = 0)
    (mean_det : ∑ᶠ l, len (e l).range * (T l).det = 0)
    (projects : g.Projects G₀ (Offset.letter T) e) :
    ∃ G, Gauge.Letter G k k₀ u g G₀ (Offset.letter T) e

variable {ι ℓ : Type} {C : Stage} {W : C.Obj} {O : Offset ι ℓ} {e : ℓ → W.End}

lemma Offset.Centered.affine [Finite ℓ]
    (h : O.Centered e) (he : Diag e) (w : ι → ℤ) (d : ℤ) :
    ∑ᶠ l, len (e l).range * ((d + O.slope l w : ℤ) : ℝ) = W.vol * d := by
  cases nonempty_fintype ℓ
  have z := h w
  rw [Weave.diag_vol he]
  simp only [finsum_eq_sum_of_fintype] at z ⊢
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, z, add_zero, Finset.sum_mul]

lemma Offset.eventually_positive (O : Offset ι ℓ) [Finite ℓ] (w : ι → ℤ) :
    ∀ᶠ d in atTop, O.Positive w d := by
  refine (eventually_gt_atTop (0 : ℤ)).and ?_
  exact eventually_all.mpr fun l => (eventually_gt_atTop (-O.slope l w)).mono
    (fun _ h => neg_lt_iff_pos_add.mp h)

variable {C₀ : ℕ → Stage} {W₀ : ∀ n, (C₀ n).Obj}
  {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
  {g : GrLim W₀ W}
  [Fintype ι] {G₀ : ∀ n, Gauge (W₀ n) ι} {G : Gauge W ι}
  {t : ι → Tors} {w : ι → ℤ} {A : Finset Tors} {H : Line M.sp} {d : ℤ}

lemma GrLim.Good.len_code [GaugeAPI] [∀ n, (C₀ n).Strict]
    (hg : g.Good u k₀ k) (hi : ∀ n, (G₀ n).Good (k₀ n))
    (h : Deg' H d) (hd : 0 < d) (hA : d < A.card)
    (t : ι → Tors) (w : ι → ℤ) :
    len (g.code G₀ t w H A) = W.vol * d :=
  hg.len_smul (fun n => Gauge.len_code (hi n).exact h hd hA t w)

namespace Gauge

local notation:max "spray " x:max => Obj.Hom.piMap (fun _ => x)

lemma Matched.squeeze [GaugeAPI] [Finite ℓ] [C.Strict] [∀ n, (C₀ n).Strict]
    (hm : G.Matched k k₀ u g G₀ O e)
    (h : Deg H d) (hd : O.Positive w d) (hA : O.Large w d A)
    (hadj : ∀ l, Deg (H + O.on l t w) (d + O.slope l w))
    (hle : ∀ l, (spray (e l)).map (G.code t w (H + O.on l t w) A) ≤
        g.code G₀ t w H A) :
    G.Agree g G₀ O e t w H A := by
  have inc (l) : (spray (e l)).map (G.code t w (H + O.on l t w) A) ≤
      (spray (e l)).map (g.code G₀ t w H A) := by
    intro x hx
    exact Obj.Hom.mem_map.mpr
      ⟨x, hle l hx, funext (Weave.fixed_if_mem (hm.diag.idem l) hx)⟩
  intro l
  refine (eq_of_len_eq (inc l) (Weave.tight (fun i => len_mono (inc i)) ?_ l)).symm
  have hl (l) := (hm.acts l).len_map_code hm.good.exact
    (hadj l).deg' (hd.2 l) (hA.2 l) t w
  simp_rw [hl]
  rw [hm.centered.affine hm.diag, ← hm.grGood.len_code hm.initial h.deg' hd.1 hA.1 t w]
  exact Weave.diag_len (Weave.diag_spray hm.diag A) (fun l => hm.stable l _)

private lemma map_twice (a b : W.End) (U : (C.copies A W).Cut) :
    (spray a).map ((spray b).map U) = (spray (a*b)).map U := by
  rw [← Obj.Hom.comp_map]; rfl

lemma Agree.map_eq (ha : G.Agree g G₀ O e t w H A)
    {p : W.End} {l} (hp : p * e l = p) :
    (spray p).map (g.code G₀ t w H A) = (spray p).map (G.code t w (H + O.on l t w) A) := by
  rw [← hp, ← map_twice, ha l, map_twice]

lemma Agree.len_map_of_acts [GaugeAPI] [C.Strict]
    (ha : G.Agree g G₀ O e t w H A) (hx : G.F.Exact)
    {p : W.End} {l} (hp : p * e l = p) (hact : G.Acts p)
    (h : Deg' (H + O.on l t w) d) (hd : 0 < d) (hA : d < A.card) :
    len ((spray p).map (g.code G₀ t w H A)) = len p.range * d := by
  rw [ha.map_eq hp]
  exact hact.len_map_code hx h hd hA t w

lemma MDS.len_map (hm : G.MDS t w H d) (hd : 0 ≤ d) (hA : d ≤ A.card)
    {p : W.End} (hs : (spray p).map (G.code t w H A) ≤ G.code t w H A) :
    len ((spray p).map (G.code t w H A)) = len p.range * d := by
  obtain ⟨B, hB, eB⟩ := Finset.exists_subset_card_eq
    (s := A) (n := d.toNat) (by omega)
  have hb : (B.card : ℤ) = d := by omega
  have det : Weave.Detects ((spray p).map (G.code t w H A)) hB := by
    intro x hx h
    obtain ⟨v, rfl⟩ := Obj.Hom.mem_range.mp (hs hx)
    have vz : v = 0 := by
      apply (hm B hb).1
      rw [map_zero]
      exact funext fun r => h _ r.property
    rw [vz, map_zero]
  have surj :
      (Weave.readOff W hB).map ((spray p).map (G.code t w H A)) =
        Cut.pi (fun _ => p.range) := by
    apply le_antisymm (Weave.readOff_proj_le ..)
    intro x hx
    choose y hy using fun i => Obj.Hom.mem_range.mp (Cut.mem_pi.mp hx i)
    obtain ⟨v,hv⟩ := (hm B hb).2 y
    refine Obj.Hom.mem_map.mpr
      ⟨_, (spray p).map_mem (Obj.Hom.mem_range.mpr ⟨v,rfl⟩), ?_⟩
    exact funext fun i => (congrArg p (congrFun hv i)).trans (hy i)
  rw [← det.len_eq, surj, Weave.len_copy_cut, ← hb, Int.cast_natCast]

lemma Agree.len_map_of_stable (ha : G.Agree g G₀ O e t w H A)
    {p : W.End} {l} (hl : G.Acts (e l)) (hp : p * e l = p) (hp' : e l * p = p)
    (hs : (spray p).map (g.code G₀ t w H A) ≤ g.code G₀ t w H A)
    (hm : G.MDS t w (H + O.on l t w) d)
    (hd : 0 ≤ d) (hA : d ≤ A.card) :
    len ((spray p).map (g.code G₀ t w H A)) = len p.range * d := by
  rw [ha.map_eq hp]
  apply hm.len_map hd hA
  refine le_trans ?_ (hl.code_stable ..)
  rw [← ha l, ← ha.map_eq hp, ← hp', ← map_twice]
  exact Obj.Hom.map_mono _ hs

end Gauge
end OAI.NumberTheory.BSD.C11
