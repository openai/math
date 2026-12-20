module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Defs
import OAI.NumberTheory.BSD.C11.C.Gauge.API

/-!
# Matching path-codes by colors
-/

public section
namespace OAI.NumberTheory.BSD.C11.Gauge
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AuxGeom AG

variable {ι ℓ : Type} [Fintype ι]
  {C : Stage} {C₀ : ℕ → Stage} {W : C.Obj} {W₀ : ∀ n, (C₀ n).Obj}
  {G : Gauge W ι} {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg}
  {u : Ultrafilter ℕ} {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
  {O : Offset ι ℓ} {e : ℓ → W.End}
  {t : ι → Tors} {w : ι → ℤ} {H : Line M.sp} {A : Finset Tors}

lemma Matched.mem_agree [Finite ℓ] (h : G.Matched k k₀ u g G₀ O e)
    (ha : G.Agree g G₀ O e t w H A)
    (v : C.copies A W) :
    v ∈ g.code G₀ t w H A ↔ ∀ l, (fun r => e l (v r)) ∈ G.code t w (H + O.on l t w) A := by
  let f (l : ℓ) := Obj.Hom.piMap (fun _ : A => e l)
  constructor
  · intro hv l
    apply (h.acts l).code_stable
    rw [← ha]
    exact ⟨v, hv, rfl⟩
  · intro hv
    cases nonempty_fintype ℓ
    have hs : ∑ l, f l v = v := by
      funext r
      change Obj.eval _ r (∑ l, f l v) = _
      rw [map_sum]
      change ∑ l, e l (v r) = v r
      rw [← Obj.Hom.sum_apply,h.diag.sum_univ]
      rfl
    rw [← hs]
    refine (g.code ..).sg.sum_mem fun l _ => ?_
    have hh : (f l).map (g.code G₀ t w H A) ≤ g.code G₀ t w H A := h.stable l _
    apply hh
    change _ ∈ (Obj.Hom.piMap _).map _
    rw [ha]
    refine ⟨_, hv l, funext fun r => ?_⟩
    exact DFunLike.congr_fun (h.diag.idem l) (v r)
end OAI.NumberTheory.BSD.C11.Gauge
