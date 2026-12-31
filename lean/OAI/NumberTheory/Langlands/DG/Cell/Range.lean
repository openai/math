module

public import OAI.NumberTheory.Langlands.DG.Cell.Triangular.LinPair
public import OAI.NumberTheory.Langlands.DG.Horizon
public import OAI.NumberTheory.Langlands.DG.DGVertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


theorem room {p} (r : Horizon K p) {m t} (pm : p m)
    {i j} {a : K.edge i j} (ha : Deg t a) (e : K.eps a = 0) (nz : a ≠ 0) :
    p (1+(m+t)) ∧ p (m+t) := by
  rcases r.size with h | h
  · exact ⟨h _,h _⟩
  have := h ha e nz
  exact ⟨r.down (by omega) pm, r.down (by omega) pm⟩

namespace Triangular

open Diag

variable {C : DGCat} {D : DGCat} {x y : Diag K C} {w z : Diag K D}

variable {P : Chain (HomC x y) (HomC w z)} {F : Tests x y w z}

theorem fill (h : Triangular P F) {m} (k : Steps F m)
    (pt : ∀ i, (F i i).Fill m) : P.Fill m := by
  intro r s hr dr hs ds
  have l (i) : Obstruction (F i i) m (eval r (K.point i)) (eval s (K.point i)) :=
    ⟨(vert C i).map.deg hr,(vert D i).map.deg hs,
      by rw [← eval_d_point,dr,map_zero,LinearMap.zero_apply],
      by rw [← eval_d_point,ds,h.eval_point]⟩
  obtain ⟨u,v,hu,hv,_,_,p,q⟩ := h.solve k r s ⟨hr,hs,dr,ds⟩ (fun i => (l i).solve (pt i))
  exact ⟨u,v,hu,hv,p,q⟩

theorem surj (h : Triangular P F) {m} (k : Steps F m)
    (pt : ∀ i, Function.Surjective ((F i i).homology m)) :
    Function.Surjective (P.homology m) := by
  intro s
  obtain ⟨s,rfl⟩ := Submodule.mkQ_surjective _ s

  obtain ⟨u,v,hu,hv,_,_,du,dv⟩ := h.solve k 0 s
    ⟨.zero ..,s.2.1,map_zero _,by rw [map_zero,s.2.2]⟩ (fun i => by
      rw [map_zero,LinearMap.zero_apply]
      exact homology_preimage (pt i) ((vert D i).map.deg s.2.1)
        (by rw [← eval_d_point,s.2.2,map_zero,LinearMap.zero_apply]))
  refine ⟨(HomC x y).π m ⟨u,hu,du⟩, ?_⟩
  rw [P.homology_π]
  change _ = (HomC w z).π m s
  rw [eq_comm, ← sub_eq_zero,← map_sub, Ch.π_eq_zero_iff]
  refine ⟨v,hv,?_⟩
  change _ = s - P u
  rw [← dv,add_sub_cancel_left]

theorem range (h : Triangular P F) {p} (r : Horizon K p)
    (good : ∀ i j n, p n → Function.Bijective ((F i j).homology n)) :
    ∀ n, p n → Function.Bijective (P.homology n) := by
  have k n (pn : p n) : Steps F n := by
    intro t i j a ha e nz
    obtain ⟨p₁,p₂⟩ := room r pn ha e nz
    exact (F i j).fill_of _ (good i j _ p₁).1 (good i j _ p₂).2
  intro n pn
  refine ⟨?_, h.surj (k n pn) (fun i => (good i i n pn).2)⟩
  have pm := r.down (show n-1 ≤ n by omega) pn
  have e : P.Fill (n-1) := h.fill (k _ pm) (fun i => (F i i).fill_of _ (good i i _ (by rwa [add_sub_cancel])).1
    (good i i _ pm).2)

  rw [P.fill_iff,add_sub_cancel] at e
  exact e.1

theorem quasiIso (h : Triangular P F) (good : ∀ i j, (F i j).QuasiIso) :
    P.QuasiIso :=
  fun n => h.range (.all K) (fun i j n _ => good i j n) n trivial

end Triangular

end Cell
end OAI.NumberTheory.Langlands.DG
