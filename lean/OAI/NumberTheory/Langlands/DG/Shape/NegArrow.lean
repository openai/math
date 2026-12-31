module

public import OAI.NumberTheory.Langlands.DG.Horizon
public import OAI.NumberTheory.Langlands.DG.DegInd
public import OAI.NumberTheory.Langlands.DG.Shape.Edge
public import OAI.NumberTheory.Langlands.DG.PreShape.Conil

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable {K : Shape}

theorem join_deg {i j k} {a : K.edge j k} {b : K.edge i j} {m n}
    (ha : Deg m a) (hb : Deg n b) : Deg (m+n) (K.join a b) :=
  Gr.deg_joinDuo (A := fun j => K.edge j k) (B := fun j => K.edge i j) j ha hb

theorem reduced_deg {i j} {a : K.edge i j} {n} (ha : Deg n a) : Deg n (K.reduced a) := by
  have p := join_deg (K.deg_point j) ha
  have q := join_deg ha (K.deg_point i)
  rw [zero_add] at p
  rw [add_zero] at q
  exact ((K.delta.deg ha).sub p).sub q

theorem Negative.arrow (h : K.Negative) {i j} {a : K.edge i j} (ha : Deg (-1) a) :
    K.Arrow a := by
  have e := K.eps_deg (by decide) ha
  refine ⟨ha, ?_, e, ?_⟩
  · by_contra nz
    have := h ha.d (K.eps_d _) nz
    omega
  · suffices K.reduced a = 0 by
      rwa [K.reduced_eq,sub_sub,sub_eq_zero] at this
    rw [← Gr.project_eq (reduced_deg ha)]
    refine PreShape.reducedSpan_le (T := ((K.duo i j).project (-1)).ker) ?_ (K.reduced_mem a e)
    intro _ x y _ _ hx ex _ hy ey _
    rw [LinearMap.mem_ker]
    by_cases nx : x = 0
    · rw [nx,map_zero,LinearMap.zero_apply,map_zero]
    by_cases ny : y = 0
    · rw [ny,map_zero,map_zero]

    exact Gr.project_zero (join_deg hx hy) (by have := h hx ex nx; have := h hy ey ny; omega)

end Shape
end OAI.NumberTheory.Langlands.DG
