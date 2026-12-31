module

public import OAI.NumberTheory.Langlands.DG.Cell.Task.Transport
public import OAI.NumberTheory.Langlands.DG.Cell.Problem.Engine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


namespace Task

variable {C : DGCat} {D : DGCat} {x : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

variable {T : Task x w z} {o p : K.Co C x x} {l q : K.Co D w z}
  {B : Base K} {U : Band x x} {V : Band w z}

theorem Initial.preserve (h : T.Initial o l) (hp : Holds B U 1 o p)
    (hq : Holds B V 0 l q) : T.Initial p q :=
  ⟨hp.deg, fun i => (hp.pt i).trans (h.reduced i), hq.deg, fun i => (hq.pt i).trans (h.pt i)⟩

structure Solution (T : Task x w z) (p : K.Co C x x) (q : K.Co D w z) : Prop
    extends T.Initial p q where
  eqn : curve p = 0
  closed : T.err p q = 0

theorem solve (init : T.Initial o l)
    (fixed : ∀ {p q}, T.Initial p q → Holds B U 1 o p → Holds B V 0 l q →
      B.In (both (curve p) (T.err p q)))
    (fill : ∀ {p q}, T.Initial p q → Holds B U 1 o p → Holds B V 0 l q →
      ∀ {i j t} {a : K.edge i j}, Ready (both (curve p) (T.err p q)) t a →
      Solvable (T.test i j) (U i j) (V i j) (1+t) (val (curve p) a) (val (T.err p q) a)) :
    ∃ p q, T.Solution p q ∧ Holds B U 1 o p ∧ Holds B V 0 l q := by
  suffices Problem B U V 1 0 o l (fun p _ => curve p) T.err
      (fun i j => saddle (T.test i j)) by
    obtain ⟨p,q,hp,hq,e,c⟩ := this.solve init.deg init.deg₂

    exact ⟨p,q, ⟨init.preserve hp hq,e,c⟩,hp,hq⟩
  constructor
  · intro _ _ _ _ hp hq
    exact ⟨hp.curved, Arrives.twisted (T.src.cont hp) (T.tgt.cont hp) hq⟩
  · exact fun hp hq => fixed (init.preserve hp hq) hp hq
  · intro _ _ hp hq _ _ _ _ H
    exact (fill (init.preserve hp hq) hp hq H).pair rfl
  · intro _ _ _ _ hp hq du dv _ nu nv _ _ _ _ H
    have h := init.preserve hp hq
    rw [H.curve_sub h.deg h.reduced du nu,h.variation du dv nu nv H,saddle_mk]

theorem exists_solution (T : Task x w z)
    (fill : ∀ {p q}, T.Initial p q →
      ∀ {i j t} {a : K.edge i j}, Ready (both (curve p) (T.err p q)) t a →
      Solvable (T.test i j) ⊤ ⊤ (1+t) (val (curve p) a) (val (T.err p q) a)) :
    ∃ p q, T.Solution p q := by
  have h : T.Initial 0 (K.vertexCo D w z (fun i => (T.vert i).1) 0
      (fun i => (T.vert i).2.1)) :=
    ⟨.zero ..,fun _ => by rw [map_zero,LinearMap.zero_apply],K.vertexCo_deg ..,
     fun _ => K.vertexCo_pt ..⟩
  obtain ⟨p,q,s,_⟩ := solve (B := .points K) (U := ⊤) (V := ⊤) h
    (by intro _ _ h _ _ _ _ _ e; cases e; exact ⟨reduced_curve h.deg h.reduced _, h.err_red _⟩)
    (fun h _ _ => fill h)
  exact ⟨p,q,s⟩

end Task

end Cell
end OAI.NumberTheory.Langlands.DG
