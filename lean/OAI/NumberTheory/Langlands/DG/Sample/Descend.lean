module

public import OAI.NumberTheory.Langlands.DG.Sample.Patch.Works
public import OAI.NumberTheory.Langlands.DG.Shape.Vertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


open Shape

variable {K : Shape}

section

variable {D : DGCat} {X Y : K.Obj → D.Obj}

private theorem naturality {p : K.Co D X X} {q : K.Co D Y Y} {f : K.Co D X Y}
    (dq : Deg 1 q) (eq : Equation q) (df : Deg 0 f) (z : (K.Co D _ _).d f = 0)
    (h : conv f p = conv q f) :
    conv f ((K.Co D _ _).d p + conv p p) = 0 := by
  have a := congrArg (K.Co D _ _).d h
  rw [d_conv _ df,d_conv _ dq,z,sign_zero,one_smul,map_zero,
      LinearMap.zero_apply,zero_add,map_zero,smul_zero,add_zero] at a
  rw [map_add,a,← conv_assoc,h,conv_assoc,h,← conv_assoc,
      ← LinearMap.add_apply,← map_add]
  change (K.Co D _ _).d q + conv q q = 0 at eq
  rw [eq,map_zero]
  rfl

private theorem signs_zero {G : Gr} (x : G) : G.signs 0 x = x := by
  induction x using Gr.induction with
  | pure _ _ d => rw [Gr.signs_apply _ d,zero_mul,sign_zero,one_smul]
  | add _ _ p q => rw [map_add,p,q]

private theorem vertical {p : K.Co D X X} {q : K.Co D Y Y}
    (f : ∀ i, D.Z (X i) (Y i))
    (dq : Deg 1 q) (eq : Equation q)
    (h : ∀ {i j} (a : K.edge i j), D.comp (f j).1 (val p a) = D.comp (val q a) (f i).1)
    {i j} (a : K.edge i j) :
    D.comp (f j).1 (val ((K.Co D _ _).d p + conv p p) a) = 0 := by
  have hf : ∀ i, Deg 0 (f i).1 := fun i => (f i).2.1
  let F := K.vertexCo D X Y _ 0 hf
  have n : conv F p = conv q F := ext_co (fun _ _ x => by
    dsimp [F]
    rw [val_vertex_conv,val_conv_vertex,signs_zero,h])
  have e := naturality dq eq (K.vertexCo_deg ..) (vertex_d_zero hf (fun i => (f i).2.2)) n
  have z := congrArg (fun x => val x a) e
  rw [val_vertex_conv,map_zero] at z
  exact z

end

theorem equation {A : T → Diag K vec} {P : ∀ i, Patch (fun t => (A t).ob i)}
    (p : K.Co vec (fun i => (P i).X) (fun i => (P i).X))
    (h : ∀ {i j} (a : K.edge i j), (P i).Works (P j) (val p a) (fun t => (A t).on a)) :
    Equation p := by
  apply ext_co
  intro i j a
  apply Vec.ext
  intro x
  apply (P j).ext
  intro t
  have e := vertical (p := p) (q := (A t).tau) (fun k => (P k).leg t)
    (A t).deg (A t).eqn (fun b => h b t) a
  have z := congrArg (fun f => act f x) e
  simp only [LinearMap.map_zero,LinearMap.zero_apply]
  simp only [LinearMap.map_zero,LinearMap.zero_apply] at z
  exact z

end Sample
end OAI.NumberTheory.Langlands.DG
