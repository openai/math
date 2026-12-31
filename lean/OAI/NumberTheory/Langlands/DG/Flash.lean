module

public import OAI.NumberTheory.Langlands.DG.Vec.Cone
public import OAI.NumberTheory.Langlands.DG.Pi
public import OAI.NumberTheory.Langlands.DG.Shape.Counit
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Flash

open _root_.CategoryTheory Limits Vec

variable {I : Type} (P : I → Ch)

def seed (i j : I) : Chain (P i) (P j) := by
  classical
  exact if h : i = j then h ▸ Chain.id (P i)
  else ⟨0,fun _ => .zero ..,by simp⟩

def seedAll (i) : Chain (P i) (Ch.pi P) :=
  Chain.pi (seed P i)

theorem get_seed (i) (x : P i) : Gr.proj i (seedAll P i x) = x := by
  change seed P i i x = _
  rw [seed, dite_eq_left rfl]
  rfl

@[instance_reducible] def minus (A : Ch) : Ch where
  toGr := A
  d := -A.d
  d_deg h := h.d.neg
  dd x := by simp

variable (K : Shape)

def red (i j) : Chain (K.edge i j) (K.edge i j) where
  val := K.redProj
  deg := by
    intro n x d
    by_cases h : n = 0
    · subst n
      rw [Shape.redProj]
      split
      · subst j
        exact d.sub ((K.deg_point i).smul _)
      · exact d
    rwa [K.redProj_ker _ (K.eps_deg h d)]
  d x := by
    rw [Shape.redProj]
    split
    · subst j
      simp
    · rfl

@[instance_reducible] def pool (j : K.Obj) : Ch := Ch.pi (K.edge · j)
@[instance_reducible] def target (j : K.Obj) : vec.Obj := minus (pool K j)
@[instance_reducible] def disk (j : K.Obj) : vec.Obj := Vec.Cone.obj (vec.zid (target K j))

theorem zero_cone_id {C : DGCat} [Stable C] {X} (c : C.Cone (C.zid X)) : IsZero c.obj := by
  have t : C.triCat.tri (𝟙 X) (C.π c.i) := c.tri
  exact t.iso₁_iff.mp (IsIso.id _)

theorem zero_disk (i) : IsZero (disk K i) :=
  zero_cone_id (Vec.Cone.out _)

def port (i) : disk K i →ₗ[ℚ] ℚ :=
  K.eps ∘ₗ Gr.proj i ∘ₗ LinearMap.snd _ (target K i) (target K i)

theorem port_deg {i n} (h : n ≠ -1) {x : disk K i} (hx : Deg n x) :
    port K i x = 0 :=
  K.eps_deg (n := 1+n) (by omega)
    (((Vec.Cone.deg n x.1 x.2).mp hx).2.proj i)

theorem port_d {i} (x : disk K i) : port K i ((disk K i).d x) = 0 := by
  change K.eps (Gr.proj i (-(-(pool K i).d x.2))) = _
  rw [neg_neg]
  exact K.eps_d _

theorem port_one (i) : ∃ x, port K i x = 1 := by
  refine ⟨(0, seedAll (K.edge · i) i (K.point i)), ?_⟩
  change K.eps (Gr.proj i (seedAll (K.edge · i) i (K.point i))) = _
  rw [get_seed, K.eps_point]

def send (i j) : Chain (K.edge i j) (pool K j) :=
  (seedAll (K.edge · j) i).comp (red K i j)
def beacon (j) : Chain (target K j) (disk K j) :=
  Vec.Cone.i _

def flash (i j) : K.edge i j →ₗ[ℚ] disk K j :=
  (beacon K j).val ∘ₗ (send K i j).val

variable {i j : K.Obj}

theorem flash_deg {n} {a : K.edge i j} (h : Deg n a) : Deg n (flash K i j a) :=
  (beacon K j).deg ((send K i j).deg h)

theorem flash_d (a : K.edge i j) :
    (disk K j).d (flash K i j a) = -flash K i j ((K.edge i j).d a) := by
  rw [flash,LinearMap.comp_apply, LinearMap.comp_apply,(beacon K j).d, ← (send K i j).d]
  exact map_neg (beacon K j).val _

theorem flash_port (a : K.edge i j) :
    port K j (flash K i j a) = 0 := by
  change K.eps (Gr.proj (G := fun i => K.edge i j) j 0) = _
  rw [map_zero,map_zero]

theorem flash_point (i) : flash K i i (K.point i) = 0 := by
  change beacon K i (seedAll (K.edge · i) i (K.redProj (K.point i))) = _
  rw [K.redProj_point,map_zero,map_zero]

theorem flash_zero (a : K.edge i j) (h : K.eps a = 0) (e : flash K i j a = 0) : a = 0 := by
  have t : seedAll (K.edge · j) i (K.redProj a) = 0 := congrArg Prod.fst e
  rw [K.redProj_ker _ h] at t
  rw [← get_seed (K.edge · j) i a,t,map_zero]

end Flash
end OAI.NumberTheory.Langlands.DG
