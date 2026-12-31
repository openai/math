module

public import OAI.NumberTheory.Langlands.DG.Cell.Flag.FibFlag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

/-- Subterminal DG category. -/
structure Sparse (D : DGCat) : Prop where
  obj (x y : D.Obj) : x = y
  eq {x y} (a b : D.hom x y) : a = b

namespace Sparse

theorem flags (h : Sparse D) (A B : Flag D) : A = B := by
  obtain ⟨x,y,u,_⟩ := A
  obtain ⟨x',y',v,_⟩ := B
  cases h.obj x x'
  cases h.obj y y'
  exact Flag.ext rfl rfl (heq_of_eq (Subtype.ext (h.eq _ _)))

theorem fib (h : Sparse D) (F : Strict C D) : F.Fib :=
  Flag.fib (fun _ _ _ => ⟨0,h.eq ..⟩) (fun x _ _ => ⟨Flag.refl x,rfl,h.flags ..⟩)

theorem hom_heq (h : Sparse D) {x y x' y' : D.Obj} (u : D.hom x y) (v : D.hom x' y') :
    u ≍ v := by
  cases h.obj x x'; cases h.obj y y'; exact heq_of_eq (h.eq ..)

theorem diag (h : Sparse D) (K : Shape) : Sparse (K ⤇ D) where
  obj _ _ := Diag.ext (funext fun _ => h.obj ..) (fun _ => h.hom_heq ..)
  eq _ _ := hom_ext (fun _ => h.eq ..)

theorem map (h : Sparse D) (C : DGCat) (x : D.Obj) : Nonempty (Strict C D) :=
  ⟨{
    obj := fun _ => x
    map := {
      val := 0
      deg := fun _ => Deg.zero ..
      d := fun _ => h.eq ..
    }
    map_comp := fun _ _ => h.eq ..
    map_id := fun _ => h.eq ..
  }⟩

end Sparse

def blank : Shape where
  Obj := Empty
  edge := Empty.elim
  point i := Empty.elim i
  eps {i} := Empty.elim i
  delta {i} := Empty.elim i
  deg_point i := Empty.elim i
  d_point i := Empty.elim i
  eps_point i := Empty.elim i
  delta_point i := Empty.elim i
  eps_off {i} := Empty.elim i
  eps_deg {i} := Empty.elim i
  eps_d {i} := Empty.elim i
  coassoc := fun {i} => Empty.elim i
  conil := fun _ _ i => Empty.elim i
  marked {i} := Empty.elim i
  arrow {i} := Empty.elim i

def blankMap (K : Shape) : blank.Hom K where
  obj := Empty.elim
  map {i} := Empty.elim i
  map_point i := Empty.elim i
  map_eps {i} := Empty.elim i
  map_delta {i} := Empty.elim i
  inv {i} := Empty.elim i

theorem blank_mono (K : Shape) : (blankMap K).Mono :=
  ⟨fun {i} => Empty.elim i,fun i => Empty.elim i⟩

theorem blank_sparse (D : DGCat) : Sparse (blank ⤇ D) where
  obj _ _ := Diag.ext (funext (fun i => Empty.elim i)) (fun {i} => Empty.elim i)
  eq _ _ := hom_ext (fun {i} => Empty.elim i)

def blankDiag (D : DGCat) : Diag blank D where
  obj := Empty.elim
  tau := 0
  deg := Deg.zero ..
  eqn := ext_co (fun {i} => Empty.elim i)
  point i := Empty.elim i
  mark {i} := Empty.elim i

end Cell
end OAI.NumberTheory.Langlands.DG
