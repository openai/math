module

public import OAI.NumberTheory.Langlands.DG.Pi

/-!
# Stability of products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.DGCat

universe u

variable {I : Type} {C : I → DGCat.{u}}

def piCone {X Y : (pi C).Obj} (f : (pi C).Z X Y)
    (c : ∀ i, (C i).Cone ((piProj C i).zmap f)) :
    (pi C).Cone f where
  obj i := (c i).obj
  i := piCycle fun i => (c i).i
  p := Gr.piMk (fun i => (c i).p) _ (fun i => (c i).p_deg)
  j := Gr.piMk (fun i => (c i).j) _ (fun i => (c i).j_deg)
  q := Gr.piMk (fun i => (c i).q) _ (fun i => (c i).q_deg)
  p_deg := Gr.deg_piMk ..
  j_deg := Gr.deg_piMk ..
  q_deg := Gr.deg_piMk ..
  d_j := pi_ext fun i => (c i).d_j
  pi := pi_ext fun i => (c i).pi
  qj := pi_ext fun i => (c i).qj
  pj := pi_ext fun i => (c i).pj
  qi := pi_ext fun i => (c i).qi
  total := pi_ext fun i => (c i).total

def piShift {X : (pi C).Obj} {n} (s : ∀ i, (C i).Shift (X i) n) :
    (pi C).Shift X n where
  obj i := (s i).obj
  to_ := Gr.piMk (fun i => (s i).to_) _ (fun i => (s i).to_deg)
  from_ := Gr.piMk (fun i => (s i).from_) _ (fun i => (s i).from_deg)
  to_deg := Gr.deg_piMk ..
  from_deg := Gr.deg_piMk ..
  d_to := pi_ext fun i => (s i).d_to
  left_inv := pi_ext fun i => (s i).left_inv
  right_inv := pi_ext fun i => (s i).right_inv

instance [∀ i, Stable (C i)] : Stable (pi C) where
  zero := by
    choose x h using fun i => Stable.zero (C := C i)
    exact ⟨x,pi_ext h⟩
  cone f := ⟨piCone f (fun i => (C i).cone _)⟩
  shift _ _ := ⟨piShift fun i => (C i).shift _ _⟩

end OAI.NumberTheory.Langlands.DG.DGCat
