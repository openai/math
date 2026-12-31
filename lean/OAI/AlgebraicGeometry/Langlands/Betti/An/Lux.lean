module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnPlot
public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames

/-! Analytification of regular functions. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Filter Topology

variable (X : Over (spec ℂ))

def lux (a : Gm.Func X.left) (x : An X) : ℂ := Gm.Func.eval x.val a

private lemma lux_at (a : Gm.Func X.left) {T : Type} [TopologicalSpace T] {R : Regular T}
    {p : T → An X} {t} (h : FamilyAt R p t) : R.atPt (lux X a ∘ p) t := by
  obtain ⟨A,x,v,h⟩ := h
  apply R.congr ((mem_of_mem_nhds h).2 (Gm.Func.eval x a))
  filter_upwards [h] with s hs
  rw [Gm.Func.eval_map,hs.1]
  rfl

lemma holo_lux (a : Gm.Func X.left) : Holo (lux X a) :=
  ⟨continuous_of_family _ (fun h => lux_at X a h), fun _ _ _ h => lux_at X a (R:=holRegular _) h⟩

def beam (a : Gm.Func X.left) : Form (An X) :=
  Form.c (holo_lux X a).psmooth

end OAI.AlgebraicGeometry.Langlands.Betti.An
