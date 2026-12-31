module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw

/-!
# Sequencing throws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X Y : Pier}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z Z' : Type}
variable {x : Z → K → X.A.Obj} {y : Z' → K → Y.A.Obj}
variable {f : Leg X Y} {κ : I → Hue V x X.η} {τ : I → Hue V y Y.η}

variable {P : Pier} {Z'' : Type} {w : Z'' → K → P.A.Obj} {g : Leg Y P}
  {υ : I → Hue V w P.η}

namespace Throw

abbrev seq (d : Throw V Z y) (e : Throw V Z' w) (g : Leg Y P) : Throw V Z w where
  dest z := e.dest (d.dest z)
  aim z A := e.aim (d.dest z) (d.aim z A)
  send z _ _ h := e.send (d.dest z) (d.send z h)
  hop z A := push g.a (d.hop z A) * e.hop (d.dest z) (d.aim z A)

lemma Lands.seq {d : Throw V Z y} {e : Throw V Z' w}
    (l : d.Lands κ f τ) (r : e.Lands τ g υ) (h : g.Fits) :
    (d.seq e g).Lands κ (g.comp f) υ := by
  refine ⟨fun z A => ((l.fits z A).push g.a).trans (r.fits ..),?_⟩
  intro i z A B t
  have eq U : (d.seq e g).path x (g.comp f) z U =
      push g.o (d.path x f z U) * e.path y g (d.dest z) (d.aim z U) := by
    simp only [path, Leg.comp, map_mul,map_inv, mul_inv_rev,vertex_pre,vertex_post]
    have := naturality h (l.fits z U)
    rw [← push_comp, ← push_comp, eq_mul_inv_iff_mul_eq.mpr this]
    simp [obj,mul_assoc]
  rw [eq, eq, show (g.comp f).o = g.o.comp f.o from rfl, DGCat.Obj.comp_h_map]
  exact ((l.pin i z t).push g.o).trans (r.pin ..)

end Throw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
