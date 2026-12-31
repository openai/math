module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bulb

/-!
# Changing transmitter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {L : Ac.{0}} [Tensor L] {S : Store.{0}} {W : Stock L S}
variable {a : Recipe V W} {F G : Enh (Db V.C) (Db W.C)}
variable {p q : K → Brand (Db W.C).Obj} {M : Type} {X Y : K}
variable {x y : (Db V.C).Obj} {r : Brand (Db V.C).Obj}

namespace Mark

lemma emit (h : Mark a F p)
    {f : M → V.arr X Y} {g : M → (x ⟶ y)}
    (b : Beam r (fun i => printWire V (f i)) g) :
    Beam (p X * push F r) (fun i => printWire W (a.map (f i))) (fun i => F.h.map (g i)) :=
  Beam.trans ⟨h.fits X,_,h.fits Y,fun i => h.across (f i)⟩ (b.push F)

lemma spark (h : Mark a F p) {f : V.arr X Y} {g : x ⟶ y}
    (b : Flash r (printWire V f) g) :
    Flash (p X * push F r) (printWire W (a.map f)) (F.h.map g) :=
  h.emit (f := fun _ => f) b

lemma bend [Db.Law] [V.Sound] (h : Mark a F p) (k : Mark a G q)
    (o : Fits r (V.wearing X) x)
    {i j : (Db W.C).Obj} {f : M → (i ⟶ j)} {g : M → (x ⟶ y)}
    (b : Beam (p X * push F r) f (fun m => F.h.map (g m))) :
    Beam (q X * push G r) f (fun m => G.h.map (g m)) := by
  obtain ⟨_,w,z⟩ := h.compare k
  have l := b.trans (beamVertex w g)
  rw [mul_assoc,naturality w o,← mul_assoc,z] at l
  exact l

lemma neutralize (h : Mark a F p) (f : IsoA X Y) (g : IsoA (a.obj X) (a.obj Y))
    (eq : a.map (V.F.map f.hom) = W.F.map g.hom) :
    neutral W g * p Y = p X * push F (neutral V f) := by
  have b := h.across (V.F.map f.hom)
  rw [eq] at b
  rw [neutral,neutral,push, ← sig_map]
  exact (Across.sig_iff (h.fits X) (h.fits Y) ..).mp b

end Mark

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
