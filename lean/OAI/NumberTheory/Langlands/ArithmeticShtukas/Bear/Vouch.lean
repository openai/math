module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Marks
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Tender

/-! Keystone gap on wet launches implies high-salad test. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {n : ℕ} {D ι : Type} [AddCommGroup D]

def title (l : Context M D) (b : D) : Context M D :=
  ⟨l.stamp,l.pre.box,{l.pre.tag with yaw := b}⟩

omit [AddCommGroup D] in
theorem title_ok (l : Context M D) (b : D) {s : Station I} (h : l.OK s) :
    (title l b).OK s :=
  ⟨h.1,⟨⟨h.2.approaches,h.2.allowed,h.2.term⟩,h.2.usage,h.2.bound⟩,h.3⟩

variable [Serre.Available.{0}]

theorem vouches {o : Office M D} {e : Edict M D ι} {φ : Flight M n} {y}
    (law : o.Checks e)
    (clear : ∀ i X, (o.lamp i).film.Clear X) (cost : ∀ i, (o.lamp i).factor = 1)
    {l : Context M D} (ok : l.OK e.st) (use : l.Use e.st (φ.launch y (0:D)).all)
    (fly : ∃ r b, (φ.launch y (0:D)).OK e r b)
    (b : D) (live : ∀ t : Vtx n, e.head.live (l.sheet.tag.width + level t • y) b)
    (fits : ∀ t, (plank e.st.U o.lamp).ok (glow o.lamp (l.sheet.box.mul (φ.load t))))
    (low : ∀ t, (o.duo.lo b).salad e.st.U 0 (l.sheet.box.mul (φ.load t)) = ⊥) :
    Tests e.st.U o.lamp (φ.box o.toViewer l.sheet.box) (fun t =>
      (o.duo.hi b).salad e.st.U 0 (l.sheet.box.mul (φ.load t))) := by
  let B := (φ.launch y (0:D)).board.wl (title l b).sheet
  have yaw (t) : (B.obj t).tag.yaw = b := by
    change 0 + b + level t • (0:D) = b
    simp
  have on : B.Live e.head := by
    intro t
    change e.head.live _ (B.obj t).tag.yaw
    rw [yaw]
    exact live t
  intro k
  have h : o.gapFee e.st B k := law.launch _ _ fly (title_ok l b ok) use on k
  let salad (k : Bool) (t) :=
    (o.rate (B.obj t) k).salad e.st.U 0 (l.sheet.box.mul (φ.load t))
  have ticket : LayerTest
      (fun t => meal e.st.U o.lamp ((φ.box o.toViewer l.sheet.box).obj t))
      (fun s t g => mealMap e.st.U o.lamp ((φ.box o.toViewer l.sheet.box).edge s t g))
      (salad false) (salad true) k :=
    (layer e.st.U clear cost (fun t => glow o.lamp (B.obj t).box)
      (fun _ _ g => o.map (B.map g.le))
      (fun t => o.room (B.obj t) false) (fun t => o.room (B.obj t) true) fits k).mpr h
  simp only [salad, Office.rate, yaw] at ticket
  erw [funext low] at ticket
  exact ticket

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
