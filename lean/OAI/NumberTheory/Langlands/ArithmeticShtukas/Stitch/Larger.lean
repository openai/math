module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Relaxation of edge errors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}
  {p : License} {t : Climate G W} {l : G → ℝ}

variable [IsTopologicalGroup G] {P : Pitch p t l}
open Orbit

variable {B : Grid} {X Y : RatSlot} {fx : Fare X} {fy : Fare Y}
  {n k : ℕ} {E : Edge B X Y n} {ε δ c : ℝ}

lemma glove_mono {rx : Carry X} {ry : Carry Y} {F : X.Act ⥤ Y.Act}
    (h : Glove B rx ry F ε) (d : ε ≤ δ) : Glove B rx ry F δ where
  phase j hj := (h.phase j hj).mono d
  mass j hj V := (h.mass j hj V).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (Price.mass_nonneg ..))
  carry := h.carry

lemma glove_bill {rx : Carry X} {ry : Carry Y} {F : X.Act ⥤ Y.Act}
    (h : Glove B rx ry F ε) (d : ε ≤ 1) (V : X.Act) :
    (Y.P I).mass (F.obj V) ≤ 2 * (X.P I).mass V := by
  exact (h.mass 0 (Nat.zero_le _) V).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Price.mass_nonneg ..))

lemma Regular.mono (h : Regular fx fy E c ε) (d : ε ≤ δ) (hc : 0 ≤ c) :
    Regular fx fy E c δ :=
  { h with
    glove := glove_mono h.glove d
    cost := by
      obtain ⟨D,p,b,m⟩ := h.cost
      refine ⟨D,p,?_,m⟩
      intro k e h A ha M q hq B f hf
      have := ha.h_nonneg
      exact (b ha q hq hf).mono (by gcongr) le_rfl }

lemma Ready.mono {a : Bow X.Act} (h : Ready fx fy E a c ε) (d : ε ≤ δ) :
    Ready fx fy E a c δ :=
  { h with
    glove := glove_mono h.glove d
    charge := fun _ => (h.charge _).trans
      (mul_le_mul_of_nonneg_right d (Price.mass_nonneg ..)) }

lemma quick_mono {a : Bow X.Act} {r}
    (h : Signal.Quick (X.P I) a ε c k r) (d : ε ≤ δ) :
    Signal.Quick (X.P I) a δ c k r :=
  { h with
    drift := fun _ => (h.drift _).trans
      (mul_le_mul_of_nonneg_right d (Price.mass_nonneg ..)) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
