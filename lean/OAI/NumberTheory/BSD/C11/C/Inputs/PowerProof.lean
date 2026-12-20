module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Power
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.AG.Rel.XP
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.Cat.DiagTensor
import OAI.NumberTheory.BSD.C11.C.Inputs.PowerGauge
import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat

/-!
# Foundations on powers

Fills PowerAPI.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage HeckeWeil.AR Finset
open scoped AuxFast

variable {C : Stage} [C.Tensor] {W : C.Obj}
    {ι J ℓ : Type} [Fintype J]

lemma centered [C.TensorVol] [Finite ℓ]
    {e : ℓ → W.End} {O : Offset ι ℓ} (h : O.Centered e) :
    (O.power J).Centered (tensorProj J e) := by
  classical
  cases nonempty_fintype ℓ
  intro w
  rw [finsum_eq_sum_of_fintype]
  simp only [tensorProj, Obj.Hom.range_tensor, Obj.Cut.len_tensor, O.power_slope,
    Int.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  let f (i : J) (l : ℓ) := len (e l).range *
    (if i = j then (O.slope l (atRow w j) : ℝ) else 1)
  have : (∏ i, ∑ l, f i l) = 0 :=
    prod_eq_zero (mem_univ j) (by simpa [f, finsum_eq_sum_of_fintype] using h (atRow w j))
  rw [← this, Fintype.prod_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [f, prod_mul_distrib]
  simp

lemma productOK [XPGeom] (ι J : Type) [Fintype ι] [Fintype J] :
    LexMod.ProductOK Kalg (fun j : J => (rowMap (ι := ι) j).hom) :=
  XPGeom.ok (isPi_rows J ι)

lemma valid [Curve.CubeAPI] {O : Offset ι ℓ} (h : O.Valid) : (O.power J).Valid := by
  intro l t w
  rw [O.power_on, O.power_slope]
  exact DegWith.sum _ fun _ _ => h _ _ _

variable [Fintype ι] {G : Gauge W ι}

lemma acts [Nonempty J] [XPGeom] [LexCogenAPI] {P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι)}
    (x : G.Power P) {a : J → W.End} (ha : ∀ j, G.Acts (a j)) :
    P.Acts (Obj.Hom.tensor a) := by
  unfold Gauge.Acts at ha
  choose f hf using ha
  exact ⟨_, x.action_of_isMap hf (x.toXP.isMap_map x.toXP (productOK ι J).dense.denseFor f)⟩

variable [XPGeom] [FibAPI] [LexMod.XPAPI]

lemma exists_power [C.TensorFlat] (k : C.KLin Kalg) (h : G.Good k.toScalars) :
    ∃ P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι),
      P.Good k.toScalars ∧ Nonempty (G.Power P) := by
  have ok := productOK ι J
  obtain ⟨F,⟨x⟩,lin⟩ := ok.canXP (F := fun _ => G.F) (T := powChart (J × ι)) k
    (fun _ => h.linear) (fun _ _ => Obj.flat _)
  exact ⟨G.fromXP x, ⟨x.exact ok (fun _ => h.exact),lin⟩,⟨G.powerFromXP x⟩⟩

public theorem power_api [LexCogenAPI] [Curve.CubeAPI] : PowerAPI where
  exists_power k h _ _ _ := exists_power k h
  acts x _ ha := acts x ha
  valid h _ _ := valid h
  centered h _ _ _ := centered h
  diag h _ _ := Diag.tensor (fun _ => h)

end OAI.NumberTheory.BSD.C11
