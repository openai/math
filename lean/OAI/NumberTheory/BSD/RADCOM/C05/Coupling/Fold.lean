module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Zoom
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Whisker
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Shear
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Ultra
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Folding at the paired length limit

Use an iterated limit: pitch coefficient tends to its correct
value **before** we send the zoom parameter to zero. And in
the innermost layer we have the original centered limit from
the grid. Combine these limits before forming the rank ultrapower.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Sheet Filter Topology

variable (a : PairData)
variable {T : Tower} {C : Sheet} [C.Length] [C.Tensor]

theorem trailing {Y : TensorWalls C} (hy : Y.IsStd a.pad true) :
    Padded.Trailing Y a.pad a.E := by
  have e (s) : (a.E s).Subdom (WallDom.real s) :=
    (a.k.dom_le_axes ..).trans (WallDom.rat_sub s true)
  exact {
    d hs f g := (hy.std hs).laws.on ((e _).valid f) ((e _).step g)
    mul hs ht st f g := hy.coherent.on hs ht st ((e _).valid f) ((e _).valid g)
    unit := hy.coherent.unit
  }

variable [C.Linear KB]

structure Folded (W : Padded T C) (Y : TensorWalls C) (r : ℝ) : Prop where
  laws : a.Laws W Y
  rk {s A} : s ⊆ a.pad → (a.D s).Valid A →
    (W.X s A).rk = r * ((a.fold A).restr (a.output s)).detP

variable [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]

theorem scale {Y : TensorWalls C} (hy : Y.IsStd a.pad true)
    {W : Padded T C} (h : a.Folded W Y 1) (R : C.Ob) :
    a.Folded (W.whisker R) Y R.rk where
  laws := h.laws.whisker R (.coupled ..) (a.trailing hy)
  rk hs v := by rw [Padded.whisker_X, Ob.rk_mul, h.rk hs v, one_mul]


variable [C.Ab] [UPTheory]

omit [C.Biexact] [C.Compatible KB] in
private theorem atLimit (Y : TensorWalls C)
    {ι : Type} [Countable ι] [Infinite ι] (U : Ultrafilter ι) [FreeUl U]
    (V : ι → Padded T C) (law : ∀ i, a.Laws (V i) Y)
    (len : ∀ ⦃s A⦄, s ⊆ a.pad → (a.D s).Valid A →
      Tendsto (fun i => ((V i).X s A).rk) U (𝓝 (((a.fold A).restr (a.output s)).detP))) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧ ∃ W, a.Folded (T := T) W (Y.map (UP.diag U C)) 1 := by
  let e : ι ≃ ℕ := Classical.ofNonempty
  have h {s A} (hs : s ⊆ a.pad) (v : (a.D s).Valid A) :
      Tendsto (fun i => ((V (e.symm i)).X s A).rk) (U.map e)
        (𝓝 (((a.fold A).restr (a.output s)).detP)) := by
    simpa only [Ultrafilter.coe_map, tendsto_map'_iff, Function.comp_def,
      Equiv.symm_apply_apply] using len hs v
  refine ⟨U.map e, inferInstance, Padded.ultra _ (fun i => V (e.symm i)), ?_, ?_⟩
  · exact Padded.ultra_lex (.of_forall (fun _ => law _)) (.coupled ..)
      (fun _ _ hs v => .of_tendsto (h hs v)) (.const ..)
  · intro s A hs v
    rw [one_mul]
    exact tendsto_nhds_unique (UP.ob_rk (.of_tendsto (h hs v))) (h hs v)

theorem folded [T.Laws] (sc : Scales C)
    {Y : TensorWalls C} (hy : Y.IsStd a.pad true)
    {U : Ultrafilter ℕ} [FreeUl U] {W : ℕ → Padded T C} {r c}
    (h : Padded.CoupledLimit W a.k a.p a.b Y U r c) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧ ∃ V, a.Folded (T := T) V (Y.map (UP.diag U C)) 1 := by
  obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto c
  let t (i : ℕ) : ℚ := 1 / (i + 1 : ℚ)
  have nz (i) : (t i : ℝ) ≠ 0 := by unfold t; positivity
  have lim : Tendsto (fun i => (t i : ℝ)) U (𝓝 0) := by
    unfold t; push_cast
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (FreeUl.le_atTop U)
  let fac i := (|(t i : ℝ)⁻¹| ^ a.b)^2 / c ^ a.b
  have hc := h.pos
  choose R hR using fun i n => sc (fac i * r n) (mul_nonneg (by unfold fac; positivity)
    (h.scale n).le)
  refine a.atLimit Y (fubiniUl U fun _ => fubiniUl U fun _ => U)
    (fun (i,j,n) => (a.focused (t i) (q j) (W n)).whisker (R i n))
    (fun (i,j,n) => (a.focused_laws _ _ (h.laws n)).whisker (R i n) (.coupled ..)
      (a.trailing hy)) ?_
  intro s A hs v
  refine fubiniUl.tendsto (.of_forall ?_) (a.delta_limit hs (Kinds.Valid.on v) hc nz lim)
  intro i
  have C : Continuous (fun x => fac i *
      ((a.pitch c (a.zoom (t i) x A)).restr (a.input s)).detP) := by
    unfold pitch zoom
    fun_prop
  refine fubiniUl.tendsto (.of_forall ?_) ((C.tendsto c).comp (hq.mono_left (FreeUl.le_atTop U)))
  intro j
  simp only [Function.comp_apply, Padded.whisker_X, Ob.rk_mul, focused_X, hR, mul_assoc]
  exact (h.tendsto hs (a.valid_zoom _ _ v)).const_mul _

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
