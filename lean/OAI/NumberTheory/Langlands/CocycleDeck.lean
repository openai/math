module

public import OAI.NumberTheory.Langlands.WireSys.Root
public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.NumberTheory.Langlands.WireSys.Emb.LimitLocus
import OAI.NumberTheory.Langlands.CocycleBalance
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Deck action on an effective root
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C} {G : Type*} [Group G]

section
open Filter _root_.MeasureTheory

theorem Meter.continuous_shift_cell
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {u : T.Label X G} (hu : u.law = haarProb G) (s : Set G) :
    Continuous (fun g ↦ (u.shift g).cell s) := by
  by_cases hs : MeasurableSet s
  swap
  · simp only [cell_not_meas _ hs]
    exact continuous_const
  let f (g : G) : C(G,G) := ⟨(· * g), by fun_prop⟩
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact continuous_snd.mul continuous_fst)
  have hp (g : G) : MeasurePreserving (f g) (haarProb G) (haarProb G) :=
    measurePreserving_mul_right _ _
  refine continuous_iff_continuousAt.mpr fun g ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
  have hm (g) : MeasurableSet ((· * g) ⁻¹' s) := (f g).continuous.measurable hs
  simp only [shift, cell_map _ hs, dist_eq_rdist, rdist_cell _ (hm _) (hm _),
    measureReal_eq_mul_law, hu]
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto g)
      (Eventually.of_forall hp) (hp g) hs.nullMeasurableSet (measure_ne_top _ _))
  rw [ENNReal.toReal_zero] at hh
  rw [← mul_zero (rk (⊤ : T.pred X) - rk (⊥ : T.pred X))]
  exact hh.const_mul _

end

namespace WireSys

section
variable [MeasurableSpace G] [MeasurableMul₂ G]

theorem Emb.label_shift (f : S.Emb T) (u : S.Label X G) (g : G) :
    f.label (u.shift g) = (f.label u).shift g :=
  Meter.push_shift ..

variable [MeasurableInv G] [StandardBorelSpace G]
  [T.Complete] [T.Independent]
  {f : S.Emb T} {p : S.Label (X ⊗ₒ X) G} {u : T.Label X G}

theorem Splits.exhaustive (hu : T.Splits X (f.label p) u) (hX : 0 < T.mass X)
    (hg : f.hullLabel u = ⊤)
    (d : G → T.Emb T) (df : ∀ g, (d g).comp f = f)
    (du : ∀ g, (d g).label u = u.shift g⁻¹)
    (e : T.Emb T) (he : e.comp f = f) :
    ∃ g, d g = e := by
  have he' := hu.emb e
  rw [← Emb.comp_label, he] at he'
  obtain ⟨g,hg'⟩ := hu.exists_shift he' hX
  exact ⟨g⁻¹, f.eq_of_hullLabel u hg ((df _).trans he.symm) (by rw [du, inv_inv, hg'])⟩

end

variable [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Deck action, with base fixed, regular on a label. -/
structure IsDeck (f : S.Emb T) (u : T.Label X G) (a : T.RightAct G) : Prop where
  cont : a.IsContinuous
  comp (g : G) : (a.act g).comp f = f
  label (g : G) : (a.act g).label u = u.shift g⁻¹
  injective : Function.Injective a.act
  onto (e : T.Emb T) (he : e.comp f = f) : ∃ g, a.act g = e
  fix : a.fix Set.univ = f.range

theorem Effective.exists_deck [S.Independent] [S.Attained] [T.Independent] [T.Attained]
    {f : S.Emb T} {p : S.Label (X ⊗ₒ X) G} {u : T.Label X G}
    (hp : S.Effective X p) (hu : T.Splits X (f.label p) u) (hg : f.hullLabel u = ⊤) :
    ∃ a, IsDeck f u a := by
  have hb := hp.toBalanced.emb f
  choose d df du using fun g ↦ hp.extension f hu hg f (hu.shift g⁻¹)
  let a : T.RightAct G := {
    act := d
    act_one := f.eq_of_hullLabel u hg (by simp [df]) (by simp [du])
    act_mul := fun g h ↦ f.eq_of_hullLabel u hg (by rw [Emb.comp_assoc, df, df, df])
      (by rw [du, Emb.comp_label, du, Emb.label_shift, du, Meter.shift_shift, mul_inv_rev])
  }
  have onto := hu.exhaustive hb.pos hg d df du
  have fx (g) {Y} (x : S.pred Y) : d g (f x) = f x :=
    congrArg (fun e : S.Emb T ↦ e x) (df g)
  refine ⟨a, ?_, df, du, ?_, onto, ?_⟩
  · have hl : (⊤ : T.Sub) ≤ Emb.continuousLocus d := by
      rw [← hg]
      refine Sub.attain_le (sup_le (Emb.range_le_iff.mpr ?_) (spanLabel_le.mpr ?_))
        (Emb.attainClosed_continuousLocus d)
      · intro Y x
        exact (Emb.mem_continuousLocus ..).mpr (by simp only [fx]; exact continuous_const)
      · intro s
        exact (Emb.mem_continuousLocus ..).mpr
          (((Meter.continuous_shift_cell (hb.law_splits hu) s).comp continuous_inv).congr
            (fun g ↦ congrArg (·.cell s) (du g).symm))
    exact fun _ x ↦ (Emb.mem_continuousLocus d x).mp (hl trivial)
  · have := mass_pos_iff.mp hb.pos
    intro g h e
    change d g = d h at e
    exact inv_injective (u.shift_injective (by rw [← du, ← du, e]))
  · refine le_antisymm ?_ (Emb.range_le_iff.mpr (fun x g _ ↦ fx g x))
    intro Y x hx
    refine hp.invariants f hu hg x ?_
    intro e he
    obtain ⟨g,rfl⟩ := onto e he
    exact hx g trivial

end OAI.NumberTheory.Langlands.WireSys
