module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Defs
import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.DirectedExist
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Tag

/-! Building an atlas on address sets up to the continuum. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} [W.TensorCompat]

theorem rack_exists (reg : ∀ i, W.Register (base i)) (e : α ↪ ℝ) :
    Nonempty (Rack base) := by
  let item i := (base i).tag (e i)
  have col (s : Finset α) : (s.ten item).Colors (e '' (s : Set α)) :=
    Ob.colors_ten (fun i hi => .tag _ ⟨i, hi, rfl⟩)
  refine ⟨{
    box := fun s => s.ten item
    enter := fun i => ((base i).enter (e i)).back.inv
    enter_on := fun i => by rw [Finset.ten_singleton]; dsimp only [item]; wt
    enter_iso := fun i => by wt
    register := ?_
    empty := Finset.ten_empty _
    union := fun d => Finset.ten_union d
      (fun _ _ _ _ n => (Ob.tag_apart _ _ (e.injective.ne n)).commute)
    apart := fun d => (col _).apart (col _) (Set.disjoint_image_of_injective
      e.injective (Finset.disjoint_coe.mpr d))
  }⟩
  intro s
  refine Finset.ten_induction W.Register (fun _ _ => Coh.Register.mul)
    W.register_one (fun i _ => ?_)
  dsimp only [item]
  exact (reg i).of_iso (by wt) (Ob.iso_enter (base i) (e i))

public theorem atlas_exists (reg : ∀ i, W.Register (base i)) (e : α ↪ ℝ) :
    ∃ (M : Type 1) (_ : RankLat M), Nonempty (Atlas base M) := by
  obtain ⟨R⟩ := rack_exists reg e
  obtain ⟨M, _, H⟩ := R.dir.exists_horizon
  exact ⟨M, _, H.map fun h => ⟨R, h⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C14
