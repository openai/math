module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ZeroObject ENNReal

namespace BSD.Probe.Pointed

universe u

variable (C : Type u) [SmallCategory C] [HasZeroObject C]
  [HasZeroMorphisms C] [HasFiniteLimits C]

structure Value where
  δ : C → ℝ
  nonneg (X) : 0 ≤ δ X
  iso {X Y} (e : X ≅ Y) : δ X = δ Y
  prod (X Y) : δ (X ⨯ Y) = δ X + δ Y
  loss_nonneg {X Y} (f : X ⟶ Y) :
    0 ≤ δ Y - δ X + δ (kernel f)


def kit : Kit C where
  nonempty_hom _ _ := ⟨0⟩
  term := 0
  term_unique := (isZero_zero C).eq_of_tgt
  prod X Y := X ⨯ Y
  fst := prod.fst
  snd := prod.snd
  pair f g := prod.lift f g
  pair_fst := prod.lift_fst
  pair_snd := prod.lift_snd
  prod_ext := prod.hom_ext
  silent f := f = 0
  silent_pre _ _ h := by rw [h, comp_zero]
  silent_post _ h := by rw [h, zero_comp]
  silent_pair h k := by
    apply prod.hom_ext
    · rw [prod.lift_fst,h,zero_comp]
    · rw [prod.lift_snd,k,zero_comp]
  silent_term := (isZero_zero C).eq_of_src _ _
  fiber f := kernel f
  ι f := kernel.ι f
  mono_ι f := inferInstance
  silent_fiber f := kernel.condition f
  lift_exists _ _ h := ⟨_, kernel.lift_ι _ _ h⟩
  quiet_unitFiber X := by
    rw [← cancel_mono (kernel.ι (𝟙 X)), Category.id_comp, zero_comp]
    simpa only [Category.comp_id] using kernel.condition (𝟙 X)

variable {C}

def Value.realDim (v : Value C) : (kit C).RealDim where
  δ := v.δ
  nonneg := v.nonneg
  iso := v.iso
  quiet := by
    intro X h
    have hx := (IsZero.iff_id_eq_zero X).mpr h
    have hz : IsZero (X ⨯ X) :=
      (IsZero.iff_id_eq_zero _).mpr
        (prod.hom_ext (hx.eq_of_tgt _ _) (hx.eq_of_tgt _ _))
    exact (add_eq_left.mp ((v.prod _ _).symm.trans (v.iso (hz.iso hx))))
  prod := v.prod
  fiber := by
    intro X Y f
    rw [← sub_nonneg, add_sub_right_comm]
    exact v.loss_nonneg f

namespace Value

variable (v : Value C) (U : Ultrafilter ℕ)

abbrev tests : Probe.{u} :=
  v.realDim.probe.upScale U 1

theorem saturated (h : (U : Filter ℕ) ≤ atTop) : (v.tests U).Saturated :=
  Up.saturated h

lemma unique {X Y : (v.tests U).C} {f g : X ⟶ Y}
    (hf : (v.tests U).k.silent f) (hg : (v.tests U).k.silent g) : f = g :=
  Up.eq_iff.mpr ((((Up.silent_iff f).mp hf).and ((Up.silent_iff g).mp hg)).mono
    fun _ ⟨h,k⟩ => Eq.trans h (Eq.symm k))

theorem topology {X : (v.tests U).C} (S : Sieve X) :
    S ∈ (v.tests U).top X ↔
      ∀ (Y : (v.tests U).C) (f : Y ⟶ X), cost (fun g => S (g ≫ f)) = 0 := by
  rw [mem_top]
  refine ⟨fun h _ f => (h.res f).cost_zero, fun h => ⟨?_, ?_⟩⟩
  · intro Y f hf
    have e : cost (fun g => S (g ≫ f)) < ⊤ := by rw [h]; simp
    obtain ⟨Z,g,hg,-⟩ := get_of_cost_lt e
    obtain ⟨i⟩ := (v.tests U).k.nonempty_hom Y Z
    have hi : i ≫ g ≫ f = f :=
      v.unique U ((v.tests U).k.silent_pre i ((v.tests U).k.silent_pre g hf)) hf
    rw [← hi]
    exact S.downward_closed hg i
  · intro Y f
    rw [← nonpos_iff_eq_zero, ← h Y f]
    exact cost_mono fun {_} _ hg {_} a => S.downward_closed hg a

end Value
end BSD.Probe.Pointed

end OAI.NumberTheory.BirchSwinnertonDyer
