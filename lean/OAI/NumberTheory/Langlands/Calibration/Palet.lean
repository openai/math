module

public import OAI.NumberTheory.Langlands.Calibration.Pool
public import OAI.NumberTheory.Langlands.Calibration.Wedge
import OAI.NumberTheory.Langlands.Calibration.Local
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Coloring directions without completeness

With performance + control allowing passage to a bounded ultraproduct:
each direction lifts to the complete category, by staining and the
slightly wider local lemma; its norm bound lifts too. Pull the colors
back along the diagonal.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Palet

open DG BUP _root_.CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} [U.CI] {C : DGCat.{0}} [Stable C]
  {K : BUP U (fun _ => C)} [Stable K.pre] [BUP.Law]
  {P : Price C.triCat} (m : K.MatchesNow (fun _ => P))

def Up (x : C.triCat → ℝ) (y : K.cat.triCat → ℝ) : Prop :=
  ∀ X, Tendsto (fun i => x (X.1 i)) U.f (𝓝 (y (K.ob X)))

variable {x : C.triCat → ℝ} {y : K.cat.triCat → ℝ} {k : ℝ}

omit [Stable K.pre] in
lemma bound (b : Bound P x k) (g : IsCharge y) (t : Up x y) :
    Bound m.fare y k := by
  intro Y
  obtain ⟨X,⟨e⟩⟩ := m.valid.exists_rep Y
  rw [← g.iso e, ← m.fare.mass_iso e]
  exact le_of_tendsto_of_tendsto (t X).abs ((m.stamp X).tendsto_mass.const_mul k)
    (.of_forall fun _ => b _)


omit [Stable K.pre] [U.CI] [BUP.Law] in
include m in
lemma back (g : IsCharge y) (t : Up x y) :
    y ∘ K.diagonal.h.obj = x := by
  funext X
  let z : K.pre.Obj := ⟨fun _ => X, m.bulk.mpr (DSeries.stamp_always U P X).bulk⟩
  have i := m.exec_diagonal.obj X z (fun _ => ⟨(DMap.hId C).app X⟩)
  exact (g.iso i.some).trans (tendsto_nhds_unique (t z) tendsto_const_nhds)

variable {A : Ac.{0}} [Tensor A] {S : ActionA C.triCat.ac A}
  {T : ActionA K.cat.triCat.ac A}

def pool (a : K.SeriesMove (fun _ => S) T) : Pool U.f (fun _ => S) (fun _ => P) T m.fare where
  B := K.pre.triCat
  R := a.pre
  f i := (K.eval i).h
  e i := (K.eval i).exact
  slip i := a.eval i
  g := K.q.h
  d := K.q.exact
  move := a.quot
  frac := ⟨_, m.valid.verdier.toFractions⟩
  mass X := (m.stamp X).tendsto_mass
  r p X := (m.stamp X).tendsto_r p
  band X := (m.bulk.mp X.2).band

variable (a : K.SeriesMove (fun _ => S) T)
  [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
  [Law.Calc] [Law.EnvelopeAPI] [WedgeAPI A] [Price.Deformation]
include a

lemma lifts (r : Regular T) (l : Lit T m.fare) (h : x ∈ dir S P) :
    ∃ y, y ∈ dir T m.fare ∧ Up x y := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, (dir T m.fare).zero_mem, fun _ => tendsto_const_nhds⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,h,t⟩ := h
    obtain ⟨_,k,u⟩ := k
    exact ⟨_,(dir T m.fare).add_mem h k,fun X => (t X).add (u X)⟩
  | smul c _ _ h =>
    obtain ⟨_,h,t⟩ := h
    exact ⟨_,(dir T m.fare).smul_mem c h,fun X => (t X).const_mul c⟩
  | mem _ h =>
    obtain ⟨v,h,b,rfl⟩ := h
    obtain ⟨k,g⟩ := b.bound
    obtain ⟨_,e⟩ := (h.vector b).bound
    rcases b.supported with p|p
    all_goals
      obtain ⟨_,u,s,d,t⟩ := (pool m a).stain (fun _ => h) (fun _ => p)
        (fun _ => g.mono (le_max_left k 0)) (le_max_right ..) (by norm_num) (by norm_num)
        U.ultra le_rfl
      refine ⟨_,Local.wide_dir r l m.complete u ?_ d (bound m e u.charge t), t⟩
    · exact .inl (s.wide (by norm_num) (by norm_num))
    · exact .inr (s.wide (by norm_num) (by norm_num))

include m in
public lemma dyed (l : Lit S P) (r : Regular T) : Dyed S P := by
  intro x h k b hk
  have u : Lit T m.fare := Lit.ultra m a (fun _ => l)
  obtain ⟨y,g,t⟩ := lifts m a r u h
  have v := vector_of_dir g
  have : LocalAPI A := Local.api A
  have c := color' r u m.complete g (bound m b v.charge t) hk
  have f : K.diagonal.Toll P m.fare 0 := m.roll_toll (.of_forall fun _ => .refl P)
  have d := a.exec m.exec_diagonal (fun _ => .id S)
  have z := c.pull (by positivity) (b := 5/8) (by norm_num)
    K.diagonal.rep.exact d f.sends f.mass
  rw [← back m v.charge t]
  rw [Real.exp_zero,mul_one] at z
  exact z

end OAI.NumberTheory.Langlands.Calibration.Palet
