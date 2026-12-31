module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Simultaneous optimization of test placements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest

open scoped Ac


open TimeGroup Arith Filter
open scoped NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  {k : KernelSource R G} {A : R.Bundle} {w : ℝ}

namespace Trial.Valid

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem cons_iff {i : Request G A} {q : Trial G A} :
    Valid (i :: q) s ↔ s.Core A i.target ∧ q.Valid s := by
  simp [Trial.Valid]

end Trial.Valid

namespace Merge

variable [R.Ambient] [T2Space G] [SecondCountableTopology G] [KernelAPI]
  (hk : k.Good s m) (ha : A.Neutral) (hw : 0 ≤ w)

include hk hw

theorem core {x : A.Cut} (hx : s.Core A x) (f : Profile G) (z : TimeGroup G) :
    s.Core (A.tensor (k.T w)) (k.test s w A x f z) :=
  let hs := hk.sample.action
  let h := hk.sectionLaws.core_ker hw (f.right z)
  hs.core_sup (hs.core_tRight (hx.act_core z) h.neutral) (hs.core_tLeft h hx.neutral)

theorem act {x : A.Cut} (hx : s.Core A x) (f : Profile G) (z y : TimeGroup G) :
    s.act (A.tensor (k.T w)) y (k.test s w A x f z) = k.test s w A x f (z*y) := by
  let hs := hk.sample.action
  have h := hk.sectionLaws.core_ker hw (f.right z)
  simp only [KernelSource.test, Sb.boxPlus]
  rw [hs.act_sup (hs.core_tRight (hx.act_core z) h.neutral) (hs.core_tLeft h hx.neutral),
    hs.act_tRight (hx.act_core z) h.neutral,hs.act_tLeft h hx.neutral, hs.act_mul hx,
    hk.sectionLaws.act_ker hw, Profile.right_mul]

include ha

theorem core_cut {p : Placement G A} (hp : p.trial.Valid s) :
    s.Core (A.tensor (k.T w)) (p.cut k s w) := by
  induction p with
  | nil =>
    have h := (hk.sectionLaws.core_ker hw ⊥).neutral
    exact hk.sample.action.core_top (ha.tensor h)
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := Trial.Valid.cons_iff.mp hp
    exact hk.sample.action.core_inf (core hk hw hi _ _) (ih hp)

theorem act_cut {p : Placement G A} (hp : p.trial.Valid s) (y : TimeGroup G) :
    ∃ r : Placement G A, r.trial = p.trial ∧
      s.act (A.tensor (k.T w)) y (p.cut k s w) = r.cut k s w := by
  induction p with
  | nil =>
    have h := (hk.sectionLaws.core_ker hw ⊥).neutral
    exact ⟨[],rfl,hk.sample.action.act_top (ha.tensor h) _⟩
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := Trial.Valid.cons_iff.mp hp
    obtain ⟨r,h,h'⟩ := ih hp
    refine ⟨⟨i.toRequest,i.z*y⟩ :: r,congrArg (_ :: ·) h,?_⟩
    exact (hk.sample.action.act_inf (core hk hw hi i.f i.z)
      (core_cut hk ha hw hp) y).trans (congrArg₂ (· ⊓ ·) (act hk hw hi i.f i.z y) h')

variable {C D : (A.tensor (k.T w)).Cut} {c d : ℝ}

/-- Time shift the first request to a shared placement, retaining strict bounds. -/
private theorem shift {i : Request G A} (hi : s.Core A i.target)
    {p : Placement G A} (hp : p.trial.Valid s)
    (hC : s.Core _ C) {z : TimeGroup G}
    (h : rk (k.test s w A i.target i.f z ⊓ p.cut k s w ⊓ C) < c) :
    ∀ᶠ t : ℝ in atBot, rk (p.cut k s w ⊓
      (k.test s w A i.target i.f (.ofAdd t,1) ⊓ C)) < c := by
  let hs := hk.sample.action
  let X := k.test s w A i.target i.f 1
  let Y := p.cut k s w ⊓ C
  let g (y : TimeGroup G) := rk (s.act (A.tensor (k.T w)) y X ⊓ Y)
  have hgl : (⨅ y, g y) < c := by
    have b : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨y,rfl⟩; exact rk_nonneg _⟩
    refine lt_of_le_of_lt (ciInf_le b z) ?_
    unfold g X Y
    rwa [act hk hw hi,one_mul, ← inf_assoc]
  have ht : Tendsto (fun t => ((.ofAdd t,1) : TimeGroup G)) atBot (comap scale (nhds 0)) :=
    tendsto_comap_iff.mpr Real.tendsto_exp_atBot
  have hY := (hs.core_inf (core_cut hk ha hw hp) hC).visible
  filter_upwards [((hs.tendsto_rk_inf (core hk hw hi i.f 1) hY).comp ht).eventually
    (gt_mem_nhds hgl)] with t ht'
  simp only [Function.comp_apply, act hk hw hi, one_mul] at ht'
  rwa [inf_left_comm]

theorem merge (hC : s.Core _ C) (hD : s.Core _ D)
    {p q : Placement G A} (hp : p.trial.Valid s) (he : p.trial = q.trial)
    (h : rk (p.cut k s w ⊓ C) < c) (h' : rk (q.cut k s w ⊓ D) < d) :
    ∃ r : Placement G A, r.trial = p.trial ∧
      rk (r.cut k s w ⊓ C) < c ∧ rk (r.cut k s w ⊓ D) < d := by
  induction p generalizing q C D with
  | nil =>
    cases q with
    | nil => exact ⟨[],rfl,h,h'⟩
    | cons => simp at he
  | cons i p ih =>
    obtain ⟨i,z⟩ := i
    obtain ⟨hi,hp⟩ := Trial.Valid.cons_iff.mp hp
    cases q with
    | nil => simp at he
    | cons j q =>
      obtain ⟨j,z'⟩ := j
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      change Placement.trial p = Placement.trial q at he'
      obtain ⟨t,h₀,h₁⟩ := ((shift hk ha hw hi hp hC (z := z) h).and
        (shift hk ha hw hi (p := q) (he' ▸ hp) hD (z := z') h')).exists
      have hc := core hk hw hi i.f (.ofAdd t,1)
      obtain ⟨r,hr,g,g'⟩ := ih (hk.sample.action.core_inf hc hC)
        (hk.sample.action.core_inf hc hD) hp he' h₀ h₁
      refine ⟨⟨i,(.ofAdd t,1)⟩ :: r,congrArg (i :: ·) hr,?_,?_⟩
      · rw [Placement.cut_cons,inf_assoc,inf_left_comm]; exact g
      · rw [Placement.cut_cons,inf_assoc,inf_left_comm]; exact g'

end Merge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
