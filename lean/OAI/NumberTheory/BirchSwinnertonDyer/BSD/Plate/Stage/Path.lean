module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Thread

/-! The homotopy operator on forms, with local naturality and projection formulas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory
open scoped Topology

namespace BSD.Plate.Stage

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : Stage X) (N : Stage Y) (P : Stage Z)

/-- Sweep a form along a path. -/
def sweep (f : ℝ × X → Y) (α : N.Form) (a b : ℝ) : M.Form :=
  M.thread (M.tube.pull N f α) a b

theorem sweep_eq (f) (α) (a b) :
    M.sweep N f α a b = M.thread (M.tube.pull N f α) a b := rfl

theorem sweep_zero (f) (a b) : M.sweep N f 0 a b = 0 := by rw [sweep, map_zero, thread_zero]

theorem sweep_neg (f) (α) (a b) : M.sweep N f (-α) a b = -M.sweep N f α a b := by
  rw [sweep, map_neg, thread_neg, sweep]

theorem sweep_smul (f) (c : ℂ) (α) (a b) : M.sweep N f (c • α) a b = c • M.sweep N f α a b := by
  rw [sweep, map_smul, thread_smul, sweep]

variable {f : ℝ × X → Y} {α β : N.Form} {a b : ℝ} {x : X}

theorem sweep_congr (h : ∀ t ∈ uIcc a b, α (f (t,x)) = β (f (t,x))) :
    M.sweep N f α a b x = M.sweep N f β a b x :=
  M.thread_congr fun t ht => M.tube.pull_eq N (h t ht)

theorem sweep_congr_left {g : ℝ × X → Y} (h : ∀ t ∈ uIcc a b, f =ᶠ[𝓝 (t,x)] g) (α) :
    M.sweep N f α a b x = M.sweep N g α a b x :=
  M.thread_congr fun t ht => M.tube.pull_congr N (h t ht) _

theorem sweep_eq_zero (h : ∀ t ∈ uIcc a b, α (f (t,x)) = 0) :
    M.sweep N f α a b x = 0 := by rw [M.sweep_congr N (β := 0) h, sweep_zero, Pi.zero_apply]

variable {M N P}
namespace PathAt

variable (hf : M.PathAt N f a b x)
include hf

theorem eventually_along {q : Y → Prop} (h : ∀ t ∈ uIcc a b, ∀ᶠ y in 𝓝 (f (t,x)), q y) :
    ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, q (f (t,z)) :=
  eventually_tube isCompact_uIcc (fun t ht => (hf t ht).continuousAt.eventually (h t ht))

theorem agree_sweep (h : ∀ t ∈ uIcc a b, N.Agree (f (t,x)) α β) :
    M.Agree x (M.sweep N f α a b) (M.sweep N f β a b) :=
  (hf.eventually_along h).mono (fun _ => M.sweep_congr N)

theorem agree_sweep_zero (h : ∀ t ∈ uIcc a b, N.Agree (f (t,x)) α 0) :
    M.Agree x (M.sweep N f α a b) 0 := by
  simpa only [sweep_zero] using hf.agree_sweep h

variable (ha : ∀ t ∈ uIcc a b, N.Good α (f (t,x)))
include ha

theorem eventually_good :
    ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, N.Good α (f (t,z)) :=
  hf.eventually_along fun t ht => (ha t ht).eventually

theorem tubeGood : M.TubeGood (M.tube.pull N f α) a b x :=
  fun t ht => (ha t ht).pull (hf t ht)

theorem good_sweep : M.Good (M.sweep N f α a b) x :=
  (hf.tubeGood ha).thread

theorem sweep_add (hb : ∀ t ∈ uIcc a b, N.Good β (f (t,x))) :
    M.sweep N f (α+β) a b x = M.sweep N f α a b x + M.sweep N f β a b x := by
  rw [sweep, map_add, (hf.tubeGood ha).thread_add (hf.tubeGood hb)]
  rfl

theorem sweep_part (i : ℤ) :
    M.sweep N f (N.part i α) a b x = M.part (i-1) (M.sweep N f α a b) x := by
  rw [sweep, pull_part]
  exact (hf.tubeGood ha).thread_part i

theorem deg_sweep {i : ℤ} (hd : ∀ t ∈ uIcc a b, Blade.Deg i (α (f (t,x)))) :
    Blade.Deg (i-1) (M.sweep N f α a b x) := by
  rw [Blade.deg_iff, ← part_apply, ← hf.sweep_part ha]
  exact M.sweep_congr N fun t ht => Blade.deg_iff.mp (hd t ht)

theorem homotopy :
    M.pull N (fun y => f (b,y)) α x - M.pull N (fun y => f (a,y)) α x =
    M.sweep N f (N.d α) a b x + M.d (M.sweep N f α a b) x := by
  rw [← hf.right.slice_pull, ← hf.left.slice_pull, (hf.tubeGood ha).homotopy]
  exact congrArg₂ _ (M.thread_congr fun t ht => (ha t ht).d_pull (hf t ht)) rfl

theorem d_sweep :
    M.d (M.sweep N f α a b) x =
    M.pull N (fun y => f (b,y)) α x - M.pull N (fun y => f (a,y)) α x -
      M.sweep N f (N.d α) a b x := by rw [hf.homotopy ha, add_sub_cancel_left]

theorem agree_d_sweep :
    M.Agree x (M.d (M.sweep N f α a b))
      (M.pull N (fun y => f (b,y)) α - M.pull N (fun y => f (a,y)) α -
        M.sweep N f (N.d α) a b) := by
  filter_upwards [hf.eventually, hf.eventually_good ha] with y hy h
  exact hy.d_sweep h

theorem agree_d_sweep_of_closed (hc : ∀ t ∈ uIcc a b, N.Agree (f (t,x)) (N.d α) 0) :
    M.Agree x (M.d (M.sweep N f α a b))
      (M.pull N (fun y => f (b,y)) α - M.pull N (fun y => f (a,y)) α) :=
  (hf.agree_d_sweep ha).trans <| (hf.agree_sweep_zero hc).mono fun y h => by
    rw [Pi.sub_apply, h, Pi.zero_apply, sub_zero]

variable {γ : M.Form}
  (h : ∀ t ∈ uIcc a b, M.tube.pull N f β (t,x) = M.tube.pull M (fun p => p.2) γ (t,x))
include h

theorem sweep_mul :
    M.sweep N f (α*β) a b x = M.sweep N f α a b x * γ x := by
  rw [sweep, map_mul]
  exact (M.thread_congr fun t ht => congrArg₂ (· * ·) rfl (h t ht)).trans
    ((hf.tubeGood ha).thread_mul γ)

theorem mul_sweep :
    M.sweep N f (β*α) a b x = M.odd γ x * M.sweep N f α a b x := by
  rw [sweep, map_mul]
  exact (M.thread_congr fun t ht => congrArg₂ (· * ·) (h t ht) rfl).trans
    ((hf.tubeGood ha).mul_thread γ)

end PathAt

namespace PathAt

theorem sweep_pull (hf : M.PathAt N f a b x)
    {g : Y → Z} (hg : ∀ t ∈ uIcc a b, N.SmoothAt P g (f (t,x))) (α : P.Form) :
    M.sweep N f (N.pull P g α) a b x = M.sweep P (fun p => g (f p)) α a b x :=
  M.thread_congr fun t ht => (hf t ht).pull_pull (hg t ht) _

theorem pull_sweep {g : Z → X} {z : Z} (hf : M.PathAt N f a b (g z))
    (ha : ∀ t ∈ uIcc a b, N.Good α (f (t,g z))) (hg : P.SmoothAt M g z) :
    P.pull M g (M.sweep N f α a b) z = P.sweep N (fun p => f (p.1,g p.2)) α a b z :=
  ((hf.tubeGood ha).pull_thread hg).trans (P.thread_congr fun t ht =>
    (hg.tubeMap t).pull_pull (hf t ht) _)

end PathAt

/-! ### Local deformation of a pointed germ -/

/-- Path in self-maps of a pointed germ starting at a given map and ending at id. -/
structure Unwind (M : Stage X) (x : X) (g : X → X) (f : ℝ × X → X) : Prop where
  smooth (s : ℝ) : M.tube.SmoothAt M f (s,x)
  center (s : ℝ) : f (s,x) = x
  start : (fun y => f (0,y)) =ᶠ[𝓝 x] g
  finish : (fun y => f (1,y)) =ᶠ[𝓝 x] (fun y => y)

namespace Unwind

variable {g : X → X} {f : ℝ × X → X} {α β : M.Form}
  (h : M.Unwind x g f)
include h

theorem pathAt : M.PathAt M f 0 1 x := fun s _ => h.smooth s

theorem along {p : X → Prop} (hp : p x) :
    ∀ s ∈ uIcc (0:ℝ) 1, p (f (s,x)) :=
  fun s _ => (h.center s).symm ▸ hp

theorem good_sweep (ha : M.Good α x) : M.Good (M.sweep M f α 0 1) x :=
  h.pathAt.good_sweep (h.along ha)

theorem sweep_congr (he : M.Agree x α β) :
    M.Agree x (M.sweep M f α 0 1) (M.sweep M f β 0 1) :=
  h.pathAt.agree_sweep fun s _ => (h.center s).symm ▸ he

theorem sweep_zero (he : M.Agree x α 0) :
    M.Agree x (M.sweep M f α 0 1) 0 :=
  h.pathAt.agree_sweep_zero fun s _ => (h.center s).symm ▸ he

theorem homotopy (ha : M.Good α x) :
    M.Agree x α (M.pull M g α + M.d (M.sweep M f α 0 1) + M.sweep M f (M.d α) 0 1) := by
  filter_upwards [h.pathAt.agree_d_sweep (h.along ha),
    h.start.eventuallyEq_nhds, h.finish.eventuallyEq_nhds] with y he e0 e1
  simp only [Pi.add_apply, he, Pi.sub_apply]
  rw [M.pull_congr M e0, M.pull_congr M e1, pull_id]
  abel

theorem homotopy_of_closed (ha : M.Good α x) (hc : M.Agree x (M.d α) 0) :
    M.Agree x α (M.pull M g α + M.d (M.sweep M f α 0 1)) :=
  (h.homotopy ha).trans <| (h.sweep_zero hc).mono fun y e => by
    rw [Pi.add_apply, e, Pi.zero_apply, add_zero]

omit h in
theorem poincare (h : M.Unwind x (fun _ => x) f)
    (ha : M.Good α x) (hc : M.Agree x (M.d α) 0) :
    M.Agree x α (M.scalar α x • 1 + M.d (M.sweep M f α 0 1)) := by
  simpa only [pull_const] using h.homotopy_of_closed ha hc

theorem df_mul_sweep {t : X → ℂ}
    (ht : M.SmoothAt (Room ℂ) t x)
    (he : ∀ s : ℝ, (fun p => t (f p)) =ᶠ[𝓝 (s,x)] (fun p => t p.2))
    (ha : M.Good α x) :
    M.Agree x (M.sweep M f (M.df t * α) 0 1) (-(M.df t * M.sweep M f α 0 1)) := by
  have q (s : ℝ) : M.tube.Agree (s,x) (M.tube.pull M f (M.df t))
      (M.tube.pull M (fun p => p.2) (M.df t)) := by
    refine ((h.smooth s).agree_pull_df ((h.center s).symm ▸ ht)).trans ?_
    refine Agree.trans ?_ (((Room ℝ).smoothAt_snd M).agree_pull_df ht).symm
    exact (he s).eventuallyEq_nhds.mono fun _ => M.tube.df_congr
  filter_upwards [h.pathAt.eventually, h.pathAt.eventually_good (h.along ha),
    eventually_tube (s := uIcc (0:ℝ) 1) isCompact_uIcc (fun s _ => q s)] with y hf ha hd
  rw [hf.mul_sweep ha hd, odd_df, Pi.neg_apply, neg_mul]
  rfl

theorem homotopy_relative {t : X → ℂ}
    (ht : M.SmoothAt (Room ℂ) t x)
    (he : ∀ s : ℝ, (fun p => t (f p)) =ᶠ[𝓝 (s,x)] (fun p => t p.2))
    (ha : M.Good α x) (hc : M.Agree x (M.df t * M.d α) 0) :
    M.Agree x (M.df t * α) (M.df t * (M.pull M g α + M.d (M.sweep M f α 0 1))) := by
  have q := (h.df_mul_sweep ht he ha.d).symm.trans (h.sweep_zero hc)
  filter_upwards [h.homotopy ha, q] with y e hz
  rw [Pi.neg_apply, Pi.mul_apply, Pi.zero_apply, neg_eq_zero] at hz
  rw [Pi.mul_apply, e, Pi.add_apply, mul_add, hz, add_zero, Pi.mul_apply]

end Unwind

theorem LocalIso.unwind {c : X → E} {p : E → X}
    (hc : M.LocalIso (Room E) c p x) (he : c x = 0) :
    M.Unwind x (fun _ => x) (fun z => p (z.1 • c z.2)) where
  smooth s := by
    refine (((Room ℝ).smoothAt_fst M).smul
      (((Room ℝ).smoothAt_snd M).trans hc.smooth)).trans_of_eq hc.smooth_inv ?_
    simp only [he, smul_zero]
  center s := by simpa [he] using hc.eq
  start := Eventually.of_forall fun y => by simpa [he] using hc.eq
  finish := hc.left.mono fun y hy => by simpa using hy

variable (M) in
theorem exists_unwind (x : X) : ∃ f, M.Unwind x (fun _ => x) f := by
  obtain ⟨_,_,hc,he⟩ := M.exists_chart x
  exact ⟨_,hc.unwind he⟩

/-- Smooth Poincaré lemma (all degrees). -/
theorem Good.poincare {α : M.Form} (ha : M.Good α x) (hc : M.Agree x (M.d α) 0) :
    ∃ β, M.Good β x ∧ M.Agree x α (M.scalar α x • 1 + M.d β) := by
  obtain ⟨_,h⟩ := M.exists_unwind x
  exact ⟨_, h.good_sweep ha, h.poincare ha hc⟩

theorem Good.exists_primitive {α : M.Form} (ha : M.Good α x) (hc : M.Agree x (M.d α) 0)
    (hz : M.scalar α x = 0) :
    ∃ β, M.Good β x ∧ M.Agree x α (M.d β) := by
  simpa only [hz, zero_smul, zero_add] using ha.poincare hc

/-- Global version under a contraction. -/
theorem poincare_of_contract (g : ℝ × X → X)
    (hg : ∀ y, M.PathAt M g 0 1 y) (h0 : ∀ y, g (0,y) = x) (h1 : ∀ y, g (1,y) = y)
    {α : M.Form} (ha : ∀ y, M.Good α y) (hc : M.d α = 0) :
    ∃ β, (∀ y, M.Good β y) ∧ α = M.scalar α x • 1 + M.d β := by
  refine ⟨_, fun y => (hg y).good_sweep (α := α) (fun _ _ => ha _), ?_⟩
  funext y
  rw [Pi.add_apply, (hg y).d_sweep (fun _ _ => ha _), hc, sweep_zero,
    funext h0, funext h1, pull_const, pull_id, Pi.zero_apply, sub_zero, add_sub_cancel]

end BSD.Plate.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
