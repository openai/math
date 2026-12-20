module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Fills
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Mixed

/-!
# Passage from mixed differences to first variation

For sufficiently enlarged axes, rich increments fill a thickening of
the positive cone. The mixed difference inequalities imply Lipschitz,
so all inequalities extend to all PSD increments. These conclusions
then restrict back to the base axes by splitting.

From the mixed differences we get additive PSD first variation
for lengths of matrix kernels. Finally, taking differences of these
gives first variation for all terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet OAI.NumberTheory.HeckeWeil.AR Analysis Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length]

/-- Kernel lengths have positive and mixed increments for the PSD cone. -/
structure KernelControl (W : World T C) (s t : Finset ℕ) : Prop where
  above : W.Above s t
  steps {c u} : Kernel W s c u →
    Steps (widths W.k t) (0 ≤ ·) (fun A => len (u t ∅ A))

structure Control (W : World T C) (s t : Finset ℕ) : Prop
    extends KernelControl W s t where
  mono {c u} : Term W s c u →
    ∀ ⦃A B⦄, W.Valid t A → W.Valid t B → A ≤ B →
      len (u t ∅ A) ≤ len (u t ∅ B)
  fraction {l : Lane C} {u} : Term W s l.single u →
    ∀ ⦃A B⦄, W.Valid t A → W.Valid t B → A ≤ B →
      len (u t ∅ A) * (l.X W t ∅ B).rk ≤ len (u t ∅ B) * (l.X W t ∅ A).rk


variable {W : World T C} {s t : Finset ℕ} {c : Carrier C} {u : Ev C.Cut}

theorem KernelControl.kernel_jet (h : KernelControl W s t) (hu : Kernel W s c u) :
    Jet (widths W.k t) (0 ≤ ·) (fun A => len (u t ∅ A)) :=
  let scale : Scalable (fun A : HMat ℕ => 0 ≤ A) := fun _ hp _ hx => smul_nonneg hx.le hp
  (h.steps hu).jet scale (fun _ _ => add_nonneg)
    ((h.steps hu).lip scale (diag_mem ..) fun _ hm _ hx => dominates hm hx)

variable [C.Linear KB] [hW : W.Good]
include hW

theorem KernelControl.jet (h : KernelControl W s t) (hu : Term W s c u) :
    Jet (widths W.k t) (0 ≤ ·) (fun A => len (u t ∅ A)) := by
  obtain ⟨_, _, _, a, b, e⟩ := hu.len_eq_sub
  exact Jet.of_sub (fun _ _ => add_nonneg) (h.kernel_jet a) (h.kernel_jet b)
    fun _ ha => e (.empty h.above ha)

section fills

variable [C.Compatible KB] [T.BasicLaws] [C.Biexact]

theorem Kernel.rich_steps (hu : Kernel W s c u) (ht : W.Above s t) :
    Steps (widths W.k t) (Rich W.k s t) (fun A => len (u t ∅ A)) where
  mono ha _ hp := hu.term.gen_le (.empty ht ha) hp.base
  mixed ha _ _ := hu.rich_mixed (.empty ht ha)


theorem KernelControl.of_fills (ht : W.Above s t) (f : Fills W.k s t) :
    KernelControl W s t where
  above := ht
  steps hu :=
    (hu.rich_steps ht).broaden
      ((hu.rich_steps ht).lip (fun _ h _ hx => h.smul hx.le) (diag_mem ..)
        (fun _ h _ hx => f.dominates h hx))
      (diag_mem ..) (fun _ h => f h)

end fills

open HMat

private theorem thick (h : KernelControl W s t) (hu : Term W s c u)
    {A P} (ha : W.Valid t A) (hp : W.Valid t P) :
    Tendsto (fun x : ℝ => len (u t ∅ (A + (P + x • diagId t))))
      (𝓝[>] 0) (𝓝 (len (u t ∅ (A+P)))) := by
  apply ((h.jet hu).lip.continuousOn _ (ha.add hp)).tendsto.comp
    (f := fun x : ℝ => A + (P + x • diagId t))
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have g : Continuous (fun x : ℝ => A + (P + x • diagId t)) := by fun_prop
    simpa using (g.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact Eventually.of_forall fun x => ha.add (hp.add (Kinds.Valid.diagId.real_smul x))


variable [RegionTheory] [C.Rectangle] [C.ProductLength]

theorem Control.of_fills [C.Compatible KB] [T.BasicLaws] [C.Biexact]
    (ht : W.Above s t) (f : Fills W.k s t) : Control W s t := by
  have h := KernelControl.of_fills ht f
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  refine ⟨h, ?_, ?_⟩
  · intro _ _ hu A B ha hb le
    rw [← add_sub_cancel A B]
    exact ge_of_tendsto (thick h hu ha (hb.sub ha))
      (pos.mono fun _ hx => hu.gen_le (.empty ht ha)
        (f (hb.sub ha) (sub_nonneg.mpr le) _ hx).base)
  · intro _ _ hu A B ha hb le
    rw [← add_sub_cancel A B]
    have r := thick h (Term.full hu.valid) ha (hb.sub ha)
    exact le_of_tendsto_of_tendsto (r.const_mul _) ((thick h hu ha (hb.sub ha)).mul_const _)
      (pos.mono fun _ hx => hu.gen_fraction (.empty ht ha)
        (f (hb.sub ha) (sub_nonneg.mpr le) _ hx).base)


variable [C.Ranked] {r : Finset ℕ}

theorem Term.len_pad (hu : Term W s c u)
    {F A} (h : W.Test s t F A) (hr : W.Has r) (hd : Disjoint t r) :
    len (u (t ∪ r) F (diagId r + A)) = len (u t F A) := by
  simpa only [Finset.union_empty, Face.cost_empty, capacity_zero_cost,
    relDelta_self (diagId_nonneg r), mul_one, add_comm (diagId r)]
    using hu.len_split h (.empty hr Kinds.Valid.diagId) hd

theorem Lane.Valid.rk_pad {l : Lane C} (hl : l.Valid W s)
    {F A} (h : W.Test s t F A) (hr : W.Has r) (hd : Disjoint t r) :
    (l.X W (t ∪ r) F (diagId r + A)).rk = (l.X W t F A).rk :=
  hl.term.len_pad h hr hd


theorem Control.restrict (h : Control W s (t ∪ r))
    (ht : W.Above s t) (hd : Disjoint t r) : Control W s t := by
  have hr := h.above.has.subset Finset.subset_union_right
  have lift {A} (ha : W.Valid t A) : W.Valid (t ∪ r) A :=
    ha.mono Finset.subset_union_left
  have pad {A} (ha : W.Valid t A) : W.Valid (t ∪ r) (diagId r + A) :=
    (Kinds.Valid.diagId.mono Finset.subset_union_right).add (lift ha)
  have mono {c u} (hu : Term W s c u) {A B} (ha : W.Valid t A)
      (hb : W.Valid t B) (le : A ≤ B) : len (u t ∅ A) ≤ len (u t ∅ B) := by
    rw [← hu.len_pad (.empty ht ha) hr hd, ← hu.len_pad (.empty ht hb) hr hd]
    exact h.mono hu (pad ha) (pad hb) (by gcongr)
  refine ⟨⟨ht, ?_⟩, fun hu _ _ => mono hu, ?_⟩
  · intro _ _ hu
    let D := widths W.k t
    refine ⟨fun ha hp nn =>
      mono hu.term ha (D.add_mem ha hp) (le_add_of_nonneg_right nn), ?_⟩
    intro A P Q ha hp hq np nq
    have m := (h.steps hu).mixed (pad ha) (lift hp) (lift hq) np nq
    rw [add_assoc, add_assoc (diagId r) A Q, add_assoc (diagId r),
      hu.term.len_pad (.empty ht (D.add_mem ha hp)) hr hd,
      hu.term.len_pad (.empty ht (D.add_mem ha hq)) hr hd,
      hu.term.len_pad (.empty ht ha) hr hd,
      hu.term.len_pad (.empty ht (D.add_mem (D.add_mem ha hp) hq)) hr hd] at m
    exact m
  · intro _ _ hu A B ha hb le
    have hl := Carrier.valid_single.mp hu.valid
    rw [← hu.len_pad (.empty ht ha) hr hd, ← hu.len_pad (.empty ht hb) hr hd,
        ← hl.rk_pad (.empty ht ha) hr hd, ← hl.rk_pad (.empty ht hb) hr hd]
    exact h.fraction hu (pad ha) (pad hb) (by gcongr)

end OAI.NumberTheory.BSD.RADCOM.C05.Post
