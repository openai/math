module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Rendering derivatives

In finite vector shapes we can render derivatives of modeled analytic
functions, given just a small scale. We don't need any price bounds in
advance on the values, the base points or the directions; nor do we need
any regularity of the raw models. The scale **does** need to have known
smallness relative to the width on which we have analyticity.

This is a wrapper on the realization and transfer theorems. We take care
of normed space instances here, so users can work with just real vector
space operations. Because this method only requires modeling and
analyticity on a disc around one point, the very same renderer over a
varying family works for joint lifting, and it can even work for different
zooms on the same model when the hypotheses hold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra Set

variable {R S : Type} [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]

section Norms
variable (R) [FiniteDimensional ℝ R]

private abbrev rawN : NormedAddCommGroup R :=
  let e := (Module.finBasis ℝ R).equivFun
  .induced R _ e e.injective

private abbrev rawNS : letI := rawN R; NormedSpace ℝ R :=
  NormedSpace.induced ℝ R _ (Module.finBasis ℝ R).equivFun

end Norms

open Classical in
/-- Renderer of iterated derivatives for finite vector shapes. Intended use:
scale `s` of positive exact price at least the disc width. -/
def Render.iterZ (s : ℝ) (n : ℕ) (g : R → S) (x : R) (v : Fin n → R) : S :=
  if _ : FiniteDimensional ℝ R then
    if _ : FiniteDimensional ℝ S then
      letI := rawN R
      letI := rawN S
      letI := rawNS R
      letI := rawNS S
      iteratedFDeriv ℝ n (realizeRaw (s*s) g) x v
    else 0
  else 0

/-- Renderer of a directional derivative; first-order case of `Render.iterZ`. -/
def Render.difZ (s : ℝ) (g : R → S) (x v : R) : S :=
  Render.iterZ s 1 g x (fun _ => v)

variable [TransferTheory] [FilterTheory] [Zoom]
variable {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]
    {r d : ℝ} {n : ℕ}

section

variable {f : A → B} {g : Hy (R → S)} {a : A} {x : Hy R} {σ : K} {s : Hy ℝ}

/-- The iteration renderer reads correctly, given just modeling and
analyticity on one disc, and a suitable scale. The directions are
arbitrary. -/
theorem ModelsOn.render_iterZ {v : Fin n → A} {w : Hy (Fin n → R)}
    (h : ModelsOn f g (disc r a)) (hf : Hol f (disc r a))
    (hs : Reads σ s) (he : ExactPrice d σ) (hd : 0 < d) (hr : r ≤ d)
    (hx : Reads a x) (hw : Reads v w) :
    Reads (iterZ n f a v) (Render.iterZ s n g x w) := by
  have hR : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := A)
  have hS : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  let := rawN R
  let := rawN S
  let := rawNS R
  let := rawNS S
  have ht : max r 0 < d+d := lt_of_le_of_lt (max_le hr hd.le) (lt_add_of_pos_right d hd)
  obtain ⟨hm, htame⟩ := h.realized hf ht
    ((hs.mul hs).ev_pos (mul_self_pos.mpr he.ne_zero))
    ((hs.mul hs).exactPrice_iff.mp (he.mul he))
  simp only [Render.iterZ, dite_eq_left hR, dite_eq_left hS]
  exact hm.reads_iterZ htame (.disc ..) hx hw

theorem ModelsOn.render_difZ {v : A} {w : Hy R}
    (h : ModelsOn f g (disc r a)) (hf : Hol f (disc r a))
    (hs : Reads σ s) (he : ExactPrice d σ) (hd : 0 < d) (hr : r ≤ d)
    (hx : Reads a x) (hw : Reads v w) :
    Reads (difZ f a v) (Render.difZ s g x w) := by
  have hv : Reads (fun _ : Fin 1 => v) (fun _ => w) := fun _ => hw
  simpa only [Render.difZ, iterZ_succ, iterZ_zero] using h.render_iterZ hf hs he hd hr hx hv

end

namespace LiftsOn

/-! ## Joint liftability -/

section

variable {P Q : Type} [Reps P Q]
    {f : P → A → B} {a : P → A} {U : Set P}

/-- Joint liftability of derivatives evaluated in a family. -/
theorem iterZ_family {v : P → Fin n → A}
    (h : LiftsOn (fun z : P × A => f z.1 z.2)
      {z | z.1 ∈ U ∧ z.2 ∈ disc r (a z.1)})
    (hf : ∀ i ∈ U, Hol (f i) (disc r (a i))) (ha : LiftsOn a U) (hv : LiftsOn v U) :
    LiftsOn (fun i => iterZ n (f i) (a i) (v i)) U := by
  obtain ⟨d, hd⟩ := exists_gt (Max.max 0 r)
  obtain ⟨g, hg⟩ := h
  obtain ⟨x, hx⟩ := ha
  obtain ⟨w, hw⟩ := hv
  refine ⟨fun j => Render.iterZ (stepR d) n (fun y => g (j,y)) (x j) (w j), ?_⟩
  intro i hi j hj
  have hm : ModelsOn (f i) (fun y => g (j,y)) (disc r (a i)) :=
    fun _ hy _ hz => hg ⟨hi, hy⟩ (hj.pair hz)
  obtain ⟨hd, hr⟩ := max_lt_iff.mp hd
  exact hm.render_iterZ (hf i hi) (.mon d) (.mon d) hd hr.le (hx hi hj) (hw hi hj)

theorem difZ_family {v : P → A}
    (h : LiftsOn (fun z : P × A => f z.1 z.2)
      {z | z.1 ∈ U ∧ z.2 ∈ disc r (a z.1)})
    (hf : ∀ i ∈ U, Hol (f i) (disc r (a i))) (ha : LiftsOn a U) (hv : LiftsOn v U) :
    LiftsOn (fun i => difZ (f i) (a i) (v i)) U := by
  have hv' : LiftsOn (fun i (_ : Fin 1) => v i) U := .pi fun _ => hv
  simpa only [iterZ_succ, iterZ_zero] using h.iterZ_family hf ha hv'

end

variable {f : A → B} {U : Set A}

theorem iterZ_local (h : LiftsOn f U)
    (hu : ∀ a ∈ U, disc r a ⊆ U ∧ Hol f (disc r a)) (n : ℕ) :
    LiftsOn (fun z => iterZ n f z.1 z.2) (U ×ˢ univ) :=
  iterZ_family (r := r)
    (h.comp LiftsOn.id.snd (fun _ hz => (hu _ hz.1.1).1 hz.2))
    (fun _ hz => (hu _ hz.1).2) LiftsOn.id.fst LiftsOn.id.snd

theorem difZ_local (h : LiftsOn f U)
    (hu : ∀ a ∈ U, disc r a ⊆ U ∧ Hol f (disc r a)) :
    LiftsOn (fun z => difZ f z.1 z.2) (U ×ˢ univ) :=
  difZ_family (r := r)
    (h.comp LiftsOn.id.snd (fun _ hz => (hu _ hz.1.1).1 hz.2))
    (fun _ hz => (hu _ hz.1).2) LiftsOn.id.fst LiftsOn.id.snd

theorem iterZ_wide (h : LiftsOn f U) (hf : Hol f U) (hw : WideZ U) (n : ℕ) :
    LiftsOn (fun z => iterZ n f z.1 z.2) (U ×ˢ univ) :=
  let ⟨_, hu⟩ := hw
  h.iterZ_local (fun a ha => ⟨hu a ha, hf.mono (hu a ha)⟩) n

theorem difZ_wide (h : LiftsOn f U) (hf : Hol f U) (hw : WideZ U) :
    LiftsOn (fun z => difZ f z.1 z.2) (U ×ˢ univ) :=
  let ⟨_, hu⟩ := hw
  h.difZ_local (fun a ha => ⟨hu a ha, hf.mono (hu a ha)⟩)

theorem iterZ_const_dir (h : LiftsOn f U) (hf : Hol f U) (hw : WideZ U) (v : Fin n → A) :
    LiftsOn (fun a => iterZ n f a v) U :=
  (h.iterZ_wide hf hw n).comp (f := fun x => (x,v))
    (.pair .id (.const _)) fun _ ha => ⟨ha, trivial⟩

theorem difZ_const_dir (h : LiftsOn f U) (hf : Hol f U) (hw : WideZ U) (v : A) :
    LiftsOn (fun a => difZ f a v) U :=
  (h.difZ_wide hf hw).comp (f := fun x => (x,v))
    (.pair .id (.const _)) fun _ ha => ⟨ha, trivial⟩

end LiftsOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
