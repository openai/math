module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketTest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Finite-order chain smoothness

Convenience lemmas for compact integration in Ch. Only finite-order smoothness
is required, at *feasible* time pairs. This is enough also at boundaries,
since indexed by closed feasibility sets.

In particular, `Sym.Well` gives joint regularity when endpoint times vary;
`Sym.Slices` gives compact data processing and disintegration (slice formula
for packet tests).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology MeasureTheory
open SpK
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Joint arguments in integrands. -/
abbrev Stage := Args × V 3

def onStage {Z : Type} (f : ℝ → ℝ → V 3 → V 3 → V 3 → Z) (p : Stage) : Z :=
  f p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2

namespace Sym

/-- Uniform frequency support. -/
def spectrum (F : Sym) : Set (V 3) :=
  closure {k | ∃ imp s t x, F.a imp s t x k ≠ 0}

/-- Bounds independent of the step and the mask. -/
structure Envelope (F : Sym) (n : ℕ) : Prop where
  aperture {x : V 3} : x ∉ disk → F.χ x = 0
  χ : ContDiff ℝ n F.χ
  compact : IsCompact F.spectrum

/-- Regularity at one time pair. -/
structure Regular (F : Sym) (n : ℕ) (m : Band) (s t : ℝ) : Prop extends Envelope F n where
  wave (imp : Bool) (x y k : V 3) : ‖x‖ ≤ 1 →
    ContDiffAt ℝ n (onStage (F.wave m imp)) ((s,t,x,y),k)

section

variable (F : Sym) (m : Band) (imp : Bool) (s t : ℝ) (x y : V 3) {k : V 3}

theorem amp_zero (hk : k ∉ F.spectrum) : F.a imp s t x k = 0 :=
  by_contra fun h => hk (subset_closure ⟨_, _, _, _, h⟩)

theorem wave_zero (hk : k ∉ F.spectrum) : F.wave m imp s t x y k = 0 := by
  simp only [wave, F.amp_zero imp s t x hk, smul_zero]

theorem pic_zero (hk : k ∉ F.spectrum) : F.pic m imp s t x y k = 0 := by
  rw [pic_wave, F.wave_zero m imp s t x y hk, smul_zero]

end

namespace Envelope

variable {F : Sym} {n : ℕ} (h : F.Envelope n) {x y : V 3}
include h

theorem kernel_left (m : Band) (imp : Bool) (s t : ℝ) (hx : x ∉ disk) :
    F.kernel m imp s t x y = 0 :=
  F.kernel_zero_left _ _ _ _ _ _ (h.aperture hx)

theorem kernel_right (m : Band) (imp : Bool) (s t : ℝ) (hy : y ∉ disk) :
    F.kernel m imp s t x y = 0 :=
  F.kernel_zero_right _ _ _ _ _ _ (h.aperture hy)

theorem chain_left (M : Masks) (imp : Bool) (G : Grid) (hx : x ∉ disk) :
    F.chain M imp G x y = 0 :=
  F.chain_zero_left _ _ _ _ _ (h.aperture hx)

theorem chain_right (M : Masks) (imp : Bool) (G : Grid) (hy : y ∉ disk) :
    F.chain M imp G x y = 0 :=
  F.chain_zero_right _ _ _ _ _ (h.aperture hy)

theorem bounds_pic {m : Band} {imp : Bool} {s t : ℝ} {k : V 3}
    (hp : F.pic m imp s t x y k ≠ 0) :
    x ∈ disk ∧ y ∈ disk ∧ k ∈ F.spectrum :=
  let ⟨_,_,hx,hy⟩ := F.of_paint _ _ _ _ _ _ _ (F.paint_nonzero_of_pic _ _ _ _ _ _ _ hp)
  ⟨by_contra (mt h.aperture hx), by_contra (mt h.aperture hy),
    by_contra (mt (F.pic_zero _ _ _ _ _ _) hp)⟩

end Envelope

namespace Regular

variable {F : Sym} {n : ℕ} {m : Band} {s t : ℝ}
  (h : F.Regular n m s t) (imp : Bool)
include h

theorem pic (x y k : V 3) :
    ContDiffAt ℝ n (onStage (F.pic m imp)) ((s,t,x,y),k) := by
  by_cases hx : x ∈ disk
  · unfold onStage
    simp only [pic_wave]
    exact ((((h.χ.contDiffAt.comp _ contDiffAt_fst.snd.snd.fst).mul
      (h.χ.contDiffAt.comp _ contDiffAt_fst.snd.snd.snd)).div_const _).smul
      (h.wave imp x y k ((mem_disk.mp hx).trans (by norm_num))))
  · refine contDiffAt_const (c := (0 : Mtx)) |>.congr_of_eventuallyEq ?_
    have he : ∀ᶠ z : Stage in 𝓝 ((s,t,x,y),k), z.1.2.2.1 ∉ disk :=
      (continuous_fst.snd.snd.fst.continuousAt (x := ((s,t,x,y),k)))
        (compact_disk.isClosed.isOpen_compl.mem_nhds hx)
    exact he.mono fun _ hne => by_contra fun hp => hne (h.toEnvelope.bounds_pic hp).1

theorem integrable_wave (x y : V 3) (hx : ‖x‖ ≤ 1) :
    Integrable (F.wave m imp s t x y) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr
    fun k => (h.wave imp x y k hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    (compact_zero h.compact fun _ hk => F.wave_zero _ _ _ _ _ _ hk)

theorem kernel_eq (x y : V 3) :
    F.kernel m imp s t x y =
      (F.χ x * F.χ y / (2 * π)^3) • ∫ k, F.wave m imp s t x y k := by
  rw [Sym.kernel]
  by_cases hx : x ∈ disk
  · rw [intV_eq (h.integrable_wave imp x y ((mem_disk.mp hx).trans (by norm_num)))]
  · simp only [h.aperture hx, zero_mul, zero_div, zero_smul]

theorem integrable_pic (x y : V 3) :
    Integrable (F.pic m imp s t x y) :=
  Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr
    fun k => (h.pic imp x y k).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    (compact_zero h.compact fun _ hk => F.pic_zero _ _ _ _ _ _ hk)

theorem kernel_eq_pic (x y : V 3) :
    F.kernel m imp s t x y = ∫ k, F.pic m imp s t x y k := by
  rw [kernel_pic, intV_eq (h.integrable_pic imp x y)]

theorem kernel (x y : V 3) :
    ContDiffAt ℝ n (fun z : Args => F.kernel m imp z.1 z.2.1 z.2.2.1 z.2.2.2)
      (s,t,x,y) := by
  simp only [kernel_pic]
  exact contDiffAt_intV h.compact
    (.of_forall fun _ _ hk => F.pic_zero _ _ _ _ _ _ hk) (fun k _ => h.pic imp x y k)

theorem nice : (F.kernel m imp s t).Nice where
  continuous := continuous_iff_continuousAt.mpr fun p =>
    (h.kernel imp p.1 p.2).continuousAt.comp (f := fun p => (s,t,p)) (x := p)
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
  left hx := h.toEnvelope.kernel_left _ _ _ _ hx
  right hy := h.toEnvelope.kernel_right _ _ _ _ hy

end Regular

end Sym

section

variable {E A B D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem cdAt_bilin {f : E → A} {g : E → B} {x : E} {n : WithTop ℕ∞}
    (L : A →ₗ[ℝ] B →ₗ[ℝ] D) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => L (f y) (g y)) x :=
  (isBoundedBilinearMap_of_linear L).contDiff.contDiffAt.comp x (hf.prodMk hg)

end

section

open EAlg
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Ten ℂ} {A : E → Mtx} {x : E} {n : WithTop ℕ∞}

theorem cdAt_dot (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => star (f y) ⬝ᵥ g y) x :=
  cdAt_bilin (dotProductBilin ℝ ℝ) ((starL' ℝ).contDiff.contDiffAt.comp _ hf) hg

theorem cdAt_mulVec (ha : ContDiffAt ℝ n A x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => A y *ᵥ f y) x :=
  cdAt_bilin (Matrix.mulVecBilin ℝ ℝ) ha hf

end

namespace SpK

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothAt (n : ℕ) (K : E → SpK) (e : E) : Prop :=
  ∀ x y, ContDiffAt ℝ n (fun z : E × V 3 × V 3 => K z.1 z.2.1 z.2.2) (e,x,y)

variable {n : ℕ} {A B : E → SpK} {e : E}

theorem SmoothAt.pre {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {z : D} {p : D → E} {x y : D → V 3} (h : SmoothAt n A (p z))
    (hp : ContDiffAt ℝ n p z) (hx : ContDiffAt ℝ n x z) (hy : ContDiffAt ℝ n y z) :
    ContDiffAt ℝ n (fun u => A (p u) (x u) (y u)) z :=
  (h _ _).comp (f := fun u => (p u,x u,y u)) z (hp.prodMk (hx.prodMk hy))

theorem SmoothAt.comp (hA : SmoothAt n A e) (hB : SmoothAt n B e)
    (hz : ∀ p x y, y ∉ disk → A p x y = 0) :
    SmoothAt n (fun p => (A p).comp (B p)) e := by
  intro x y
  simp only [comp_apply]
  refine contDiffAt_intV compact_disk (.of_forall fun p z h => by rw [hz _ _ _ h, zero_mul])
    (fun z _ => cdAt_bilin (LinearMap.mul ℝ Mtx)
      (SmoothAt.pre (A := A) ?_ contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_snd)
      (SmoothAt.pre (A := B) ?_ contDiffAt_fst.fst contDiffAt_snd contDiffAt_fst.snd.snd))
  · exact hA
  · exact hB

theorem SmoothAt.stack {K : E → ℕ → SpK} {a b : ℕ}
    (h : ∀ i ∈ Finset.Ico a b, SmoothAt n (fun p => K p i) e)
    (hz : ∀ i ∈ Finset.Ico a b, ∀ p x y, y ∉ disk → K p i x y = 0) :
    SmoothAt n (fun p => stack (K p) a b) e := by
  induction b with
  | zero =>
    simp only [SpK.stack]
    exact fun _ _ => contDiffAt_const
  | succ b ih =>
    rcases lt_trichotomy a b with hlt|rfl|hgt
    · have hs := Finset.Ico_subset_Ico (a₁ := a) le_rfl (Nat.le_succ b)
      have hb := Finset.mem_Ico.mpr ⟨hlt.le, Nat.lt_succ_self b⟩
      simp only [stack_succ _ hlt]
      exact (h b hb).comp (ih (fun i hi => h i (hs hi)) (fun i hi => hz i (hs hi))) (hz b hb)
    · simp only [stack_one]
      exact h _ (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
    · simp only [stack_zero _ hgt]
      exact fun _ _ => contDiffAt_const

end SpK

namespace Sym

/-- Finite-order chain regularity for all feasible endpoints. -/
structure Well (F : Sym) (n : ℕ) (C : Studio) (M : Masks) (G : Grid) : Prop
    extends Envelope F n where
  regular : ∀ i ∈ G.steps, ∀ ⦃s t : ℝ⦄, C.Slot s t → F.Regular n (M i) s t

namespace Well

variable {F : Sym} {n : ℕ} {C : Studio} {M : Masks} {G : Grid}
  (h : F.Well n C M G) {s t : ℝ}
include h

theorem ends (s t : ℝ) : F.Well n C M (G.ends s t) :=
  ⟨h.toEnvelope, h.regular⟩

theorem sub {i j : ℕ} (hp : G.Piece i j) : F.Well n C M (G.sub i j) :=
  ⟨h.toEnvelope, fun k hk => h.regular k (G.sub_steps_mono _ _ hp.1 hp.2.2 hk)⟩

theorem nice (imp : Bool) (hw : G.Fits C) : F.Nice M imp G :=
  fun i hi => (h.regular i hi (hw.2 i hi)).nice _

theorem chain (imp : Bool) (hw : (G.ends s t).Fits C) :
    SmoothAt n (fun z : ℝ × ℝ => F.chain M imp (G.ends z.1 z.2)) (s,t) := by
  simp only [Sym.chain, Grid.ends_lo, Grid.ends_hi]
  refine SmoothAt.stack (K := fun z : ℝ × ℝ => F.step M imp (G.ends z.1 z.2)) (a := G.lo)
    (b := G.hi) (fun i hi x y => ?_)
    (by simp only [step]; exact fun _ _ _ _ _ hy => h.toEnvelope.kernel_right _ _ _ _ hy)
  simp only [step, Grid.ends_pulse]
  let T (i : ℕ) (z : (ℝ × ℝ) × V 3 × V 3) := (G.ends z.1.1 z.1.2).time i
  have hT (i : ℕ) : ContDiffAt ℝ n (T i) ((s,t),x,y) := by
    unfold T
    simp only [Grid.ends_time]
    split_ifs
    · exact contDiffAt_fst.fst
    · exact contDiffAt_fst.snd
    · exact contDiffAt_const
  exact ((h.regular i hi (hw.2 i hi)).kernel (G.pulse imp i) x y).comp
    (f := fun z => (T i z,T (i+1) z,z.2)) ((s,t),x,y)
    ((hT _).prodMk ((hT _).prodMk contDiffAt_snd))

theorem bridge {p q : V 4} (hw : (G.ends (q 0) (p 0)).Fits C) :
    ContDiffAt ℝ n (Function.uncurry (F.bridge M G)) (p,q) := by
  have hc : ContDiff ℝ n (sp (n := 3)) :=
    contDiff_pi.mpr fun i => contDiff_apply ..
  have ht : ContDiff ℝ n (fun z : V 4 => z 0) := contDiff_apply ..
  exact (h.chain true hw).pre (p := fun z => (z.2 0,z.1 0)) (z := (p,q))
    ((ht.comp contDiff_snd).prodMk (ht.comp contDiff_fst)).contDiffAt
    (hc.comp contDiff_fst).contDiffAt (hc.comp contDiff_snd).contDiffAt

end Well
end Sym

/-! ### Disintegration -/

section
variable {d : ℕ}

theorem volume_preserving_tx :
    MeasurePreserving (txCLE d) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)
  have he : (txCLE d : _ → _) = e.symm := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl (funext fun i => by
      change tx z.1 z.2 ((0 : Fin (d+1)).succAbove i) = _
      rw [Fin.zero_succAbove, tx_succ])
  rw [he]
  exact MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V (d+1) → E}

omit [NormedSpace ℝ E] in
theorem integrable_tx (hf : Integrable f) :
    Integrable (fun z : ℝ × V d => f (tx z.1 z.2)) (volume.prod volume) :=
  (volume_preserving_tx.integrable_comp hf.aestronglyMeasurable).mpr hf

theorem integral_tx (hf : Integrable f) :
    ∫ z, f z = ∫ t, ∫ x, f (tx t x) :=
  (volume_preserving_tx.integral_comp
    (txCLE d).toHomeomorph.measurableEmbedding f).symm.trans
    (integral_prod _ (integrable_tx hf))

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem intV_tx (hf : Integrable f) :
    intV f = ∫ t, intV (fun x => f (tx t x)) := by
  rw [intV_eq hf, integral_tx hf]
  exact integral_congr_ae ((integrable_tx hf).prod_right_ae.mono fun _ h => (intV_eq h).symm)

end

open EAlg

theorem dot_intV {α : Type} [MeasureSpace α] (v : Ten ℂ) (f : α → Ten ℂ) :
    v ⬝ᵥ intV f = intV (fun x => v ⬝ᵥ f x) :=
  map_intV (dotProductBilin ℂ ℂ v) f

theorem pair_intV (X Y : CFld) :
    pair X Y = intV (fun z => star (X z) ⬝ᵥ Y z) := by
  rw [pair_def]
  exact (dual_intV LinearMap.id _).symm

def sliceAt (X : CFld) (t : ℝ) : VecFld :=
  fun x => X (tx t x)

/-- Closed time footprint for compact fields. -/
def times (X : CFld) : Set ℝ :=
  (fun z => z 0) '' tsupport X

/-- Test at a spatial slice. -/
def testSlice (X : CFld) (t : ℝ) : VecFld →ₗ[ℂ] ℂ where
  toFun f := intV (fun x => star (sliceAt X t x) ⬝ᵥ f x)
  map_add' _ _ := by simp only [Pi.add_apply, dotProduct_add, intV_add]
  map_smul' _ _ := by simp only [Pi.smul_apply, dotProduct_smul, intV_smul, RingHom.id_apply]

theorem testSlice_apply (X : CFld) (t : ℝ) (f : VecFld) :
    testSlice X t f = intV (fun x => star (sliceAt X t x) ⬝ᵥ f x) := rfl

theorem testSlice_zero {X : CFld} {t : ℝ} (h : sliceAt X t = 0) (f : VecFld) :
    testSlice X t f = 0 := by
  simp only [testSlice_apply, h, Pi.zero_apply, star_zero, zero_dotProduct, intV_zero]

theorem pair_testSlice {X Y : CFld} (h : Integrable (fun z => star (X z) ⬝ᵥ Y z)) :
    pair X Y = ∫ t, testSlice X t (sliceAt Y t) :=
  (pair_intV X Y).trans (intV_tx h)

section

variable {X : CFld}

theorem sliceActive {z : V 4} (h : X z ≠ 0) : sliceAt X (z 0) ≠ 0 := by
  intro he
  apply h
  simpa only [sliceAt, tx_sp, Pi.zero_apply] using congrFun he (sp z)

theorem slice_time {t : ℝ} (h : sliceAt X t ≠ 0) : t ∈ times X := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact ⟨tx t x, subset_tsupport X hx, rfl⟩

theorem times_compact (h : HasCompactSupport X) : IsCompact (times X) :=
  h.image (continuous_apply 0)

theorem times_subset {S : Set ℝ} (hc : IsClosed S) (h : ∀ t, sliceAt X t ≠ 0 → t ∈ S) :
    times X ⊆ S := by
  rintro _ ⟨z,hz,rfl⟩
  have hc' : IsClosed {z : V 4 | z 0 ∈ S} :=
    hc.preimage (show Continuous (fun z : V 4 => z 0) from continuous_apply 0)
  exact (closure_minimal (s := Function.support X) (t := {z : V 4 | z 0 ∈ S})
    (fun z hz => h _ (sliceActive hz)) hc') hz

end

/-- Compact field, smooth to order `n`. -/
structure Foot (n : ℕ) (X : CFld) : Prop where
  smooth : ContDiff ℝ n X
  compact : HasCompactSupport X

namespace Foot

variable {n : ℕ} {X : CFld} (h : Foot n X)
include h

theorem slice (t : ℝ) : Continuous (sliceAt X t) :=
  h.smooth.continuous.comp (((txCLE 3).continuous).comp
    (continuous_const.prodMk continuous_id))

theorem compact_sp : IsCompact (sp '' tsupport X) :=
  h.compact.image (continuous_pi fun _ => continuous_apply _)

omit h in
theorem slice_zero {x : V 3} (hx : x ∉ sp '' tsupport X) (t : ℝ) :
    sliceAt X t x = 0 :=
  by_contra fun hn => hx ⟨tx t x, subset_tsupport X hn, sp_tx ..⟩

theorem testSlice_integrable (t : ℝ) {f : VecFld} (hf : Continuous f) :
    Integrable (fun x => star (sliceAt X t x) ⬝ᵥ f x) :=
  ((h.slice t).star.dotProduct hf).integrable_of_hasCompactSupport
    (compact_zero h.compact_sp fun x hx => by rw [slice_zero hx, star_zero, zero_dotProduct])

theorem testSlice_eq (t : ℝ) {f : VecFld} (hf : Continuous f) :
    testSlice X t f = ∫ x, star (sliceAt X t x) ⬝ᵥ f x :=
  intV_eq (h.testSlice_integrable t hf)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
  {t : E → ℝ} (ht : ContDiffAt ℝ n t e)
include ht

theorem slice_cd {x : E → V 3} (hx : ContDiffAt ℝ n x e) :
    ContDiffAt ℝ n (fun z => sliceAt X (t z) (x z)) e :=
  (h.smooth.comp (txCLE 3).contDiff).contDiffAt.comp e (ht.prodMk hx)

theorem testSlice_cd {f : E → VecFld}
    (hf : ∀ x, ContDiffAt ℝ n (Function.uncurry f) (e,x)) :
    ContDiffAt ℝ n (fun z => testSlice X (t z) (f z)) e := by
  simp only [testSlice_apply]
  refine contDiffAt_intV h.compact_sp (.of_forall fun _ _ hx => by
    rw [slice_zero hx, star_zero, zero_dotProduct]) ?_
  intro x _
  have hs := h.slice_cd (ht.comp (e,x) contDiffAt_fst) contDiffAt_snd
  exact cdAt_dot hs (hf x)

theorem send_cd {K : E → SpK} (hk : SmoothAt n K e) (x : V 3) :
    ContDiffAt ℝ n (fun z : E × V 3 => (K z.1).send (sliceAt X (t z.1)) z.2) (e,x) := by
  simp only [send_apply]
  refine contDiffAt_intV h.compact_sp (.of_forall fun _ _ hy => by
    rw [slice_zero hy, Matrix.mulVec_zero]) ?_
  intro y _
  exact cdAt_mulVec
    (SmoothAt.pre (A := K) (z := ((e,x),y)) (p := fun z => z.1.1) hk
      contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd)
    (h.slice_cd (ht.comp ((e,x),y) contDiffAt_fst.fst) contDiffAt_snd)

end Foot

namespace SpK

/-- Slice-to-slice pairing. -/
def hit (K : SpK) (X Y : CFld) (s t : ℝ) : ℂ :=
  testSlice X t (K.send (sliceAt Y s))

variable {X Y : CFld} {n : ℕ}

theorem hit_support {K : SpK} {s t : ℝ} (h : K.hit X Y s t ≠ 0) :
    sliceAt Y s ≠ 0 ∧ sliceAt X t ≠ 0 :=
  ⟨fun he => h (by rw [hit, he, map_zero, map_zero]),
    fun he => h (testSlice_zero he _)⟩

theorem SmoothAt.hit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
    {K : E → SpK} (hk : SmoothAt n K e) (hx : Foot n X) (hy : Foot n Y)
    {s t : E → ℝ} (hs : ContDiffAt ℝ n s e) (ht : ContDiffAt ℝ n t e) :
    ContDiffAt ℝ n (fun z => (K z).hit X Y (s z) (t z)) e :=
  hx.testSlice_cd ht (hy.send_cd hs hk)

end SpK

namespace Grid

/-- All active slice pairs are feasible. -/
def Hosts (G : Grid) (C : Studio) (X Y : CFld) : Prop :=
  ∀ s t, sliceAt Y s ≠ 0 → sliceAt X t ≠ 0 → (G.ends s t).Fits C

theorem Hosts.closure {G : Grid} {C : Studio} {X Y : CFld}
    (h : G.Hosts C X Y) {s t : ℝ} (hs : s ∈ times Y) (ht : t ∈ times X) :
    (G.ends s t).Fits C := by
  have hc := G.closed_fits C
  exact times_subset (hc.preimage (continuous_id.prodMk (continuous_const (y := t)))) (fun s hs =>
    times_subset (hc.preimage ((continuous_const (y := s)).prodMk continuous_id))
      (fun t ht => h s t hs ht) ht) hs

/-- One output time is feasible for every active input slice. -/
def Feeds (G : Grid) (C : Studio) (Y : CFld) (t : ℝ) : Prop :=
  ∀ s, sliceAt Y s ≠ 0 → (G.ends s t).Fits C

theorem Feeds.closure {G : Grid} {C : Studio} {Y : CFld}
    {t : ℝ} (h : G.Feeds C Y t)
    {s : ℝ} (hs : s ∈ times Y) : (G.ends s t).Fits C :=
  times_subset ((G.closed_fits C).preimage
    (continuous_id.prodMk (continuous_const (y := t)))) h hs

end Grid

namespace Sym

/-- Pairing at two slices with the endpoint-adjusted chain (impulse on). -/
def strike (F : Sym) (M : Masks) (G : Grid) (X Y : CFld) (s t : ℝ) : ℂ :=
  (F.chain M true (G.ends s t)).hit X Y s t

theorem strike_support {F : Sym} {M : Masks} {G : Grid} {X Y : CFld} {s t : ℝ}
    (h : F.strike M G X Y s t ≠ 0) : sliceAt Y s ≠ 0 ∧ sliceAt X t ≠ 0 :=
  hit_support h

theorem pair_site (F : Sym) (G : Grid) (X Y : CFld) :
    BySite G.steps (fun M => pair X (F.act M G Y)) :=
  (F.act_site G Y).post ((pair X).restrictScalars ℝ)

namespace Well

variable {F : Sym} {n : ℕ} {C : Studio} {M : Masks} {G : Grid} (h : F.Well n C M G)
include h

variable {Y : CFld} (hy : Foot n Y)
include hy

variable {p : V 4}

theorem act_integrand (hf : G.Feeds C Y (p 0)) (q : V 4) :
    ContDiffAt ℝ n (fun z : V 4 × V 4 => F.bridge M G z.1 z.2 *ᵥ Y z.2) (p,q) := by
  by_cases hq : q ∈ tsupport Y
  · exact cdAt_mulVec
      (h.bridge (p := p) (q := q) (hf.closure ⟨q,hq,rfl⟩))
      ((hy.smooth.comp contDiff_snd).contDiffAt)
  · refine contDiffAt_const (c := (0 : Ten ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (p := (p,q)) ((isClosed_tsupport Y).isOpen_compl.mem_nhds hq)]
      with z hz
    change z.2 ∉ tsupport Y at hz
    rw [image_eq_zero_of_notMem_tsupport hz, Matrix.mulVec_zero]

theorem act_integrable (hf : G.Feeds C Y (p 0)) :
    Integrable (fun q => F.bridge M G p q *ᵥ Y q) :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun q =>
      (h.act_integrand hy hf q).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
    (compact_zero hy.compact (fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport hq, Matrix.mulVec_zero]))

theorem act (hf : G.Feeds C Y (p 0)) :
    ContDiffAt ℝ n (F.act M G Y) p :=
  contDiffAt_intV hy.compact
    (.of_forall fun _ _ hq => by rw [image_eq_zero_of_notMem_tsupport hq, Matrix.mulVec_zero])
    (fun q _ => h.act_integrand hy hf q)

theorem act_eq (hf : G.Feeds C Y (p 0)) :
    F.act M G Y p = ∫ q, F.bridge M G p q *ᵥ Y q :=
  intV_eq (h.act_integrable hy hf)

variable {t : ℝ}

theorem act_slice (hf : G.Feeds C Y t) (x : V 3) :
    F.act M G Y (tx t x) =
      ∫ s, (F.chain M true (G.ends s t)).send (sliceAt Y s) x := by
  rw [act_apply, intV_tx (h.act_integrable hy (p := tx t x) hf)]
  simp only [Sym.bridge, tx_zero, sp_tx]
  rfl

theorem response (hf : G.Feeds C Y t) (s : ℝ) (x : V 3) :
    ContDiffAt ℝ n (fun z : (ℝ × ℝ) × V 3 =>
      (F.chain M true (G.ends z.1.1 z.1.2)).send (sliceAt Y z.1.1) z.2) ((s,t),x) := by
  by_cases hs : s ∈ times Y
  · exact hy.send_cd contDiffAt_fst (h.chain true (hf.closure hs)) x
  · have he : ∀ᶠ z : (ℝ × ℝ) × V 3 in 𝓝 ((s,t),x), z.1.1 ∉ times Y :=
      continuous_fst.fst.continuousAt (x := ((s,t),x))
        ((times_compact hy.compact).isClosed.isOpen_compl.mem_nhds hs)
    refine contDiffAt_const (c := (0 : Ten ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    rw [show sliceAt Y z.1.1 = 0 from by_contra (mt slice_time hz), map_zero]
    rfl

end Well
end Sym

theorem Foot.pair_integrable {X Z : CFld} {n : ℕ} (h : Foot n X)
    (hz : ∀ p ∈ tsupport X, ContDiffAt ℝ n Z p) :
    Integrable (fun p => star (X p) ⬝ᵥ Z p) := by
  have he (p) (hp : p ∉ tsupport X) : star (X p) ⬝ᵥ Z p = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hp, star_zero, zero_dotProduct]
  refine Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun p => ?_) (compact_zero h.compact he)
  by_cases hp : p ∈ tsupport X
  · exact (cdAt_dot h.smooth.contDiffAt (hz p hp)).continuousAt
  · refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
    filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hp] with q hq
    exact (he q hq).symm

/-- Exchange a slice test with a compact integral. -/
theorem Foot.testSlice_integral {A : Type} [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] [MeasureSpace A] [BorelSpace A]
    [IsLocallyFiniteMeasure (volume (α := A))]
    {X : CFld} {n : ℕ} (h : Foot n X) (t : ℝ) {f : A → VecFld}
    (hf : Continuous (Function.uncurry f))
    {K : Set A} (hK : IsCompact K) (hz : ∀ u ∉ K, f u = 0) :
    testSlice X t (fun x => ∫ u, f u x) = ∫ u, testSlice X t (f u) := by
  have hfix (u : A) : Continuous (f u) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z : A × V 3 => star (sliceAt X t z.2) ⬝ᵥ f z.1 z.2) :=
    (((h.slice t).comp continuous_snd).star.dotProduct hf).integrable_of_hasCompactSupport
      (compact_zero (hK.prod h.compact_sp) (fun z he => by
        change star (sliceAt X t z.2) ⬝ᵥ f z.1 z.2 = 0
        by_cases h1 : z.1 ∈ K
        · rw [Foot.slice_zero (fun h2 => he ⟨h1,h2⟩), star_zero, zero_dotProduct]
        · rw [hz _ h1, Pi.zero_apply, dotProduct_zero]))
  rw [testSlice_apply]
  simp only [h.testSlice_eq t (hfix _)]
  calc
    _ = intV (fun x => intV (fun u => star (sliceAt X t x) ⬝ᵥ f u x)) :=
      intV_congr fun x => by
        rw [← dot_intV, intV_eq]
        exact (hf.comp (continuous_id.prodMk continuous_const))
          |>.integrable_of_hasCompactSupport (compact_zero hK fun u hu => congrFun (hz u hu) x)
    _ = _ := ((intV_prod_symm hi).symm.trans (intV_eq hi)).trans
      (integral_prod _ hi)

namespace Sym

/-- Compact slice families. -/
structure Slices (F : Sym) (n : ℕ) (C : Studio) (M : Masks) (G : Grid)
    (X Y : CFld) : Prop where
  well : F.Well n C M G
  hx : Foot n X
  hy : Foot n Y
  hosts : G.Hosts C X Y

namespace Slices

variable {F : Sym} {n : ℕ} {C : Studio} {M : Masks} {G : Grid}
  {X Y : CFld} (h : F.Slices n C M G X Y)
include h

theorem feeds {t : ℝ} (ht : t ∈ times X) : G.Feeds C Y t :=
  fun _ hs => h.hosts.closure (slice_time hs) ht

theorem strike_cd : ContDiff ℝ n (Function.uncurry (F.strike M G X Y)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,t⟩
  by_cases hw : (G.ends s t).Fits C
  · exact (h.well.chain true hw).hit h.hx h.hy contDiffAt_fst contDiffAt_snd
  · have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,t), ¬(G.ends z.1 z.2).Fits C :=
      (G.closed_fits C).isOpen_compl.mem_nhds hw
    exact contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq (he.mono fun z hz =>
      by_contra fun hn =>
        hz (h.hosts _ _ (strike_support hn).1 (strike_support hn).2))

theorem strike_compact : HasCompactSupport (Function.uncurry (F.strike M G X Y)) :=
  .of_support_subset_isCompact ((times_compact h.hy.compact).prod (times_compact h.hx.compact))
    (fun _ hn => ⟨slice_time (strike_support hn).1, slice_time (strike_support hn).2⟩)

theorem act_testSlice (t : ℝ) :
    testSlice X t (sliceAt (F.act M G Y) t) = ∫ s, F.strike M G X Y s t := by
  by_cases hx : sliceAt X t = 0
  · simp only [strike, hit, testSlice_zero hx, integral_zero]
  · have hf := h.feeds (slice_time hx)
    unfold sliceAt
    simp only [h.well.act_slice h.hy hf]
    refine h.hx.testSlice_integral t ?_ (times_compact h.hy.compact) ?_
    · exact continuous_iff_continuousAt.mpr fun z =>
        ((h.well.response h.hy hf z.1 z.2).comp (f := fun z : ℝ × V 3 => ((z.1,t),z.2)) z
          ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)).continuousAt
    · intro s hs
      rw [show sliceAt Y s = 0 from by_contra (mt slice_time hs), map_zero]

theorem pair_integrable :
    Integrable (fun p => star (X p) ⬝ᵥ F.act M G Y p) :=
  h.hx.pair_integrable fun p hp => h.well.act h.hy (h.feeds ⟨p,hp,rfl⟩)

/-- The full packet pairing, disintegrated into spatial slice tests. -/
theorem pair_eq :
    pair X (F.act M G Y) = ∫ t, ∫ s, F.strike M G X Y s t := by
  rw [pair_testSlice h.pair_integrable]
  simp only [h.act_testSlice]

end Slices

end Sym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
