module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Comparison after time translation

A shift by `a` means that the new time `s` corresponds to old time `s + a`.
We record identities (see also `Ray`) and the effect on various notions of convergence.
Shift amounts in a comparison may vary, around a common limit.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Shifted domain for convergence statements. -/
def shiftRegion (a : ℝ) (U : Set (V 4)) : Set (V 4) :=
  (· + tx a 0) ⁻¹' U

namespace Corr

lemma shift_zero (c : Corr) : c.shift 0 = c := by
  simp [Corr.shift]

lemma shift_shift (c : Corr) (a b : ℝ) :
    (c.shift b).shift a = c.shift (a + b) := by
  simp only [Corr.shift, Bichar.shift_shift]

lemma shift_dress (c : Corr) (a s : ℝ) (e : Phase) :
    (c.shift a).dress s e = c.dress (s+a) e := by
  simp only [dress, Corr.shift, shift_tx]

lemma shift_undress (c : Corr) (a s : ℝ) (e : Phase) :
    (c.shift a).undress s e = c.undress (s+a) e :=
  c.symm.shift_dress a s e

lemma fiber_shift (c : Corr) (a : ℝ) (z : V 4) :
    (c.shift a).Fiber z ↔ c.Fiber (z + tx a 0) :=
  ⟨fun h => ⟨h.left,h.right,h.smul⟩, fun h => ⟨h.left,h.right,h.smul⟩⟩

lemma Regular.of_shift {c : Corr} {a : ℝ} {k : ℕ∞ω} {z : V 4}
    (h : c.Regular k (z + tx a 0)) :
    (c.shift a).Regular k z := by
  filter_upwards [(continuousAt_id.add_const (tx a 0)).tendsto.eventually h] with y hy
  refine ⟨(fiber_shift ..).mpr hy.1, fun p hp => ?_⟩
  let f : V 4 × V 3 → V 4 × V 3 := fun v => (v.1 + tx a 0, v.2)
  have hs : ContDiffAt ℝ k f (y, p) :=
    (contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd
  exact ⟨(hy.2 p hp).1.comp (f := f) (g := fun v => c.fwd v.1 v.2) _ hs,
    (hy.2 p hp).2.comp (f := f) (g := fun v => c.bwd v.1 v.2) _ hs⟩

lemma regular_shift (c : Corr) (a : ℝ) (k : ℕ∞ω) (z : V 4) :
    (c.shift a).Regular k z ↔ c.Regular k (z + tx a 0) := by
  refine ⟨fun h => ?_, Regular.of_shift⟩
  have hh : ((c.shift a).shift (-a)).Regular k (z + tx a 0) := by
    apply Regular.of_shift
    simpa [add_assoc, tx_shift]
  rwa [shift_shift, neg_add_cancel, shift_zero] at hh

end Corr

lemma cLives_shift (a : ℝ) {g : Met} {c : Corr} {s t : ℝ} {e : Phase} :
    CLives (shift a g) (c.shift a) s e t ↔ CLives g c (s+a) e (t+a) := by
  rw [CLives, CLives, c.shift_undress]
  exact through_shift a (fun _ => c.regular_shift ..)

lemma cRay_shift (a : ℝ) (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) :
    cRay (shift a g) (c.shift a) s e t = cRay g c (s+a) e (t+a) := by
  rw [cRay, cRay, c.shift_dress, c.shift_undress, ray_shift]

lemma pcRay_shift (a : ℝ) (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) :
    pcRay (shift a g) (c.shift a) s e t = pcRay g c (s+a) e (t+a) := by
  rw [pcRay, pcRay, cRay_shift]

/-! ## Comparison -/

variable {ι : Type*} {l : Filter ι}
  {g : Met} {c : Corr} {gi : ι → Met} {ci : ι → Corr}
  {U : Set (V 4)} {a : ℝ} {ai : ι → ℝ}

lemma tends_translate (ha : Tendsto ai l (𝓝 a)) (k : ℕ∞ω) (z : V 4) :
    TendsCAt k l (fun i y => y + tx (ai i) 0) (fun y => y + tx a 0) z :=
  tendsCAt_id.add (tendsCAt_const
    ((txCLE 3).continuous.continuousAt.tendsto.comp (ha.prodMk_nhds tendsto_const_nhds)))

lemma tends_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fi : ι → V 4 → F} {f : V 4 → F} {k : ℕ∞ω}
    (hf : TendsCOn k l fi f U) (ha : Tendsto ai l (𝓝 a)) :
    TendsCOn k l (fun i => shift (ai i) (fi i)) (shift a f) (shiftRegion a U) := by
  intro z hz
  exact (tends_translate ha k z).andThen (hf _ hz)

lemma BaseLimit.shift (h : BaseLimit l gi g U) (ha : Tendsto ai l (𝓝 a)) :
    BaseLimit l (fun i => Bichar.shift (ai i) (gi i)) (Bichar.shift a g) (shiftRegion a U) where
  op := h.op.preimage (continuous_id.add continuous_const)
  regular _ hz := (regular_shift a).mpr (h.regular _ hz)
  eventually_regular z hz :=
    ((tendsto_fst.prodMk (tends_translate ha 0 z).tendsto).eventually
      (h.eventually_regular _ hz)).mono fun _ hy => (regular_shift _).mpr hy
  metric := tends_shift h.metric ha

private def onInputs (a : ℝ) (v : ℝ × Phase × ℝ) := (v.1+a, v.2.1, v.2.2+a)

private lemma tends_inputs (ha : Tendsto ai l (𝓝 a)) (k : ℕ∞ω) (v : ℝ × Phase × ℝ) :
    TendsCAt k l (fun i => onInputs (ai i)) (onInputs a) v :=
  (tendsCAt_fst.add (tendsCAt_const ha)).prodMk
    (tendsCAt_snd.fst.prodMk (tendsCAt_snd.snd.add (tendsCAt_const ha)))

private lemma throughSet_shift {v : ℝ × Phase × ℝ} :
    v ∈ throughSet (shift a g) (shiftRegion a U) ↔ onInputs a v ∈ throughSet g U :=
  through_shift a (fun _ => Iff.rfl)

lemma Lite.shift (h : Lite l gi g U) (ha : Tendsto ai l (𝓝 a)) :
    Lite l (fun i => Bichar.shift (ai i) (gi i)) (Bichar.shift a g) (shiftRegion a U) where
  toBaseLimit := h.toBaseLimit.shift ha
  lives v hv :=
    ((tendsto_fst.prodMk (tends_inputs ha 0 v).tendsto).eventually
      (h.lives _ (throughSet_shift.mp hv))).mono fun _ hy => (lives_shift _).mpr hy
  flow v hv := by
    have ht := (tends_inputs ha 0 v).andThen (h.flow _ (throughSet_shift.mp hv))
    unfold inputs
    simp only [ray_shift]
    exact ht

lemma TendsCorr.shift (h : TendsCorr l ci c U) (ha : Tendsto ai l (𝓝 a)) :
    TendsCorr l (fun i => (ci i).shift (ai i)) (c.shift a) (shiftRegion a U) := by
  have hp (z : V 4) (p : V 3) :
      Tendsto (fun y => (y.1, y.2.1 + tx (ai y.1) 0, y.2.2))
        (l ×ˢ 𝓝 (z,p)) (l ×ˢ 𝓝 (z + tx a 0,p)) :=
    tendsto_fst.prodMk
      (((tends_translate ha 0 z).tendsto.comp
        (tendsto_fst.prodMk tendsto_snd.fst_nhds)).prodMk_nhds tendsto_snd.snd_nhds)
  refine ⟨fun z hz => (h.regular _ hz).of_shift, ?_,
    fun z hz p hp' => (h.value _ hz p hp').comp (hp z p),
    fun z hz p hp' => (h.vert _ hz p hp').comp (hp z p)⟩
  intro z hz
  exact ((tendsto_fst.prodMk (tends_translate ha 0 z).tendsto).eventually
    (h.eventually_regular _ hz)).mono fun _ hy => hy.of_shift

lemma Weak.shift (h : Weak l gi ci g U) (ha : Tendsto ai l (𝓝 a)) :
    Weak l (fun i => Bichar.shift (ai i) (gi i)) (fun i => (ci i).shift (ai i))
      (Bichar.shift a g) (shiftRegion a U) where
  toLite := h.toLite.shift ha
  corr := h.corr.shift ha
  proj v hv := by
    unfold inputs
    simp only [pcRay_shift, pRay_shift]
    exact (tends_inputs ha 1 v).andThen (h.proj _ (throughSet_shift.mp hv))

lemma Plus.shift (h : Plus l gi ci g U) (ha : Tendsto ai l (𝓝 a)) :
    Plus l (fun i => Bichar.shift (ai i) (gi i)) (fun i => (ci i).shift (ai i))
      (Bichar.shift a g) (shiftRegion a U) where
  toWeak := h.toWeak.shift ha
  full v hv := by
    unfold inputs
    simp only [cRay_shift, ray_shift]
    exact (tends_inputs ha 1 v).andThen (h.full _ (throughSet_shift.mp hv))

/-! ## Restriction of the region -/

variable {W : Set (V 4)}

lemma throughSet_mono (hw : W ⊆ U) : throughSet g W ⊆ throughSet g U :=
  fun _ h => Through.mono h hw

lemma TendsCorr.mono (h : TendsCorr l ci c U) (hw : W ⊆ U) :
    TendsCorr l ci c W where
  regular z hz := h.regular z (hw hz)
  eventually_regular z hz := h.eventually_regular z (hw hz)
  value z hz := h.value z (hw hz)
  vert z hz := h.vert z (hw hz)

lemma BaseLimit.mono (h : BaseLimit l gi g U) (ho : IsOpen W) (hw : W ⊆ U) :
    BaseLimit l gi g W where
  op := ho
  regular z hz := h.regular z (hw hz)
  eventually_regular z hz := h.eventually_regular z (hw hz)
  metric z hz := h.metric z (hw hz)

lemma Lite.mono (h : Lite l gi g U) (ho : IsOpen W) (hw : W ⊆ U) :
    Lite l gi g W where
  toBaseLimit := h.toBaseLimit.mono ho hw
  lives z hz := h.lives z (throughSet_mono hw hz)
  flow z hz := h.flow z (throughSet_mono hw hz)

lemma Weak.mono (h : Weak l gi ci g U) (ho : IsOpen W) (hw : W ⊆ U) :
    Weak l gi ci g W where
  toLite := h.toLite.mono ho hw
  corr := h.corr.mono hw
  proj z hz := h.proj z (throughSet_mono hw hz)

lemma Plus.mono (h : Plus l gi ci g U) (ho : IsOpen W) (hw : W ⊆ U) :
    Plus l gi ci g W where
  toWeak := h.toWeak.mono ho hw
  full z hz := h.full z (throughSet_mono hw hz)

/-! ## Replacing inputs by eventually equal ones -/

variable {gi' : ι → Met} {ci' : ι → Corr}

lemma TendsCorr.congr (h : TendsCorr l ci c U) (he : ci =ᶠ[l] ci') :
    TendsCorr l ci' c U where
  regular := h.regular
  eventually_regular z hz := by
    filter_upwards [h.eventually_regular z hz, tendsto_fst.eventually he] with _ hy he
    rwa [← he]
  value z hz p hp := (h.value z hz p hp).congr' <| by
    filter_upwards [tendsto_fst.eventually he] with _ he
    rw [he]
  vert z hz p hp := (h.vert z hz p hp).congr' <| by
    filter_upwards [tendsto_fst.eventually he] with _ he
    rw [he]

lemma BaseLimit.congr (h : BaseLimit l gi g U) (he : gi =ᶠ[l] gi') :
    BaseLimit l gi' g U where
  op := h.op
  regular := h.regular
  eventually_regular z hz := by
    filter_upwards [h.eventually_regular z hz, tendsto_fst.eventually he] with _ hy he
    rwa [← he]
  metric z hz := by
    refine (h.metric z hz).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually he] with _ he
    rw [he]

lemma Lite.congr (h : Lite l gi g U) (he : gi =ᶠ[l] gi') :
    Lite l gi' g U where
  toBaseLimit := h.toBaseLimit.congr he
  lives z hz := by
    filter_upwards [h.lives z hz, tendsto_fst.eventually he] with _ hy he
    rwa [← he]
  flow z hz := by
    refine (h.flow z hz).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually he] with _ he
    rw [he]

lemma Weak.congr (h : Weak l gi ci g U) (hg : gi =ᶠ[l] gi') (hc : ci =ᶠ[l] ci') :
    Weak l gi' ci' g U where
  toLite := h.toLite.congr hg
  corr := h.corr.congr hc
  proj z hz := by
    refine (h.proj z hz).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually hg, tendsto_fst.eventually hc] with _ hg hc
    rw [hg, hc]

lemma Plus.congr (h : Plus l gi ci g U) (hg : gi =ᶠ[l] gi') (hc : ci =ᶠ[l] ci') :
    Plus l gi' ci' g U where
  toWeak := h.toWeak.congr hg hc
  full z hz := by
    refine (h.full z hz).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually hg, tendsto_fst.eventually hc] with _ hg hc
    rw [hg, hc]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
