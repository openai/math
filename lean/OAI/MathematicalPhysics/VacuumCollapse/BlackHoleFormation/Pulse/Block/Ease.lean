module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Valid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic

/-!
# Basic weakening and reparameterization lemmas
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P R : Type}

namespace Cue

variable (d h : Cue P) {r : ℝ}

lemma start_concat (hT : 0 < d.T) : (d.concat h).start = d.start :=
  ite_eq_left hT

lemma finish_concat (hT : 0 < h.T) : (d.concat h).finish = h.finish := by
  rw [finish, concat]
  dsimp
  rw [ite_eq_right (not_lt_of_ge (le_add_of_nonneg_right hT.le)), add_sub_cancel_left]
  rfl

lemma start_pulse : (d.pulse r).start = d.start := by
  rw [start, pulse]
  dsimp
  rw [zero_div]
  rfl

lemma finish_pulse (hr : r ≠ 0) : (d.pulse r).finish = d.finish := by
  rw [finish, pulse]
  dsimp
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hr)]
  rfl

end Cue

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {k m : ℕ} {K K' : Set P} {A : Set R} {f : R → P}
variable {x y : P → Face} {W W' : ℝ}

namespace Cue.Good

variable {d : Cue P}

lemma reindex (h : d.Good K) (hf : ContDiff ℝ ∞ f) (hK : MapsTo f A K) :
    (d.reindex f).Good A := by
  have ht := hf.continuous.tendsto_nhdsSet hK
  refine ⟨h.pos, h.cdL, h.tilt_pos, ?_, ?_, ht.eventually h.weight⟩
  · obtain ⟨δ, hδ, h₁, h₂, h₃⟩ := h.ends
    exact ⟨δ, hδ, h₁, h₂, ht.eventually h₃⟩
  · refine (ht.eventually h.cdS).mono fun r hr z hz => ?_
    exact (hr z hz).comp (r, z) (f := fun p : R × Sky => (f p.1, p.2))
      ((hf.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

end Cue.Good

namespace Face
open SmoothBranching.Extensions

lemma CD.weaken (h : CD k K W x) (hm : m ≤ k) (hK : K' ⊆ K) (hw : W' ≤ W) :
    CD m K' W' x :=
  fun p hp z hz hu => (h p (hK hp) z ⟨hz.1, hz.2.trans hw⟩ hu).of_le (Nat.cast_le.mpr hm)

lemma CD.reindex (h : CD k K W x) (hf : ContDiff ℝ k f) (hK : MapsTo f A K) :
    CD k A W (x ∘ f) :=
  fun p hp z hz hu => (h (f p) (hK hp) z hz hu).comp (p, z)
    (f := fun p : R × Sky => (f p.1, p.2))
    ((hf.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

lemma Ready.lower {x : Face} {e : ℝ} {b : Shift} (h : x.Ready k e b) (hm : m ≤ k) :
    x.Ready m e b :=
  ⟨h.toProper, h.corner.of_le (Nat.cast_le.mpr hm)⟩

variable {ι : Type} {l : Filter ι} {X : ι → P → Face}

lemma Strong.weaken (h : Strong k K W l X x) (hm : m ≤ k) (hK : K' ⊆ K) (hw : W' ≤ W) :
    Strong m K' W' l X x :=
  fun z hz => (h z ⟨hK hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hw⟩, hz.2.2⟩).mono
    fun _ ht => ht.of_le (Nat.cast_le.mpr hm)

lemma Strong.cd (h : Strong k K W l X x) : CD k K W x :=
  fun p hp z hz hu => (h (p, z) ⟨hp, hz, hu⟩).self_of_nhds.contDiffAt

lemma Strong.reindex (h : Strong k K W l X x) (hf : ContDiff ℝ k f) (hK : MapsTo f A K) :
    Strong k A W l (fun i => X i ∘ f) (x ∘ f) := by
  have hc : ContDiff ℝ k (fun z : R × Sky => (f z.1, z.2)) :=
    (hf.comp contDiff_fst).prodMk contDiff_snd
  intro z hz
  refine (hc.continuous.continuousAt.eventually (h _ ⟨hK hz.1, hz.2⟩)).mono fun y hy => ?_
  exact hc.contDiffAt.tendsCAt.andThen hy

lemma Strong.congr (h : Strong k K W l X x)
    (he : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 → (x p).pack z = (y p).pack z) :
    Strong k K W l X y := by
  intro z hz
  have he' : ∀ᶠ w : P × Sky in 𝓝 z, (x w.1).pack w.2 = (y w.1).pack w.2 := by
    have hne : z.2.2 ≠ 0 := hz.2.2
    filter_upwards [continuous_fst.continuousAt.eventually
        (he.filter_mono (nhds_le_nhdsSet hz.1)),
      (continuous_snd.snd.continuousAt.eventually_ne hne)]
      with w hw hn using hw _ hn
  filter_upwards [h z hz, eventually_eventually_nhds.mpr he'] with w hw he
  exact hw.congr (Eventually.of_forall fun _ => rfl) he

namespace Approximates

variable {b : Shift}

lemma weaken (h : Approximates k K W b l X x)
    (hm : m ≤ k) (hK : K' ⊆ K) (hw : W' ≤ W) :
    Approximates m K' W' b l X x :=
  ⟨h.strong.weaken hm hK hw,
    (h.ready.filter_mono (l.prod_mono_right (nhdsSet_mono hK))).mono
      fun _ hz => hz.lower hm⟩

lemma reindex (h : Approximates k K W b l X x)
    (hf : ContDiff ℝ k f) (hK : MapsTo f A K) :
    Approximates k A W b l (fun i => X i ∘ f) (x ∘ f) :=
  ⟨h.strong.reindex hf hK,
    (tendsto_id.prodMap (hf.continuous.tendsto_nhdsSet hK)).eventually h.ready⟩

lemma congr (h : Approximates k K W b l X x)
    (he : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 → (x p).pack z = (y p).pack z) :
    Approximates k K W b l X y :=
  ⟨h.strong.congr he, h.ready⟩

lemma refl (hc : CD k K W x) (hr : ∀ᶠ p in 𝓝ˢ K, (x p).Ready k 1 b) :
    Approximates k K W b l (fun _ => x) x :=
  ⟨fun z hz => ((hc _ hz.1 _ hz.2.1 hz.2.2).eventually (by simp)).mono
      fun _ h => h.tendsCAt,
    tendsto_snd.eventually hr⟩

end Approximates
end Face

namespace Cell

variable {d : Cue P} {c : Cell P} {e : P → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma Run.shrink {p : P} {δ ε r : ℝ} {x y : Face} (h : c.Run k d p r x y δ) (hle : ε ≤ δ) :
    c.Run k d p r x y ε :=
  { h with
    solves := h.solves.shrink hle
    psi w hw := h.psi w ⟨hw.1, hw.2.trans (by gcongr)⟩ }

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Change the extension of the outgoing face. -/
lemma Run.change {p : P} {δ r : ℝ} {x y z : Face} (h : c.Run k d p r x y δ)
    (hs : Weight 2 z.psi)
    (hb : ∀ u : Q, u ≠ 0 → y.bill u = z.bill u)
    (hp : ∀ w ∈ Icc 0 (c.top d.T + δ), ∀ u : Q, u ≠ 0 → y.psi (w, u) = z.psi (w, u)) :
    c.Run k d p r x z δ :=
  ⟨h.solves, h.left, ⟨h.right.cash.congr hb, hs⟩,
    fun u hu => (h.paid u hu).trans (hb u hu),
    fun w hw u hu => (h.psi w hw u hu).trans (hp w hw u hu)⟩

lemma Plays.reindex (h : c.Plays k K e d x y) (hf : ContDiff ℝ ∞ f) (hK : MapsTo f A K) :
    (c.reindex f).Plays k A (e ∘ f) (d.reindex f) (x ∘ f) (y ∘ f) := by
  have ht := hf.continuous.tendsto_nhdsSet hK
  refine ⟨h.good.reindex hf hK, h.box, fun p hp => h.out (f p) (hK hp), ?_, ?_⟩
  · intro z hz
    exact (h.cd (f z.1, z.2) ⟨hK hz.1, hz.2⟩).comp z (f := fun z : R × Pt => (f z.1, z.2))
      (((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top))
  · obtain ⟨δ, hδ, hm⟩ := h.margin
    exact ⟨δ, hδ, (ht.eventually hm).mono fun _ hp => { hp with }⟩

lemma Plays.lower (h : c.Plays k K e d x y) (hm : m ≤ k) :
    c.Plays m K e d x y := by
  have hl : (m : ℕ∞ω) ≤ k := Nat.cast_le.mpr hm
  refine ⟨h.good, h.box, h.out, fun _ hz => (h.cd _ hz).of_le hl, ?_⟩
  obtain ⟨δ, hδ, hg⟩ := h.margin
  exact ⟨δ, hδ, hg.mono fun _ hp => { hp with solves := hp.solves.of_le hl }⟩

lemma Plays.shrink (h : c.Plays k K e d x y) (hK : K' ⊆ K) :
    c.Plays k K' e d x y :=
  h.reindex contDiff_id hK

lemma Plays.equiv (h : c.Plays k K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, IsEquiv (c.u p) :=
  h.solves.mono fun _ hp => hp.equiv

lemma Strong.weaken {ι : Type} {l : Filter ι} {C : ι → Cell P}
    (h : Strong k K d l C c) (hm : m ≤ k) (hK : K' ⊆ K) :
    Strong m K' d l C c :=
  fun z hz => (h z ⟨hK hz.1, hz.2⟩).mono fun _ ht => ht.of_le (Nat.cast_le.mpr hm)

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
