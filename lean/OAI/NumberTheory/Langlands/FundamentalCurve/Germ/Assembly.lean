module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Seam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Formula
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Kernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Exhaust
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Slack
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof

/-!
# Centering with pure-wave comparison
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open ArithmeticIntersections Cen MatrixVolume TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [R.Ambient] {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

open _root_.MeasureTheory

variable {s : Sample P G}

/-- At a distinguished tape. -/
private structure Input (S : Source s) (M : UDual G → Measure ℝ) : Prop where
  valid : S.t.Valid
  spectrum : WaveSpectrum M
  energy : S.t.HasEnergy M
  exhaust (P : LProfile G) :
    ∃ f : ℕ → LProfile G, Monotone f ∧ (∀ z, Tendsto (fun n => (f n) z) atTop (𝓝 (P z))) ∧
      ∀ n, Good M (f n)

variable {S : Source s} {M : UDual G → Measure ℝ}
variable (h : Input S M)
variable {p : TimeMode G} {X Y : LProfile G}

namespace Input
include h

private lemma exact_bill (g : Good M X) {k : ℝ} (hk : 0 < k) :
    dKernel S X k = dModel S X k (bill M X) := by
  unfold dKernel dModel
  rw [g.d_kernel h.valid h.energy h.spectrum (by linarith), add_sub_cancel_right]

private lemma cost (g : Good M X) {e : ℝ} (he : bill M X ≤ e) :
    Cost S X e := by
  intro k hk
  rw [h.exact_bill g.rev hk, bill_rev]
  exact EReal.coe_le_coe (neg_le_neg (mul_le_mul_of_nonneg_left
    (add_le_add_right he _) h.valid.mult_pos.le))

private lemma rich (q : Quiet M X) : RichNull S X where
  cost := h.cost q.good q.bill_zero.le
  rev := h.cost q.good.rev ((bill_rev ..).trans q.bill_zero).le
  rich A := by
    obtain ⟨f, m, l, g⟩ := h.exhaust A
    refine ⟨f, m, l, fun n k hk => ⟨_, h.exact_bill (g n) hk, ?_⟩⟩
    rw [h.exact_bill ((g n).add q.good) hk, q.bill_add]

private lemma pays {e : ℝ} (u : Slack M X Y e) : Pays S X Y e :=
  let ⟨_, _, q, g, le, a⟩ := u
  ⟨_, _, h.rich q, h.cost g le, a⟩

private lemma close (hp : p ≠ TimeMode.triv G) (u : Train p)
    (g : PureWave M p Y) {A : p.Mat} (a : Y.coord p = A) :
    Close S u.val Y (error M u A) :=
  let ⟨c,d⟩ := train_compare h.spectrum hp u g a
  ⟨error_nn .., h.pays c, h.pays d⟩

variable {I : Type} [Fintype I] [LinearOrder I] {D : Sq p.dim I}

/-- The value with the exact pure wave additions already equals the centered volume. -/
private lemma limit [GeoAPI] (hp : p ≠ TimeMode.triv G)
    (Y : Link I → LProfile G) (g : ∀ e, PureWave M p (Y e))
    (a : ∀ e, (Y e).coord p = D e.val.2 e.val.1)
    {T : Room R} (hne : T.Neutral) (B : Venue s T I) (C : Link I → LProfile G) :
    Limit p (p.cost M) D B C (B.volume (fun _ => S) (width (p.cost M) D) (C + Y)) := by
  intro α l u N k hu hk
  refine (geo s I).convergence hne B S _ _ N k (fun n e => C e + (u n e).val) hk (fun e => ?_)
  refine ⟨_, tendsto_error (M := M) (s := fun n => u n e) (hu.delta e) (hu.coord e), ?_⟩
  exact Eventually.of_forall fun n => (h.close hp (u n e) (g e) (a e)).add_left (C e)

private lemma det [VolumeGeometry] (hp : 0 < p.cost M)
    (Y : Link I → LProfile G) (g : ∀ e, PureWave M p (Y e))
    (a : ∀ e, (Y e).coord p = D e.val.2 e.val.1)
    (hD : Herm p.alg D) (pp : PSD D)
    {J : Type} [Fintype J] {φ : p.Mat → Matrix J J ℝ} (hφ : Model p.alg φ)
    {k : ℕ} (e : I ≃ Fin k) :
    S.t.vol Finset.univ (width (p.cost M) D) (mirror Y) =
      top e (form (p.cost M) φ D) := by
  have hp' := costly_ne h.spectrum hp
  obtain ⟨V, L, v⟩ := VolumeGeometry.exists_volume (t := S.t) S.good
    (h.valid.wave h.energy hp (h.spectrum.exactWaves hp')
      (fun _ b => b.hasEnergy h.spectrum))
  rw [← determinant L hφ hD pp]
  refine (v hD ?_ ?_ ?_).symm
  · constructor
    · intro i _ j _
      rcases lt_trichotomy i j with e|rfl|e
      · simp [mirror, e, e.not_gt]
      · simp [mirror]
      · simp [mirror, e, e.not_gt]
    · simp [mirror]
  · intro i j
    unfold mirror
    split
    · exact g _
    split
    · exact (g _).rev
    exact .zero ..
  · intro i j ne
    rcases lt_or_gt_of_ne ne with e|e
    · simp [mirror, e, a]
    · simp [mirror, e, e.not_gt, a, hD.1.apply]

private lemma formula [GeoAPI] [VolumeGeometry] (hp : 0 < p.cost M) (hD : Herm p.alg D) :
    Formula s p (p.cost M) D := by
  have hp' := costly_ne h.spectrum hp
  choose Y g a using fun e : Link I =>
    (h.spectrum.exactWaves hp').onto (hD.2 e.val.2 e.val.1)
  choose u d moment c using fun e : Link I => train_exists hp' (hD.2 e.val.2 e.val.1)
  have add : Additions D atTop (fun n e => u e n) := ⟨d, c⟩
  refine ⟨⟨_, add, moment⟩, ?_, ?_⟩
  · intro T hne B C
    have l := h.limit hp' Y g a hne B C
    refine ⟨_, l, fun w hw => ?_⟩
    exact tendsto_nhds_unique
      (hw _ (fun _ _ => S) _ add tendsto_const_nhds)
      (l _ _ _ add tendsto_const_nhds)
  · intro pp J _ φ hφ k e T hne L
    have l := h.limit hp' Y g a hne (bare s I L) 0
    rwa [zero_add, (geo s I).volume_bare, h.det hp Y g a hD pp hφ e] at l

end Input

variable [HaveTapeSource]

private theorem source_good {m n : PrimeMotion P G} (hm : m.IsLevel)
    {L : ℝ} {t : Tape P L} {l : t.Label G} (h : l.Phase n)
    (e : ∀ᶠ p in cosparse, m.h p = n.h p) :
    l.source.Good m.sample 1 := by
  obtain ⟨_,_,_,hp⟩ := hm.exists_witness
  refine { h.source_good with sample := hp.source_good.sample, contact := ?_ }
  intro γ _ _
  have r : γ.theta m.sample = γ.theta n.sample := by
    unfold ReturnGerm.theta ReturnGerm.lim
    congr 1
    unfold limUnder
    apply congrArg _
    apply Filter.map_congr
    have h' : IsSparse {p | m.h p = n.h p}ᶜ := e
    filter_upwards [γ.avoid_sparse h'] with i hi
    exact congrFun (not_not.mp hi) _
  simp only [r]
  exact h.source_good.contact γ (n.selected_of_sparse h.motion.sparse γ)

public theorem result [KernelAPI] [VolumeGeometry] [GeoAPI] [HaveTapeTransfer] [ModesTheory.{0}]
    {m : PrimeMotion P G} (hm : m.IsLevel) : Theorem m := by
  obtain ⟨_, l, _, ph⟩ := hm.exists_witness
  let S : Source m.sample := ⟨l.source, ph.source_good⟩
  have hs := waveSpectrum hm.spectrum
  have hi : Input S (modeMeasure m.retainedᶜ m.law) :=
    ⟨VTape.valid S.good, hs, ph.mode_height, exhaust ph.isEnergy hs
      (fun g => ph.spectral_energy.eq_spectralEnergy g.isSignal g.nonneg)⟩
  exact
    { source := ⟨S⟩
      spectrum := hm.spectrum.pair
      locallyFinite := hs.locallyFinite
      eligible := source_good hm
      formula := fun _ hp => hi.formula hp }

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
