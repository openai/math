module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.GridTorus.MachineTorusMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Sparse torus theory: completeness at finite order

We prove an estimate from Fourier coefficients to the function, inducting
on difference order. At the same time this proves uniqueness. Instead of
estimating Fourier tails on the full lattice (hyperfinite dimension!), the
only full Fourier inversion we need is at one site, where a separate
fixed-dimensional theory applies.

We develop consequences for order, support and frequency mixing. We also
cover interactions with differentiation, arcs and single-site synthesis;
and invariance to reindexing the lattice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.GridTorus

set_option autoImplicit false

public section
noncomputable section

section

open Ultra ZoomCalc Phase TorusAPI
open scoped ComplexConjugate
open Classical

section
variable [Request] [Design] [Block] [Loom]

/-! ## A single-site frequency projection -/

namespace Projection

@[expose] def insertWord (i : Site) (w : Word) := (2 * K.pi) • single i w

theorem lifts_insert (i) : Lifts (insertWord i) :=
  (LiftsOn.const _).smul (((LiftsOn.const i).pair .id).post lifts_single)

theorem add (i u v) : insertWord i (u+v) = insertWord i u + insertWord i v := by
  simp [insertWord, single_add, smul_add]

theorem cover (i u) : ∃ v, single i u = insertWord i v :=
  ⟨(2*K.pi)⁻¹ • u, by
    rw [insertWord, single_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero K.pi_pos.ne'), one_smul]⟩

theorem osc [DotTheory] (k : Phase) (i u) :
    k.wave (insertWord i u) = waveZ (k i) u := by
  simp [waveZ, wave, insertWord, dot_smul, dot_single, KC.wave, pairZ_pi]

theorem oscillation [DotTheory] (i w u) :
    (single i w).wave (insertWord i u) = waveZ w u := by rw [osc, single_same]

@[expose] def slice {A : Type} (f : Phase → A) (i : Site) (θ : Phase) (u : Word) : A :=
  f (θ + insertWord i u)

theorem sliceL {A R : Type} [Reps A R] {f : Phase → A} (h : Lifts f) (i θ) :
    Lifts (slice f i θ) :=
  ((LiftsOn.const θ).add (lifts_insert i)).post h

theorem sliceP {A : Type} {f : Phase → A} (h : Per f) (i θ) : PeriodicZ (slice f i θ) := by
  intro u v hv
  unfold slice
  rw [add, ← add_assoc]
  exact h _ _ (.single _ (cartInt_word.mp hv))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Module KC A]

/-- Single-site projection, eigenmodal at i. -/
@[expose] def mode (f : Phase → A) (i : Site) (w : Word) (θ : Phase) : A :=
  fourierCoeffZ (slice f i θ) w

/-- Single-site projection, demodulated. -/
@[expose] def demod (f : Phase → A) (i : Site) (w : Word) (θ : Phase) : A :=
  (-(single i w)).wave θ • mode f i w θ

theorem demod_per [DotTheory] {f : Phase → A} (h : Per f) (i) {w} (hw : IntWord w) :
    Per (demod f i w) :=
  (Label.single i hw).neg.per_wave.smul <| by
    intro θ k hk
    unfold mode
    refine congrArg (fun g => fourierCoeffZ g w) (funext fun u => ?_)
    unfold slice
    rw [add_right_comm, h _ _ hk]

theorem diff_away [DotTheory] (f : Phase → A) (i w l) (h : i ∉ l.map Prod.fst) (θ) :
    diff l (demod f i w) θ = demod (diff l f) i w θ := by
  induction l generalizing θ with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨hne, hl⟩ := h
    have hw : (-(single i w)).wave (single a.1 a.2) = 1 :=
      wave_single_eq_one.mpr (by rw [neg_apply, single_ne (Ne.symm hne), neg_zero]) _
    rw [diff, ih hl, ih hl]
    unfold demod mode
    rw [wave_add, hw, mul_one, ← smul_sub, ← fourierCoeffZ_sub]
    exact congrArg _ (congrArg (fun g => fourierCoeffZ g w)
      (funext fun _ => by unfold slice; rw [diff, add_right_comm]))

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IsScalarTower K KC A]
variable [DotTheory] [FourierTheory]
variable {f : Phase → A}

theorem demod_lifts (hf : Lifts f) (i w) : Lifts (demod f i w) :=
  (waveL _).csmul (liftsOn_fourierCoeffZ
    ((LiftsOn.id.fst.add (LiftsOn.id.snd.post (lifts_insert i))).post hf) (.const w))

theorem invariant (hf : Lifts f) (hp : Per f) (i) {w} (hw : CartInt w) (θ u) :
    demod f i w (θ + single i u) = demod f i w θ := by
  obtain ⟨v,e⟩ := cover i u
  have tr : slice f i (θ + insertWord i v) = fun x => slice f i θ (x+v) :=
    funext fun x => by unfold slice; rw [add, add_assoc, add_comm (insertWord i v)]
  unfold demod mode
  rw [e, tr, fourierCoeffZ_translate (sliceL hf i θ) (sliceP hp i θ) v hw,
    wave_add, smul_smul, mul_assoc, ← oscillation i w v,
    neg_wave, neg_wave, inv_mul_cancel₀ (wave_ne_zero _ _), mul_one]

theorem lower (hf : Lifts f) (hp : Per f) {n} (ho : Order (n+1) f)
    (i) {w} (hw : CartInt w) (hne : w ≠ 0) :
    Order n (demod f i w) := by
  intro l hd hn θ
  by_cases hi : i ∈ l.map Prod.fst
  · exact diff_eq_zero hi (invariant hf hp i hw) θ
  rw [diff_away _ _ _ _ hi]
  have e : slice (diff l f) i θ = fun _ => diff l f θ := by
    ext u
    rw [slice, insertWord, ← single_smul]
    exact sub_eq_zero.mp (ho ((i, _) :: l) (List.nodup_cons.mpr ⟨hi,hd⟩)
      (Nat.succ_lt_succ hn) θ)
  rw [demod, mode, e, fourierCoeffZ_const _ hw, ite_eq_right hne, smul_zero]

variable [IntegrationTheory] [CoeffTheory]

theorem coeffMode (hf : Lifts f) (hp : Per f) (i) {w} (hw : CartInt w) {k} (hk : Label k) :
    coeff (mode f i w) k = if w = k i then coeff f k else 0 := by
  refine Eq.trans ?_ ((fourierCoeffZ_waveZ_smul (coeff f k) (cartInt_word.mpr (hk i)) hw).trans
    (by split <;> simp [*]))
  rw [fourierCoeffZ_apply]
  have hL : Lifts (waveZ (-w)) := by
    rw [show waveZ (-w) = fun x => (single i (-w)).wave (insertWord i x) from
      funext fun x => (oscillation ..).symm]
    exact (lifts_insert i).post (waveL _)
  have l : Lifts (fun p : Word × Phase => waveZ (-w) p.1 • f (p.2 + insertWord i p.1)) :=
    (LiftsOn.id.fst.post hL).csmul
      ((LiftsOn.id.snd.add (LiftsOn.id.fst.post (lifts_insert i))).post hf)
  have e : mode f i w = fun θ => ∫ᶻ x, waveZ (-w) x • f (θ + insertWord i x) ∂unitZ :=
    funext fun _ => fourierCoeffZ_apply _ _
  rw [e, coeff_integralZ (l.restrict _)]
  exact integralZ_congr fun x _ => by rw [coeff_smul, coeff_translate hf hp hk, osc]

theorem of_coeff_ne (hf : Lifts f) (hp : Per f) {i w} (hw : CartInt w)
    {k} (hk : Label k) (hne : coeff (demod f i w) k ≠ 0) :
    ∃ l, Label l ∧ coeff (demod f i w) k = coeff f l ∧ coeff f l ≠ 0 ∧
      (Price 0 l → Price 0 w ∧ Price 0 k) := by
  have hl := hk.add (.single i (cartInt_word.mp hw))
  unfold demod at *
  rw [coeff_modulate, sub_neg_eq_add, coeffMode hf hp i hw hl] at *
  split at hne
  · rename_i e
    rw [ite_eq_left e]
    refine ⟨_, hl, rfl, hne, fun h => ?_⟩
    have bw : Price 0 w := (congrArg (Price 0) e).mpr (h i)
    have bs : Price 0 (single i w) := fun j => by
      rw [single_apply]; split; exact bw; exact .zero
    exact ⟨bw, by simpa only [add_sub_cancel_right] using h.sub bs⟩
  · contradiction

end Projection

/-! ## Price induction -/

namespace Inversion

open Projection

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Module KC A] [IsScalarTower K KC A] [PriceSMul KC A]
variable [FourierTheory]

theorem fluctuation {g : Word → A} (hl : Lifts g) (hp : PeriodicZ g) {p}
    (h : ∀ w, CartInt w → w ≠ 0 → fourierCoeffZ g w ≠ 0 →
      Price 0 w ∧ Price p (fourierCoeffZ g w)) (x y : Word) :
    Price p (g x - g y) := by
  let a := fourierCoeffZ g 0
  let f u := g u - a
  have lf : Lifts f := hl.sub (.const _)
  have pf : PeriodicZ f := fun _ _ hw => congrArg (· - a) (hp _ _ hw)
  have hf w (hw : CartInt w) :
      fourierCoeffZ f w ≠ 0 → Price 0 w ∧ Price p (fourierCoeffZ f w) := by
    unfold f; rw [fourierCoeffZ_sub, fourierCoeffZ_const _ hw]
    split
    · subst w; rw [sub_self]; exact fun ne => (ne rfl).elim
    · rw [sub_zero]; exact h w hw ‹_›
  have b w hw ne := (hf w hw ne).1
  have c w (hw : CartInt w) : Price p (fourierCoeffZ f w) := by
    by_cases e : fourierCoeffZ f w = 0
    · rw [e]; exact .zero
    · exact (hf w hw e).2
  have r z : Price p (f z) := by
    simpa only [min_self, mul_zero, add_zero, synthZ_fourierCoeffZ lf pf ⟨_,b⟩] using
      price_synthZ ((lifts_fourierCoeffZ lf).restrict _) b c z
  simpa only [f, sub_sub_sub_cancel_right] using (r x).sub (r y)

variable [SiteTheory] [IntegrationTheory] [DotTheory] [HaarTheory] [CoeffTheory]

theorem price {n} {f : Phase → A} {p} (hf : Lifts f) (hp : Per f) (ho : Order n f)
    (hs : ∀ k, Label k → coeff f k ≠ 0 → Price 0 k)
    (hc : ∀ k, Label k → Price p (coeff f k)) (θ) : Price (p - n * Jj) (f θ) := by
  induction n generalizing f p θ with
  | zero =>
    have eq (φ) : f φ = f θ := const_of_single hf
      (fun x i w => sub_eq_zero.mp (ho [(i,w)] (by simp) (by simp) x)) φ θ
    have e : coeff f 0 = f θ := by
      rw [coeff_zero_label]
      exact (integralZ_congr fun φ _ => eq φ).trans (haar_const _)
    simpa only [e, Nat.cast_zero, zero_mul, sub_zero] using hc 0 .zero
  | succ n ih =>
    have local_bound (i φ w) (hw : CartInt w) (hne : w ≠ 0) (hm : mode f i w φ ≠ 0) :
        Price 0 w ∧ Price (p - n * Jj) (mode f i w φ) := by
      have tr (k) (hk : Label k) (ne : coeff (demod f i w) k ≠ 0) :
          (Price 0 w ∧ Price 0 k) ∧ Price p (coeff (demod f i w) k) :=
        let ⟨l,hl,e,h,g⟩ := of_coeff_ne hf hp hw hk ne
        ⟨g (hs l hl h), e.symm ▸ hc l hl⟩
      -- Apply the induction at a price on contributing coefficients.
      have T (q) (t : Price 0 w → q = p) : Price (q - n * Jj) (mode f i w φ) := by
        have cq k (hk : Label k) : Price q (coeff (demod f i w) k) := by
          by_cases ne : coeff (demod f i w) k = 0
          · rw [ne]; exact .zero
          · have g := tr k hk ne; rw [t g.1.1]; exact g.2
        have b := ih (demod_lifts hf i w) (demod_per hp i (cartInt_word.mp hw))
          (lower hf hp ho i hw hne) (fun _ hk ne => (tr _ hk ne).1.2) cq φ
        simpa only [zero_add, demod, neg_wave, smul_smul,
          mul_inv_cancel₀ (wave_ne_zero _ _), one_smul] using
          (priceWave (single i w) φ).smul b
      exact ⟨by_contra fun e => hm (zero_of_price fun q => by
        rw [← add_sub_cancel_right q (n * Jj)]
        exact T _ (fun h => (e h).elim)), T _ (fun _ => rfl)⟩
    have oneSite (φ i u) : Price (p - n * Jj) (f (φ + single i u) - f φ) := by
      obtain ⟨v,e⟩ := cover i u
      rw [e]
      simpa [slice, insertWord] using
        fluctuation (sliceL hf i φ) (sliceP hp i φ) (local_bound i φ) v 0
    have delta : Price (p - (n+1 : ℕ) * Jj) (f θ - coeff f 0) := by
      rw [Nat.cast_add, Nat.cast_one, add_one_mul, ← sub_sub, coeff_zero_label]
      simpa only [integralZ_sub, haar_const] using
        price_haar ((LiftsOn.const (f θ)).sub hf) (price_of_single hf oneSite θ)
    rw [← sub_add_cancel (f θ) (coeff f 0)]
    exact delta.add ((hc 0 .zero).mono (sub_le_self _ (by positivity)))

end Inversion
end

/-! ## Frequency tests -/

section

variable [Request] [Design] [Block] [Loom]

structure Good {A R : Type} [Reps A R] [Zero A] [Sub A] (f : Phase → A) : Prop where
  lifts : Lifts f
  per : Per f
  spectral : Spectral f

namespace Good

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {f g : Phase → A}

theorem map {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (h : Good f) (e : A →ₗ[K] B) : Good (fun θ => e (f θ)) :=
  let ⟨_,ho⟩ := h.spectral
  ⟨h.lifts.linear _, h.per.comp e, _, ho.map e⟩

omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem translate (h : Good f) (φ) : Good (fun θ => f (θ+φ)) :=
  let ⟨_,ho⟩ := h.spectral
  ⟨(LiftsOn.id.add (.const φ)).post h.lifts, h.per.translate φ, _, ho.translate φ⟩

theorem sub (h : Good f) (h' : Good g) : Good (fun θ => f θ - g θ) :=
  let ⟨m,hm⟩ := h.spectral
  let ⟨n,hn⟩ := h'.spectral
  ⟨h.lifts.sub h'.lifts, h.per.sub h'.per, max m n,
    (hm.mono (le_max_left ..)).sub (hn.mono (le_max_right ..))⟩

theorem difference (h : Good f) (l) : Good (diff l f) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.translate (single a.1 a.2)).sub ih

section Complex
variable [Module KC A] [IsScalarTower K KC A]

theorem scale (h : Good f) (c : KC) : Good (fun θ => c • f θ) :=
  h.map ((LinearMap.lsmul KC A c).restrictScalars K)

theorem detects [CoeffTheory] (h : Good f) (l) {k} (hk : Label k) :
    coeff (diff l f) k ≠ 0 ↔ coeff f k ≠ 0 ∧
      ∀ s ∈ l, k.wave (single s.1 s.2) ≠ 1 := by
  induction l with
  | nil => exact (and_iff_left (by simp)).symm
  | cons s l ih =>
    have smul (c : KC) (x : A) : c • x - x = (c-1) • x := by rw [sub_smul, one_smul]
    have d := h.difference l
    rw [show diff (s :: l) f = fun θ => _ - _ from rfl,
      coeff_sub, coeff_translate d.lifts d.per hk,
      smul, smul_ne_zero_iff, sub_ne_zero, List.forall_mem_cons, ih]
    exact and_left_comm

theorem few [DotTheory] [CoeffTheory] (h : Good f) {n} (ho : Order n f)
    (k) (hk : Label k) (ne : coeff f k ≠ 0) : AtMost n k := by
  by_contra hno
  have build (m : ℕ) (hm : m ≤ n+1) :
      ∃ l : List (Site × Word), (l.map Prod.fst).Nodup ∧ l.length = m ∧
        ∀ s ∈ l, k.wave (single s.1 s.2) ≠ 1 := by
    induction m with
    | zero => exact ⟨[], by simp⟩
    | succ m ih =>
      obtain ⟨l,hd,e,g⟩ := ih (by omega)
      have h : ¬ ∀ i, k i ≠ 0 → i ∈ (l.map Prod.fst).toFinset :=
        fun h => hno ⟨_, by rw [List.toFinset_card_of_nodup hd, List.length_map, e]; omega, h⟩
      simp only [List.mem_toFinset] at h
      obtain ⟨i,hn,hi⟩ := not_forall.mp h |>.imp fun _ => Classical.not_imp.mp
      obtain ⟨w,hw⟩ := not_forall.mp (mt wave_single_eq_one.mp hn)
      exact ⟨(i,w) :: l, List.nodup_cons.mpr ⟨hi,hd⟩, by simp [e],
        List.forall_mem_cons.mpr ⟨hw,g⟩⟩
  obtain ⟨l,hd,e,g⟩ := build _ le_rfl
  exact (h.detects l hk).mpr ⟨ne,g⟩ (by rw [funext (ho l hd (by omega)), coeff_zero])

end Complex

variable [SiteTheory] [IntegrationTheory] [FourierTheory]
    [DotTheory] [HaarTheory] [CoeffTheory]

theorem zeroKC {f : Phase → KC} (h : Good f) (hz : ∀ k, Label k → coeff f k = 0) (θ) :
    f θ = 0 := by
  obtain ⟨n,ho⟩ := h.spectral
  refine zero_of_price (fun p => ?_)
  rw [← add_sub_cancel_right p (n * Jj)]
  exact Inversion.price h.lifts h.per ho (fun k hk ne => (ne (hz k hk)).elim)
    (fun _ hk => by rw [hz _ hk]; exact .zero) _

theorem zeroR (h : Good f) (hz : ∀ k, Label k → ¬Signal f k) (θ) : f θ = 0 :=
  probe_ext fun e => by
    rw [map_zero]
    exact (h.map e).zeroKC (fun k hk => by_contra fun ne => hz k hk ⟨e,ne⟩) θ

section Complex
variable [Module KC A] [IsScalarTower K KC A]

theorem zero (h : Good f) (hz : ∀ k, Label k → coeff f k = 0) (θ) : f θ = 0 :=
  h.zeroR (fun k hk s => (signal_complex.mp s).elim (· (hz k hk)) (· (hz _ hk.neg))) θ

theorem eq (h : Good f) (h' : Good g) (he : ∀ k, Label k → coeff f k = coeff g k) :
    f = g :=
  funext fun θ => sub_eq_zero.mp ((h.sub h').zero
    (fun _ hk => by rw [coeff_sub, he _ hk, sub_self]) θ)

theorem order (h : Good f) {n} :
    Order n f ↔ ∀ k, Label k → coeff f k ≠ 0 → AtMost n k := by
  refine ⟨h.few, fun hn l hd hl => (h.difference l).zero fun k hk => by_contra fun ne => ?_⟩
  obtain ⟨gne,g⟩ := (h.detects l hk).mp ne
  obtain ⟨s,hs,hs'⟩ := hn k hk gne
  have sub : (l.map Prod.fst).toFinset ⊆ s := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact hs' _ (fun e => g w hw (wave_single_eq_one.mpr e _))
  have := (Finset.card_le_card sub).trans hs
  rw [List.toFinset_card_of_nodup hd, List.length_map] at this
  exact hl.not_ge this

theorem eigen (h : Good f) {φ} {c : KC} :
    (∀ θ, f (θ+φ) = c • f θ) ↔ ∀ k, Label k → coeff f k ≠ 0 → k.wave φ = c := by
  constructor
  · intro e k hk ne
    have T := coeff_translate h.lifts h.per hk φ
    rw [funext e, coeff_smul] at T
    exact smul_left_injective KC ne T.symm
  · intro e
    apply congrFun
    apply (h.translate φ).eq (h.scale c)
    intro k hk
    rw [coeff_translate h.lifts h.per hk, coeff_smul]
    by_cases ne : coeff f k = 0
    · rw [ne, smul_zero, smul_zero]
    · rw [e k hk ne]

end Complex

theorem orderR (h : Good f) {n} :
    Order n f ↔ ∀ k, Label k → Signal f k → AtMost n k := by
  constructor
  · rintro ho k hk ⟨e,ne⟩
    exact (h.map e).few (ho.map e) k hk ne
  · intro g l hd hn θ
    refine probe_ext fun e => ?_
    rw [map_zero, ← diff_map]
    exact (h.map e).order.mpr (fun k hk ne => g k hk ⟨e,ne⟩) l hd hn θ

theorem eigenR (h : Good f) {φ} {c : K} :
    (∀ θ, f (θ+φ) = c • f θ) ↔ ∀ k, Label k → Signal f k → k.wave φ = c := by
  constructor
  · rintro g k hk ⟨e,ne⟩
    exact (h.map e).eigen.mp (fun θ => by simp only [g, map_smul, ofK_smul]) k hk ne
  · intro g θ
    refine probe_ext fun e => ?_
    rw [map_smul, ← ofK_smul]
    exact (h.map e).eigen.mpr (fun k hk ne => g k hk ⟨e,ne⟩) θ

theorem fixed (h : Good f) {φ} :
    (∀ θ, f (θ+φ) = f θ) ↔ ∀ k, Label k → Signal f k → k.wave φ = 1 := by
  simpa only [one_smul, KC.ofK_one] using h.eigenR (φ := φ) (c := 1)

theorem depends (h : Good f) {s : Set Site} :
    (∀ θ φ : Phase, (∀ i ∈ s, θ i = φ i) → f θ = f φ) ↔
      ∀ k, Label k → Signal f k → ∀ i, k i ≠ 0 → i ∈ s := by
  constructor
  · intro g k hk hg i hi
    by_contra hn
    refine hi (wave_single_eq_one.mp (fun w => h.fixed.mp ?_ k hk hg))
    exact fun _ => g _ _ fun j hj => by
      rw [add_apply, single_ne (show j ≠ i by rintro rfl; contradiction), add_zero]
  · intro g θ φ he
    have e : ∀ k, Label k → Signal f k → k.wave (θ-φ) = 1 := by
      intro k hk hg
      have : k.dot (θ-φ) = 0 := by
        rw [dot_def]
        refine Eq.trans (integralZ_congr ?_) (integralZ_zero _)
        intro i _
        by_cases hi : k i = 0
        · simp [hi]
        · simp [he i (g k hk hg i hi)]
      rw [wave, this, KC.phase_zero]
    simpa only [add_sub_cancel] using h.fixed.mpr e φ

end Good

theorem haar_detect [GenericTheory] [SiteTheory] [IntegrationTheory] [FourierTheory]
    [DotTheory] [HaarTheory] [CoeffTheory]
    {f : Phase → K} (h : Good f) (hp : ∀ θ, 0 ≤ f θ) (hz : integralZ haar f = 0) (θ) :
    f θ = 0 := by
  refine h.zeroR (fun k _ g => ?_) θ
  have hl : Lifts (fun t => (-k).wave t * f t) := (waveL _).mul h.lifts.ofK
  have b := norm_integralZ_le_integralZ_norm (hl.integrableZ haar)
  simp only [KC.abs_mul, abs_wave, KC.abs_ofK, abs_of_nonneg (hp _), one_mul, hz] at b
  exact (KC.abs_pos.mpr (signal_k.mp g)).not_ge b

end

theorem completeness [GenericTheory] [SiteTheory] [IntegrationTheory] [FourierTheory]
    [DotTheory] [HaarTheory] [CoeffTheory] : SparseTheory where
  price_of_coeff := Inversion.price
  zero_of_coeff := fun l p s => Good.zero ⟨l,p,s⟩
  zero_of_no_signal := fun l p s => Good.zeroR ⟨l,p,s⟩
  eq_of_coeff := fun l p s l' p' s' => Good.eq ⟨l,p,s⟩ ⟨l',p',s'⟩
  eigen_iff := fun l p s => Good.eigen ⟨l,p,s⟩
  eigen_iff_signal := fun l p s => Good.eigenR ⟨l,p,s⟩
  atMost_of_coeff := fun l p ho => Good.few ⟨l,p,ho.spectral⟩ ho
  atMost_of_signal := fun l p ho => (Good.orderR ⟨l,p,ho.spectral⟩).mp ho
  order_iff_coeff := fun l p s => Good.order ⟨l,p,s⟩
  order_iff_signal := fun l p s => Good.orderR ⟨l,p,s⟩
  depends_iff := fun l p s => Good.depends ⟨l,p,s⟩
  zero_of_haar_zero := fun l p s => haar_detect ⟨l,p,s⟩

/-! ## The stain test for interactions -/

namespace Stain

variable [Request] [Design] [Block] [Loom]
section

variable {A B : Type} [AddCommGroup A] [Module KC A] [AddCommGroup B] [Module KC B]
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Module KC C] (e : A →ₗ[KC] B →ₗ[KC] C) (k : Phase)

@[expose] def blur (f : Phase → A) (g : Phase → B) (φ : Phase) : C :=
  coeff (fun θ => e (f (φ + θ)) (g θ)) k

variable {f : Phase → A} (g : Phase → B)

theorem zero : blur e k f g 0 = coeff (fun θ => e (f θ) (g θ)) k := by simp [blur]

theorem per (h : Per f) : Per (blur e k f g) :=
  fun _ _ hk => coeff_congr (fun _ _ => by rw [add_right_comm, h _ _ hk]) _

theorem order {n} (h : Order n f) : Order n (blur e k f g) :=
  Order.integralZ (μ := haar)
    (f := fun θ φ => (-k).wave θ • e (f (φ + θ)) (g θ)) fun θ _ =>
      (h.translate θ).map ((LinearMap.lsmul KC C _).comp (e.flip (g θ)))

end
section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Module KC A] [IsScalarTower K KC A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
  [Module KC C] [IsScalarTower K KC C]
  [CoeffTheory] {X U : Type} [Reps X U]
  (e : A →ₗ[KC] B →ₗ[KC] C) (k : Phase)

theorem lifts {s : Set X} {f : X → Phase → A} {g : X → Phase → B}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ Set.univ)) :
    LiftsOn (fun p : X × Phase => blur e k (f p.1) (g p.1) p.2) (s ×ˢ Set.univ) :=
  liftsOn_coeff
    ((hf.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.add LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1,trivial⟩)).bilinear_c
      (hg.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1,trivial⟩)) e)
    (.const k)

theorem lifts' {f} {g} (hf : Lifts f) (hg : Lifts g) : Lifts (blur e k f g) :=
  liftsOn_coeff (((LiftsOn.id.fst.add LiftsOn.id.snd).post hf).bilinear_c
    (LiftsOn.id.snd.post hg) e) (.const k)

variable [DotTheory] [HaarTheory]

include T

theorem interaction {f} {g} (hf : Lifts f) (hp : Per f) (hg : Lifts g)
    {l} (hl : Label l) :
    coeff (blur e k f g) l = e (coeff f l) (coeff g (k-l)) := by
  have h : Lifts (fun p : Phase × Phase =>
      (-k).wave p.1 • e (f (p.2+p.1)) (g p.1)) :=
    (LiftsOn.id.fst.post (waveL _)).csmul
      (((LiftsOn.id.snd.add LiftsOn.id.fst).post hf).bilinear_c (LiftsOn.id.fst.post hg) e)
  rw [map_coeff]
  refine (coeff_integralZ (μ := haar)
    (f := fun θ φ => (-k).wave θ • e (f (φ + θ)) (g θ)) (h.restrict _) l).trans
    (integralZ_congr fun θ _ => ?_)
  have E : coeff (fun φ => e (f (φ+θ)) (g θ)) l =
      l.wave θ • e (coeff f l) (g θ) := by
    simpa only [coeff_translate hf hp hl, map_smul, LinearMap.flip_apply] using
      (map_coeff (fun φ => f (φ+θ)) l (e.flip (g θ))).symm
  rw [coeff_smul, E, smul_smul, show -(k-l) = -k+l by abel, add_wave]

variable [SparseTheory]

theorem test {f} {g} (hf : Lifts f) (hp : Per f) (hs : Spectral f) (hg : Lifts g)
    (ne : coeff (fun θ => e (f θ) (g θ)) k ≠ 0) :
    ∃ l, Label l ∧ e (coeff f l) (coeff g (k-l)) ≠ 0 := by
  by_contra! h
  obtain ⟨n,ho⟩ := hs
  exact ne ((zero e k g).symm.trans (zero_of_coeff (lifts' e k hf hg)
    (per e k g hp) (order e k g ho).spectral
    (fun l hl => (interaction e k hf hp hg hl).trans (h l hl)) 0))

theorem integral [GenericTheory] {μ : MeasureZ X} [μ.Finite]
    {f : X → Phase → A} {g : X → Phase → B} {n : ℕ}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ))
    (hp : ∀ x ∈ μ.set, Per (f x))
    (ho : ∀ x ∈ μ.set, Order n (f x))
    (ne : (∫ᶻ x, coeff (fun θ => e (f x θ) (g x θ)) k ∂μ) ≠ 0) :
    ∃ l, Label l ∧ (∫ᶻ x, e (coeff (f x) l) (coeff (g x) (k-l)) ∂μ) ≠ 0 := by
  by_contra! h
  let b x := blur e k (f x) (g x)
  have bl := lifts e k hf hg
  have li : Lifts (fun φ => ∫ᶻ x, b x φ ∂μ) :=
    .integralZ_finite (bl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
      (fun _ h => ⟨h.2,trivial⟩))
  refine ne ((integralZ_congr fun _ _ => (zero e k _).symm).trans
    (zero_of_coeff li
      (Per.integralZ (f := b) (fun _ h => per _ _ _ (hp _ h)))
      (Order.integralZ (f := b) (fun _ h => order _ _ _ (ho _ h))).spectral
      (fun l hl => ?_) 0))
  rw [coeff_integralZ bl, ← h l hl]
  exact integralZ_congr fun x hx => interaction e k
    (hf.comp ((LiftsOn.const x).pair .id) (fun _ _ => ⟨hx,trivial⟩))
    (hp x hx)
    (hg.comp ((LiftsOn.const x).pair .id) (fun _ _ => ⟨hx,trivial⟩)) hl

end

variable [DotTheory] [HaarTheory] [CoeffTheory] [SparseTheory]

theorem mul {f g : Phase → KC} (hf : Lifts f) (hp : Per f) (hs : Spectral f)
    (hg : Lifts g) {k} (hk : Label k) (ne : coeff (fun θ => f θ * g θ) k ≠ 0) :
    ∃ a b, Label a ∧ Label b ∧ a+b = k ∧ coeff f a ≠ 0 ∧ coeff g b ≠ 0 :=
  let ⟨_,ha,n⟩ := test (LinearMap.mul KC KC) k hf hp hs hg ne
  ⟨_,_,ha,hk.sub ha, add_sub_cancel .., mul_ne_zero_iff.mp n⟩

theorem real {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {C : Type} [AddCommGroup C] [Module K C] {f : Phase → A} {g : Phase → B}
    (hf : Lifts f) (hp : Per f) (hs : Spectral f) (hg : Lifts g)
    {k} (hk : Label k) (e : A →ₗ[K] B →ₗ[K] C)
    (ne : Signal (fun θ => e (f θ) (g θ)) k) :
    ∃ a b, Label a ∧ Label b ∧ a+b = k ∧ Signal f a ∧ Signal g b := by
  obtain ⟨p,hn⟩ := ne
  let := Fintype.ofFinite (Cart.Index A)
  dsimp only at hn
  let r i := p.comp (e (Cart.unit i))
  have eq θ : p (e (f θ) (g θ)) = ∑ i : Cart.Index A, probe (A := A) i (f θ) * r i (g θ) := by
    have t := Cart.sum_coord (f θ)
    simpa only [map_sum, map_smul, KC.smul_def] using!
      (congrArg (p.comp (e.flip (g θ))) t.symm)
  rw [funext eq, coeff_sum] at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have j := Good.map (f := f) ⟨hf,hp,hs⟩ (probe i)
  obtain ⟨a,b,ha,hb,h,na,nb⟩ :=
    mul j.lifts j.per j.spectral (hg.linear (r i)) hk hi
  exact ⟨a,b,ha,hb,h,⟨_,na⟩,_,nb⟩

end Stain

theorem stains [GenericTheory] [DotTheory] [HaarTheory] [CoeffTheory] [SparseTheory] :
    StainTheory where
  stain_coeff := fun hf hp hg e k _ hl => by
    rw [← Stain.interaction e k hf hp hg hl]
    exact coeff_congr (fun _ _ => coeff_congr (fun _ _ => by simp only [add_comm]) _) _
  stain := fun hf hp hs hg k e => Stain.test e k hf hp hs hg
  stain_mul := Stain.mul
  stain_signal := Stain.real
  stain_integralZ := fun hf hg hp ho k e => Stain.integral e k hf hg hp ho

/-! ## Differentiation and limits -/

namespace Move
variable [Request] [Design] [Block] [Loom]

theorem waveD [DotTheory] [ElemTheory] (k θ v) :
    HasDifZ (wave k) θ v (KC.I * k.dot v * k.wave θ) := by
  have h : HasDifZ (dot k) θ v (dot k v) := fun _ => ⟨0, fun t _ ht => by
    rw [dot_add, dot_smul, add_sub_cancel_left, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht,
      one_mul, sub_self]
    exact .zero⟩
  rw [mul_comm _ (k.wave θ), ← mul_assoc]
  exact h.phase

section
variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
variable {n : ℕ} {g : Phase → A}

theorem limit {f : ℕ → Phase → A}
    (h : ∀ j, Order n (f j)) (c : ∀ θ, Convs (fun j => f j θ) (g θ)) : Order n g := by
  have r l θ : Convs (fun j => diff l (f j) θ) (diff l g θ) := by
    induction l generalizing θ with
    | nil => exact c θ
    | cons _ _ ih => exact LimZ.sub (ih _) (ih θ)
  intro l hd hn θ
  have e := r l θ
  simp only [fun j => h j l hd hn θ] at e
  exact e.uniq (.const _)

variable [Module K A] {f : Phase → A}

theorem per (h : Per f) (v) : Per (fun θ => difZ f θ v) := by
  intro θ k hk
  dsimp only
  rw [← difZ_line, ← difZ_line (x := θ)]
  exact congrArg (fun g => difZ g 0 1) (funext fun _ => by rw [add_right_comm, h _ _ hk])

theorem order {v} (h : Order n f) (d : ∀ θ, HasDifZ f θ v (g θ)) : Order n g := by
  have r l θ : HasDifZ (diff l f) θ v (diff l g θ) := by
    induction l generalizing θ with
    | nil => exact d θ
    | cons a l ih =>
      have ht : HasDifZ (fun θ => diff l f (θ + single a.1 a.2)) θ v
          (diff l g (θ + single a.1 a.2)) :=
        (ih _).congr_line (Filter.Eventually.of_forall fun _ => by rw [add_right_comm])
      exact ht.sub (ih θ)
  intro l hd hn θ
  have e := r l θ
  rw [funext (h l hd hn)] at e
  exact e.uniq (.const _)

end

section
variable [HaarTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {f g : Phase → A} {v : Phase}

theorem haarD (hf : Lifts f) (hp : Per f) (hg : Lifts g)
    (d : ∀ θ, HasDifZ f θ v (g θ)) : integralZ haar g = 0 := by
  -- Differentiate an invariant integral.
  have h : HasDifZ (fun t : K => ∫ᶻ θ, f (θ + t • v) ∂haar) 0 1
      (∫ᶻ θ, g (θ + (0:K) • v) ∂haar) := by
    have l : LiftsOn (fun p : K × Phase => p.2 + p.1 • v) (Set.univ ×ˢ haar.set) :=
      LiftsOn.id.snd.add (LiftsOn.id.fst.smul (.const v))
    refine hasDifZ_integralZ .univ (l.post hf)
      (g := fun t θ => g (θ + t • v)) (l.post hg)
      (fun _ _ _ _ => (d _).congr_line ?_)
    exact Filter.Eventually.of_forall fun _ => by
      simp only [smul_eq_mul, mul_one, add_smul, add_assoc]
  simp only [haar_translate hf hp, zero_smul, add_zero] at h
  exact h.uniq (.const _)

variable [DotTheory] [ElemTheory] [Module KC A] [IsScalarTower K KC A]

theorem coeffD (hf : Lifts f) (hp : Per f) (hg : Lifts g)
    (d : ∀ θ, HasDifZ f θ v (g θ)) {k} (hk : Label k) :
    coeff g k = (KC.I * k.dot v) • coeff f k := by
  have lw := waveL (-k)
  have h (θ) : HasDifZ (fun θ => (-k).wave θ • f θ) θ v
      ((KC.I * (-k).dot v) • ((-k).wave θ • f θ) + (-k).wave θ • g θ) := by
    rw [smul_smul]
    exact (waveD _ _ _).bilinear (d θ) ((LinearMap.lsmul KC A).restrictScalars₁₂ K K)
  have z := haarD (lw.csmul hf) (hk.neg.per_wave.smul hp)
    (((LiftsOn.const _).csmul (lw.csmul hf)).add (lw.csmul hg)) h
  rw [integralZ_add, integralZ_csmul, neg_dot, KC.ofK_neg, mul_neg, neg_smul, neg_add_eq_zero] at z
  exact z.symm

end

/-! ## Arc criterion -/

section
variable [SpaceTheory] [CoeffTheory] [SparseTheory] [ArcTheory]

/-- Interpolate in the family of coefficient arcs and transfer the
error. The family is uniformly bounded in the price sense, pointwise
in the arc parameter. -/
theorem interpolate {f : K → Phase → KC} {n : ℕ}
    (l : ∀ t ∈ delta, Lifts (f t)) (p : ∀ t ∈ delta, Per (f t))
    (o : ∀ t ∈ delta, Order n (f t))
    (s : ∀ t ∈ delta, ∀ k, Label k → coeff (f t) k ≠ 0 → Price 0 k)
    (a : ∀ k, Label k → Arc (fun t => coeff (f t) k)) (θ) :
    Arc (fun t => f t θ) := by
  apply arc_of_linear (f := fun k : {k // Label k} => fun t => coeff (f t) k)
    (fun k => a k k.property)
  · intro t ht
    obtain ⟨r,h⟩ := (p t ht).exists_price (l t ht)
    exact ⟨r,fun _ => price_coeff (l t ht) h _⟩
  intro r
  refine ⟨r + n * Jj, ?_⟩
  intro m t u c ht hu _ h
  let g θ := f t θ - ∑ i, c i • f (u i) θ
  have lg : Lifts g :=
    (l t ht).sub (.sum fun i _ => (LiftsOn.const _).smul (l _ (hu i)))
  have pg : Per g := by
    intro x k hk
    unfold g
    rw [p _ ht x k hk]
    simp only [fun i => p _ (hu i) x k hk]
  have og : Order n g :=
    (o t ht).sub (Order.sum fun i _ =>
      (o _ (hu i)).map (c i • LinearMap.id (R := K) (M := KC)))
  have e k : coeff g k = coeff (f t) k - ∑ i, c i • coeff (f (u i)) k := by
    simp only [g, coeff_sub, coeff_sum, ← ofK_smul, coeff_smul]
  rw [← add_sub_cancel_right r (n * Jj)]
  refine price_of_coeff lg pg og (fun k hk ne => ?_) (fun k hk => by rw [e]; exact h ⟨k,hk⟩) θ
  by_contra he
  have z v (hv : v ∈ delta) : coeff (f v) k = 0 :=
    by_contra fun nz => he (s v hv k hk nz)
  exact ne (by simp [e,z t ht, fun i => z _ (hu i)])

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Module KC A] [IsScalarTower K KC A]
  {f : K → Phase → A}

theorem of_arcs {n : ℕ}
    (l : ∀ t ∈ delta, Lifts (f t)) (p : ∀ t ∈ delta, Per (f t))
    (o : ∀ t ∈ delta, Order n (f t))
    (s : ∀ t ∈ delta, ∀ k, Label k → coeff (f t) k ≠ 0 → Price 0 k)
    (a : ∀ k, Label k → Arc (fun t => coeff (f t) k)) (θ) :
    Arc (fun t => f t θ) := by
  have e (L : A →ₗ[KC] KC) : Arc (fun t => L (f t θ)) := by
    let M := L.restrictScalars K
    refine interpolate (f := fun t θ => L (f t θ)) (fun _ h => (l _ h).linear M)
      (fun _ h => (p _ h).comp L) (fun _ h => (o _ h).map L) ?_ ?_ θ
    · intro t ht k hk ne
      rw [← map_coeff] at ne
      exact s t ht k hk (fun z => ne (by rw [z,map_zero]))
    · intro k hk
      simp only [← map_coeff]
      exact (a k hk).linear M
  exact Cart.arc_iff.mpr fun i => by
    simpa only [re_plus_probe] using (e (plus (probe i))).re

end

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K → Phase → A}
  [DotTheory] [HaarTheory] [IntegrationTheory]

theorem arc_coeff [Module KC A] [IsScalarTower K KC A]
    (l : ∀ t ∈ delta, Lifts (f t))
    (a : ∀ θ, Arc (fun t => f t θ)) (k) :
    Arc (fun t => coeff (f t) k) :=
  arc_integralZ
    (fun θ _ => (a θ).linear ((LinearMap.lsmul KC A _).restrictScalars K))
    (fun _ h => Lifts.integrableZ ((waveL _).csmul (l _ h)) haar)

variable [SpaceTheory] [CoeffTheory] [SparseTheory] [ArcTheory]

theorem moving [Module KC A] [IsScalarTower K KC A] {n : ℕ}
    (l : ∀ t ∈ delta, Lifts (f t)) (p : ∀ t ∈ delta, Per (f t))
    (o : ∀ t ∈ delta, Order n (f t))
    (s : ∀ t ∈ delta, ∀ k, Label k → coeff (f t) k ≠ 0 → Price 0 k)
    (a : ∀ x, Arc (fun t => f t x))
    {θ : K → Phase} (ht : Arc θ) (hc : ∀ t ∈ delta, Price 0 (θ t - θ 0)) :
    Arc (fun t => f t (θ t)) := by
  let F t x := f t (x + θ t)
  have e {t k} (h : t ∈ delta) (hk : Label k) :
      coeff (F t) k = k.wave (θ t) • coeff (f t) k :=
    coeff_translate (l t h) (p t h) hk (θ t)
  suffices Arc (fun t => F t 0) by simpa only [F, zero_add]
  refine of_arcs (f := F) (fun _ h => (LiftsOn.id.add (.const _)).post (l _ h))
    (fun _ h => (p _ h).translate _) (fun _ h => (o _ h).translate _) ?_ ?_ 0
  · intro t h k hk ne
    exact s t h k hk (fun z => ne (by rw [e h hk, z, smul_zero]))
  · intro k hk
    by_cases z : ∀ t ∈ delta, coeff (f t) k = 0
    · exact (Arc.const 0).congr fun t h => by rw [e h hk, z t h, smul_zero]
    push Not at z
    obtain ⟨t,h,ne⟩ := z
    have few := atMost_of_coeff (l t h) (p t h) (o t h) k hk ne
    have aw := few.arc_wave (by simpa using s t h k hk ne) ht hc
    exact (aw.bilinear (arc_coeff l a k) ((LinearMap.lsmul KC A).restrictScalars₁₂ K K)).congr
      fun _ h => (e h hk).symm

theorem movingR {n : ℕ}
    (l : ∀ t ∈ delta, Lifts (f t)) (p : ∀ t ∈ delta, Per (f t))
    (o : ∀ t ∈ delta, Order n (f t))
    (s : ∀ t ∈ delta, ∀ k, Label k → Signal (f t) k → Price 0 k)
    (a : ∀ x, Arc (fun t => f t x))
    {θ : K → Phase} (ht : Arc θ) (hc : ∀ t ∈ delta, Price 0 (θ t - θ 0)) :
    Arc (fun t => f t (θ t)) := by
  have e (L : A →ₗ[K] KC) : Arc (fun t => L (f t (θ t))) :=
    moving (f := fun t x => L (f t x)) (fun _ h => (l _ h).linear L)
      (fun _ h => (p _ h).comp L) (fun _ h => (o _ h).map L)
      (fun _ h _ hk ne => s _ h _ hk ⟨L, ne⟩) (fun x => (a x).linear L) ht hc
  exact Cart.arc_iff.mpr fun i => (e (probe i)).re.congr fun _ _ => KC.ofK_re _

end Move

theorem flow [ArcTheory] [IntegrationTheory] [ElemTheory]
    [SpaceTheory] [DotTheory] [HaarTheory] [CoeffTheory] [SparseTheory] : FlowTheory where
  arc_coeff := Move.arc_coeff
  arc_of_coeff := Move.of_arcs
  arc_shift := Move.movingR
  arc_shift_complex := Move.moving
  hasDifZ_wave := Move.waveD
  haar_hasDifZ := Move.haarD
  coeff_hasDifZ := Move.coeffD
  per_difZ := Move.per
  order_hasDifZ := Move.order
  order_limit := Move.limit

/-! ## Single-site synthesis -/

namespace Paint

variable [Request] [Design] [Block] [Loom]

theorem enclosure [IntegrationTheory] :
    ∃ s, CompactZ s ∧ s ⊆ gridZ.set ∧ ∀ w : Word, IntWord w → Price 0 w → w ∈ s := by
  let b : Word := fun _ => mon (-1)
  refine ⟨_, (gridBoxZ (-b) b).compact_set,
    fun _ h => (mem_gridBoxZ_set.mp h).1, fun w hw hp => ?_⟩
  have h c := abs_le.mp ((hp c).high (show (-1 : ℝ) < 0 by norm_num)).abs_lt_mon.le
  exact mem_gridBoxZ_set.mpr ⟨cartInt_word.mpr hw, fun i => (h i.1).1, fun i => (h i.1).2⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [DotTheory]

@[expose] def term (b : Site → Word → A) (θ : Phase) (i : Site) (w : Word) : A :=
  (single i w).wave θ • b i w

@[expose] def layer (b : Site → Word → A) (θ : Phase) (i : Site) : A :=
  integralZ gridZ (term b θ i)

theorem per (b : Site → Word → A) : Per (render b) :=
  fun _ _ hk => integralZ_congr fun i _ => integralZ_congr fun w hw =>
    congrArg (· • b i w) ((Label.single i (word_mem_gridZ.mp hw)).per_wave _ _ hk)

theorem order (b : Site → Word → A) : Order 1 (render b) :=
  Order.integralZ (f := fun i θ => layer b θ i) fun i _ =>
    Order.integralZ (f := fun w θ => term b θ i w) fun w _ =>
      (AtMost.single i w).order_wave.map (LinearMap.toSpanSingleton KC A (b i w))

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [IsScalarTower K KC A] {b : Site → Word → A}

omit [Module K A] [Prices A] [Arcs A] [Cart A] [DotTheory]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IsScalarTower K KC A] in
theorem support (h : Input b) θ i w (hw : IntWord w) (ne : term b θ i w ≠ 0) :
    Price 0 w :=
  h.bound i w hw (fun e => ne (by rw [term, e, smul_zero]))

section
variable {X S : Type} [Reps X S] {s : Set X}
  {i : X → Site} {θ : X → Phase} {b : X → Site → Word → A}

theorem terms (hi : LiftsOn i s) (ht : LiftsOn θ s)
    (hb : LiftsOn (fun p : X × Word => b p.1 (i p.1) p.2) (s ×ˢ gridZ.set)) :
    LiftsOn (fun p : X × Word => term (b p.1) (θ p.1) (i p.1) p.2) (s ×ˢ gridZ.set) :=
  (((((hi.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd).post
    lifts_single).pair (ht.comp LiftsOn.id.fst (fun _ h => h.1))).post lifts_wave).csmul hb

variable [GenericTheory] [IntegrationTheory]

theorem layers (h : ∀ x ∈ s, Input (b x)) (hi : LiftsOn i s) (ht : LiftsOn θ s)
    (hb : LiftsOn (fun p : X × Word => b p.1 (i p.1) p.2) (s ×ˢ gridZ.set)) :
    LiftsOn (fun x => layer (b x) (θ x) (i x)) s :=
  let ⟨_,hc,hs,hm⟩ := enclosure
  LiftsOn.integralZ (terms hi ht hb)
    ⟨_,hc,hs,fun _ hx _ hw ne =>
      hm _ (word_mem_gridZ.mp hw) (support (h _ hx) _ _ _ (word_mem_gridZ.mp hw) ne)⟩

theorem family [SiteTheory] (h : ∀ x ∈ s, Input (b x))
    (hb : LiftsOn (fun p : X × Site × Word => b p.1 p.2.1 p.2.2)
      {p | p.1 ∈ s ∧ IntWord p.2.2}) :
    LiftsOn (fun p : X × Phase => render (b p.1) p.2) (s ×ˢ Set.univ) :=
  liftsOn_siteZ (layers (b := fun p : (X × Phase) × Site => b p.1.1)
    (fun _ hp => h _ hp.1) LiftsOn.id.snd LiftsOn.id.fst.snd
    (hb.comp (LiftsOn.id.fst.fst.fst.pair
      (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)) (fun _ hp => ⟨hp.1.1,word_mem_gridZ.mp hp.2⟩)))

end

theorem termL (h : Input b) i :
    LiftsOn (fun p : Phase × Word => term b p.1 i p.2) (Set.univ ×ˢ gridZ.set) :=
  terms (b := fun _ => b) (.const _) .id (h.lifts.comp ((LiftsOn.const i).pair LiftsOn.id.snd)
    (fun _ hp => word_mem_gridZ.mp hp.2))

theorem termL' (h : Input b) θ i : LiftsOn (term b θ i) gridZ.set :=
  (termL h i).comp ((LiftsOn.const θ).pair .id) (fun _ hp => ⟨trivial,hp⟩)

variable [GenericTheory] [IntegrationTheory]

theorem layerL (h : Input b) : Lifts (Function.uncurry (layer b)) :=
  layers (b := fun _ => b) (fun _ _ => h) LiftsOn.id.snd LiftsOn.id.fst
    (h.lifts.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)
      (fun _ hp => word_mem_gridZ.mp hp.2))

theorem layerL' (h : Input b) θ : Lifts (layer b θ) :=
  ((LiftsOn.const θ).pair .id).post (layerL h)

variable [SiteTheory]

theorem lifts (h : Input b) : Lifts (render b) :=
  liftsOn_siteZ ((layerL h).restrict _)

theorem price [PriceSMul KC A] (h : Input b) {p} (hp : ∀ i w, IntWord w → Price p (b i w))
    (θ) : Price (p - Jj) (render b θ) := by
  refine price_siteZ (layerL' h θ) (fun i => ?_)
  have pt w (hw : CartInt w) : Price p (term b θ i w) := by
    simpa only [term,zero_add] using
      (priceWave (single i w) θ).smul (hp i w (cartInt_word.mp hw))
  simpa only [min_self, mul_zero, add_zero] using!
    price_gridZ (termL' h θ i) pt (fun w hw => support h θ i w (cartInt_word.mp hw))

theorem arc {b : K → Site → Word → A} (h : ∀ t ∈ delta, Input (b t))
    (a : ∀ i w, IntWord w → Arc (fun t => b t i w)) θ :
    Arc (fun t => render (b t) θ) := by
  refine arc_integralZ (f := fun t => layer (b t) θ) (fun i _ => ?_)
    (fun t ht => (layerL' (h t ht) θ).integrableZ siteZ)
  exact arc_integralZ (f := fun t => term (b t) θ i)
    (fun w hw => (a i w (word_mem_gridZ.mp hw)).linear
      ((LinearMap.lsmul KC A _).restrictScalars K))
    (fun t ht => (termL' (h t ht) θ i).integrable_gridZ
      ⟨_,fun w hw => support (h t ht) θ i w (cartInt_word.mp hw)⟩)

variable [HaarTheory]

section
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

/-- Test a synthesis under Haar. -/
theorem test (h : Input b) (e : Phase → A →ₗ[K] C)
    (he : Lifts (fun p : Phase × A => e p.1 p.2)) :
    (∫ᶻ θ, e θ (render b θ) ∂haar) =
      ∫ᶻ i, (∫ᶻ w, (∫ᶻ θ, e θ (term b θ i w) ∂haar) ∂gridZ) ∂siteZ := by
  have l := (LiftsOn.id.fst.pair (layerL h)).post he
  change (∫ᶻ θ, e θ (integralZ siteZ (layer b θ)) ∂haar) = _
  simp only [map_integralZ]
  rw [integralZ_swap_finite (l.restrict _)]
  refine integralZ_congr fun i _ => ?_
  simp only [layer, map_integralZ]
  refine integralZ_swap
    ((LiftsOn.id.fst.pair ((termL h i).mono
      (fun _ hp => ⟨trivial,hp.2⟩))).post he) ?_
  obtain ⟨_,hc,hs,hm⟩ := enclosure
  refine ⟨_, haar.compact_set.prod hc, fun _ hp => ⟨hp.1,hs hp.2⟩, ?_⟩
  rintro ⟨θ,w⟩ hp ne
  have hw := word_mem_gridZ.mp hp.2
  exact ⟨hp.1, hm _ hw (support h θ i w hw (fun z => ne (show e θ _ = 0 by rw [z, map_zero])))⟩

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B]

include T in
theorem pair (h : Input b) {g : Phase → B} (hg : Lifts g) (e : A →ₗ[K] B →ₗ[K] C)
    (label : Phase → Phase)
    (he : ∀ k θ a y, e (k.wave θ • a) y = e a ((-(label k)).wave θ • y)) :
    (∫ᶻ θ, e (render b θ) (g θ) ∂haar) =
      ∫ᶻ i, (∫ᶻ w, e (b i w) (coeff g (label (single i w))) ∂gridZ) ∂siteZ :=
  (test h (fun θ => e.flip (g θ)) ((LiftsOn.id.fst.post hg).bilinear LiftsOn.id.snd e.flip)).trans
    (integralZ_congr fun i _ => integralZ_congr fun w _ =>
      (integralZ_congr fun θ _ => he (single i w) θ _ _).trans
        (map_integralZ haar _ (e (b i w))).symm)

end

variable [CoeffTheory]

theorem spectrum (h : Input b) {k} (hk : Label k) :
    coeff (render b) k =
      ∫ᶻ i, if single i (k i) = k then b i (k i) else 0 ∂siteZ := by
  let e θ := (LinearMap.lsmul KC A ((-k).wave θ)).restrictScalars K
  refine (test h e ((LiftsOn.id.fst.post (waveL _)).csmul LiftsOn.id.snd)).trans
    (integralZ_congr fun i _ => ?_)
  have t w (hw : IntWord w) : (∫ᶻ θ, e θ (term b θ i w) ∂haar) =
      if single i w = k then b i w else 0 := by
    change coeff (fun θ => (single i w).wave θ • b i w) k = _
    rw [coeff_smul_const, coeff_wave (.single i hw) hk]
    split <;> simp [*]
  refine (gridZ_eq_single (cartInt_word.mpr (hk i)) (fun w hw hn => ?_)).trans (t _ (hk i))
  exact (t _ (cartInt_word.mp hw)).trans
    (ite_eq_right (fun e => hn (by rw [← e, single_same])))

theorem singleCoeff (h : Input b) (i) {w} (hw : IntWord w) :
    coeff (render b) (single i w) = b i w := by
  rw [spectrum h (.single i hw), siteZ_single i]
  · rw [single_same, ite_eq_left rfl]
  · intro j hj
    simp [single_ne hj, h.zero]

theorem coeffNe (h : Input b) {k} (hk : Label k) (ne : coeff (render b) k ≠ 0) :
    ∃ i w, IntWord w ∧ k = single i w ∧ b i w ≠ 0 := by
  by_contra! hz
  rw [spectrum h hk] at ne
  refine ne ((integralZ_congr (fun i _ => ?_)).trans (integralZ_zero _))
  split
  · exact hz i _ (hk i) (Eq.symm ‹_›)
  · rfl

end Paint

theorem synthesis [GenericTheory] [IntegrationTheory] [SiteTheory]
    [DotTheory] [HaarTheory] [CoeffTheory] : RenderTheory where
  per_render := Paint.per
  order_render := Paint.order
  lifts_render := Paint.lifts
  liftsOn_render := Paint.family
  price_render := fun h hp => Paint.price h hp
  arc_render := Paint.arc
  coeff_render_single := Paint.singleCoeff
  coeff_render_ne := Paint.coeffNe
  pair_render := fun h _ hg e he =>
    Paint.pair h hg e (fun k => -k) (fun _ _ _ _ => by rw [neg_neg, he])
  pair_render_conj := fun h _ hg e he =>
    Paint.pair h hg e (fun k => k) (fun _ _ _ _ => by rw [he, waveBar])

/-! ## Reindexing invariance -/

namespace Re

variable [Request] [Design] [Block] [Loom]
variable (e : Site ≃ Site) (he : Lifts e)

theorem lifts : Lifts (reindex e he) :=
  (Phase.liftsOn_iff _ _).mpr ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post he)).post lifts_eval)

theorem surj [SiteTheory] : Function.Surjective (reindex e he) :=
  fun θ => ⟨reindex e.symm (lifts_site_symm he) θ, Phase.ext fun _ => by simp⟩

theorem add (θ φ) : reindex e he (θ+φ) = reindex e he θ + reindex e he φ :=
  Phase.ext fun _ => rfl

theorem label {k} : Label (reindex e he k) ↔ Label k :=
  (e.surjective.forall (p := fun i => IntWord (k i))).symm

theorem spike i w :
    reindex e he (single i w) = single (e.symm i) w :=
  Phase.ext fun _ => by simp [single_apply, e.eq_symm_apply]

theorem per {A : Type} {f : Phase → A} (h : Per f) : Per (fun θ => f (reindex e he θ)) :=
  fun θ _ hk => h (reindex e he θ) _ ((label e he).mpr hk)

theorem order {A : Type} [Zero A] [Sub A] {n} {f : Phase → A} (h : Order n f) :
    Order n (fun θ => f (reindex e he θ)) := by
  let g (p : Site × Word) := (e.symm p.1, p.2)
  have u l θ : diff l (fun θ => f (reindex e he θ)) θ =
      diff (l.map g) f (reindex e he θ) := by
    induction l generalizing θ with
    | nil => rfl
    | cons p l ih =>
      rw [diff, ih, ih, add, spike]
      rfl
  intro l hd hn θ
  rw [u]
  apply h
  · rw [List.map_map, show Prod.fst ∘ g = e.symm ∘ Prod.fst from rfl, ← List.map_map]
    exact hd.map e.symm.injective
  · simpa

variable [SiteTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : Phase → A}

theorem integral [HaarTheory] (l : Lifts f) (p : Per f) :
    (∫ᶻ θ, f (reindex e he θ) ∂haar) = integralZ haar f :=
  haar_comp (lifts ..) (add e he) (surj e he) l p (per e he p)

variable [GenericTheory] [DotTheory] [Module KC A] [IsScalarTower K KC A]

theorem dot' k θ : dot (reindex e he k) (reindex e he θ) = dot k θ := by
  rw [dot_def,dot_def]
  exact integral_siteZ_reindex _ e (D.lifts k θ) he

theorem coeff' [HaarTheory] (l : Lifts f) (p : Per f) {k} (hk : Label k) :
    coeff (fun θ => f (reindex e he θ)) k = coeff f (reindex e he k) := by
  refine Eq.trans (integralZ_congr (fun _ _ => ?_))
    (integral e he ((waveL _).csmul l) (((label e he).mpr hk).neg.per_wave.smul p))
  rw [neg_wave, neg_wave, wave, wave, dot']

theorem render' [IntegrationTheory] {b : Site → Word → A} (h : Input b) (θ) :
    render (fun i => b (e i)) (reindex e he θ) = render b θ := by
  refine Eq.trans (integralZ_congr (fun i _ => integralZ_congr (fun w _ => ?_)))
    (integral_siteZ_reindex _ e (Paint.layerL' h θ) he)
  simp [Paint.term, wave, single_dot]

end Re

theorem invariance [GenericTheory] [SiteTheory] [IntegrationTheory]
    [DotTheory] [HaarTheory] : ReindexTheory where
  lifts_reindex := fun e he => Re.lifts e he
  surjective_reindex := fun e he => Re.surj e he
  reindex_label := fun e he => Re.label e he
  reindex_single := fun e he => Re.spike e he
  dot_reindex := fun e he => Re.dot' e he
  haar_reindex := fun e he => Re.integral e he
  coeff_reindex := fun e he => Re.coeff' e he
  per_reindex := fun e he => Re.per e he
  order_reindex := fun e he => Re.order e he
  render_reindex := fun e he => Re.render' e he

/-! ## Bundle -/

theorem torus [SpaceTheory] [DotTheory] [HaarTheory] [CoeffTheory] [SparseTheory]
    [StainTheory] [FlowTheory] [RenderTheory] [ReindexTheory] : TorusTheory :=
  ⟨‹_›,‹_›,‹_›,‹_›,‹_›,‹_›,‹_›,‹_›,‹_›⟩

end

open ADS.Wave.GridTorus in
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] completeness stains flow synthesis invariance torus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.GridTorus
