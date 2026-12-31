module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Palette
import OAI.Analysis.AsymptoticField.MultiPCF
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param

/-!
# Tuning in

Use the pitch hypothesis (local phase description of the launch signal)
to place the spool signal in a thread.

* On a cell there are fixed phases and allowed additive modulations.
  Take Fourier series in the angles. With any velvet cutoff, the cell-fold
  of the signal lies in the saturation for these modulations.
* Make all those choices, non-uniformly in the cell. Aggregate to a global
  zone-fold using a sliding bell. Only the integrand actually aggregated
  needs joint NI and boundedness.

Finally package resonance: period, support, and the curl formula.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.WaveMatch

open LaunchDepth Analysis.AsymptoticField Asymptotic.Wind MovingDomain Set Filter Function
open scoped Topology FastCol Matrix

variable [Scale]

public section

/-- A planar vertical copotential on the spool, qualifying for
the Tail comparison. -/
structure Signal (L : ℝ) (f : Bool → AsymptoticVector3 → 𝓡) : Prop where
  band : ∃ r M, ∀ b, LaunchDepth.Band r (f b) M
  inner (b) : LaunchDepth.InTube (f b) (1 / 2)
  curl (b x) : ‖spin (f b) x‖ ≤ L⁻¹ ^ 24
  lace (b) : ∃ T : LaunchDepth.Thread, T.has (f b)

/-- Active spool curls come exactly from the address formula,
with the requisite Piola map. -/
structure Echo (a : Address) (P : AsymptoticVector3 → 𝓡)
    (f : Bool → AsymptoticVector3 → 𝓡) : Prop where
  value (b) {p} : p ∈ a.zone b →
    RegularAt (a.q b) p ∧ a.q b p ∈ strip (1 / 2) ∧
    let J := jacobianWithin univ (a.q b) p
    spin (f b) (a.q b p) = J.det⁻¹ • (J *ᵥ spin P p)
  source (b) {x} : spin (f b) x ≠ 0 →
    ∃ p ∈ a.zone b, spin P p ≠ 0 ∧ Same (a.q b p) x

end

/-! ## Bounded NI families of folds -/

variable {R : Room} {M : ℝ}

namespace Cell

lemma isum_fold (C : Cell R) {G : Palette}
    {g : 𝓡 → AsymptoticVector3 → 𝓡} {f : AsymptoticVector3 → 𝓡} {a b : 𝓡}
    (n : NearlyInternalOn (uncurry g) (irange a b ×ˢ C.S))
    (s : Inset (irange a b ×ˢ C.S) ((irange a b ×ˢ C.S) ∩ support (uncurry g)))
    (h : ∀ x ∈ irange a b, Sat G (C.fold (g x)))
    (e : ∀ p ∈ C.S, isum a b (fun x => g x p) = f p) :
    Sat G (C.fold f) := by
  obtain ⟨n, ⟨_, bound⟩, _⟩ := R.family C.here C.isOpen n s
  refine (Sat.aggregate (f := R.batch C.S g) (.step a b) h n bound).congr fun x => ?_
  change isum a b (fun y => C.fold (g y) x) = _
  by_cases hx : x ∈ C.spindle
  · obtain ⟨p, hp, r⟩ := hx
    simp_rw [C.value hp r]
    exact e p hp
  · simp_rw [C.zero hx]
    exact isum_zero a b

/-! ## Cell rails from pitch -/

/-- A good choice of modulations, guaranteeing acceptance of the
cell-fold against all cutoffs. -/
def Plays (C : Cell R) (M : ℝ) (P : AsymptoticVector3 → 𝓡) (s : Set (AsymptoticVector3 → 𝓡)) : Prop :=
  C.Good M s ∧ ∀ L : Rails R M, L.Z C = s →
    ∀ b : AsymptoticVector3 → 𝓡, C.Velvet b → L.sat (C.fold (fun p => b p * P p))

variable (C : Cell R) {P : AsymptoticVector3 → 𝓡}

lemma slow_plays (n : NearlyInternalOn P C.S) (r : RigOn P C.S) : C.Plays M P ∅ := by
  refine ⟨⟨by simp, by simp, by simp⟩, fun L _ b v => ?_⟩
  have w : C.Velvet (fun p => b p * P p) :=
    v.smul n r
  exact L.env ⟨w.width, w.leaf⟩

private lemma scaled {f : AsymptoticVector3 → 𝓡} (r : RegularOn f C.S)
    (s : OkSlope R.d R.H M C.S (cgrad univ f)) {a : 𝓡} (ha : ‖a‖ = 1) :
    C.PitchBound (a • f) R.H (R.d ^ 2) ∨ ∃ F ≤ M, C.Fast (a • f) F := by
  have grad_scale (p) : cgrad univ (a • f) p = a • cgrad univ f p := cgrad_smul_post f a p
  have aux h z (b : C.PitchBound f h z) : C.PitchBound (a • f) h z := by
    refine ⟨(RegularOn.const a).smul r, fun p hp => ?_⟩
    obtain ⟨u, v⟩ := b.bounds _ hp
    simp only [Function.comp_def, grad_scale, map_smul, Pi.smul_apply]
    exact ⟨((JetBound.const a).smul u).mono (by rw [ha, one_mul]),
      ((JetBound.const a).smul v).mono (by rw [ha, one_mul])⟩
  rcases s with s | ⟨F, ⟨h, m⟩, b, g⟩
  · exact .inl (aux _ _ ⟨r, s⟩)
  refine .inr ⟨F, m, h, aux _ _ ⟨r, b⟩, fun p hp => ?_⟩
  rw [grad_scale, map_smul, norm_smul, ha, one_mul, g _ hp]

section

open MultiPCF

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (φ : AsymptoticVector3 → ι → 𝓡) (Z : ι → AddSubgroup 𝓡) (f : AsymptoticVector3 × (ι → 𝓡) → 𝓡)

def note (k : ι → 𝓡) : AsymptoticVector3 → 𝓡 := (2 * cpi) • (fun p => k ⬝ᵥ φ p)

def notes : Set (AsymptoticVector3 → 𝓡) :=
  note φ '' {k | (∀ i, k i ∈ cInt) ∧ ∀ i, k i ∈ Z i}

def harmonic (k : ι → 𝓡) p := mpcf (fun x => f (p, x)) k

def component (k : ι → 𝓡) p := cchar 1 1 (k ⬝ᵥ φ p) * harmonic f k p

variable {φ Z f}
variable (t : Pitch R.d R.H M C.S φ Z)
variable (u : InTune R.d R.H C.S Z f)

include t in
omit [DecidableEq ι] in
lemma notes_good : C.Good M (notes φ Z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, ⟨h, z⟩, rfl⟩ _ ⟨l, ⟨g, w⟩, rfl⟩
    exact ⟨k + l, ⟨fun i => add_mem (h i) (g i), fun i => add_mem (z i) (w i)⟩,
      funext fun p => by simp [note, add_dotProduct, mul_add]⟩
  · rintro _ ⟨k, ⟨h, z⟩, rfl⟩
    exact ⟨-k, ⟨fun i => neg_mem (h i), fun i => neg_mem (z i)⟩,
      funext fun p => by simp [note]⟩
  · rintro _ ⟨k, ⟨h, z⟩, rfl⟩
    refine C.scaled ?_ (t.slope k h z) (by simp)
    exact RegularOn.sum fun i _ => (RegularOn.const (k i)).mul (t.reg.apply i)

include u

lemma harmonic_spec (k) :
    NearlyInternalOn (harmonic f k) C.S ∧ RigOn (harmonic f k) C.S := by
  obtain ⟨A, h⟩ := u.amp
  have r : RegularOn (harmonic f k) C.S :=
    RegularOn.mpcf (f := fun p x => f (p, x)) u.reg.ofReal (RegularOn.const _) C.isOpen
  exact ⟨r.ni, C.rig r (fun p hp => JetBound.mpcf (f := fun p x => f (p, x))
    u.reg.ofReal C.isOpen hp (fun x => (h _ hp x).ofReal) k)⟩

lemma slice_ni {p} (hp : p ∈ C.S) : NearlyInternal (fun x => (f (p, x) : 𝓒)) :=
  u.reg.ni.ofReal.comp ((NearlyInternalOn.const p).prod .id) fun _ _ => ⟨hp, trivial⟩

lemma harmonic_mute (k : ι → 𝓡) (hk : ∀ i, k i ∈ cInt) (h : ¬ ∀ i, k i ∈ Z i)
    (p) (hp : p ∈ C.S) : harmonic f k p = 0 :=
  let ⟨i, hi⟩ := not_forall.mp h
  mpcf_eq_zero (C.slice_ni u hp) k i fun x => u.spectrum p hp x i _ (hk i) hi

lemma cast_component (L : Rails R M) (s : L.Z C = notes φ Z)
    (k : ι → 𝓡) (hk : ∀ i, k i ∈ cInt)
    {b : AsymptoticVector3 → 𝓡} (v : C.Velvet b) :
    L.sat (C.fold (fun p => b p * cre (component φ f k p))) := by
  by_cases hz : ∀ i, k i ∈ Z i
  · obtain ⟨n, r⟩ := C.harmonic_spec u k
    have w : C.Velvet (fun p => b p • harmonic f k p) :=
      v.smul n r
    have mem : note φ k ∈ L.Z C := s.symm ▸ (show note φ k ∈ notes φ Z from ⟨k, ⟨hk, hz⟩, rfl⟩)
    refine (L.play mem w).congr fun x => ?_
    by_cases hx : x ∈ C.spindle
    · obtain ⟨p, hp, e⟩ := hx
      have h : cchar 1 1 (k ⬝ᵥ φ p) = wave (note φ k p) := by simp [cchar, note]
      rw [C.value hp e, pvalue hp e, component, h, smul_mul_assoc, map_smul,
        smul_eq_mul, mul_comm (harmonic f k p)]
    · rw [pzero hx, C.zero hx, map_zero]
  · refine (L.const 0).congr fun x => ?_
    by_cases hx : x ∈ C.spindle
    · obtain ⟨p, hp, e⟩ := hx
      rw [C.value hp e, component, C.harmonic_mute u k hk hz p hp, mul_zero, map_zero, mul_zero]
    · rw [C.zero hx]

include t

/-- The harmonics can be many, so we need uniformity in the index.
The box enumerator `encode` lets us sum them jointly on an integer interval. -/
lemma component_ni {N} (hn : N ∈ cInt) (hn0 : 0 ≤ N) (a) :
    NearlyInternalOn (fun q => component φ f (encode N q.1) q.2) (irange 0 a ×ˢ C.S) := by
  have h : NearlyInternalOn (fun q => encode (ι := ι) N q.1) (irange 0 a ×ˢ C.S) :=
    (ni_encode hn hn0).comp NearlyInternalOn.id.fst fun _ hp => hp.1.1
  have g := t.reg.ni.comp (NearlyInternalOn.id (S := irange 0 a ×ˢ C.S)).snd fun _ hp => hp.2
  exact ((NearlyInternalOn.const _).cchar _
    (NearlyInternalOn.sum fun i _ => (h.apply i).mul (g.apply i))).mul
    (NearlyInternalOn.mpcf (f := fun (q : 𝓡 × AsymptoticVector3) x => f (q.2, x))
      (u.reg.ni.ofReal.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
        (fun _ hp => ⟨hp.1.2, hp.2⟩)) h)

omit u [DecidableEq ι] in
lemma fence : ∃ N ∈ cInt, 0 ≤ N ∧ ∀ i, ∀ k ∈ cInt, k ∈ Z i → k ∈ irange (-N) N := by
  have e : ∀ᶠ r : 𝓡 in atTop, ∀ i, ∀ k ∈ Z i, k ≤ r := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨A, b⟩ := t.bounded i
    filter_upwards [eventually_lt_norm A, eventually_ge_atTop 0] with r hr h k hk
    exact le_of_not_ge fun le => hr.not_ge ((norm_mono h le).trans (b k hk))
  obtain ⟨r, h, e⟩ := ((eventually_ge_atTop 0).and e).exists
  exact ⟨_, cceil_mem r, h.trans (le_cceil _), fun i k hk hz =>
    ⟨hk, neg_le.mp ((e i _ (neg_mem hz)).trans (le_cceil _)), (e i k hz).trans (le_cceil _)⟩⟩

lemma phase_plays (read : ∀ p ∈ C.S, P p = f (p, φ p)) :
    C.Plays M P (notes φ Z) := by
  obtain ⟨N, hn, hn0, fence⟩ := C.fence t
  let a := (2 * N + 1) ^ Fintype.card ι - 1
  have n := C.component_ni t u hn hn0 a
  refine ⟨C.notes_good t, fun L s b v =>
    C.isum_fold (g := fun k p => b p * cre (component φ f (encode N k) p))
      ((v.ni.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)).mul n.cre) ?_
      (fun _ hk => C.cast_component u L s _ (encode_mem hn hk.1) v) ?_⟩
  · exact ((Inset.of_kSet kSet_irange .rfl).prod v.buf).right
      fun _ hp => ⟨hp.1.1, hp.1.2, (mul_ne_zero_iff.mp hp.2).1⟩
  intro p hp
  have ni := n.holdRight hp
  have eq : isum 0 a (fun k => component φ f (encode N k) p) = (f (p, φ p) : 𝓒) :=
    mpcf_inversion (C.slice_ni u hp)
      (fun i x => congrArg _ (u.periodic p hp x i)) hn hn0
      (fun i x k hk outside => u.spectrum p hp x i k hk (mt (fence i k hk) outside)) _
  refine (isum_smul ni.cre (b p)).trans ?_
  rw [isum_map ni NearlyInternalOn.id.cre (map_sub cre), eq, cre_ofReal, smul_eq_mul, read p hp]

end

lemma plays (r : Regular P)
    (tune : ∀ p, P p ≠ 0 → Tuned R.d R.H M (box R.d R.H p) P) :
    ∃ s, C.Plays M P s := by
  have r := r.mono (subset_univ C.S)
  by_cases h : ∀ p ∈ C.S, P p = 0
  · exact ⟨_, C.slow_plays r.ni (fun _ _ hp =>
      (Disc.const 0).congr fun _ ht => (h _ (hp _ ht)).symm)⟩
  push Not at h
  obtain ⟨p, hp, n⟩ := h
  have t := tune p n
  rw [← C.self_box hp] at t
  cases t with
  | slow h =>
    obtain ⟨_, h⟩ := h
    exact ⟨_, C.slow_plays r.ni (C.rig r h)⟩
  | phase t u e => exact ⟨_, C.phase_plays t u e⟩

end Cell

/-! ## Augment by centers -/

namespace Room

variable (R : Room) {P b : AsymptoticVector3 → 𝓡}

abbrev load (P : AsymptoticVector3 → 𝓡) := R.fold R.zone P

lemma load_cell (C : Cell R) (h : support P ∩ R.zone ⊆ C.S) :
    R.load P = C.fold P := by
  funext x
  by_cases hx : x ∈ C.spindle
  · obtain ⟨p, hp, e⟩ := hx
    exact (R.value Subset.rfl (C.here hp) e).trans (C.value hp e).symm
  rw [C.zero hx]
  exact Fold.load_zero_off h hx

abbrev hear (b P : AsymptoticVector3 → 𝓡) (x y : AsymptoticVector3) :=
  R.load (fun p => b (y - p) * P p) x

/-- Sliding bell: for each center `y`, take the velvet-buffered signal.
Thickness handles a center not itself in the zone to begin with. -/
lemma hear_sat (h : Bell R b) (L : Rails R M)
    (plays : ∀ C, Cell.Plays C M P (L.Z C))
    (y) : L.sat (fun x => R.hear b P x y) := by
  by_cases z : ∀ x, R.hear b P x y = 0
  · exact (L.const 0).congr fun x => (z x).symm
  obtain ⟨x, hx⟩ := not_forall.mp z
  obtain ⟨p, hp, _, a⟩ := Fold.load_ne_zero hx
  obtain ⟨v, _⟩ := mul_ne_zero_iff.mp a
  let C := R.cell hp
  have hy : y ∈ C.S := (C.mem_iff (R.mem_cell hp)).mpr (h.small v)
  unfold hear
  rw [R.load_cell C]
  · exact (plays C).2 _ rfl _ (h.velvet hy)
  intro q hq
  apply (C.mem_iff hy).mpr
  rw [← neg_sub y q]
  exact R.disk.neg (h.small (mul_ne_zero_iff.mp hq.1).1)

lemma gather (h : Bell R b) (P) (x) :
    spaceIntegral (R.hear b P x) * (spaceIntegral b)⁻¹ = R.load P x := by
  by_cases hx : x ∈ R.image R.zone
  · obtain ⟨p, hp, e⟩ := hx
    have sp : Spaceable b := by
      obtain ⟨A, ha⟩ := h.buffer.isBounded.exists_norm_le
      exact ⟨h.ni, A, fun x hx => by_contra fun ne => hx.not_ge (ha x ne)⟩
    have pos := spaceIntegral_pos sp h.nonneg ⟨0, h.center.symm ▸ zero_lt_one⟩
    have eq : R.hear b P x = fun y => P p • b (-p + y) := by
      funext y
      rw [hear, load, R.value Subset.rfl hp e, smul_eq_mul, mul_comm,
        sub_eq_add_neg, add_comm y]
    rw [eq, spaceIntegral_smul (sp.translate _), spaceIntegral_translate sp,
      smul_eq_mul, mul_inv_cancel_right₀ pos.ne', load, R.value Subset.rfl hp e]
  · have eq : R.hear b P x = fun _ => 0 := funext fun _ => Fold.load_zero hx
    rw [eq, spaceIntegral_zero, zero_mul, load, fold, Fold.load_zero hx]

lemma tune (r : Regular P) (s : support P ⊆ R.K)
    (t : ∀ p, P p ≠ 0 → Tuned R.d R.H M (box R.d R.H p) P) :
    ∃ L : Rails R M, L.sat (R.load P) := by
  choose Z z using fun C : Cell R => C.plays r t
  let L : Rails R M := ⟨Z, fun C => (z C).1⟩
  obtain ⟨b, h⟩ := R.bell
  let g y p := b (y - p) * P p
  have k : Inset (univ ×ˢ R.zone) ((univ ×ˢ R.zone) ∩ support (uncurry g)) := by
    refine ((h.buffer.prod R.compact).image
      ((NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd).prod NearlyInternalOn.id.snd)).mono
      (image_subset_iff.mpr fun _ hp => ⟨trivial, hp.2⟩) ?_
    rintro ⟨y, p⟩ ⟨⟨_, hp⟩, ne⟩
    obtain ⟨n, m⟩ := mul_ne_zero_iff.mp ne
    exact ⟨(y - p, p), ⟨n, s m, hp⟩, Prod.ext (sub_add_cancel ..) rfl⟩
  obtain ⟨n, ⟨_, bound⟩, ⟨_, u⟩⟩ := R.family Subset.rfl R.openZone
    ((h.ni.after (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)).mul
      (r.ni.after NearlyInternalOn.id.snd)) k
  have sat := L.base.shade.space (w := 0) (R.hear_sat h L z)
    (n.mono (fun _ _ => ⟨trivial, trivial⟩)) (fun x y => bound x y trivial)
    ⟨_, fun x _ y => u x y trivial⟩
  exact ⟨L, (sat.mul (L.const _) L.base).congr (R.gather h P)⟩

end Room

/-! ## Curl transport -/

namespace Room

variable (R : Room) {P : AsymptoticVector3 → 𝓡} {p x : AsymptoticVector3}

def voice (P : AsymptoticVector3 → 𝓡) x := R.load P x * R.k⁻¹

lemma heard (r : Regular P) (s : support P ⊆ R.K)
    (t : ∀ p, P p ≠ 0 → Tuned R.d R.H M (box R.d R.H p) P) :
    (∃ A, LaunchDepth.Band (R.width M) (R.voice P) A) ∧ ∃ T :
      LaunchDepth.Thread, T.has (R.voice P) := by
  obtain ⟨L, h⟩ := R.tune r s t
  have n : L.sat (R.voice P) := h.mul (L.const _) L.base
  obtain ⟨_, bound⟩ := n.bound L.base
  obtain ⟨ni, _, disc⟩ := n.width L.base
  refine ⟨⟨_, R.width_pos M, fun x => ?_, ni, fun _ _ hv => (disc trivial hv).disc, bound⟩,
    L.kit.thread, n⟩
  unfold voice load
  rw [fold, (Fold.repeats_load _ _ _).periodic_asymptoticUnitVec]

lemma inner : LaunchDepth.InTube (R.voice P) (1 / 2) := by
  intro x nx
  obtain ⟨p, hp, ⟨m, _, rfl⟩, _⟩ := Fold.load_ne_zero (mul_ne_zero_iff.mp nx).1
  rw [shift_asymptoticUnitVec, LaunchDepth.tube_shift]
  exact R.w.inner _ hp

lemma place (n : spin (R.voice P) x ≠ 0) :
    x ∈ R.image R.zone := by
  by_contra hx
  apply n
  apply SupplementaryPaths.spin_zero
  filter_upwards [Metric.ball_mem_nhds x R.rp] with y hy
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  by_contra ny
  obtain ⟨p, hp, e, _⟩ := Fold.load_ne_zero (mul_ne_zero_iff.mp ny).1
  let C := R.cell hp
  have sp := C.spindle_add (x := y) ⟨p, R.mem_cell _, e⟩ hy
  rw [add_sub_cancel] at sp
  obtain ⟨q, hq, e⟩ := sp
  exact hx ⟨q, C.here hq, e⟩

variable {r A : ℝ} (v : LaunchDepth.Band r (R.voice P) A)
include v

lemma echo (hp : p ∈ R.zone) (e : Same (R.q p) x) :
    spin P p = (R.jac p).adjugate *ᵥ spin (R.voice P) x := by
  obtain ⟨m, hm, rfl⟩ := e
  have b := v.smul (Band.const v.pos
    (le_refl ‖(asymptoticUnitVec 2 : AsymptoticVector3)‖))
  unfold spin
  rw [shift_asymptoticUnitVec, b.ccurl.periodic_int hm]
  rw [jac, ← ccurl_pull (R.regAt hp) (b.reg.regAt univ_mem)]
  refine ccurl_congr ?_
  filter_upwards [R.openZone.mem_nhds hp] with p hp
  rw [Matrix.mulVec_smul, R.row hp, voice, load, R.value Subset.rfl hp (.refl _), smul_smul,
    mul_assoc, inv_mul_cancel₀ R.kne, mul_one]

lemma push (hp : p ∈ R.zone) (e : Same (R.q p) x) :
    spin (R.voice P) x = (R.jac p).det⁻¹ • (R.jac p *ᵥ spin P p) := by
  have d := norm_pos_iff.mp ((R.det_jac hp).symm ▸ zero_lt_one)
  rw [R.echo v hp e, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ d]

lemma active_source (n : spin (R.voice P) x ≠ 0) :
    ∃ p ∈ R.zone, spin P p ≠ 0 ∧ Same (R.q p) x := by
  obtain ⟨p, hp, e⟩ := R.place n
  exact ⟨p, hp, fun z => n (by rw [R.push v hp e, z, Matrix.mulVec_zero, smul_zero]), e⟩

lemma curl {L}
    (large : 1 < L) (small : ∀ p, ‖spin P p‖ ≤ R.d / L ^ 32)
    (x) : ‖spin (R.voice P) x‖ ≤ L⁻¹ ^ 24 := by
  by_cases n : spin (R.voice P) x = 0
  · rw [n, norm_zero]; positivity
  obtain ⟨p, hp, e⟩ := R.place n
  rw [R.push v hp e, norm_smul, norm_inv, R.det_jac hp, inv_one, one_mul,
    jac, jacobianWithin_mulVec, R.w.scale _ hp _ (SupplementaryPaths.spin_up P p)]
  trop [small p, large]

end Room

/-- Resonance: the pitched material potential gives a spool signal
compatible with its address. -/
public theorem resonance {a : Address} {K d h G H P}
    (addr : a.Works K d h G) (hH : h ≤ H) (HG : H ≤ G)
    (pitch : Pitched K d H P)
    {L : ℝ} (large : 1 < L) (small : ∀ p, ‖spin P p‖ ≤ d / L ^ 32) :
    ∃ f, Signal L f ∧ Echo a P f := by
  obtain ⟨M, t⟩ := pitch.tuned
  let R (b) : Room := ⟨d, H, a, K, addr.tighten hH HG, b⟩
  have heard b := (R b).heard pitch.reg pitch.supp t
  choose A band using fun b => (heard b).1
  exact ⟨fun b => (R b).voice P,
    ⟨⟨(R false).width M, max (A false) (A true),
        fun b => (band b).weaken (by cases b <;> simp)⟩,
      fun b => (R b).inner,
      fun b => (R b).curl (band b) large small,
      fun b => (heard b).2⟩,
    fun b _ hp => ⟨(R b).regAt hp, addr.inner b hp, (R b).push (band b) hp (.refl _)⟩,
    fun b _ => (R b).active_source (band b)⟩

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
