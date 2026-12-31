module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Rendering the energy correction

Bridge from `Score` toward `Spool`. Here we obtain a rough real representative
of `Score.G - 1` on the cutoff band. We know it lives at low frequency, and
so can arrange for the real representatives to act there also. This is the
correction to energy used in the medium part of the reversal in ADS.

We respect symmetries exactly. Agreement on arbitrary packets is via
self-adjointness: we test on modes first, then on arbitrary amplitudes
against modes (taking an adjoint). The construction also uses that though
the correction acts real-linearly on positive-frequency waves, in the
reversal we can have a complex-linear correction on the signed space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design]

namespace Tune

variable [Moment]

def Reality (A : Op) : Prop := ∀ v, rev (A v) = A (rev v)

def Local (A : Op) : Prop := ∀ v, cut low (A v) = A v

def adj (A : Op) : Op := mat fun i j => conj (A (one i) j)

theorem adj_one (A : Op) (i j : Cal) : adj A (one i) j = conj (A (one j) i) :=
  mat_one ..

private theorem inner_adj_one (A : Op) (i : Cal) (v : Tune) :
    ⟪adj A (one i), v⟫_ℂ = ⟪one i, A v⟫_ℂ := by
  rw [inner_one_left, apply_sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adj_one, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]

theorem inner_adj_left (A : Op) (x y : Tune) :
    ⟪adj A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [← sum_one x, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_left, inner_adj_one]

theorem inner_adj_right (A : Op) (x y : Tune) :
    ⟪x, adj A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [← inner_conj_symm, inner_adj_left, inner_conj_symm]

theorem adj_adj (A : Op) : adj (adj A) = A :=
  ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [inner_adj_left, inner_adj_right]

variable {A B : Op}

theorem Reality.adj (h : Reality A) : Reality (adj A) := by
  intro x
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨z,rfl⟩ : ∃ z, y = rev z := ⟨_,(rev_rev y).symm⟩
  rw [inner_rev_rev, inner_adj_left, ← h, inner_rev_rev, inner_adj_right]

theorem Reality.real (h : Reality A) {x : Tune} (hx : real x) : real (A x) := by
  rw [Tune.real, h, hx]

/-- Make the operator exactly low at the output. -/
def narrow (A : Op) : Op := (cut low).comp A

theorem narrow_apply (A : Op) (x : Tune) :
    narrow A x = cut low (A x) := rfl

theorem adj_narrow (A : Op) (x : Tune) : adj (narrow A) x = adj A (cut low x) :=
  ext_inner_right ℂ fun _ => by rw [inner_adj_left, inner_adj_left, cut_inner, narrow_apply]

theorem Reality.narrow (h : Reality A) : Reality (narrow A) :=
  fun x => by rw [narrow_apply, rev_cut, h, narrow_apply]

theorem local_narrow (A : Op) : Local (narrow A) :=
  fun x => by rw [narrow_apply, cut_cut, min_self]

/-- Average two actions. -/
def blend (A B : Op) : Op := (2 : ℝ)⁻¹ • (A + B)

theorem blend_apply (A B : Op) (x : Tune) :
    blend A B x = (2 : ℝ)⁻¹ • (A x + B x) := rfl

theorem Reality.blend (h : Reality A) (g : Reality B) : Reality (blend A B) :=
  fun x => by rw [blend_apply, map_smul, map_add, h, g, blend_apply]

theorem Local.blend (h : Local A) (g : Local B) : Local (blend A B) :=
  fun x => by rw [blend_apply, ContinuousLinearMap.map_smul_of_tower, map_add, h, g]

def mirror (A : Op) : Op := inv.comp (A.comp inv)

theorem mirror_apply (A : Op) (x : Tune) : mirror A x = inv (A (inv x)) := rfl

theorem Reality.mirror (h : Reality A) : Reality (mirror A) :=
  fun x => by rw [mirror_apply, rev_inv, h, rev_inv, mirror_apply]

theorem Local.mirror (h : Local A) : Local (mirror A) :=
  fun x => by rw [mirror_apply, ← inv_cut, h]

def squareCut (A : Op) : Op := narrow (adj (narrow A))

def evenize (A : Op) : Op := blend A (mirror A)

/-- Low, symmetric and inversion-equivariant. -/
def corrected (A : Op) : Op :=
  let B := squareCut A
  evenize (blend B (adj B))

theorem cs_mul (r : ℝ) (x : Tune) : r • x = (r : ℂ) • x := by
  ext; exact Complex.real_smul

theorem inn_mul_left (r : ℝ) (x y : Tune) : ⟪r • x, y⟫_ℂ = r • ⟪x, y⟫_ℂ := by
  rw [cs_mul]; exact inner_smul_real_left ..

theorem inn_mul_right (r : ℝ) (x y : Tune) : ⟪x, r • y⟫_ℂ = r • ⟪x, y⟫_ℂ := by
  rw [cs_mul]; exact inner_smul_real_right ..

private theorem proper_evenize (h : Reality A)
    (hs : ∀ x y : Tune, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) : Proper (evenize A) where
  rev := h.blend h.mirror
  inv := fun x => by
    rw [evenize, blend_apply, blend_apply, mirror_apply, mirror_apply,
      ContinuousLinearMap.map_smul_of_tower, map_add, inv_inv, inv_inv, add_comm]
  symm x y := by
    rw [evenize, blend_apply, blend_apply, mirror_apply, mirror_apply,
      inn_mul_left, inn_mul_right, inner_add_left, inner_add_right,
      hs, inv_inner, hs, inv_inner]

theorem Reality.proper (h : Reality A) : Proper (corrected A) := by
  let B := squareCut A
  have hb : Reality B := h.narrow.adj.narrow
  refine proper_evenize (hb.blend hb.adj) ?_
  intro x y
  rw [blend_apply, blend_apply, inn_mul_left, inn_mul_right,
    inner_add_left, inner_add_right, inner_adj_left, inner_adj_right, add_comm]

theorem local_corrected (A : Op) : Local (corrected A) := by
  have h : Local (adj (squareCut A)) := fun x => by
    rw [squareCut, adj_narrow, adj_adj]
    exact local_narrow ..
  have g := (local_narrow (adj (narrow A))).blend h
  exact g.blend g.mirror

variable (X Y : GMode → Tune)

/-- Real matrix columns as a complex-linear operator. -/
def perform : Op :=
  LinearMap.toContinuousLinearMap <| sumMap fun i =>
    match i.tone with
    | (.neg, j) => (2 : ℝ)⁻¹ • (X j - Complex.I • Y j)
    | (.pos, j) => (2 : ℝ)⁻¹ • (X j + Complex.I • Y j)

private theorem perform_on (i : Cal) :
    perform X Y (one i) =
      match i.tone with
      | (.neg, j) => (2 : ℝ)⁻¹ • (X j - Complex.I • Y j)
      | (.pos, j) => (2 : ℝ)⁻¹ • (X j + Complex.I • Y j) := by
  rw [perform]
  change sumMap _ (one i) = _
  rw [sumMap_one]

theorem perform_1 {j : GMode} (h : (j.freq : ℝ) ≤ mid) :
    perform X Y (drum j 1) = X j := by
  rw [drum, dite_eq_left h, one_smul, map_one, one_smul, map_add, perform_on, perform_on]
  change _ • (X j - Complex.I • Y j) + _ • (X j + Complex.I • Y j) = _
  rw [← smul_add, add_comm (X j), ← add_assoc, sub_add_cancel,
    ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem perform_i {j : GMode} (h : (j.freq : ℝ) ≤ mid) :
    perform X Y (drum j Complex.I) = Y j := by
  rw [drum, dite_eq_left h, map_add, map_smul, map_smul, Complex.conj_I, neg_smul,
    ← sub_eq_add_neg, ← smul_sub, perform_on, perform_on]
  change Complex.I • (_ • (X j - Complex.I • Y j) - _ • (X j + Complex.I • Y j)) = _
  rw [← smul_sub, show X j - Complex.I • Y j - (X j + Complex.I • Y j) =
    -((Complex.I • Y j) + (Complex.I • Y j)) by abel,
    smul_neg, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul, neg_neg]

theorem reality_perform (hX : ∀ j, real (X j)) (hY : ∀ j, real (Y j)) :
    Reality (perform X Y) := by
  intro v
  induction v using induction with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul c v h => rw [map_smul, rev_smul, h, rev_smul, map_smul]
  | one i =>
    rw [rev_one, perform_on, perform_on]
    rcases i with ⟨⟨s,j⟩,h⟩
    unfold real at hX hY
    cases s <;> simp [sub_eq_add_neg, Cal.flip, Tone.flip, rev_smul, hX, hY]

end Tune

open Ultra ZoomCalc Pack Tune
variable [Block]

theorem Sings.congr {x : WallOsc} {v v' : BTune} (h : Sings x v)
    (e : Ev (v = v')) : Sings x v' where
  real := by
    filter_upwards [h.real, e] with _ hr he
    rwa [← he]
  lift := h.lift.congr (e.mono fun he => by rw [he])

namespace Etude

/-- Oscillator specification of one correction. -/
structure Brief (D : WallOsc → WallOsc) : Prop where
  pos {x} : Pos x → Pos (D x)
  mid {x} : Pos x → Keeps mid (D x)
  low {x} : Pos x → Keeps low (D x)
  symm {x y} : Pos x → Pos y → ipR (D x) y = ipR x (D y)
  mirror {x} : Pos x → D (winvert x) = winvert (D x)

/-- Core rendering goal for the energy correction. -/
structure Prints (D : WallOsc → WallOsc) (A : ∀ [UIdx], Op) : Prop where
  reality : Ev (Reality A)
  sings {x} {v : BTune} : Sings x v → Sings (D x) (A v)

structure Columns (D : WallOsc → WallOsc) (A : ∀ [UIdx], Op) : Prop where
  reality : Ev (Reality A)
  sings {k : KMode} {j : Hy GMode} : Reads k j → Ev ((j.freq : ℝ) ≤ mid) →
    Sings (D ((1 : KC) • k.fock)) (A (drum j 1)) ∧
    Sings (D (KC.I • k.fock)) (A (drum j Complex.I))

variable {D : WallOsc → WallOsc} {A B : ∀ [UIdx], Op}

variable [SchAPI] [OscAPI] [BridgeTheory] [ModeTheory] [FockTheory]

omit [SchAPI] [BridgeTheory] [FockTheory] in
theorem Prints.columns (h : Prints D A) : Columns D A :=
  ⟨h.reality, fun hj e =>
    ⟨h.sings (sings_drum .one hj e), h.sings (sings_drum .I hj e)⟩⟩

theorem Columns.adjoint (h : Columns D A) (hb : Brief D) :
    Prints D (adj A) where
  reality := h.reality.mono Reality.adj
  sings {x v} hx := by
    refine .of_pair (hb.pos hx.pos) (hb.mid hx.pos) ?_ ?_
    · filter_upwards [hx.real, h.reality] with _ hr hh
      exact hh.adj.real hr
    · intro k j hj e
      have test {y : WallOsc} {w : BTune}
          (hw : Sings y w) (ha : Sings (D y) (A w)) :
          Reads (ipR y (D x)) (half w (adj A v)) := by
        rw [← hb.symm hw.pos hx.pos]
        simpa only [ipR, half, inner_adj_right] using ha.half hx
      exact ⟨test (sings_drum .one hj e) (h.sings hj e).1,
        test (sings_drum .I hj e) (h.sings hj e).2⟩

theorem Prints.adjoint (h : Prints D A) (hb : Brief D) :
    Prints D (adj A) :=
  h.columns.adjoint hb

theorem Columns.prints (h : Columns D A) (hb : Brief D) : Prints D A := by
  simpa only [adj_adj] using (h.adjoint hb).adjoint hb

theorem Prints.trim (h : Prints D A) (hb : Brief D) : Prints D (narrow A) where
  reality := h.reality.mono Reality.narrow
  sings hx := (h.sings hx).cut (hb.low hx.pos)

omit [SchAPI] [OscAPI] [BridgeTheory] [ModeTheory] [FockTheory] in
theorem Prints.blending (h : Prints D A) (g : Prints D B) : Prints D (blend A B) where
  reality := (h.reality.and g.reality).mono fun p => p.1.blend p.2
  sings hx := by
    have z := ((h.sings hx).add (g.sings hx)).smul ((Reads.ofNat 2).inv two_ne_zero)
    rwa [← two_smul K, inv_smul_smul₀ two_ne_zero] at z

variable [RotateTheory]

omit [ModeTheory] in
theorem Prints.mirroring (h : Prints D A) (hb : Brief D) : Prints D (mirror A) where
  reality := h.reality.mono Reality.mirror
  sings {x v} hx := by
    have e : winvert (winvert x) = x :=
      (by simpa only [Tune.inv_inv] using hx.invert.invert : Sings _ v).uniq hx
    have z := (h.sings hx.invert).invert
    rwa [← hb.mirror hx.invert.pos, e] at z

theorem Columns.correct (h : Columns D A) (hb : Brief D) :
    Prints D (corrected A) :=
  have z := (((h.prints hb).trim hb).adjoint hb).trim hb
  have w := z.blending (z.adjoint hb)
  w.blending (w.mirroring hb)

end Etude

namespace Score

variable {n : ℕ}
variable [OscAPI] [ModeTheory]

theorem keep_mid {x : WallOsc} (hx : Band (c 170) x) : Keeps mid x :=
  keeps_of_band hx (Nat.cast_nonneg _) reads_mid (mon_pos _)
    (mt price_mon_iff.mp (by unfold height Years.chi; price []))

theorem keep_low {x : WallOsc} (hx : Band (c 170) x) : Keeps low x :=
  keeps_of_band hx (Nat.cast_nonneg _) reads_low (mon_pos _)
    (mt price_mon_iff.mp (by price []))

variable {s : Score n}

def delta (s : Score n) (t : K) (x : WallOsc) := s.G t x - x

theorem Backbone.brief [InstallTheory] (h : Backbone s) (t : K) :
    Etude.Brief (s.delta t) where
  pos {x} hx :=
    let hg := h.pos_G t hx
    ⟨(h.band_G t hx).softZ, fun θ z => by
      rw [delta, Pi.sub_apply, hg.2, hx.2, ← mul_sub]; rfl⟩
  mid hx := keep_mid (h.band_G t hx)
  low hx := keep_low (h.band_G t hx)
  symm hx hy := by
    simp only [ipR, delta, kip2_sub_left, kip2_sub_right, KC.sub_re]
    exact congrArg (· - (kip2 _ _).re) (h.self_G t hx hy).symm
  mirror hx := by
    have z := osc_laws.inversion.lin.combo (h.pos_G t hx).1 hx.1 1 (-1)
    simpa only [delta, h.inv_G t hx, one_smul, neg_smul, ← sub_eq_add_neg] using z.symm

/-!
### Rendering columns

Use joint lifting on the entire K-mode domain. The trick to get uniform
bands at input: insert a frequency cutoff (which we can lift since we're
on the discrete lattice of modes).
-/

section

omit [OscAPI] [ModeTheory]

open Classical in
private def spot (z : KC) (k : KMode) : KC :=
  if Ev (( (rep k).freq : ℝ) ≤ mid) then z else 0

private theorem spot_yes {k : KMode} {j : Hy GMode} (hj : Reads k j)
    (h : Ev ((j.freq : ℝ) ≤ mid)) (z : KC) : spot z k = z :=
  ite_eq_left (by
    filter_upwards [h, (KMode.eq_iff hj (.rep k)).mp rfl] with _ h e
    rwa [e] at h)

private theorem lifts_spot (z : KC) : Lifts (spot z) := by
  refine ⟨fun j => if (j.freq : ℝ) ≤ mid then rep z else 0, ?_⟩
  intro k _ j hj
  by_cases h : Ev ((j.freq : ℝ) ≤ mid)
  · rw [spot_yes hj h]
    exact (Reads.rep z).congr (h.mono fun h => (ite_eq_left h).symm)
  · have e : spot z k = 0 := ite_eq_right (by
      intro hh
      apply h
      filter_upwards [hh, (KMode.eq_iff hj (.rep k)).mp rfl] with _ h e
      rwa [e])
    rw [e]
    exact Reads.zero.congr ((ev_not.mpr h).mono fun h => (ite_eq_right h).symm)

end

variable [FockTheory] [InstallTheory]

private theorem lift_strike (h : Backbone s) (z : KC) :
    ∃ v : Family (ℝ → GMode → Tune), (∀ [UIdx] t j, Tune.real (v t j)) ∧
      ∀ ⦃t : K⦄ ⦃r : Hy ℝ⦄ ⦃k : KMode⦄ ⦃j : Hy GMode⦄,
        Reads t r → Reads k j → Ev ((j.freq : ℝ) ≤ mid) →
        Sings (s.delta t (z • k.fock)) (v r j) := by
  let y := fun k => spot z k • k.fock
  have hl : Lifts (Function.uncurry y) :=
    ((lifts_spot z).comp (.fst .id) (fun _ _ => Set.mem_univ _)).mul KMode.lifts_fock
  have hp (k) : Pos (y k) := by
    refine ⟨k.softZ_fock.const_smul (spot z k), fun θ p => ?_⟩
    simp only [y, Pi.smul_apply, smul_eq_mul]
    rw [k.chiral_fock, mul_left_comm]
  have hb (k) : Band height (y k) := by
    have hn : 0 ≤ height := by unfold height Years.chi; price []
    dsimp [y, spot]
    split
    · rename_i he
      have fq := (KMode.reads_freq (.rep k)).le reads_mid he
      have hq := (price_mon_iff.mpr (le_refl (-height))).of_le
        (le_trans (by norm_num) k.three_le_freq) fq
      exact ((k.band_fock hn).mpr (hq.mono (by linarith only [hn]))).const_smul z
    · rw [zero_smul]
      exact PhaseBand.zero
  let f := fun a : K × KMode => s.delta a.1 (y a.2)
  have hf : LiftsOn (Function.uncurry f) (Set.univ ×ˢ Set.univ) := by
    let W : Set ((K × KMode) × Sp) := Set.univ ×ˢ Set.univ
    have hp₁ : LiftsOn (fun a => (a.1.2, a.2)) W :=
      (LiftsOn.id.fst.snd).pair LiftsOn.id.snd
    have hy := hl.comp hp₁ (fun _ _ => Set.mem_univ _)
    have hz := (h.lifts_G (x := y) hl hp hb).comp (LiftsOn.id.fst.fst.pair hp₁)
      (fun _ _ => Set.mem_univ _)
    exact hz.sub hy
  obtain ⟨w,hw,hw'⟩ := play_lift hf (fun a _ => (h.brief _).pos (hp _))
    (fun a _ => h.band_G _ (hp _)) (fun a _ => (h.brief _).mid (hp _))
  refine ⟨fun r j => w (r,j), fun _ _ => hw _, ?_⟩
  intro t r k j ht hj he
  have zz := hw' (Set.mem_univ _) (ht.pair hj)
  dsimp only [f,y] at zz
  rwa [spot_yes hj he] at zz

variable [SchAPI] [BridgeTheory] [RotateTheory]

/-- A symmetric low correction realizing the energy metric. -/
theorem Backbone.play (h : Backbone s) :
    ∃ A : Family (ℝ → Tune.Op),
      (∀ [UIdx] r, Proper (A r) ∧ Local (A r)) ∧
      ∀ ⦃t : K⦄ ⦃r : Hy ℝ⦄, Reads t r →
        ∀ ⦃x : WallOsc⦄ ⦃v : BTune⦄, Sings x v → Sings (s.G t x - x) (A r v) := by
  obtain ⟨X,hX,hX'⟩ := lift_strike h 1
  obtain ⟨Y,hY,hY'⟩ := lift_strike h KC.I
  let B [UIdx] (r) := perform (X r) (Y r)
  have hb [UIdx] (r) : Reality (B r) := reality_perform _ _ (hX r) (hY r)
  refine ⟨fun r => corrected (B r), fun r => ⟨(hb r).proper, local_corrected _⟩, ?_⟩
  intro t r ht
  have hc : Etude.Columns (s.delta t) (B r) :=
    ⟨.of_forall (hb r), fun hj e =>
      ⟨(hX' ht hj e).congr (e.mono fun h => (perform_1 _ _ h).symm),
       (hY' ht hj e).congr (e.mono fun h => (perform_i _ _ h).symm)⟩⟩
  intro _ _ hv
  exact (hc.correct (h.brief t)).sings hv

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
