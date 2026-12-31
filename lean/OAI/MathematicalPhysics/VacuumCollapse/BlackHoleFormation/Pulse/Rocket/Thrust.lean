module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket.Design
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpoch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RocketStageBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Manifest
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectTemplate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RedAPI

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.ShellProfileDuet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpochValid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle

/-!
# The photon rocket step

The incoming shell can make a prescribed positive jump in the mass
aspect, changing boosts. The translation lapse can vary smoothly
through the shell and we level it out while actually radiating.

Here and through the train we keep exact accounting for the flux, to
allow prescribing its variation or keeping it fixed; and we annihilate
finite linear readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter AP AP.Scri Block Edge Manifest
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Reachability invariant

The ideal experiment follows instantaneous jump rules from one
boosted Schwarzschild epoch to the next. At each epoch we ask for
reachability `AtBurn`.

Our redshift stage initiated this process with a nearly ideal mass:
the pulse deposit is the square of an affine function, determined by
a pair of constants. In line mode we carry the resulting discrepancy
through the whole program. In curve mode we gradually absorb it, so
that by the end of the train it is gone.
-/

@[expose] public section

section

variable {N : ℕ}

abbrev steer (u : Optics.Tilt N) (p : Param) : V N := (u.map p).2

theorem steer_cd (u : Optics.Tilt N) {j : ℕ∞ω} : ContDiff ℝ j (steer u) :=
  contDiff_const.add (u.L.contDiff.comp contDiff_snd)

theorem steer_small {u : Optics.Tilt N} (hu : u.Small) :
    ∀ᶠ p in 𝓝ˢ params, ‖steer u p‖ ≤ 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro p hp
  have h : ‖steer u p‖ < 1 := by
    have h₁ : ‖p.2‖ ≤ 1 := by simpa using hp.2
    exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hu.1
      ((u.L.le_opNorm _).trans (mul_le_mul hu.2 h₁ (norm_nonneg _) (by norm_num))))) (by norm_num)
  exact (steer_cd u (j := 0)).continuous.norm.continuousAt.eventually (ge_mem_nhds h)

def Burn.face (b : Burn N) (u : Optics.Tilt N) (p : Param) : Face :=
  Sch.face b.a (b.m (steer u p))

abbrev Aff := ℝ × ℝ

def center : Aff := (Real.sqrt mStart, 0)

/-- Discrepancy from redshift pulse. -/
def gapOf (A : Aff) (x : ℝ) : ℝ := (A.1 + A.2 * x)^2 - mStart

/-- Preserve this much. -/
def carry : Mode → Aff → ℝ → ℝ
  | .line => gapOf
  | .curve => 0

/-- Epoch mass with allowance for any discrepancy still to absorb. -/
def adjust (mode : Mode) (u : Optics.Tilt N) (b : Burn N) (z : Param × Aff) : ℝ :=
  let m := b.m (steer u z.1)
  match mode with
  | .line => m
  | .curve => m + (mEnd - m) / (mEnd - mStart) * gapOf z.2 z.1.1

def weighted (b : Burn N) (m : ℝ) (θ : Q) : ℝ :=
  m * Sch.mass b.a 1 θ

/-- Exact controls at the end of a stage. -/
structure Control (mode : Mode) {q : ℕ} (read : Reader q) (u : Optics.Tilt N) (b : Burn N)
    (s : Stage) (A : Aff) : Prop where
  affine : mode = .line → s.cue.IsAffine
  killed (z : Param) : read s.cargo s.cue.T s.cue.L (s.cue.S z) = 0
  slope : mode.Slope (fun x => 1 + carry mode A x)
  mass : ∀ᶠ z in 𝓝ˢ params, ∀ θ : Q, θ ≠ 0 →
    (s.face z).mass θ = s.cargo.ε + carry mode A z.1 + weighted b (adjust mode u b (z,A)) θ

/-- Reachability at an epoch, in either experiment mode and with any
finite linear reading challenge depending on cargo, duration and cuts. -/
def AtBurn (B : Set Cargo) (k : ℕ) (b : Burn N) (u : Optics.Tilt N) (W : ℝ)
    (f : Param → Front) : Prop :=
  ∀ mode (q : ℕ) (read : Reader q), ∃ (s : ℕ → Stage) (A : ℕ → Aff),
    Series B params k (Sch.shift b.a) W (b.face u) f s ∧
    Tendsto (fun i => (s i).cargo.ε) atTop (𝓝[≠] 0) ∧
    Tendsto A atTop (𝓝 center) ∧
    ∀ᶠ i in atTop, Control mode read u b (s i) (A i)

end

-- Explicit noncomputable avoids a Lean compiler panic (ExplicitBoxing).

/-- Time shift on beams, for pulling back readers. -/
noncomputable def delay (T : ℝ) : Beam →ₗ[ℝ] Beam where
  toFun H z := H (z.1 - T, z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

/-! ## Readers and controls -/

variable {q N : ℕ} {u : Optics.Tilt N} {b c : Burn N}

/-- Pull a reader back to before an appended cue of known duration and
lapse. -/
def back (J : Reader q) {P : Type} (d : Cargo → Cue P) : Reader q := fun C T L =>
  let e := (Cue.mk T L 0).concat (d C)
  J C e.T e.L

def after (J : Reader q) (s : Stage) {P : Type} (d : Cue P) :=
  back J (fun _ => d) s.cargo s.cue.T s.cue.L

variable {mode : Mode} {A : Aff} {J J' : Reader q} {s t : Stage} {d j : Cue Param}

def gain (mode : Mode) (u : Optics.Tilt N) (b c : Burn N) (z : Param × Aff) (θ : Q) :=
  weighted c (adjust mode u c z) θ - weighted b (adjust mode u b z) θ

theorem Control.step (h : Control mode J' u b s A) (hc : s.Changes t params d j)
    (he : J' s.cargo s.cue.T s.cue.L = after J s d)
    (hr : ∀ z, after J s d (delay s.cue.T (d.S z)) = 0)
    (ha : mode = .line → d.IsAffine)
    (hm : ∀ᶠ z in 𝓝ˢ params, ∀ θ : Q, θ ≠ 0 →
      (∫ v in 0..j.T, flux j.L (j.S z) (v,θ)) = gain mode u b c (z,A) θ) :
    Control mode J u c t A where
  affine m := hc.cue.symm ▸ (h.affine m).concat (ha m)
  killed z := by
    rw [hc.cargo, hc.cue]
    change after J s d (s.cue.S z + delay s.cue.T (d.S z)) = 0
    rw [map_add, hr, add_zero, ← he, h.killed]
  slope := h.slope
  mass := by
    filter_upwards [hc.mass, h.mass, hm] with z hc₁ h hm
    intro θ hθ
    rw [hc.cargo, hc₁ θ hθ]
    dsimp only [Face.jump]
    rw [h θ hθ, hm θ hθ, gain, add_assoc, add_sub_cancel]

/-! ## Steady propagation -/

variable {B : Set Cargo} {k : ℕ} {W : ℝ} {f g : Param → Front}

public theorem AtBurn.steady [EvolutionAPI] [CellAPI] [JoinAPI]
    (hk : 3 ≤ k) {T : ℝ} {r : Cell Param}
    (h : AtBurn B (needStep k) b u (r.top 0) f)
    (hv : r.Valid (needStep k) params (Sch.cue b.a T) (b.face u) (b.face u))
    (hy : Face.CD (needStep k) params (r.top T) (b.face u))
    (ht : r.Small (Sch.cue b.a T)) (hr : r.Rides (Sch.cue b.a T) params f g) :
    AtBurn B k b u (r.top T) g := by
  intro mode q J
  let d : Cue Param := Sch.cue b.a T
  obtain ⟨s, A, hs, he, htA, h⟩ := h mode q (back J fun _ => d)
  obtain ⟨t, hs, hc⟩ := hs.steady (d := d) isCompact_params hk hv hy ht hr
  refine ⟨t, A, hs, he.congr' (hc.mono fun _ h => congrArg Cargo.ε h.cargo.symm), htA, ?_⟩
  filter_upwards [h, hc] with i h hc
  refine h.step hc rfl (fun z => ?_) (fun _ => .of_const fun _ _ => rfl) ?_
  · exact map_zero _
  · refine .of_forall fun z θ _ => ?_
    simp [d, Cue.const, flux, dot, dvS, gain]

/-!
## Program for a jump

A duet pulse with two amplitudes pays for the difference even with the
adjusted masses. This uses `Chroma.split`: the cost is a difference of
two terms in which angle and parameters separate. We can rewrite it as
the sum of two *positive* such terms; square roots in angle and in parameters
are then smooth.

Everything is prepared with the redshift constants as extra parameters
near their limiting values. In line mode the amplitudes are independent
of the strength parameter.
-/

section
open Real smoothTransition

/-- Tilt a to zero to b. -/
def turn (a b : V 3) : Tilt := fun v =>
  Sch.shift ((1 - smoothTransition (5 * v - 1)) • a + smoothTransition (5 * v - 3) • b)

theorem turn_start (a b) {v} (h : v ≤ 0.2) : turn a b v = Sch.shift a := by
  rw [turn, zero_of_nonpos (by linarith : 5 * v - 1 ≤ 0),
    zero_of_nonpos (by linarith : 5 * v - 3 ≤ 0),
    zero_smul, sub_zero, one_smul, add_zero]

theorem turn_finish (a b) {v} (h : 1 - 0.2 ≤ v) : turn a b v = Sch.shift b := by
  rw [turn, one_of_one_le (by linarith : 1 ≤ 5 * v - 1),
    one_of_one_le (by linarith : 1 ≤ 5 * v - 3),
    sub_self, zero_smul, one_smul, zero_add]

theorem turn_level (a b) (v) (h : v ∈ Icc 0.4 0.6) : turn a b v = (1, 0) := by
  rw [turn, one_of_one_le (by linarith [h.1] : 1 ≤ 5 * v - 1),
    zero_of_nonpos (by linarith [h.2] : 5 * v - 3 ≤ 0), sub_self, zero_smul, zero_smul, add_zero]
  rfl

theorem turn_cd (a b) : ContDiff ℝ ∞ (turn a b) := by
  have h (k : ℝ) : ContDiff ℝ ∞ (fun v => smoothTransition (5 * v - k)) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact contDiff_const.prodMk
    (((contDiff_const.sub (h 1)).smul contDiff_const).add ((h 3).smul contDiff_const))

theorem pos_smul {a} (ha : Sch.Pos a) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    Sch.Pos (r • a) := by
  intro N hN
  rw [Sch.ell, smul_dotProduct, smul_eq_mul]
  rcases h₀.eq_or_lt with h|h
  · rw [← h, zero_mul, add_zero]; exact one_pos
  · have hp := mul_pos h (ha N hN)
    rw [Sch.ell, mul_add, mul_one] at hp
    exact hp.trans_le (add_le_add h₁ le_rfl)

theorem turn_pos {a b} (ha : Sch.Pos a) (hb : Sch.Pos b)
    (v : ℝ) (q : Q) (hq : q ≠ 0) :
    0 < tilt (turn a b) (v, q) := by
  suffices h : Sch.Pos (((1 - smoothTransition (5 * v - 1)) • a +
      smoothTransition (5 * v - 3) • b)) from h _ (rad_n hq)
  rcases le_total (5 * v) 3 with h|h
  · rw [zero_of_nonpos (sub_nonpos.mpr h), zero_smul, add_zero]
    exact pos_smul ha (sub_nonneg.mpr (le_one _)) (sub_le_self _ (nonneg _))
  · rw [one_of_one_le (by linarith : 1 ≤ 5 * v - 1), sub_self, zero_smul, zero_add]
    exact pos_smul hb (nonneg _) (le_one _)

theorem pleasant {a b} (ha : Sch.Pos a) (hb : Sch.Pos b) :
    Pleasant (turn a b) where
  cd := turn_cd ..
  pos := turn_pos ha hb
  start _ hv := (turn_start _ _ hv).trans (turn_start _ _ (by norm_num)).symm
  finish _ hv := (turn_finish _ _ hv).trans (turn_finish _ _ (by norm_num)).symm
  level := turn_level _ _

end

theorem chroma (hb : b.Good) : Chroma (Sch.mass b.a 1) where
  pos _ hθ := div_pos one_pos (pow_pos (hb.pos _ (rad_n hθ)) _)
  cd _ hθ := ((Sch.face_proper hb.pos 1).cash.cd hθ).fst
  spin := (Sch.face_proper hb.pos 1).cash.mass

theorem start_pos : 0 < mStart := by norm_num [mStart]

theorem adjust_center (mode u) (b : Burn N) (z : Param) :
    adjust mode u b (z,center) = b.m (steer u z) := by
  cases mode
  · rfl
  simp [adjust, gapOf, center, Real.sq_sqrt start_pos.le]

theorem cd_adjust (mode u) (hb : b.Good) : ContDiff ℝ ∞ (adjust mode u b) := by
  have hm : ContDiff ℝ ∞ (fun z : Param × Aff => b.m (steer u z.1)) :=
    (hb.cd.comp (steer_cd u)).comp contDiff_fst
  cases mode
  · exact hm
  exact hm.add ((contDiff_const.sub hm).div_const _ |>.mul
    (((contDiff_snd.fst.add (contDiff_snd.snd.mul contDiff_fst.fst)).pow 2).sub contDiff_const))

theorem weight_eq (b : Burn N) (m θ) :
    weighted b m θ = Sch.mass b.a m θ := by
  rw [weighted, Sch.mass, ← mul_div_assoc, mul_one]
  rfl

theorem gain_center (mode u) (b c : Burn N) (z θ) :
    gain mode u b c (z,center) θ =
      (c.face u z).mass θ - (b.face u z).mass θ := by
  rw [gain, adjust_center, adjust_center, weight_eq, weight_eq]
  rfl

theorem gain_pos (mode) (hj : b.Jump c) (hu : u.Small)
    (w) (hw : w ∈ params ×ˢ {center}) (θ : Q) (hθ : θ ≠ 0) :
    0 < gain mode u b c w θ := by
  rcases w with ⟨z,A⟩
  rw [show A = center from hw.2, gain_center]
  exact sub_pos.mpr (hj _ (((steer_small hu).filter_mono (nhds_le_nhdsSet hw.1)).self_of_nhds)
    _ (rad_n hθ))

theorem room {P : Param × Aff → Prop}
    (h : ∀ᶠ z in 𝓝ˢ (params ×ˢ {center}), P z) :
    ∃ U ∈ 𝓝 center, IsCompact U ∧ ∀ᶠ z in 𝓝ˢ (params ×ˢ U), P z := by
  rw [isCompact_params.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at h
  obtain ⟨X, hX, Y, hY, hp⟩ := mem_prod_iff.mp h
  obtain ⟨U, hc, hu, hi⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hY)
  have hy : ∀ᶠ y in 𝓝ˢ U, y ∈ Y := by
    rw [eventually_nhdsSet_iff_forall]
    exact fun _ h => mem_interior_iff_mem_nhds.mp (hi h)
  refine ⟨U, mem_interior_iff_mem_nhds.mp hu, hc, ?_⟩
  rw [isCompact_params.nhdsSet_prod_eq hc]
  exact mem_prod_iff.mpr ⟨X, hX, Y, hy, hp⟩

abbrev Knob (q : ℕ) := V (2*q+1)
abbrev Deck (q : ℕ) := Aff × Knob q

structure Program (mode : Mode) (u : Optics.Tilt N) (b c : Burn N) (U : Set Aff)
    (K : Set (Knob q)) (d : Cue (Param × Deck q)) : Prop where
  domain : U ∈ 𝓝 center
  compact : IsCompact U
  range_compact : IsCompact K
  good : d.Good (params ×ˢ (U ×ˢ K))
  time : d.T = 1
  start : d.start = Sch.shift b.a
  finish : d.finish = Sch.shift c.a
  affine : mode = .line → ∀ v, (d.atChoice v).IsAffine
  kill (T : Beam →ₗ[ℝ] V q) : ∃ k ∈ K, ∀ z A, T (d.S (z,A,k)) = 0
  paid (v : Deck q) (hv : v ∈ U ×ˢ K) :
    ∀ᶠ z in 𝓝ˢ params, ∀ θ : Q, θ ≠ 0 →
      (∫ t in 0..d.T, flux d.L (d.S (z,v)) (t,θ)) = gain mode u b c (z,v.1) θ

theorem program (mode q) (hb : b.Good) (hc : c.Good) (hj : b.Jump c) (hu : u.Small) :
    ∃ (U : Set Aff) (K : Set (Knob q)), ∃ d, Program mode u b c U K d := by
  obtain ⟨x, y, hx, hy, α, β, he, hh⟩ := (chroma hc).split (chroma hb)
    (isCompact_params.prod isCompact_singleton)
    (cd_adjust mode u hc) (cd_adjust mode u hb) (gain_pos mode hj hu)
  obtain ⟨U, hU, hc', h⟩ := room hh
  obtain ⟨D⟩ := duet q (pleasant hb.pos hc.pos) hx hy
  let S (w : Param × Deck q) := D.play w.2.2 (α (w.1,w.2.1)) (β (w.1,w.2.1))
  refine ⟨U, D.safe, ⟨1, turn b.a c.a, S⟩, hU, hc', D.isCompact, D.good ?_, rfl,
    turn_start _ _ (by norm_num), turn_finish _ _ (by norm_num), ?_, ?_, ?_⟩
  · have ht : Tendsto (fun w : Param × Deck q => (w.1,w.2.1)) (𝓝ˢ (params ×ˢ (U ×ˢ D.safe)))
        (𝓝ˢ (params ×ˢ U)) :=
      (continuous_fst.prodMk continuous_snd.fst).tendsto_nhdsSet fun _ h => ⟨h.1, h.2.1⟩
    filter_upwards [ht.eventually h] with w hw
    exact ⟨contDiffAt_snd.snd, hw.1.comp w (contDiffAt_fst.prodMk contDiffAt_snd.fst),
      hw.2.1.comp w (contDiffAt_fst.prodMk contDiffAt_snd.fst)⟩
  · rintro rfl v
    refine .of_const fun r p => ?_
    obtain ⟨h₁,h₂⟩ := he ((r,p),v.1) ((0,p),v.1) rfl rfl
    have e := congr (congrArg (D.play v.2) h₁) h₂
    exact e
  · intro T
    obtain ⟨k,hk,h⟩ := D.kill T
    exact ⟨k,hk,fun _ _ => h _ _⟩
  · intro v hv
    have ht : Tendsto (fun z => (z,v.1)) (𝓝ˢ params) (𝓝ˢ (params ×ˢ U)) :=
      (continuous_id.prodMk continuous_const).tendsto_nhdsSet fun _ h => ⟨h,hv.1⟩
    filter_upwards [ht.eventually h] with z hz
    exact fun θ hθ => (D.energy hv.2 _ _ θ hθ).trans (hz.2.2 θ hθ)

/-!
## Executing the jump

Width is determined by cargo. After pulling the reader back, we get
an incoming series. Now choose the knob for each index and pass to
a convergent subsequence. This allows propagating smooth families
even for discontinuously prepared readers.
-/

section

variable {U : Set Aff} {K : Set (Knob q)} {prog : Cue (Param × Deck q)}
  (hp : Program mode u b c U K prog)

def listens (J : Reader q) (s : Stage) (p : Cue (Param × Deck q)) :=
  (after J s (p.pulse s.cargo.ε)).comp
    ((delay s.cue.T).comp (compress s.cargo.ε))

include hp

theorem take_jump {k : Knob q}
    (h : Control mode (back J (fun C => prog.pulse C.ε)) u b s A)
    (hv : (A,k) ∈ U ×ˢ K)
    (hl : ∀ z A, listens J s prog (prog.S (z,A,k)) = 0)
    (hc : s.Changes t params ((prog.atChoice (A,k)).pulse s.cargo.ε)
      (prog.atChoice (A,k))) :
    Control mode J u c t A :=
  h.step hc rfl (fun z => hl z A)
    (fun m => (hp.affine m _).pulse _) (hp.paid _ hv)

theorem jump_agree {k : Knob q} (hk : k ∈ K) :
    ∀ᶠ z in 𝓝ˢ params, ∀ x : Sky, x.2 ≠ 0 →
      ((b.face u z).jump prog (z,center,k)).pack x = (c.face u z).pack x := by
  filter_upwards [hp.paid (center,k) ⟨mem_of_mem_nhds hp.domain, hk⟩] with z hz
  intro x hx
  have h := hz _ hx
  rw [gain_center] at h
  exact Prod.ext ((congrArg (_ + ·) h).trans (add_sub_cancel ..)) rfl

end

/-- Jump the epoch by a weak shell. -/
public theorem AtBurn.jump [EvolutionAPI] [CellAPI] [JoinAPI]
    (hk : 3 ≤ k) {V : ℝ} (h : AtBurn B (needStep k) b u W f)
    (hb : b.Good) (hc : c.Good) (hj : b.Jump c) (hu : u.Small)
    (hV : 0 < V) (hlt : V < W) (hW : W < 2)
    (hf : ∀ p ∈ params, Stationed (f p) V) :
    AtBurn B k c u V f := by
  intro mode q J
  obtain ⟨U,K,p,hp⟩ := program mode q hb hc hj hu
  obtain ⟨s,A,hs,he,ha,h⟩ := h mode q (back J fun C => p.pulse C.ε)
  choose knob hk' hl using fun i => hp.kill (listens J (s i) p)
  obtain ⟨k₀,hk₀,g,hg,ht⟩ := hp.range_compact.tendsto_subseq hk'
  have hg := hg.tendsto_atTop
  have ha := ha.comp hg
  have hv := ha.eventually hp.domain
  rw [← hp.start] at hs
  obtain ⟨t,ht,hc⟩ := (hs.reindex hg).jump isCompact_params hk
    (hp.compact.prod hp.range_compact) (ha.prodMk_nhds ht)
    (hv.mono fun i hi => ⟨hi,hk' (g i)⟩) hp.good hp.time (he.comp hg) hV hlt hW
    (.of_forall fun _ => Sch.face_proper hb.pos _) (.inl fun _ => rfl) hf
  rw [hp.finish] at ht
  refine ⟨t, A ∘ g, ht.congr (jump_agree hp hk₀),
    (he.comp hg).congr' (hc.mono fun _ h => congrArg Cargo.ε h.cargo.symm), ha, ?_⟩
  filter_upwards [hg.eventually h, hv, hc] with i h hv hc
  exact take_jump hp h ⟨hv,hk' (g i)⟩ (hl (g i)) hc

/-! ## Entering and exiting the train -/

public theorem m_start : mStart ∈ Red.masses :=
  ⟨by norm_num [mStart], by norm_num [mStart]⟩

theorem at_first (mode) (u : Optics.Tilt N) (z A θ) :
    carry mode A z.1 + weighted first (N := N) (adjust mode u first (z,A)) θ =
      (A.1 + A.2 * z.1) ^ 2 := by
  have he : mEnd - mStart ≠ 0 := by norm_num [mEnd, mStart]
  cases mode <;> simp [weight_eq, first, Sch.mass, adjust, carry, gapOf, he]

theorem slopes (mode) (ha : 0 < A.2) (hm : A.2 * 2 < A.1) :
    Mode.Slope mode (fun x => 1 + carry mode A x) := by
  cases mode
  · change ContDiff ℝ ∞ (fun x => 1 + gapOf A x) ∧ _
    unfold gapOf
    refine ⟨by fun_prop, fun b hb => ?_⟩
    have hd : HasDerivAt (fun x => A.1 + A.2 * x) A.2 b := by
      simpa only [mul_one] using ((hasDerivAt_id' b).const_mul A.2).const_add A.1
    have hd' := (((hd.pow 2).sub_const mStart).const_add 1).deriv
    have hp : 0 < A.1 + A.2 * b := by
      have := mul_le_mul_of_nonneg_left hb.1 ha.le
      linarith
    exact hd'.symm ▸ (by positivity)
  exact ⟨1 + 0, rfl⟩

public theorem atBurn_first [RedshiftAPI] (N k : ℕ) :
    ∃ n ≥ k, ∀ B, Cargo.Supply B n mStart → ∀ η ∈ Ioc 0 0.00001, ∀ u : Optics.Tilt N,
      AtBurn B k first u 0.9 (fun z => .round (Red.radius mStart (η * z.1))) := by
  obtain ⟨n,hn,h⟩ := RedshiftAPI.exists_order k
  refine ⟨n,hn,fun B hs η hη u mode q J => ?_⟩
  obtain ⟨s,A,d,hs,he,ha,hd,h⟩ := h m_start hs hη q J
  refine ⟨s, (fun i => (A i, d i)), hs,
    tendsto_nhdsWithin_iff.mpr ⟨he, hs.valid.mono fun _ hi => hi.1.good.pos.ne'⟩,
    ha.prodMk_nhds hd, ?_⟩
  have hm := (hd.mul_const 2).eventually_lt ha
    (by rw [zero_mul]; exact Real.sqrt_pos.mpr start_pos)
  filter_upwards [hm,h] with i hm h
  refine ⟨fun _ => h.2.1, h.2.2.1, slopes mode h.1 hm, ?_⟩
  filter_upwards [h.2.2.2] with z hz
  intro θ hθ
  rw [add_assoc, at_first]
  exact hz θ hθ

public theorem Control.last_mass (h : Control mode J u last s A) :
    ∀ᶠ z in 𝓝ˢ params, ∀ θ : Q, θ ≠ 0 →
      (s.face z).mass θ = s.cargo.ε + carry mode A z.1 + mEnd := by
  filter_upwards [h.mass] with z hz
  intro θ hθ
  rw [hz θ hθ]
  cases mode <;> simp [adjust, weight_eq, last, Sch.mass]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket
