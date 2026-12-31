module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Collect

/-!
# Untwist through a gap

Throughout gap semantics the experiment is packaged in `GapEvent`. Here we
record identities of absolute phases, handle the frame and other scalar
data, and collect analyticity assumptions on the source field (`Signal`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Polar

open Analysis.AsymptoticField Asymptotic.Wind Set Memory
open scoped FastCol Matrix Matrix.Norms.Elementwise Asymptotic.Hyper

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]

/-- Setup for one event across a gap. `a` is its depth before gap
insertion. `visit` will give its visit in the presence of two twists. -/
structure GapEvent (I : Type) {I₀ : ℕ → Type} [Model I I₀] [Nonempty I] where
  M : Memory
  o : Hole I
  μ : I → Mask
  v : I → Visit
  a : Hyper ℕ
  cap : Hyper ℕ
  S : Shade I
  T : Bool → Thread
  good : M.Good
  fitCap : M.s.fits cap
  start : o.s ≤ cap
  valid : o.Valid M.s.m
  spectral : o.Spectral M.s S
  maskNI : NearlyInternal μ
  masked : o.Masked μ a
  aligned : o.Aligned cap v a
  stretchNI : NearlyInternal (o.stretch M.s)

namespace GapEvent
variable (g : GapEvent I)

abbrev s := g.M.s
abbrev R := g.o.bundle g.s g.stretchNI g.S g.T

/-- Deep stretch. -/
def D := g.o.stretch g.s

/-- Untwisting the twists. -/
def undo (i : I) (θ φ : 𝓡) (p : AsymptoticVector3) :=
  (i, θ - p 2, φ - g.D i * p 2)

def visit := g.o.visit g.s g.cap g.v

lemma depth (q) : (g.visit q).depth = g.o.ins q.1 g.a :=
  g.aligned.depth _

lemma undo_depth (i θ φ p) : (g.visit (g.undo i θ φ p)).depth = g.o.ins i g.a :=
  g.aligned.depth _

lemma fitStart : g.s.fits g.o.s := g.fitCap.mono g.start

lemma inside (i) : g.o.ins i g.a < g.cap :=
  (g.aligned.depth i).symm.trans_lt (g.aligned.valid i).depth

lemma fitDepth (i) : g.s.fits (g.o.ins i g.a) := g.fitCap.mono (g.inside i).le

lemma fitA : g.s.fits g.a :=
  let i := Classical.arbitrary I
  (g.fitDepth i).mono (g.o.le_ins i)

lemma fit (q) : g.s.fits (g.visit q).depth :=
  g.fitCap.mono (g.aligned.valid q.1).depth.le

/-- Grid phase when shallow and deep shifts are decoupled. -/
def offset := g.o.offset g.s g.cap

lemma offset_ins (i θ φ) {t} (ht : t ≤ g.a) :
    g.offset i θ φ (g.o.ins i t) =
      if t < g.o.s then g.s.len t * θ else g.s.len (t - g.o.s) * φ := by
  simp only [offset, Hole.offset, Single.ripple]
  rcases lt_or_ge t g.o.s with h | h
  · rw [g.o.ins_low i h, ite_eq_left ⟨zero_le, h⟩, ite_eq_right
      (fun e => (h.trans_le (g.o.le_stop i)).not_ge e.1), ite_eq_left h, tsub_zero, add_zero]
  · have lo : g.o.stop i ≤ g.o.ins i t := by rw [← g.o.ins_s, Hole.ins_le_ins]; exact h
    have hi := ((g.o.ins_le_ins i).mpr ht).trans_lt (g.inside i)
    rw [ite_eq_right (fun e => e.2.not_ge ((g.o.le_stop i).trans lo)), ite_eq_left ⟨lo, hi⟩,
      ite_eq_right (not_lt.mpr h), zero_add, ← g.o.ins_s, Hole.ins_sub]
    rw [ite_eq_right (fun a => lt_irrefl _ a.2)]

lemma ins_split (i) {t} (deep : g.o.s ≤ t) :
    g.o.ins i t = g.o.stop i + (t - g.o.s) := by
  rw [g.o.ins_high i deep, Hole.stop, add_right_comm, add_tsub_cancel_of_le deep]

lemma len_split (i) {t} (ht : t ≤ g.a) (deep : g.o.s ≤ t) :
    g.s.len (g.o.ins i t) = g.s.len (t - g.o.s) * g.D i := by
  rw [g.ins_split i deep, add_comm]
  exact g.s.len_add ((g.fitA.mono ht).sub _) (g.valid.fits_stop i)

lemma visible (i) {k} (hk : k < g.o.ins i g.a) (see : ¬(Asymptotic.Hyper.hides (g.μ i)) k) :
    ∃ t < g.a, g.o.ins i t = k := by
  rcases g.o.ins_or_gap i k with ⟨t, rfl⟩ | ⟨lo, hi⟩
  · exact ⟨t, (g.o.ins_lt_ins i).mp hk, rfl⟩
  · exact (see (g.masked.gap (g.o.s_le_of_le_ins i (lo.trans hk.le)) i k lo hi)).elim

/-- The untwist cancels the label dependence in all visible phases;
this is enough for both frame and kernel evaluation. -/
lemma same (i θ φ p) :
    Visit.Same (g.μ i) ((g.visit (g.undo i θ φ p)).atZ g.s (p 2)) (g.visit (i, θ, φ)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [Visit.atZ_depth, undo_depth, Visit.atZ_angle]
  intro k hk see
  rw [min_eq_left hk]
  obtain ⟨t, ht, rfl⟩ : ∃ t ≤ g.a, g.o.ins i t = k := by
    rcases hk.eq_or_lt with rfl | hk
    · exact ⟨_, le_rfl, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := g.visible i hk (see.resolve_left hk.ne)
      exact ⟨t, ht.le, rfl⟩
  suffices (g.visit (g.undo i θ φ p)).angle (g.o.ins i t) +
        g.s.len (g.o.ins i t) * p 2 = (g.visit (i, θ, φ)).angle (g.o.ins i t) from by
    rw [this, sub_self]; exact cInt.zero_mem
  change (g.v i).angle _ + g.offset i _ _ _ + _ = (g.v i).angle _ + g.offset i _ _ _
  rw [g.offset_ins _ _ _ ht, g.offset_ins _ _ _ ht]
  simp only [undo]
  split
  · rename_i l
    rw [g.o.ins_low i l, mul_sub, add_assoc, sub_add_cancel]
  · rename_i l
    rw [g.len_split i ht (not_lt.mp l), mul_sub, mul_assoc, add_assoc, sub_add_cancel]

lemma ni_offset (i θ φ) : NearlyInternal (g.offset i θ φ) :=
  g.o.ni_offset g.s g.fitStart g.fitCap i θ φ

lemma family : Visit.Family g.visit univ :=
  (g.aligned.ni.comp NearlyInternalOn.id.fst (fun _ _ => trivial)).turn
    (g.o.niOn_offset g.s g.valid.ni g.fitStart g.fitCap NearlyInternalOn.id.fst.fst
      NearlyInternalOn.id.fst.snd.fst NearlyInternalOn.id.fst.snd.snd NearlyInternalOn.id.snd)

lemma angle (q) : NearlyInternal (g.visit q).angle := g.family.angle_at trivial

lemma samples (θ φ) :
    g.M.VarSamples g.S g.o g.μ (fun i => g.visit (i, θ, φ)) g.a := by
  apply g.good.gap_samples g.valid g.spectral
  refine ⟨g.masked, g.aligned.depth, fun i => g.fit _, fun i => g.angle _, ?_, g.aligned.time⟩
  intro i j t ht
  change (g.v i).angle _ + g.offset i θ φ _ = (g.v j).angle _ + g.offset j θ φ _
  rw [g.aligned.angle i j t ht, g.offset_ins _ _ _ ht, g.offset_ins _ _ _ ht]

set_option backward.isDefEq.respectTransparency false in
lemma mask (b) : g.S.fit (fun i => showLevel (g.μ i) (g.o.ins i b)) 0 := by
  let i := Classical.arbitrary I
  refine g.S.congr (g.S.const (showLevel (g.μ i) (g.o.ins i b))) fun j => ?_
  simp only [showLevel, Asymptotic.Hyper.hides, g.masked.ins i j]

/-! ## Axis scalars -/

def frame (q : I × 𝓡 × 𝓡) (b : Bool) (p : AsymptoticVector3) :=
  g.M.frame (g.μ q.1) ((g.visit q).atZ g.s (p 2)) b (hor p)

lemma frame_undo (i θ φ b p) : g.frame (g.undo i θ φ p) b p =
    g.M.frame (g.μ i) (g.visit (i, θ, φ)) b (hor p) := by
  have e := g.good.frame_congr (g.same i θ φ p) (g.fit _)
  exact congrFun (congrFun e b) _

lemma frame_flat (b k l) :
    (g.R b).flat.fit (fun q => g.frame q.1 b q.2 k l) 0 := by
  refine ⟨?_, ?_⟩
  · intro θ φ p
    change g.S.fit (fun i => g.frame (g.undo i θ φ p) b p k l) _
    simp only [frame_undo]
    exact (g.samples θ φ).frame ..
  · intro i θ φ
    change (g.T b).has (fun p => g.frame (g.undo i θ φ p) b p k l)
    simp only [frame_undo]
    have h := (g.good.frame_band (g.fit (i, θ, φ)) (g.angle _) (g.μ i) b).entry k l
    exact (g.T b).of_slow ⟨h.ni, _, h.discMap⟩

lemma lift (b) {f} {w} (h : g.S.fit f w) :
    (g.R b).flat.fit (fun q => f q.1.1) w :=
  ⟨fun _ _ _ => h, fun i _ _ => (g.T b).shade.const (f i)⟩

abbrev C := g.o.thetaFreq g.s
abbrev Freq := g.o.phiFreq g.s g.a

/-! ## Using offset as grid phase -/

/-- When can we swap in independently prescribed deep grid angles
instead of angles forced by the grid helper? -/
lemma offset_grid (i ζ u) (h : g.D i * ζ - u ∈ cInt) :
    ∀ k < g.o.ins i g.a, ¬(Asymptotic.Hyper.hides (g.μ i)) k →
      Lens.gridPhase g.s (g.o.ins i g.a) ζ k - g.offset i ζ u k ∈ cInt := by
  intro k hk see
  obtain ⟨t, ht, rfl⟩ := g.visible i hk see
  rw [Lens.gridPhase, min_eq_left hk.le, g.offset_ins _ _ _ ht.le]
  split
  · rename_i lt
    rw [g.o.ins_low i lt, sub_self]; exact cInt.zero_mem
  · rename_i lt
    rw [g.len_split i ht.le (not_lt.mp lt), mul_assoc, ← mul_sub]
    exact cInt.mul_mem (g.s.len_int ((g.fitA.mono ht.le).sub _)) h

lemma offset_fixed (ζ u) : g.o.Fixed (fun i => g.offset i ζ u) g.a := by
  refine ⟨fun _ => g.ni_offset .., fun i j t ht => ?_⟩
  rw [g.offset_ins _ _ _ ht.le, g.offset_ins _ _ _ ht.le, sub_self]
  exact cInt.zero_mem

lemma offset_period (i ζ u) :
    ∀ k < g.o.ins i g.a, ¬(Asymptotic.Hyper.hides (g.μ i)) k →
      g.offset i (ζ + 1) u k - g.offset i ζ u k ∈ cInt := by
  intro k hk see
  obtain ⟨t, ht, rfl⟩ := g.visible i hk see
  rw [g.offset_ins _ _ _ ht.le, g.offset_ins _ _ _ ht.le]
  split
  · rw [mul_add, mul_one, add_sub_cancel_left]
    exact g.s.len_int (g.fitA.mono ht.le)
  · rw [sub_self]; exact cInt.zero_mem

lemma offset_disc (i ζ u) {δ} (hδ : ‖δ‖ * g.C ≤ 1) :
    ∀ k < g.o.ins i g.a, ¬(Asymptotic.Hyper.hides (g.μ i)) k →
      BDisc (fun t => g.offset i (ζ + t * δ) u k - g.offset i (ζ + 0 * δ) u k) 1 := by
  intro k hk see
  obtain ⟨j, hj, rfl⟩ := g.visible i hk see
  simp only [g.offset_ins _ _ _ hj.le, zero_mul, add_zero]
  split
  · rename_i lt
    simp only [add_mul, add_sub_cancel_left, mul_comm (g.s.len j), mul_assoc]
    refine (BDisc.id.mul (BDisc.const (δ * g.s.len j))).weaken ?_
    rw [one_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (g.s.norm_len_mono g.fitStart lt.le)
      (norm_nonneg _)).trans hδ
  · simp only [sub_self]
    exact (BDisc.const _).weaken (by simp)

end GapEvent

/-- A single projection request. -/
structure Signal (g : GapEvent I) where
  e : EvalParams
  A : ℝ
  w : Weight
  f : I × 𝓡 × 𝓡 → Bool → AsymptoticVector3 → AsymptoticVector3
  src (q) : Scene.Source e (f q) A
  field (b) : NearlyInternal (fun q : (I × 𝓡 × 𝓡) × AsymptoticVector3 => f q.1 b q.2)
  sharp (b k) : ((g.R b).sharp g.C g.Freq).fit (fun q => f q.1 b q.2 k) w

/-- Success condition: the projection result is flat. -/
def Signal.Valid {g : GapEvent I} (s : Signal g) (stride : Hyper ℕ) : Prop :=
  ∀ b k, (g.R b).Flat (fun q =>
    g.M.project stride (g.μ q.1.1) (g.visit q.1) (s.f q.1) b q.2 k) s.w

/-- Thus we may exclusively focus on signals going forward. -/
lemma GapEvent.flats (g : GapEvent I) {base stride} (hb : base ≠ 0)
    (test : ∀ s : Signal g, s.Valid stride) (e : EvalParams) :
    Scene.Flats e (g.o.deep g.a) g.C g.Freq g.R
      (fun q => g.M.scene stride base (g.μ q.1) (g.visit q)) := by
  have scal := g.spectral.scale_fit g.valid g.fitA base
  constructor
  · intro b j l
    simp only [Memory.scene, Memory.A, Matrix.of_apply, g.depth]
    exact (g.R b).flat.mul_le (g.frame_flat ..)
      (g.lift _ (scal l).1) (zero_add _).le
  · intro b j l
    simp only [Memory.scene, Memory.B, Matrix.of_apply, g.depth]
    exact (g.R b).flat.mul_le (g.lift _ (scal j).2)
      ((g.R b).flat.adjugate (g.frame_flat b) j l) (add_zero _).le
  · intro b
    simp only [Memory.scene, g.depth]
    exact g.lift _ (scal 0).2
  · intro b
    simp only [Memory.scene, g.depth]
    exact g.lift _ (g.mask _)
  · intro b θ φ p x δ hx hδ
    simp only [Scene.baseline, horiz_frame hb (g.fit _) _ _ _ hx]
    change g.S.fit (fun i => MovingDomain.Plummer.rad δ (g.frame (g.undo i θ φ p) b p *ᵥ x)) 0
    simp only [g.frame_undo]
    exact (g.samples θ φ).den _ _ _ _
  · intro b i θ φ
    refine ⟨_, g.good.frame_band (g.fit (i, θ, φ)) (g.angle _) (g.μ i) b, ?_⟩
    intro p x hx
    rw [horiz_frame hb (g.fit _) _ _ _ hx, ← g.frame_undo]
    rfl
  · intro f A w field src sharp
    exact test ⟨e, A, w, f, src, field, sharp⟩

namespace Signal
variable {g : GapEvent I} (s : Signal g)

/-- The untwisted field. -/
def hat (b) (i θ φ) (p : AsymptoticVector3) := s.f (g.undo i θ φ p) b p

lemma bound (b i θ φ p) : ‖s.hat b i θ φ p‖ ≤ s.A :=
  ((s.src _).band b).bound p

lemma spec (b θ φ p) : g.S.vfit (fun i => s.hat b i θ φ p) s.w :=
  fun k => (s.sharp b k).1.spec θ φ p

lemma thread (b i θ φ k) : (g.T b).has (fun p => s.hat b i θ φ p k) :=
  (s.sharp b k).1.thread i θ φ

lemma debt (b p k) : Debt g.C g.Freq (fun q => s.f q b p k) :=
  (s.sharp b k).2 p

lemma line (b i θ φ p x y) (hx : ‖x‖ * g.C ≤ 1) (hy : ‖y‖ * g.Freq ≤ 1) :
    Disc (fun t => s.hat b i (θ + t * x) (φ + t * y) p) := by
  simp only [hat, GapEvent.undo, add_sub_right_comm θ, add_sub_right_comm φ]
  exact Disc.pi (fun k => (s.debt b p k).line _ _ _ _ _ hx hy)

lemma phi_eq (b i θ p) {φ ψ}
    (h : φ - ψ ∈ cInt ∨ g.a < g.o.s) :
    s.hat b i θ φ p = s.hat b i θ ψ p := by
  ext k
  rcases h with h | h
  · unfold hat GapEvent.undo
    simpa only [add_zero, show ψ - g.D i * p 2 + (φ - ψ) = φ - g.D i * p 2 by abel] using
      (s.debt b p k).period i (θ - p 2) (ψ - g.D i * p 2) 0 (φ - ψ) cInt.zero_mem h
  · have : g.Freq = 0 := by simp [GapEvent.Freq, Hole.phiFreq, Hole.deep, not_le.mpr h]
    exact (s.debt b p k).free this i _ _ _

lemma shift (b i θ φ p y z) :
    s.f (g.undo i θ φ p) b (p + mk3 y z) =
      s.hat b i (θ + z) (φ + g.D i * z) (p + mk3 y z) := by
  unfold hat GapEvent.undo
  rw [Pi.add_apply, show mk3 y z 2 = z from rfl, mul_add, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

lemma period (b i θ φ p) :
    s.hat b i (θ + 1) φ (p + asymptoticUnitVec 2) = s.hat b i θ φ p := by
  rw [asymptoticUnitVec_two, ← s.phi_eq (φ := φ + g.D i * 1), ← s.shift, ← asymptoticUnitVec_two]
  · exact ((s.src _).band b).periodic p
  · rw [add_sub_cancel_left, mul_one]
    exact .inl (g.s.len_int (g.valid.fits_stop i))

lemma ni {J : Type} {J₀} [Model J J₀] (b) {i : J → I} (hi : NearlyInternal i)
    {θ φ : J → 𝓡} (hx : NearlyInternal θ) (hy : NearlyInternal φ) {p} (hp : NearlyInternal p) :
    NearlyInternal (fun j => s.hat b (i j) (θ j) (φ j) (p j)) :=
  (s.field b).after ((hi.prod ((hx.sub (hp.apply 2)).prod
    (hy.sub ((g.stretchNI.after hi).mul (hp.apply 2))))).prod hp)

lemma scan_spec (θ φ p obs) :
    Scan g.M g.S g.μ (fun i => g.visit (g.undo i θ φ p)) (fun _ => p)
      (fun i => s.f (g.undo i θ φ p)) obs s.e s.A s.w := by
  have ni : NearlyInternal (fun i => g.undo i θ φ p) :=
    ((g.R obs).ni_label θ φ p).fst
  exact ⟨g.good, fun _ => g.fit _, g.maskNI, g.family.comp ni (mapsTo_univ _ _), .const _,
    fun _ => s.src _, fun b => (s.field b).after
      ((ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd),
    s.spec obs θ φ p⟩

lemma scan_thread (i θ φ obs) :
    Scan g.M (g.T obs).shade (fun _ => g.μ i) (fun p => g.visit (g.undo i θ φ p)) id
      (fun p => s.f (g.undo i θ φ p)) obs s.e s.A 0 := by
  have ni : NearlyInternal (g.undo i θ φ) := ((g.R obs).ni_label_space i θ φ).fst
  exact ⟨g.good, fun _ => g.fit _, .const _, g.family.comp ni (mapsTo_univ _ _), .id,
    fun _ => s.src _, fun b => (s.field b).after
      ((ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd),
    s.thread obs i θ φ⟩

end Signal

end VorticityPreparation.LaunchDepth.Polar

end

end OAI.MathematicalPhysics.NavierStokes
