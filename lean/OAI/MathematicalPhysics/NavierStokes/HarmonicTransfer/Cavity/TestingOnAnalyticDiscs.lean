module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.RawProof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.BanksAsShallowGraphsInCollar
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop Gap LayerCharging BankJump
open scoped FastPack FastCol

variable [Scale]

theorem disc_of_jet {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : 𝓡 → Y} {A} (hr : RegularOn f {z | ‖z‖ < 1})
    (hj : ∀ z, ‖z‖ < 1 → JetBound {t | ‖t‖ ≤ 1} f z A) : Disc f := by
  simpa using (BDisc.of_cjet_line (isOpen_lt continuous_norm continuous_const) hr hj
    (v := 1) (by simp) (x := 0) (by simp)).disc

/-- Test on an open parameter disc (center 0, radius `A`).
We may use smaller parameter cap `R` when exporting to
a smaller closed ball. -/
structure Window where
  slow : Bool
  c : 𝓡
  R : ℝ
  pos : 0 < R
  A : ℝ
  eq : ‖c‖ = A
  le : R ≤ A

/-- The main test: open unit disc; unit cap. -/
def standard (slow : Bool) : Window := ⟨slow, 1, 1, zero_lt_one, 1, norm_one, le_rfl⟩

namespace Window

variable (w : Window)

def ball := {z : 𝓡 | ‖z‖ < w.A}

theorem zero : (0 : 𝓡) ∈ w.ball := by simpa [ball] using w.pos.trans_le w.le

/-- Analytic on the parameter disc. -/
abbrev Test {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (f : 𝓡 → Y) :=
  Disc (fun z => f (w.c * z))

variable [Params] [FarApart]

/-- Batch on through-equations time × the open parameter disc. -/
def batch : Batch where
  base := hours.dom ×ˢ w.ball
  isOpen := hours.tile.isOpen.prod (isOpen_lt continuous_norm continuous_const)
  R := w.R
  pos := w.pos
  slow := w.slow
  one hp := tempo_one_le hp.1
  upper := ⟨_, fun _ hp => tempo_le hp.1⟩

theorem anchor {t} (ht : t ∈ hours.dom) : (t, 0) ∈ w.batch.base := ⟨ht, w.zero⟩

end Window

variable [Params] [FarApart]

/-! ## Between skins and spools -/

theorem mem_skin {p : SkinPt} : p ∈ skin.dom ↔ p.1 ∈ hours.dom :=
  ⟨fun hp => hp.1, fun ht => ⟨ht, trivial⟩⟩

/-- Real trace of a skin value. -/
def chant (f : Skin) (t x) := cre (f (t, x))

variable [MovingLoop]

theorem real_norm {slow} {f : Skin} (hf : Clean slow f) (p) :
    ‖cre (f p)‖ = ‖f p‖ := by
  simpa using congrArg norm (TrigonometricField.ofReal_cre_apply hf.real p)

theorem dirDerivWithin_chant [Wind] [Room] (f : Skin) {t} (ht : t ∈ hours.dom) (x) :
    dirDerivWithin univ 1 (chant f t) x = g (t, x) * chant (stride f) t x := by
  have hx : (t, x) ∈ skin.dom := mem_skin.mpr ht
  have d : HasRegularDerivAlongAt x 1 (fun y => (t, y)) (0, 1) := by jets; rfl
  have c := ((f.reg.regAt (skin.isOpen.mem_nhds hx)).cdat _).comp d
  change _ = g (point (t, x)) • cre (stride f (t, x))
  rw [← map_smul, ← dz_stride f hx, TrigonometricField.dz, TrigonometricField.pd_apply _ _ hx]
  exact (c.clm cre).eqn

/-- Put a skin family into batch coordinates. -/
def sing (f : 𝓡 → Skin) (u : Tag) := chant (f u.1.2) u.1.1 u.2

namespace Window
variable [Wind] [Room] (w : Window)

/-- Package a skin disc as a batch spool, with no loss.
`ha` is a weighted size hypothesis in the skin space evaluated
in a small horizontal neighborhood (in order to capture
derivatives as well). -/
theorem spool_in {f : 𝓡 → Skin} (hd : w.Test f)
    (hc : ∀ z ∈ w.ball, Clean w.slow (f z)) {A}
    (ha : ∀ z ∈ w.ball, ∀ p ∈ skin.dom, ∀ q ∈ skin.dom, horizNear w.slow p q →
      ‖f z q‖ ≤ A p) : Spool w.batch (sing f) A := by
  have hA := w.pos.trans_le w.le
  have hn := norm_pos_iff.mp (w.eq.symm ▸ hA)
  -- Joint regularity via separate disc analyticity, on the unit disc first.
  let i (u : Tag) := (u.1.2 / w.c, tx u)
  let F (z) (p) := cre (f (w.c * z) p)
  have hd' (x) (hx : x ∈ skin.dom) : Disc (fun z => F z x) :=
    (TrigonometricField.disc_iff.mp hd x hx).map cre
  have hr := Disc.joint_bound skin.isOpen (fun z _ => (f (w.c * z)).reg.cre) hd' (by
    intro z _ vs
    obtain ⟨C, hC⟩ := JetBound.word_bound (Y := 𝓡) skin.cap_mem vs
    exact ⟨_, fun x hx => hC ((f (w.c * z)).jet hx).cre⟩)
  have hi {u : Tag} (hu : u.1 ∈ w.batch.base) : ‖(i u).1‖ < 1 := by
    change ‖u.1.2 / w.c‖ < _
    rw [norm_div, w.eq, div_lt_one hA]
    exact hu.2
  have e : sing f = fun u => F (i u).1 (i u).2 := by
    simp only [F, i, mul_div_cancel₀ _ hn]; rfl
  constructor
  · rw [e]
    exact hr.comp (f := i) (by unfold i tx; fun_prop (disch := exact fun _ _ => hn))
      (fun _ hu => ⟨hi hu.1, mem_skin.mpr hu.1.1⟩)
  · intro p hp x
    change cre (f p.2 (p.1, x + 1)) = _
    rw [show (p.1, x + 1) = (p.1, x) + Frame.ez by
      change (p.1, x + 1) = (p.1, x) + (0, 1); simp, (hc p.2 hp.2).period]
    rfl
  · intro u hu
    have hp : tx u ∈ skin.dom := mem_skin.mpr hu.1
    -- Separate jets ⇒ joint jets with full unit-disc directions.
    have hj z (hz : ‖z‖ < 1) :
        JetBound (horizCap w.slow (tx u)) (F z) (tx u) (A (tx u)) := by
      have hz' : w.c * z ∈ w.ball := by change ‖_‖ < _; trop [w.eq, hz, hA]
      exact ((hc _ hz').jet_skin hp (ha _ hz' _ hp)).cre
    rw [e]
    refine (Disc.joint_cjet skin.isOpen hr hd' hp hj (hi hu)).comp (f := i) ?_
    refine affJet i (fun _ _ => by unfold i tx; jets; rfl) (.inl (Batch.cap_zero hu))
      (fun d h => ⟨?_, h.1.1, h.2⟩)
    change ‖d.1.2 / w.c‖ ≤ _
    rw [norm_div, w.eq, div_le_one hA]
    exact h.1.2.trans w.le

end Window

omit [MovingLoop] in
/-- Make a skin from a scalar profile. Correct under the hypotheses of `plays`. -/
def bankSkin (F : SkinPt → 𝓡) : Skin := TrigonometricField.build skin fun p => F p

/-- A skin built to encode a prescribed real trace. -/
structure Plays (slow : Bool) (f : Skin) (F : SkinPt → 𝓡) : Prop where
  clean : Clean slow f
  eval {p} : p ∈ skin.dom → cre (f p) = F p

namespace Plays
variable {slow : Bool} {f : Skin} {F : SkinPt → 𝓡}

theorem norm (h : Plays slow f F) {p} (hp : p ∈ skin.dom) :
    ‖f p‖ = ‖F p‖ := by rw [← h.eval hp, real_norm h.clean]

theorem stride [Wind] [Room] (h : Plays slow f F) {p} (hp : p ∈ skin.dom) :
    cre (stride f p) = (g p)⁻¹ * dirDerivWithin univ 1 (fun x => F (p.1, x)) p.2 := by
  have ht := mem_skin.mp hp
  have e : (fun x => F (p.1, x)) = chant f p.1 :=
    funext fun x => (h.eval (p := (p.1, x)) (mem_skin.mpr ht)).symm
  rw [e, dirDerivWithin_chant f ht]
  exact (inv_mul_cancel_left₀ (g_pos _).ne' _).symm

end Plays

omit [MovingLoop] [Params] [FarApart] in
/-- Insert an auxiliary parameter. -/
abbrev readTag (z : 𝓡) (p : SkinPt) : Tag := ((p.1, z), p.2)

namespace Spool
variable {w : Window} {F : Tag → 𝓡} {A}

/-- Taking a spool back to the skin space. -/
theorem plays [Wind] [Room] (h : Spool w.batch F A)
    {M} (hm : ∀ p, A p ≤ M) {z} (hz : z ∈ w.ball) :
    let f := fun p => F (readTag z p)
    Plays w.slow (bankSkin f) f := by
  intro f
  have hw {p} (hp : p ∈ skin.dom) : (readTag z p).1 ∈ w.batch.base :=
    ⟨mem_skin.mp hp, hz⟩
  have hr : RegularOn f skin.dom := h.reg.comp (f := readTag z)
    (by unfold readTag; fun_prop) (fun _ hp => ⟨hw hp, trivial⟩)
  have per (p) (hp : p ∈ skin.dom) : f (p + (0, 1)) = f p := by
    rw [show p + (0, 1) = (p.1, p.2 + 1) by ext <;> simp]
    exact h.period (hw hp) p.2
  have hj p (hp : p ∈ skin.dom) : JetBound (horizCap w.slow p) f p M := by
    refine ((h.jet (u := readTag z p) (hw hp)).mono (hm _)).comp ?_
    exact affJet (readTag 0) (fun _ _ => by unfold readTag; jets; rfl)
      (.inr (Batch.cap_zero (hw hp))) (fun _ hd => ⟨⟨hd.1, by simpa using w.batch.pos.le⟩, hd.2⟩)
  obtain ⟨hg, hc⟩ := build_skin hr per hj
  refine ⟨hc, fun hp => ?_⟩
  rw [bankSkin, TrigonometricField.build_apply hg hp, cre_ofReal]

/-- The skins from a spool form an analytic disc. -/
theorem disc [Wind] [Room] {slow} (h : Spool (standard slow).batch F A)
    {M} (hm : ∀ p, A p ≤ M) :
    Disc (fun z => bankSkin fun p => F (readTag z p)) := by
  rw [TrigonometricField.disc_iff]
  intro p hp
  let w := standard slow
  have hw {z} (hz : ‖z‖ < 1) : (readTag z p).1 ∈ w.batch.base :=
    ⟨mem_skin.mp hp, hz⟩
  have hd : Disc (fun z => F (readTag z p)) := by
    refine disc_of_jet (A := A p) (h.reg.comp (f := fun z => readTag z p)
      (by unfold readTag; fun_prop) (fun _ hz => ⟨hw hz, trivial⟩)) ?_
    intro z hz
    have z0 := Batch.cap_zero (u := readTag z p) (hw hz)
    exact (h.jet (u := readTag z p) (hw hz)).comp (f := fun z => readTag z p)
      (affJet (fun d => ((0, d), 0))
        (fun _ _ => by unfold readTag; jets; rfl)
        (.inr z0) (fun _ hd => ⟨⟨z0.1.1, hd⟩, z0.2⟩))
  apply (hd.map cOfRealCLM).congr
  intro z hz
  have k := h.plays hm hz
  exact (congrArg cOfReal (k.eval hp).symm).trans (TrigonometricField.ofReal_cre_apply k.clean.real p)

end Spool

/-!
## Charging the reference meridian

Input jumps in the skin space. Matching actual bank differences
will change the charges via a fixed point argument.
-/

/-- Potential jump and flux jump as skin fields on the time window of the through solver. -/
abbrev Charge := Skin × Skin

/-- Ball for the recentering problem. -/
structure Charged (slow : Bool) (q : Charge) : Prop where
  potential : Clean slow q.1
  normal : Clean slow q.2
  size : JumpSmall q fee

/-- Additional flux decay for nominal charges. -/
def Extra (q : Charge) : Prop :=
  ∀ p ∈ skin.dom, ‖q.2 p‖ ≤ weight p * ‖r p‖ * bound

/-- Reading a charge at a fixed time. `stride` is arclength differentiation. -/
def signal (q : Charge) (t : 𝓡) : Signal where
  j := chant q.1 t
  c := chant (stride q.1) t
  f := chant q.2 t

/-- Reading a family of charges on a batch. -/
def signals (q : 𝓡 → Charge) (p : Sheet) := signal (q p.2) p.1

section

variable [Wind]

/-- Resulting field and its branches, before matching. -/
def lake (q : Charge) (t) := release.val t (signal q t)

def lakes (q : 𝓡 → Charge) (p : Sheet) := lake (q p.2) p.1

variable [Room]

namespace Window

variable (w : Window) {q : 𝓡 → Charge} (hd : w.Test q)
  (hs : ∀ z ∈ w.ball, Charged w.slow (q z))
include hd hs

/-- Solve for a disc of charges. -/
theorem raw : Raw w.batch (signals q) (lakes q) := by
  apply release.property
  constructor
  · exact w.spool_in (f := fun z => (q z).1) hd.fst
      (fun z hz => (hs z hz).potential)
      (fun z hz _ _ x _ _ => (TrigonometricField.norm_apply_le _ x).trans (hs z hz).size.psi)
  · exact w.spool_in (f := fun z => stride (q z).1) (hd.fst.cmap stride)
      (fun z hz => (hs z hz).potential.stride)
      (fun z hz _ hp x hx he => by simpa only [he.weight_eq hp] using (hs z hz).size.tan x hx)
  · exact w.spool_in (f := fun z => (q z).2) hd.snd
      (fun z hz => (hs z hz).normal)
      (fun z hz _ hp x hx he => by simpa only [he.weight_eq hp] using (hs z hz).size.flux x hx)
  · exact fun hp x => dirDerivWithin_chant _ hp.1 x

/-- Extra smallness when available also unrolls with no loss. -/
theorem funded (he : ∀ z ∈ w.ball, Extra (q z)) {p} (hp : p ∈ w.batch.base) :
    Funded w.batch (signals q) p bound := by
  have k := w.spool_in (A := fun x => weight x * ‖r x‖ * bound)
    (f := fun z => (q z).2) hd.snd (fun z hz => (hs z hz).normal) (fun z hz _ hy x hx h => by
      simpa only [h.weight_eq hy, h.norm_r hy] using he z hz x hx)
  exact ⟨fee_le, fun x => k.jet (u := (p, x)) hp⟩

end Window

/-- Batch for a single input, i.e. testing on a constant disc. -/
abbrev alone (slow : Bool) := (standard slow).batch

theorem Charged.raw {slow q} (h : Charged slow q) :
    Raw (alone slow) (signals fun _ => q) (lakes fun _ => q) :=
  (standard slow).raw (q := fun _ => q) (Disc.const q) (fun _ _ => h)

theorem Charged.funded {slow q} (h : Charged slow q) (he : Extra q) {p}
    (hp : p ∈ (alone slow).base) :
    Funded (alone slow) (signals fun _ => q) p bound :=
  (standard slow).funded (q := fun _ => q) (Disc.const q) (fun _ _ => h) (fun _ _ => he) hp

end

/-!
## Bank positions as skin fields

From an area offset to a height ramp, also the precision of
height comparisons.
-/

/-- An individual bank. Its position (area offset) is clean with a small cost. -/
structure Positioned (slow : Bool) (y : Skin) : Prop where
  clean : Clean slow y
  size : ∀ p ∈ skin.dom, ‖y p‖ ≤ ‖r p‖ ^ 2 * shift

/-- The position and width part of an offer. -/
abbrev ShapePair := Skin × Skin

/-- Pair of bank positions separated by a small (formal, possibly signed)
width, with the latter subject to the stronger disk weight restriction. -/
structure Placed (slow : Bool) (s : ShapePair) : Prop where
  left : Positioned slow s.1
  clean : Clean slow s.2
  size : ∀ p ∈ skin.dom, ‖s.2 p‖ ≤ weight p * ‖r p‖ ^ 2 * shift

/-- The outer position; `s.1` is the inner. -/
def rightEdge (s : ShapePair) := s.1 + s.2

section

variable {slow : Bool} {s : ShapePair}

variable [Wind] [Room]

omit [Wind] [Room] in
theorem Placed.right (h : Placed slow s) :
    Positioned slow (rightEdge s) where
  clean := h.left.clean.add h.clean
  size p hp := by
    rw [rightEdge, TrigonometricField.add_apply]
    trop [h.left.size p hp, h.size p hp, MovingLoop.weight_le p]

/-- Bank height from area offset. -/
def bankHeight (y : Skin) (p) := height (p, cre (y p))

/-- Bank height over a batch. -/
def bankHeights (y : 𝓡 → Skin) (u : Tag) := bankHeight (y u.1.2) (tx u)

namespace Positioned
variable {y : Skin}

theorem tube (h : Positioned slow y) {p} (hp : p ∈ skin.dom) :
    (p, cre (y p)) ∈ areaTube := by
  change ‖cre (y p)‖ < ‖r p‖ ^ 2
  trop [norm_cre_le (y p), h.size p hp, r_norm_pos p]

theorem bound (h : Positioned slow y) {p} (hp : p ∈ skin.dom) :
    ‖bankHeight y p‖ ≤ ‖r p‖ * shift := by
  unfold bankHeight
  trop [norm_cre_le (y p), h.size p hp, height_size (h.tube hp), r_norm_pos p]

theorem diff (h : Positioned slow y) {z} (k : Positioned slow z) {p} (hp : p ∈ skin.dom) :
    ‖r p‖ * ‖bankHeight y p - bankHeight z p‖ ≤ ‖y p - z p‖ := by
  rw [bankHeight, bankHeight, height_distance (h.tube hp) (k.tube hp), ← map_sub]
  exact norm_cre_le _

end Positioned

theorem Placed.diff (h : Placed slow s) {p} (hp : p ∈ skin.dom) :
    ‖bankHeight (rightEdge s) p - bankHeight s.1 p‖ ≤ weight p * ‖r p‖ * shift := by
  have d := h.right.diff h.left hp
  rw [show (rightEdge s) p - s.1 p = s.2 p by simp [rightEdge]] at d
  trop [d, h.size p hp, MovingLoop.weight_pos p, r_norm_pos p]

namespace Window
variable (w : Window) {y : 𝓡 → Skin} (hd : w.Test y)
  (hs : ∀ z ∈ w.ball, Positioned w.slow (y z))
include hd hs

/-- Convert a disc of bank positions into a ramp to run the profile estimates over. -/
theorem ramp : Ramp w.batch (bankHeights y) := by
  have a := w.spool_in hd (fun z hz => (hs z hz).clean)
    (A := fun p => ‖r p‖ ^ 2 * shift) (fun z hz _ hp q hq he => by
      rw [← he.norm_r hp]; exact (hs z hz).size q hq)
  have ht {u : Tag} (hu : u.1 ∈ w.batch.base) : tx u ∈ skin.dom := mem_skin.mpr hu.1
  refine ⟨⟨?_, ?_, ?_⟩, fun {u} hu => (hs _ hu.2).bound (ht hu)⟩
  · exact reg_height.comp
      ((show RegularOn tx _ from by unfold tx; fun_prop).prod a.reg)
      (fun _ hu => (hs _ hu.1.2).tube (ht hu.1))
  · intro p hp x
    change height ((p.1, x + 1), sing y (p, x + 1)) = _
    rw [a.period hp x, show ((p.1, x + 1), sing y (p, x)) =
      ((p.1, x), sing y (p, x)) + ((0, 1), 0) by simp, period_height]
    rfl
  · intro u hu
    have hy : (tx u, sing y u) ∈ areaTube := (hs _ hu.2).tube (ht hu)
    have hj : JetBound (w.batch.cap u) (sing y) u (‖r (tx u)‖ ^ 2) :=
      (a.jet hu).mono (mul_le_of_le_one_right (sq_nonneg _) shift_lt.le)
    exact (Sheet.jet_height hy).comp (f := fun u => (tx u, sing y u))
      ((Batch.tx_jet hu).prod hj.map)

end Window

end

/-!
## Taking traces on a bank

For each side `i`, an operator `draw i` of the charge and the
area position of that bank. The pair returned records potential
and flux, now on the actual bank. Analytic on positioned banks
and the charge ball.
-/

variable [Wind]

/-- Height at a fixed time as function of meridian coordinate. -/
abbrev bankLane (y : Skin) (t x) := bankHeight y (t, x)

def potentialAt (i) (q : Charge) (y : Skin) (p : SkinPt) :=
  Psi (lake q p.1) i (bankLane y p.1) p.2

def fluxAt (i) (q : Charge) (y : Skin) (p : SkinPt) :=
  Flux p.1 (lake q p.1) i (bankLane y p.1) p.2

/-- Outputs: potential and flux as fields (potential per se, flux
per reference arclength and angle). -/
def draw (i : Side) (q : Charge) (y : Skin) : Skin × Skin :=
  (bankSkin (potentialAt i q y), bankSkin (fluxAt i q y))

variable [Room]

theorem Positioned.ramp {slow} {y} (hy : Positioned slow y) :
    Ramp (alone slow) (bankHeights fun _ => y) :=
  (standard slow).ramp (Disc.const y) (fun _ _ => hy)

namespace Charged
variable {slow q} (h : Charged slow q) {y} (hy : Positioned slow y) (i : Side)
include h hy

theorem plays_phi : Plays slow (draw i q y).1 (potentialAt i q y) :=
  (h.raw.psi_spool hy.ramp i).plays (w := standard slow)
    (fun _ => phi_one _) (standard slow).zero

theorem plays_vol : Plays slow (draw i q y).2 (fluxAt i q y) :=
  (h.raw.vol_spool hy.ramp i).plays (w := standard slow)
    (fun _ => le_rfl) (standard slow).zero

theorem draw_bound : ‖(draw i q y).1‖ ≤ scalePowerNorm 1 := by
  apply TrigonometricField.norm_le
  intro p hp
  rw [(h.plays_phi hy i).norm hp]
  exact ((h.raw.psi_spool hy.ramp i).jet (u := readTag 0 p)
    ((standard slow).anchor (mem_skin.mp hp))).norm.trans (phi_one _)

theorem draw_stride_bound : ‖stride (draw i q y).1‖ ≤ fee := by
  apply TrigonometricField.norm_le
  intro p hp
  have hp' := h.plays_phi hy i
  rw [← real_norm hp'.clean.stride, hp'.stride hp]
  exact h.raw.tang_bound hy.ramp i ((standard slow).anchor (mem_skin.mp hp)) _

omit hy in
/-- The bank interface matches the site solution if we use the outputs of `draw`. -/
theorem matches_draw [BankJump] (a : Offer)
    (hall : ∀ i, Positioned slow (bank a i) ∧
      psiTrace a i = (draw i q (bank a i)).1 ∧
      cTrace a i = stride (draw i q (bank a i)).1 ∧
      gTrace a i = (draw i q (bank a i)).2)
    {t} (ht : t ∈ hours.dom) : Matches (lake q t) a t := by
  rintro i ⟨x, θ⟩
  dsimp only
  have hx : (t, x) ∈ skin.dom := mem_skin.mpr ht
  obtain ⟨hy, hp', hc, hg⟩ := hall i
  have hh := hy.ramp
  have hs := (standard slow).anchor ht
  have hr : Regular (bankLane (bank a i) t) := hh.slice_regular hs
  obtain ⟨d, e⟩ := bar_derivatives hr t θ x
  rw [show bankX a i t = fun z => bar t (bankLane (bank a i) t) z.2 z.1 from rfl,
    d, e, hp', hc, hg, (h.plays_phi hy i).eval hx, (h.plays_phi hy i).stride hx,
    (h.plays_vol hy i).eval hx]
  have k := h.raw
  exact ⟨hy.bound hx, k.phi_any hh i hs θ x, k.az_any hh i hs θ x,
    k.tangent_any hh i hs θ x, k.flux_any hh i hs θ x⟩

end Charged

/-- The bank traces themselves remain analytic along discs in the inputs. -/
theorem draw_disc {q : 𝓡 → Charge} {y : 𝓡 → Skin} {slow}
    (hq : Disc q) (hs : ∀ z, ‖z‖ < 1 → Charged slow (q z))
    (hy : Disc y) (hp : ∀ z, ‖z‖ < 1 → Positioned slow (y z)) (i) :
    Disc (fun z => draw i (q z) (y z)) := by
  have a := (standard slow).raw (q := q) (by simpa [Window.Test, standard]) hs
  have b := (standard slow).ramp (y := y) (by simpa [Window.Test, standard]) hp
  exact ((a.psi_spool b i).disc (fun _ => phi_one _)).prodMk
    ((a.vol_spool b i).disc (fun _ => le_rfl))

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
