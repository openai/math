module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB.Free
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.StageOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.WKB

open scoped Names

open_stabilization_methods

/-!
# WKB recursion

See Xh3. We use the same inhomogeneous recursion in
both the sheet and fan regimes. All amplitudes complexified; all uses
of the equation on real fields.

* Conjugation (`lin_project`) gives the quadratic polynomial in
  frequency with coefficients lead (principal), transport, and the
  operator itself.
* `Media.solve`: solve with arbitrary right hand side (amplitude)
  through any specified number of steps. The construction is pointwise
  in the frequency variable, given an operator to solve the TT transport
  equation. A `Draft` carries both an amplitude and the gap in the
  equation so far. `Media.step` is flexible to allow prescribing data
  at the first step.
* `Holds.solve`: estimates and accuracy after recursion. `Holds`
  at a fixed mode lets us make assertions on a set G of points
  if transport estimates close on G.
* `Connects.solve`: continuity through standard derivatives.
* Synthesis: `Unites` relates fields to their syntheses and lets
  us commute operators through synthesis. `Audible` includes parametric
  continuity. `weave` for superpositions of modulated amplitudes.
* `Media.chop`: amplitude of a commutator term used in the
  long-range correction.
-/

set_option autoImplicit false

noncomputable section
public section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse SmoothBranching.Rig.Pulse.WKB

open SmoothBranching.Ultra _root_.Filter Topology SmoothBranching.EAlg _root_.Matrix SmoothBranching.Render
open scoped _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "Y" => V 3
local notation "Z" => V 4
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

/-! ## Complex algebra -/

@[expose] def imPart : C →L[ℝ] H :=
  LinearMap.toContinuousLinearMap ⟨⟨Profile.im,Profile.im_add⟩,Profile.im_smul⟩

def join : H × H →L[ℝ] C :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h i => ⟨h.1 i,h.2 i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := by
      funext i
      apply Complex.ext <;> simp
  }

lemma real_join (w : H × H) : WKB.realPart (join w) = w.1 := by rfl
lemma im_join (w : H × H) : imPart (join w) = w.2 := by rfl

lemma ri_ext {a b : C} (h : WKB.realPart a = WKB.realPart b) (g : imPart a = imPart b) :
    a = b := congrArg₂ (fun x y => join (x,y)) h g

@[expose] def tilt (a : C) := join (-imPart a, WKB.realPart a)
@[expose] def mix (M : Mat 10 10) (a : C) := join (M *ᵥ WKB.realPart a,M *ᵥ imPart a)

lemma mix_one (a : C) : mix 1 a = a := by
  apply ri_ext <;> simp [mix,real_join,im_join]

lemma mix_sub (M : Mat 10 10) (a b : C) : mix M (a-b) = mix M a - mix M b := by
  apply ri_ext <;> simp [mix,real_join,im_join,mulVec_sub]

lemma sub_mix (M N : Mat 10 10) (a : C) : mix (M-N) a = mix M a - mix N a := by
  apply ri_ext <;> simp [mix,real_join,im_join,sub_mulVec]

lemma mix_mix (M N : Mat 10 10) (a : C) : mix M (mix N a) = mix (M*N) a := by
  simp [mix,real_join,im_join,mulVec_mulVec]

lemma zero_mix (a : C) : mix 0 a = 0 := by
  apply ri_ext <;> simp [mix,real_join,im_join]

lemma mix_smul (M : Mat 10 10) (c : ℝ) (a : C) : mix M (c • a) = c • mix M a := by
  apply ri_ext <;> simp [mix,real_join,im_join,mulVec_smul]

/-- Read out one real polarization. -/
@[expose] def project (x : ℝ) : C →L[ℝ] H :=
  Real.cos x • WKB.realPart - Real.sin x • imPart

lemma project_apply (x : ℝ) (a : C) : project x a = WKB.realPart (spiral x a) := by
  funext i
  simp [project,spiral,realPart_apply,Profile.re,mul_comm (Complex.I) (x : ℂ)]
  exact .inl rfl

lemma project_mix (x : ℝ) (M : Mat 10 10) (a : C) :
    project x (mix M a) = M *ᵥ project x a := by
  simp [mix,project,real_join,im_join,mulVec_smul,mulVec_sub]

lemma project_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f : E → C} {s : E → ℝ} {x : E} (hs : ContDiffAt ℝ k s x)
    (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => project (s y) (f y)) x :=
  ((hs.cos.smul contDiffAt_const).sub
    (hs.sin.smul contDiffAt_const)).clm_apply hf

open SmoothBranching.Cyl

lemma lin_neg (S : Co) (f : Fabric) : Lin S (-f) = -Lin S f := by
  simpa only [neg_one_smul] using lin_smul S (-1) f

lemma lin_sub {S : Co} {z : Z} (hs : Sound S z) {f g : Fabric} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    Lin S (f-g) z = Lin S f z - Lin S g z := by
  rw [sub_eq_add_neg,lin_add (h := -g) hs hf hg.neg,lin_neg,Pi.neg_apply,← sub_eq_add_neg]

/-! ## Conjugation -/

abbrev Amp (P : Type) := P → Z → C

@[expose] def motion (S : Co) (s : Z → ℝ) (f : Z → C) (z : Z) :=
  join (TOp S s (fun y => WKB.realPart (f y)) z, TOp S s (fun y => imPart (f y)) z)

@[expose] def base (S : Co) (f : Z → C) (z : Z) :=
  join (Lin S (fun y => WKB.realPart (f y)) z, Lin S (fun y => imPart (f y)) z)

lemma lin_project [Gravity.API] {S : Co} {z : Z} {s : Z → ℝ} (hs : Sound S z)
    (hd : ContDiffAt ℝ 2 s z) (L : ℝ) {f : Z → C} (hf : ContDiffAt ℝ 2 f z) :
    Lin S (fun y => project (L*s y) (f y)) z =
      project (L*s z)
        (L^2 • mix (lead (S z) (covector s z)) (f z) +
         (L • tilt (motion S s f z) + base S f z)) := by
  let c (x : ℝ) := Real.cos (L*x)
  let t (x : ℝ) := Real.sin (L*x)
  have dc (x : ℝ) : HasDerivAt c (-t x * L) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul L).cos
  have dt (x : ℝ) : HasDerivAt t (c x * L) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul L).sin
  have hc : ContDiffAt ℝ 2 c (s z) := (contDiffAt_const.mul contDiffAt_id).cos
  have ht : ContDiffAt ℝ 2 t (s z) := (contDiffAt_const.mul contDiffAt_id).sin
  have hr := WKB.realPart.contDiff.comp_contDiffAt z hf
  have hi := imPart.contDiff.comp_contDiffAt z hf
  change Lin S (c ∘ s • WKB.realPart ∘ f - t ∘ s • imPart ∘ f) z = _
  rw [lin_sub hs ((hc.comp z hd).smul hr) ((ht.comp z hd).smul hi),
      lin_phase hd hr dc (fun x => (dt x).neg.mul_const L) hc hs,
      lin_phase hd hi dt (fun x => (dc x).mul_const L) ht hs]
  simp only [project,_root_.sub_apply,_root_.smul_apply,map_add,
    map_smul,mix,tilt,motion,base,real_join,im_join,Function.comp_def,c,t]
  module

/-! ## The recurrence -/

/-- Mode-dependent ingredients for a WKB recursion. -/
structure Media (P : Type) where
  S : P → Co
  front : P → Front
  freq : P → ℝ
  send : (P → Fabric) → P → Fabric

variable {P : Type}

/-- A correction and the new target (old target minus Lin applied to the correction). -/
structure Draft (P : Type) where
  field : Amp P
  gap : Amp P

@[expose] def append (d e : Draft P) : Draft P :=
  ⟨fun p y => d.field p y + e.field p y,e.gap⟩

namespace Media

variable (m : Media P)
@[expose] def phase (p : P) := (m.front p).phase
@[expose] def axis (p : P) := (m.front p).w

@[expose] def emit (f : Amp P) (p : P) (z : Z) : H :=
  project (m.freq p * m.phase p z) (f p z)

@[expose] def Accurate (p : P) (z : Z) (q : Amp P) (d : Draft P) :=
  Lin (m.S p) (m.emit d.field p) z = m.emit q p z - m.emit d.gap p z

@[expose] def middle (v : Amp P) : Amp P :=
  fun p z => m.freq p • tilt (motion (m.S p) (m.phase p) (v p) z)

@[expose] def side (q v : Amp P) : Amp P :=
  fun p z => (m.freq p)⁻¹ ^ 2 •
    mix (sidecar (m.S p z) (m.axis p z)) (q p z - m.middle v p z)

@[expose] def step (q v : Amp P) : Draft P :=
  let w := m.side q v
  ⟨fun p z => v p z + w p z, fun p z =>
    -(base (m.S p) (v p) z + m.middle w p z + base (m.S p) (w p) z)⟩

@[expose] def feed (q : Amp P) : Amp P :=
  fun p z => join (
    m.send (fun j y => (m.freq j)⁻¹ • imPart (q j y)) p z,
    m.send (fun j y => -(m.freq j)⁻¹ • WKB.realPart (q j y)) p z)

/-- Improve to n steps in total. -/
def solve : ℕ → Amp P → Draft P
  | 0, q => ⟨fun _ _ => 0,q⟩
  | n+1, q =>
    let d := m.step q (m.feed q)
    append d (solve n d.gap)

@[expose] def Receives (p : P) (z : Z) (q v : Amp P) :=
  mix (tt (m.axis p z)) (v p z) = v p z ∧
  mix (tt (m.axis p z)) (q p z - m.middle v p z) = 0

variable {m} {p : P} {z : Z} {q v : Amp P}

lemma emit_cd (hc : ContDiffAt ℝ 2 (m.phase p) z)
    (hv : ContDiffAt ℝ 2 (v p) z) : ContDiffAt ℝ 2 (m.emit v p) z :=
  project_cd (contDiffAt_const.mul hc) hv

private lemma add (hs : Sound (m.S p) z) (hc : ContDiffAt ℝ 2 (m.phase p) z)
    (hv : ContDiffAt ℝ 2 (v p) z) (hq : ContDiffAt ℝ 2 (q p) z) :
    Lin (m.S p) (m.emit (fun j y => v j y + q j y) p) z =
      Lin (m.S p) (m.emit v p) z + Lin (m.S p) (m.emit q p) z := by
  have e : m.emit (fun j y => v j y + q j y) p = m.emit v p + m.emit q p :=
    funext fun _ => map_add _ _ _
  rw [e,lin_add hs (emit_cd hc hv) (emit_cd hc hq)]

private lemma accurate_append {d e : Draft P}
    (hs : Sound (m.S p) z) (hc : ContDiffAt ℝ 2 (m.phase p) z)
    (hd : ContDiffAt ℝ 2 (d.field p) z) (he : ContDiffAt ℝ 2 (e.field p) z)
    (h : m.Accurate p z q d) (g : m.Accurate p z d.gap e) :
    m.Accurate p z q (append d e) := by
  refine (add hs hc hd he).trans ?_
  rw [h,g,sub_add_sub_cancel]; rfl

private lemma accurate_step [Gravity.API] (h : (m.front p).Ride (m.S p) z)
    (hl : m.freq p ≠ 0) (hrec : m.Receives p z q v)
    (hv : ContDiffAt ℝ 2 (v p) z) (hw : ContDiffAt ℝ 2 (m.side q v p) z) :
    m.Accurate p z q (m.step q v) := by
  have hc : ContDiffAt ℝ 2 (m.phase p) z := h.good.phase
  have ht : TracksRay (m.S p z) (m.axis p z) := h.tracks
  have hd : covector (m.phase p) z = wick (m.axis p z) := h.cov
  have e₁ : mix (lead (m.S p z) (wick (m.axis p z))) (v p z) = 0 := by
    rw [← hrec.1,mix_mix,ht.lead_tt,zero_mix]
  have e₂ : m.freq p ^ 2 • mix (lead (m.S p z) (wick (m.axis p z))) (m.side q v p z) =
      q p z - m.middle v p z := by
    rw [side,mix_smul,mix_mix,ht.lead_sidecar,sub_mix,hrec.2,sub_zero,mix_one,inv_pow,
      smul_inv_smul₀ (pow_ne_zero _ hl)]
  refine (add h.sound hc hv hw).trans ?_
  unfold emit
  rw [lin_project h.sound hc _ hv,lin_project h.sound hc _ hw,hd,e₁,e₂,smul_zero,zero_add,
    ← map_add,← map_sub]
  refine congrArg _ ?_
  dsimp only [step,middle]
  abel

lemma receives_pair (hl : m.freq p ≠ 0) (f g : P → Fabric)
    (hf : TT (m.axis p z) (f p z)) (hg : TT (m.axis p z) (g p z))
    (hf' : tt (m.axis p z) *ᵥ TOp (m.S p) (m.phase p) (f p) z =
      tt (m.axis p z) *ᵥ ((m.freq p)⁻¹ • imPart (q p z)))
    (hg' : tt (m.axis p z) *ᵥ TOp (m.S p) (m.phase p) (g p) z =
      tt (m.axis p z) *ᵥ (-(m.freq p)⁻¹ • WKB.realPart (q p z))) :
    m.Receives p z q (fun j y => join (f j y,g j y)) := by
  constructor
  · simp only [mix,real_join,im_join,hf.tt_eq,hg.tt_eq]
  apply ri_ext <;> simp only [middle,mix,tilt,motion,real_join,im_join,map_zero,map_sub,map_smul,
    mulVec_sub,mulVec_smul,mulVec_neg,hf',hg',neg_smul,neg_neg,smul_inv_smul₀ hl,sub_self]

end Media

/-! ## Operator sizes -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {b : Budget}
  {p : Hy P} {z : Hy Z} {l α A B : Hy ℝ}
  {S : Hy (P → Co)} {u : Hy (P → Z → ℝ)} {f : Hy (Amp P)}

lemma cell_split (hf : Cell b l A f p z) :
    Cell b l A (fun j y => WKB.realPart (f j y)) p z ∧ Cell b l A (fun j y => imPart (f j y)) p z := by
  constructor <;> pjet [hf]

lemma cell_base [Calibrated] (hs : Sturdy b l α S p z) (hf : Cell b l A f p z) :
    Cell b l (A/(α^2*l^2)) (fun j => base (S j) (f j)) p z := by
  unfold base
  pjet [hs.rates.lin (cell_split hf).1,hs.rates.lin (cell_split hf).2]

lemma cell_motion [Calibrated] (hs : Sturdy b l α S p z) (hu : Cell b l B u p z)
    (hf : Cell b l A f p z) :
    Cell b l (A*B/(α^2*l^2)) (fun j => motion (S j) (u j) (f j)) p z := by
  unfold motion
  pjet [hs.rates.top hu (cell_split hf).1,hs.rates.top hu (cell_split hf).2]

/-! ## Recursion estimates -/

/-- Medium at one mode, on a family G of points closed under transport.
With size α and inner scale R. The send formula estimates at full scale,
also gaining R at the inner scale (for sheets near the vertex). -/
structure Holds (b : Budget) (r : Hy ℝ) (m : Hy (Media P)) (p : Hy P)
    (α R : Hy Z → Hy ℝ) (G : Hy Z → Prop) : Prop where
  pos : Ev (0 < r)
  small : r ≲[b] 1
  freq : m.freq p ≐[b] r⁻¹
  jet : AllJetAt b r⁻¹ m.freq p
  scale {z : Hy Z} (hz : G z) : Ev (0 < R z) ∧ r ≲[b] R z ∧ R z ≲[b] 1
  sturdy {z : Hy Z} (hz : G z) : Sturdy b 1 (α z) m.S p z
  ride {z : Hy Z} (hz : G z) : Ev ((m.front p).Ride (m.S p) z)
  phase {z : Hy Z} (hz : G z) : Pulse.Joint b 1 m.phase p z
  axis {z : Hy Z} (hz : G z) : Pulse.Joint b 1 m.axis p z
  send {A : Hy ℝ} {q : Hy (P → Fabric)}
    (hq : ∀ y : Hy Z, G y → Pulse.Joint b (A / α y ^3) q p y) {z : Hy Z} (hz : G z) :
      Pulse.Joint b (A / α z) (m.send q) p z ∧ Cell b (R z) (A*R z / α z) (m.send q) p z ∧
      Ev (TT (m.axis p z) (m.send q p z) ∧
        tt (m.axis p z) *ᵥ TOp (m.S p) (m.phase p) (m.send q p) z =
        tt (m.axis p z) *ᵥ q p z)

section
variable {r : Hy ℝ} {m : Hy (Media P)} {a R : Hy Z → Hy ℝ} {G : Hy Z → Prop}
  {q v : Hy (Amp P)}

namespace Holds
open scoped SmoothBranching.Ultra.Grow

variable (h : Holds b r m p a R G)
include h

lemma freq_ne : Ev (m.freq p ≠ 0) := by ugrow [h.pos,h.freq]

lemma jet_inv : AllJetAt b r (fun i => (m.freq i)⁻¹) p := by
  pjet [h.jet,h.pos,h.freq,h.freq_ne]

lemma side_matrix [Calibrated] (hz : G z) :
    Pulse.Joint b (a z ^2) (fun j y => sidecar (m.S j y) (m.axis j y)) p z :=
  Cell.unit.mp ((h.sturdy hz).rates.side (Cell.unit.mpr (h.axis hz))
    ((h.ride hz).mono fun g => g.tracks))

lemma cell_side [Calibrated] (hz : G z) (hl : l ≲[b] 1)
    (hv : Cell b l A (fun j => motion (m.S j) (m.phase j) (v j)) p z)
    (hq : Cell b l (A/r) q p z) :
    Cell b l (A*r * a z ^2) (m.side q v) p z := by
  unfold Media.side mix Media.middle tilt
  pjet [hv,hq,(h.side_matrix hz).cell hl,h.pos,
    Cell.first (l := l) h.jet z,Cell.first (l := l) h.jet_inv z]

lemma step_side [Calibrated] (hz : G z)
    (hq : Pulse.Joint b (A/r / a z ^3) q p z) (hv : Pulse.Joint b (A / a z) v p z) :
    Pulse.Joint b (A*r / a z) (m.side q v) p z := by
  have s := h.sturdy hz
  refine Cell.unit.mp ((h.cell_side (A := A / a z ^3) hz (.refl 1)
    ((cell_motion s (Cell.unit.mpr (h.phase hz)) (Cell.unit.mpr hv)).mono ?_)
    (Cell.unit.mpr (hq.mono ?_))).mono ?_) <;> ugrow [s.size,h.pos]

variable [Calibrated] [Gravity.API]

lemma step (hz : G z)
    (hq : Pulse.Joint b (A/r / a z ^3) q p z) (hv : Pulse.Joint b (A / a z) v p z)
    (hrec : Ev (m.Receives p z q v)) :
    Pulse.Joint b (A / a z) (m.step q v).field p z ∧
    Pulse.Joint b (A / a z ^3) (m.step q v).gap p z ∧
    Ev (m.Accurate p z q (m.step q v)) := by
  have s := h.sturdy hz
  have hw := h.step_side hz hq hv
  refine ⟨?_,?_,?_⟩
  · dsimp only [Media.step]; pjet [hv,hw,h.small]
  · dsimp only [Media.step, Media.middle,tilt]
    pjet [Cell.unit.mp (cell_base s (Cell.unit.mpr hv)),
      Cell.unit.mp (cell_base s (Cell.unit.mpr hw)),
      Cell.unit.mp (cell_motion s (Cell.unit.mpr (h.phase hz)) (Cell.unit.mpr hw)),
      Joint.first h.jet z,s.size,h.pos,h.small]
  · filter_upwards [h.ride hz,h.freq_ne,hrec,(hv.fix 2).cd,(hw.fix 2).cd] with _ g l e v w
    exact Media.accurate_step g l e v w

omit [Calibrated] [Gravity.API] in
private lemma feed
    (hq : ∀ y : Hy Z, G y → Pulse.Joint b (A/r / a y ^3) q p y) (hz : G z) :
    Pulse.Joint b (A / a z) (m.feed q) p z ∧
    Cell b (R z) (A*R z / a z) (m.feed q) p z ∧
    Ev (m.Receives p z q (m.feed q)) := by
  obtain ⟨f,g,e⟩ := h.send (A := A) (q := fun j y => (m.freq j)⁻¹ • imPart (q j y))
    (fun y hy => by pjet [Joint.first h.jet_inv y,hq y hy,h.pos]) hz
  obtain ⟨f',g',e'⟩ := h.send (A := A) (q := fun j y => -(m.freq j)⁻¹ • WKB.realPart (q j y))
    (fun y hy => by pjet [Joint.first h.jet_inv y,hq y hy,h.pos]) hz
  unfold Media.feed
  refine ⟨by pjet [f,f'],by pjet [g,g'],?_⟩
  filter_upwards [h.freq_ne,e,e'] with _ l e e'
  exact Media.receives_pair l _ _ e.1 e'.1 e.2 e'.2

omit [Calibrated] [Gravity.API] in
lemma append_accurate (hz : G z) {d e : Hy (Draft P)}
    (hd : Pulse.Joint b A d.field p z) (he : Pulse.Joint b B e.field p z)
    (hg : Ev (m.Accurate p z q d)) (hf : Ev (m.Accurate p z d.gap e)) :
    Ev (m.Accurate p z q (append d e)) := by
  filter_upwards [h.ride hz,(hd.fix 2).cd,(he.fix 2).cd,hg,hf] with _ g a b c d
  exact Media.accurate_append g.sound g.good.phase a b c d

lemma solve (n : ℕ) (hq : ∀ y : Hy Z, G y → Pulse.Joint b (A / a y ^3) q p y) (hz : G z) :
    Pulse.Joint b (A*r / a z) (m.solve n q).field p z ∧
    Cell b (R z) (A*r*R z / a z) (m.solve n q).field p z ∧
    Pulse.Joint b (A * r^n / a z ^3) (m.solve n q).gap p z ∧
    Ev (m.Accurate p z q (m.solve n q)) := by
  induction n generalizing A q with
  | zero =>
    simp only [Media.solve,pow_zero,mul_one]
    refine ⟨AllJetAt.zero,AllJetAt.zero,hq z hz,.of_forall ?_⟩
    intro i
    have e : m.emit (fun _ _ => 0) p = 0 := funext fun _ => map_zero _
    simp [Media.Accurate,e,lin_zero]
  | succ n ih =>
    simp only [Media.solve]
    have bq (y : Hy Z) (hy : G y) : Pulse.Joint b (A*r/r / a y ^3) q p y :=
      (hq y hy).mono (by ugrow [h.pos])
    have one := fun (y : Hy Z) (hy : G y) =>
      h.step hy (bq y hy) (h.feed bq hy).1 (h.feed bq hy).2.2
    obtain ⟨f,_,g,u⟩ := ih (fun y hy => (one y hy).2.1)
    obtain ⟨f₀,_,u₀⟩ := one z hz
    refine ⟨?_,?_,g.mono ?_,h.append_accurate hz f₀ f u₀ u⟩
    · exact f₀.add (f.mono (by ugrow [h.small]))
    · have c := h.scale hz
      exact Cell.add
        ((h.feed bq hz).2.1.add
          (((h.step_side hz (bq z hz) (h.feed bq hz).1).cell c.2.2).mono (by ugrow [c])))
        ((f.cell c.2.2).mono (by ugrow [c]))
    · simp only [pow_succ]; ugrow []

end Holds
end

/-! ## Continuity -/

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}

lemma arrives_mix {mat : Hy (I → P → Mat 10 10)} {g : Hy (I → P → C)}
    (hm : Arrives K mat t p) (hg : Arrives K g t p) :
    Arrives K (fun u j => mix (mat u j) (g u j)) t p :=
  ((hm.mv (hg.map WKB.realPart)).prodMk (hm.mv (hg.map imPart))).map join

lemma arrives_tilt {g : Hy (I → P → C)} (hg : Arrives K g t p) :
    Arrives K (fun u j => tilt (g u j)) t p :=
  ((hg.map imPart).neg.prodMk (hg.map WKB.realPart)).map join

lemma both_split {g : Hy (I → Amp P)} (hg : Both K g t p z) :
    Both K (fun u j y => WKB.realPart (g u j y)) t p z ∧
    Both K (fun u j y => imPart (g u j y)) t p z :=
  ⟨hg.map WKB.realPart,hg.map imPart⟩

lemma both_base {S : Hy (I → P → Co)} {g : Hy (I → Amp P)}
    (hs : Sails K S t p z) (hg : Both K g t p z) :
    Both K (fun u j => base (S u j) (g u j)) t p z :=
  ((hs.lin (both_split hg).1).prodMk (hs.lin (both_split hg).2)).map join

lemma both_motion {S : Hy (I → P → Co)} {s : Hy (I → P → Z → ℝ)} {g : Hy (I → Amp P)}
    (hs : Sails K S t p z) (hu : Both K s t p z) (hg : Both K g t p z) :
    Both K (fun u j => motion (S u j) (s u j) (g u j)) t p z := by
  exact ((hs.top hu (both_split hg).1).prodMk (hs.top hu (both_split hg).2)).map join

structure Connects (K : Hy (Set I)) (m : Hy (I → Media P))
    (t : Hy I) (p : Hy P) (G : Hy Z → Prop) : Prop where
  mem : Ev (t ∈ K)
  freq : Arrives K (fun u => (m u).freq) t p
  ne : Ev ((m t).freq p ≠ 0)
  co {z : Hy Z} (hz : G z) : Both K (fun u => (m u).S) t p z
  phase {z : Hy Z} (hz : G z) : Both K (fun u => (m u).phase) t p z
  axis {z : Hy Z} (hz : G z) : Both K (fun u => (m u).axis) t p z
  ride {z : Hy Z} (hz : G z) : Ev (((m t).front p).Ride ((m t).S p) z)
  send {q : Hy (I → P → Fabric)}
    (hq : ∀ y : Hy Z, G y → Both K q t p y) {z : Hy Z} (hz : G z) :
      Both K (fun u => (m u).send (q u)) t p z

abbrev Live (K : Hy (Set I)) (d : Hy (I → Draft P)) (t : Hy I) (p : Hy P) (z : Hy Z) :=
  Both K (fun u => (d u).field) t p z ∧ Both K (fun u => (d u).gap) t p z

lemma Live.append {d e : Hy (I → Draft P)}
    (hd : Live K d t p z) (he : Live K e t p z) :
    Live K (fun u => append (d u) (e u)) t p z :=
  ⟨hd.1.add he.1,he.2⟩

namespace Connects

variable {m : Hy (I → Media P)} {G : Hy Z → Prop}
  (h : Connects K m t p G) {q v : Hy (I → Amp P)} (hz : G z)
include h hz

lemma feed (hq : ∀ y : Hy Z, G y → Both K q t p y) :
    Both K (fun u => (m u).feed (q u)) t p z := by
  have l := h.freq.inv h.ne
  have re := h.send (q := fun u j y => ((m u).freq j)⁻¹ • imPart (q u j y))
    (fun y hy => (Both.first l y).smul ((hq _ hy).map imPart)) hz
  have im := h.send (q := fun u j y => -((m u).freq j)⁻¹ • WKB.realPart (q u j y))
    (fun y hy => (Both.first l y).neg.smul ((hq _ hy).map WKB.realPart)) hz
  exact (re.prodMk im).map join

variable [Calibrated]

lemma sails : Sails K (fun u => (m u).S) t p z :=
  (h.co hz).sails h.mem ((h.ride hz).mono fun r => r.sound.det)

lemma middle (hv : Both K v t p z) :
    Both K (fun u => (m u).middle (v u)) t p z :=
  (Both.first h.freq z).smul (arrives_tilt (both_motion (h.sails hz) (h.phase hz) hv))

lemma step (hq : Both K q t p z) (hv : Both K v t p z) :
    Live K (fun u => (m u).step (q u) (v u)) t p z := by
  have s := h.sails hz
  have w : Both K (fun u => (m u).side (q u) (v u)) t p z :=
    ((Both.first (h.freq.inv h.ne) z).pow 2).smul (arrives_mix
      (s.side (h.axis hz) ((h.ride hz).mono fun r => r.tracks))
      (hq.sub (h.middle hz hv)))
  exact ⟨hv.add w,(((both_base s hv).add (h.middle hz w)).add (both_base s w)).neg⟩

lemma solve (n : ℕ) (hq : ∀ y : Hy Z, G y → Both K q t p y) :
    Live K (fun u => (m u).solve n (q u)) t p z := by
  induction n generalizing q with
  | zero =>
    simp only [Media.solve]
    exact ⟨Arrives.zero,hq z hz⟩
  | succ n ih =>
    simp only [Media.solve]
    have f := fun y hy => h.step hy (hq y hy) (h.feed hy hq)
    exact (f z hz).append (ih (fun y hy => (f y hy).2))

end Connects

/-! ## Commuting through synthesis -/

open MeasureTheory

section

variable {W E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasureSpace W]

/-- Corresponding values across an integral. -/
structure Match (w : Window W) (f : W → E) (v : E) : Prop where
  fit : Fittable w f
  eq : synth w f = v

namespace Match

variable {w : Window W} {f g : W → E} {u v : E}

lemma unique (h : Match w f u) (k : Match w f v) : u = v := h.eq.symm.trans k.eq

lemma congr [NormedAddCommGroup W] (h : Match w f u) (hw : Valid w)
    (e : ∀ i ∈ w.band, f i = g i) : Match w g u := by
  have e' : (fun i => w.wt i • g i) = (fun i => w.wt i • f i) := by
    funext i
    by_cases hi : i ∈ w.band
    · rw [e i hi]
    · rw [hw.2 i hi,zero_smul,zero_smul]
  exact ⟨by unfold Fittable; rw [e']; exact h.fit, by unfold synth; rw [e']; exact h.eq⟩

lemma map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (h : Match w f u) : Match w (fun i => L (f i)) (L u) := by
  constructor
  · simpa only [Fittable,map_smul] using L.integrable_comp h.fit
  · rw [← h.eq,synth,synth,← L.integral_comp_comm h.fit]
    simp only [map_smul]

lemma zero : Match w (fun _ => (0:E)) 0 :=
  ⟨by simp [Fittable],by simp [synth]⟩

lemma sub (h : Match w f u) (k : Match w g v) :
    Match w (fun i => f i - g i) (u-v) :=
  ⟨by simp only [Fittable,smul_sub]; exact Integrable.sub h.fit k.fit,
    by rw [← h.eq,← k.eq,synth_sub h.fit k.fit]⟩

lemma neg (h : Match w f u) : Match w (fun i => -f i) (-u) := by
  simpa only [zero_sub] using zero.sub h

lemma add (h : Match w f u) (k : Match w g v) :
    Match w (fun i => f i + g i) (u+v) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

lemma sum {ι : Type} {f : ι → W → E} {g : ι → E}
    (t : Finset ι) (h : ∀ i, Match w (f i) (g i)) :
    Match w (fun j => ∑ i ∈ t, f i j) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

lemma mv {f : W → H} {u : H} (h : Match w f u) (M : Mat 10 10) :
    Match w (fun i => M *ᵥ f i) (M *ᵥ u) :=
  h.map (mulVecB M)
end Match

variable [NormedAddCommGroup W] [NormedSpace ℝ W]
  [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)]
  {w : Window W}

omit [NormedSpace ℝ W] [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)] in
lemma synth_set (hw : Valid w) (f : W → E) :
    synth w f = ∫ i in w.band, w.wt i • f i :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun i hi =>
    show w.wt i • f i = 0 by rw [hw.2 i hi,zero_smul])).symm

/-- Correspondence through n derivatives at z. -/
structure Unites (n : ℕ) (w : Window W) (f : W → Z → E) (g : Z → E) (z : Z) : Prop where
  nice : Nice n w
  joint : Together n w (fun p => f p.1 p.2) z
  eq : g =ᶠ[𝓝 z] fun y => synth w (fun i => f i y)

namespace Unites

variable {n : ℕ} {f : W → Z → E} {g : Z → E} {z : Z} (h : Unites n w f g z)
include h

lemma value : Match w (fun i => f i z) (g z) :=
  ⟨h.joint.fit h.nice,h.eq.self_of_nhds.symm⟩

omit [BorelSpace W] [IsFiniteMeasureOnCompacts (volume : Measure W)] in
lemma part {i : W} (hi : i ∈ w.band) : ContDiffAt ℝ n (f i) z :=
  (h.joint i hi).comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma bulk : ContDiffAt ℝ n g z := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ h.eq
  simp only [synth_set h.nice.1]
  exact contDiffAt_setIntegral_compact h.nice.1.1 (fun i hi =>
    ((h.nice.2 i hi).comp _ contDiffAt_snd).smul
      ((h.joint i hi).comp (z,i) (contDiffAt_snd.prodMk contDiffAt_fst))) (by simp)

lemma map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) :
    Unites n w (fun i y => L (f i y)) (fun y => L (g y)) z := by
  refine ⟨h.nice,fun i hi => L.contDiff.comp_contDiffAt _ (h.joint i hi),?_⟩
  filter_upwards [h.eq,h.joint.eventually h.nice.1] with y e f
  exact (Match.map L ⟨f.fit h.nice,e.symm⟩).eq.symm

lemma diff {k : ℕ} (hk : k < n) :
    Unites k w (fun i => fderiv ℝ (f i)) (fderiv ℝ g) z := by
  refine ⟨⟨h.nice.1,fun i hi => (h.nice.2 i hi).of_le (by exact_mod_cast hk.le)⟩,?_,?_⟩
  · intro i hi
    exact ContDiffAt.fderiv (f := fun p : W × Z => f p.1)
      ((h.joint i hi).comp ((i,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by exact_mod_cast hk)
  refine h.eq.fderiv.trans ?_
  have hn : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.succ_pos k).trans_le hk
  simp only [synth_set h.nice.1]
  filter_upwards [h.joint.eventually h.nice.1] with y hf
  refine (hasFDerivAt_setIntegral_compact h.nice.1.1 (fun i hi => ?_)).fderiv.trans ?_
  · exact (((h.nice.2 i hi).comp _ contDiffAt_snd).smul
      ((hf i hi).comp (y,i) (contDiffAt_snd.prodMk contDiffAt_fst))).of_le hn
  · refine setIntegral_congr_fun h.nice.1.1.measurableSet fun i hi => fderiv_const_smul ?_ _
    exact (((hf i hi).comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le hn).differentiableAt
      one_ne_zero

lemma pd_unites [CompleteSpace E] {k : ℕ} (hk : k < n) (i : Fin 4) :
    Unites k w (fun j => pd i (f j)) (pd i g) z :=
  (h.diff hk).map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

end Unites

lemma Unites.lin [Gravity.API] {S : Co} {z : Z} {f : W → Fabric} {g : Fabric}
    (h : Unites 2 w f g z) (hs : Sound S z) :
    Match w (fun i => Lin S (f i) z) (Lin S g z) := by
  let D (u : Fabric) :=
    -(∑ i, ∑ j, Pulse.principal (S z) i j *ᵥ pd i (pd j u) z) -
    (∑ i, lowerOne S i z *ᵥ pd i u z) - lowerZero S z *ᵥ u z
  have d (j) := h.pd_unites (k := 1) (by decide) j
  have d2 (i j) := (d j).pd_unites (k := 0) (by decide) i
  have e : Match w (fun i => D (f i)) (D g) :=
    .sub (.sub (.neg (.sum _ fun i => .sum _ fun j => (d2 i j).value.mv _))
      (.sum _ fun i => (d i).value.mv _)) (h.value.mv _)
  rw [lin_expand hs h.bulk]
  exact e.congr h.nice.1 fun _ hi => (lin_expand hs (h.part hi)).symm

lemma Unites.top {z : Z} {f : W → Fabric} {g : Fabric}
    (h : Unites 2 w f g z) (S : Co) (s : Z → ℝ) :
    Match w (fun i => TOp S s (f i) z) (TOp S s g z) := by
  unfold TOp
  exact .add (.sum _ fun i => (h.pd_unites (k := 1) (by decide) i).value.mv _) (h.value.mv _)

@[expose] def weave (w : Window W) (θ : W → Z → ℝ) (f : Amp W) (z : Z) :=
  WKB.realPart (synth w fun i => spiral (θ i z) (f i z))

lemma weave_unites {n : ℕ} (hw : Nice n w) {z : Z} {θ : W → Z → ℝ} {f : Amp W}
    (hθ : Together n w (fun p => θ p.1 p.2) z)
    (hf : Together n w (fun p => f p.1 p.2) z) :
    Unites n w (fun i y => project (θ i y) (f i y)) (weave w θ f) z := by
  simp only [project_apply]
  refine Unites.map ⟨hw,fun i hi => ?_,.rfl⟩ WKB.realPart
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt _ (hθ i hi))).cexp.smul
    (hf i hi)

/-! Continuity of synthesis. Use the continuous-map lifting argument on a compact frequency band. -/

private def gather {J : Type} [TopologicalSpace J] [CompactSpace J]
    [MeasurableSpace J] [BorelSpace J] (μ : Measure J) [IsFiniteMeasure μ] :
    ContinuousMap J F →L[ℝ] F := by
  have int (f : ContinuousMap J F) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : ContinuousMap J F →ₗ[ℝ] F :=
    { toFun := fun f => ∫ j, f j ∂μ
      map_add' := fun f g => integral_add (int f) (int g)
      map_smul' := fun _ _ => integral_smul .. }
  refine L.mkContinuous (μ.real Set.univ) (fun f => ?_)
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall fun j => f.norm_coe_le_norm j)

private lemma gather_tends {J : Type} {l : Filter J} {s : Set W} (hs : IsCompact s)
    {r : J → E × W → F} {r₀ : E × W → F} {x : E} {n : ℕ}
    (h : ∀ i ∈ s, TendsCAt n l r r₀ (x,i)) :
    TendsCAt n l (fun j y => ∫ i in s, r j (y,i)) (fun y => ∫ i in s, r₀ (y,i)) x := by
  let := isCompact_iff_compactSpace.mp hs
  let γ : ContinuousMap s W := ⟨_,continuous_subtype_val⟩
  let μ : Measure s := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply]
    simpa using hs.measure_lt_top (μ := volume)⟩
  have eq (f : E × W → F) (y : E) (c : ∀ i ∈ s, ContinuousAt f (y,i)) :
      gather μ (ContinuousMap.mkD (fun t => f (y,γ t)) 0) = ∫ i in s, f (y,i) := by
    have t : Continuous (fun t => f (y,γ t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (c _ t.property).comp (x := t) (continuousAt_const.prodMk γ.continuous.continuousAt)
    rw [ContinuousMap.mkD_of_continuous t]
    exact integral_subtype_comap hs.measurableSet (fun i => f (y,i))
  refine ((TendsCAt.mkD (γ := γ) (fun i => h _ i.property) (by simp)).clm (gather μ)).congr ?_ ?_
  · have u : ∀ᶠ p in l ×ˢ 𝓝 x, ∀ i ∈ s, ContinuousAt (r p.1) (p.2,i) := by
      refine hs.eventually_all fun i hi => ?_
      have t := (h i hi).eventually_continuousAt
      rw [nhds_prod_eq] at t
      exact tendsto_prodAssoc.eventually t
    exact u.mono fun _ hp => eq _ _ hp
  · exact (hs.eventually_forall_of_forall_eventually
      (fun i hi => (h i hi).eventually_continuousAt₀)).mono fun _ hp => eq _ _ hp

lemma arrives_synth {w : Hy (Window W)} (hw : Window.Ok b w)
    {f : Hy (I → W → E → F)} {x : Hy E}
    (hf : ∀ i : Hy W, Ev (i ∈ w.band) → Both K f t i x) :
    Arrives K (fun u y => synth w (fun i => f u i y)) t x := by
  intro n
  let g : Hy (I → E × W → F) := fun [_] u p => w.wt p.2 • f u p.2 p.1
  have h : Ev (∀ i ∈ w.band, TendsCAt n (𝓝[K] t) g (g t) (x,i)) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have s : Arrives K (fun _ => w.wt) t i := Arrives.fixed fun _ => (hw.jet hi _).cd
    have id := Arrives.id (K := K) (t := t) (x := (x,i))
    exact ((id.snd.andThen s).smul ((id.snd.prodMk id.fst).andThen (hf i hi))) n
  filter_upwards [h,hw.valid] with _ h v
  simp only [synth_set v]
  exact gather_tends v.1 h

end

lemma arrives_spiral {f : Hy (I → P → C)} {s : Hy (I → P → ℝ)}
    (hs : Arrives K s t p) (hf : Arrives K f t p) :
    Arrives K (fun u j => spiral (s u j) (f u j)) t p :=
  (hs.prodMk hf).post (a := fun v => spiral v.1 v.2) fun _ =>
    .of_forall ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt _
      contDiffAt_fst)).cexp.smul contDiffAt_snd)

section
variable [MeasureSpace P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]
  {w : Hy (Window P)}

structure Audible (K : Hy (Set I)) (w : Hy (Window P))
    (θ : Hy (I → P → Z → ℝ)) (f : Hy (I → Amp P)) (t : Hy I) (z : Hy Z) : Prop where
  phase (i : Hy P) (hi : Ev (i ∈ w.band)) : Both K θ t i z
  amplitude (i : Hy P) (hi : Ev (i ∈ w.band)) : Both K f t i z

namespace Audible

variable {θ : Hy (I → P → Z → ℝ)} {f : Hy (I → Amp P)}
  (h : Audible K w θ f t z)
include h

lemma arrives (hw : Window.Ok b w) :
    Arrives K (fun u => weave w (θ u) (f u)) t z :=
  (arrives_synth hw (f := fun u i y => spiral (θ u i y) (f u i y))
    (fun i hi => arrives_spiral (h.phase i hi) (h.amplitude i hi))).map WKB.realPart

lemma unites (hw : Window.Ok b w) (n : ℕ) :
    Ev (Unites n w (fun i y => project (θ t i y) (f t i y)) (weave w (θ t) (f t)) z) := by
  have ph : Ev (Together n w (fun p => θ t p.1 p.2) z) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.phase i hi).cd n
  have amp : Ev (Together n w (fun p => f t p.1 p.2) z) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.amplitude i hi).cd n
  filter_upwards [hw.nice n,ph,amp] with _ w s a using weave_unites w s a

end Audible
end

/-! ## A cutoff commutator

For gluing: the *negative* commutator on a single modulated wave
is still in modulated form with the amplitude given by `chop`.
The L² principal term of course cancels.
-/

@[expose] def Static (χ : Z → ℝ) (z : Z) :=
  ∃ c, χ =ᶠ[𝓝 z] fun _ => c

lemma Static.eventually {χ : Z → ℝ} {z : Z} (hc : Static χ z) :
    ∀ᶠ y in 𝓝 z, Static χ y := by
  obtain ⟨c,e⟩ := hc
  exact e.eventually_nhds.mono fun _ f => ⟨c,f⟩

lemma top_const_smul (S : Co) (s : Z → ℝ) (c : ℝ) (f : Fabric) :
    TOp S s (c • f) = c • TOp S s f := by
  funext z
  simp only [TOp,Pi.smul_apply,pd_const_smul,mulVec_smul,smul_add,Finset.smul_sum]

lemma Static.top {χ : Z → ℝ} {z : Z} (hc : Static χ z) (S : Co) (f : Fabric) :
    TOp S χ f z = 0 := by
  obtain ⟨c,e⟩ := hc
  have d (j) : pd j χ =ᶠ[𝓝 z] fun _ => 0 := (e.pd j).trans (.of_forall fun _ => by simp [pd])
  have d2 (i j) : pd i (pd j χ) z = 0 := by rw [(d j).pd_eq]; simp [pd]
  simp [TOp,covector,sublead,flux,d2,(d _).self_of_nhds]

namespace Media

section
variable {Q : Type} (m : Media Q)

@[expose] def low (v : Amp Q) : Amp Q :=
  fun p z => m.middle v p z + base (m.S p) (v p) z

@[expose] def chop (χ : Z → ℝ) (v : Amp Q) : Amp Q :=
  fun p z => χ z • m.low v p z - m.low (fun j y => χ y • v j y) p z

lemma chop_spec [Gravity.API] {χ : Z → ℝ} {v : Amp Q} {p : Q} {z : Z}
    (hs : Sound (m.S p) z) (hd : ContDiffAt ℝ 2 (m.phase p) z)
    (hc : ContDiffAt ℝ 2 χ z) (hv : ContDiffAt ℝ 2 (v p) z) :
    m.emit (m.chop χ v) p z = -TOp (m.S p) χ (m.emit v p) z := by
  have e : χ • m.emit v p =
      (fun y => project (m.freq p*m.phase p y) ((χ • v p) y)) :=
    funext fun y => (map_smul (project _) (χ y) (v p y)).symm
  rw [eq_sub_iff_add_eq.mpr (lin_product hs hc (emit_cd hd hv)).symm,e,neg_sub]
  unfold emit
  rw [lin_project hs hd _ hv,lin_project hs hd _ (hc.smul hv),← map_smul,← map_sub]
  refine congrArg _ ?_
  rw [show (χ • v p) z = χ z • v p z from rfl,mix_smul,smul_comm (_ ^ 2) (χ z),
    smul_add,add_sub_add_left_eq_sub]
  rfl

lemma chop_static {χ : Z → ℝ} {z : Z} (hc : Static χ z) (v : Amp Q) (p : Q) :
    m.chop χ v p z = 0 := by
  obtain ⟨c,e⟩ := hc
  let w : Amp Q := fun j y => χ y • v j y
  have el (L : C →L[ℝ] H) : (fun y => L (w p y)) =ᶠ[𝓝 z] c • fun y => L (v p y) := by
    filter_upwards [e] with y ey
    simp only [w,ey,map_smul,Pi.smul_apply]
  rw [chop,sub_eq_zero,e.self_of_nhds]
  change _ = m.low w p z
  unfold low middle tilt motion base
  rw [top_congr _ _ (el WKB.realPart),top_congr _ _ (el imPart),
    lin_congr .rfl (el WKB.realPart),lin_congr .rfl (el imPart)]
  apply ri_ext <;>
    simp [top_const_smul,lin_smul,real_join,im_join,smul_add,smul_comm c (m.freq p)]

end
end Media

lemma Holds.chop [Calibrated] {r : Hy ℝ} {m : Hy (Media P)} {a R : Hy Z → Hy ℝ}
    {G : Hy Z → Prop} (h : Holds b r m p a R G) (hz : G z)
    {χ : Hy (Z → ℝ)} (hc : AllJetAt b 1 χ z)
    (hf : Pulse.Joint b (A*r / a z) f p z) :
    Pulse.Joint b (A / a z ^3) (m.chop χ f) p z := by
  have s := h.sturdy hz
  have L (v : Hy (Amp P)) (hv : Pulse.Joint b (A*r / a z) v p z) :
      Pulse.Joint b (A / a z ^3) (m.low v) p z := by
    unfold Media.low Media.middle tilt
    pjet [Joint.first h.jet z,
      Cell.unit.mp (cell_motion s (Cell.unit.mpr (h.phase hz)) (Cell.unit.mpr hv)),
      Cell.unit.mp (cell_base s (Cell.unit.mpr hv)),h.pos,h.small,s.size]
  have c := Joint.second hc p
  unfold Media.chop
  pjet [c,L _ hf,L (fun j y => χ y • f j y) (by pjet [c,hf])]

lemma Connects.chop [Calibrated] {m : Hy (I → Media P)} {G : Hy Z → Prop}
    (h : Connects K m t p G) (hz : G z)
    {χ : Hy (I → Z → ℝ)} (hc : Arrives K χ t z)
    {f : Hy (I → Amp P)} (hf : Both K f t p z) :
    Both K (fun u => (m u).chop (χ u) (f u)) t p z := by
  have L (v : Hy (I → Amp P)) (hv : Both K v t p z) :
      Both K (fun u => (m u).low (v u)) t p z :=
    (h.middle hz hv).add (both_base (h.sails hz) hv)
  have c := Both.second hc p
  exact (c.smul (L _ hf)).sub (L (fun u j y => χ u y • f u j y) (c.smul hf))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.WKB
