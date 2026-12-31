module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RRCost
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Kernel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound
public import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Shannon.Restore
open Relay

open AsymptoticField PressureFeedback Set Filter
open Real (exp)
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [param : Params]
variable {e : Ship} {g : Deck} {b h : ℝ} {f : Pt → AsymptoticVector3}

/-! ## Vertical line -/

section

def up (p : Pt) (x : 𝓡) : Pt := (p.1, p.2.1 + x • asymptoticUnitVec 2, p.2.2)

omit [Params] in
lemma up_zero (p) : up p 0 = p := by simp [up]

omit [Params] in
lemma up_regular : Regular (fun q : Pt × 𝓡 => up q.1 q.2) := by
  unfold Regular up
  fun_prop

def ray (f : Pt → AsymptoticVector3) (p : Pt) (x : 𝓡) : AsymptoticVector3 := f (up p x)

abbrev R := exp (-Ship.boom)
abbrev lo := param.B 811.997

variable [Separated param]

lemma up_here (w : Ship.Wide g.W) {p} (hp : p ∈ g.here) {x} (hx : ‖x‖ ≤ R) :
    up p x ∈ g.here :=
  ⟨hp.1, w.shift hp.2.1 _ hx, trivial⟩

lemma line (w : Ship.Wide g.W) (hf : g.Weft h f) (p) (hp : p ∈ g.here) :
    Line (ray f p) R (exp h) where
  reg := (hf.reg _ hp.1).comp (.prod (.add (.const _) (.smul .id (.const _))) (.const _))
    (fun _ hx => ⟨w.shift hp.2.1 _ (le_of_lt hx), trivial⟩)
  bounds := by
    obtain ⟨C, j⟩ := hf.jet
    refine ⟨C, fun x hx =>
      along (fun y => (p.2.1 + y • asymptoticUnitVec 2, p.2.2))
        (fun y => (y • asymptoticUnitVec 2, 0))
        (j _ hp.1 _ ⟨w.shift hp.2.1 _ hx.le, trivial⟩)
        (by intro x t v; simp [add_smul, mul_smul, add_assoc]) ?_⟩
    intro v hv
    have field : ‖v‖ ≤ exp (-h) := by trop [show ‖v‖ * exp h ≤ 1 from hv]
    refine ⟨⟨norm_zero.trans_le (Real.exp_pos _).le, fun i => ?_⟩,
      fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩
    by_cases i2 : i = 2
    · simpa [i2, asymptoticUnitVec]
    · simp [asymptoticUnitVec, i2, (Real.exp_pos _).le]

end

/-! ## Sweep calculus -/

/-- Inverse sweep radius. -/
def aperture := cpowN (param.B 811.992)
def radius := aperture⁻¹
abbrev D := (ShearAmplifier.cap 811.992)⁻¹

lemma aperture_pos : 0 < aperture := cpowN_pos _
lemma norm_aperture : ‖aperture‖ = ShearAmplifier.cap 811.992 := norm_cpowN _
lemma norm_radius : ‖radius‖ = D := by simp [radius, norm_aperture]

/-- Weighted sweep over [l, radius], in a joint spatial/angular
direction which can depend (spatial part only) on the vertical coordinate. -/
structure Sweep where
  l : 𝓡
  weight : 𝓡 → 𝓡
  move : 𝓡 → AsymptoticVector3
  shake : Ang

namespace Sweep

variable (s : Sweep)

def I := uIcc s.l radius

def dir (x : 𝓡) : Pt := (0, s.move x, s.shake)

def shift (p : Pt) (z : 𝓡) : Pt :=
  (p.1, p.2.1 + z • s.move (p.2.1 2), p.2.2 + z • s.shake)

omit [Params] in
lemma shift_eq (p z) : s.shift p z = p + z • s.dir (p.2.1 2) := by cases p; simp [shift, dir]; rfl

def run (f : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  intervalIntegral s.l radius fun z => s.weight z • f (s.shift p z)

structure Valid : Prop where
  left : ‖s.l‖ ≤ D
  weight : Regular s.weight
  move : Regular s.move
  size (x) : ‖s.move x‖ ≤ 1

omit [Params] in
lemma angle (p z θ) : s.shift (p + (0, 0, θ)) z = s.shift p z + (0, 0, θ) := by
  rcases p with ⟨t, x, η⟩
  simp [shift, add_right_comm]

omit [Params] in
lemma cycle (p z ξ) : s.shift (Deck.roll p ξ) z = Deck.roll (s.shift p z) ξ := by
  simp [shift, Deck.roll, add_right_comm]

namespace Valid

variable {s} [Separated param] (v : s.Valid) (rg : Range e g b)
include v

omit [Separated param] in
lemma regular_shift : Regular (fun q : Pt × 𝓡 => s.shift q.1 q.2) :=
  RegularOn.id.fst.fst.prod <| (RegularOn.id.fst.snd.fst.add
    (RegularOn.id.snd.smul (v.move.after (RegularOn.id.fst.snd.fst.apply 2)))).prod <|
      RegularOn.id.fst.snd.snd.add (RegularOn.id.snd.smul (.const _))

omit [Separated param] in
lemma reach {z} (hz : z ∈ s.I) : ‖z‖ ≤ D :=
  norm_inside hz v.left norm_radius.le

lemma small (x) {z : 𝓡} (hz : ‖z‖ ≤ D) : ‖z • s.move x‖ ≤ exp (-param.B 811.99) := by
  trop [hz, v.size x]

lemma maps {S} (w : Ship.Wide S) {x} (hx : x ∈ S) {z : 𝓡} (hz : ‖z‖ ≤ D) :
    x + z • s.move (x 2) ∈ S :=
  w.ball hx ((v.small _ hz).trans (Real.exp_le_exp.mpr (by separate)))

lemma near (p) {z} (hz : z ∈ s.I) :
    ‖(s.shift p z).2.1 2 - p.2.1 2‖ ≤ exp (-param.B 811.99) := by
  dsimp [shift]
  rw [add_sub_cancel_left]
  exact (norm_le_pi_norm (z • s.move (p.2.1 2)) 2).trans (v.small _ (v.reach hz))

include rg

lemma shift_mem {p} (hp : p ∈ g.labels b) {z} (hz : ‖z‖ ≤ D) :
    s.shift p z ∈ g.labels b :=
  ⟨hp.1, v.maps rg.toYard.wide hp.2.1 hz, trivial⟩

lemma labels {p} (hp : p ∈ g.labels b) {z} (hz : z ∈ s.I) :
    s.shift p z ∈ g.labels b :=
  v.shift_mem rg hp (v.reach hz)

lemma reg_ball (hf : RegularOn f (g.labels b)) :
    RegularOn (fun q : Pt × 𝓡 => s.weight q.2 • f (s.shift q.1 q.2))
      (g.labels b ×ˢ {z | ‖z‖ ≤ D}) :=
  (v.weight.after RegularOn.id.snd).smul (hf.comp v.regular_shift.onSet
    (fun _ h => v.shift_mem rg h.1 h.2))

lemma joints (hf : RegularOn f (g.labels b)) :
    RegularOn (fun q : Pt × 𝓡 => s.weight q.2 • f (s.shift q.1 q.2))
      (g.labels b ×ˢ s.I) :=
  (v.reg_ball rg hf).mono fun _ h => ⟨h.1, v.reach h.2⟩

lemma has (hf : RegularOn f (g.labels b)) {p} (hp : p ∈ g.labels b) :
    HasCI s.l radius (fun z => s.weight z • f (s.shift p z)) (s.run f p) :=
  ((v.joints rg hf).ni.holdLeft hp).hasCI

/-- Pull the derivative under the integral if the sweep
acts like a translation in that direction. -/
lemma dirDerivWithin_has (hf : RegularOn f (g.labels b)) {p} (hp : p ∈ g.labels b) (d)
    (h : dirDerivWithin univ (d.2.1 2) s.move (p.2.1 2) = 0) :
    HasCI s.l radius (fun z => s.weight z • dirDerivWithin univ d f (s.shift p z))
      (dirDerivWithin univ d (s.run f) p) := by
  have op := g.isOpen_labels rg.toYard.openW b
  refine ⟨(v.has rg (hf.cds_univ op [d]) hp).ni, ?_⟩
  refine Eq.trans ?_ ((v.joints rg hf).cds_intervalIntegral_const_open op hp [d]).symm
  refine intervalIntegral_congr fun z hz => Eq.symm ?_
  have axis : HasRegularDerivAlongAt p d (fun q => s.move (q.2.1 2)) 0 :=
    ((HasRegularDerivAlongAt.id.snd.fst.apply 2).after s.move (v.move.regAt univ_mem)).of_eq h
  have hd : HasRegularDerivAlongAt p d (fun q => s.dir (q.2.1 2)) 0 :=
    (HasRegularDerivAlongAt.const _).prod (axis.prod (.const _))
  have step : HasRegularDerivAlongAt p d (fun q => s.shift q z) d := by
    simp_rw [shift_eq]
    exact (HasRegularDerivAlongAt.id.add ((HasRegularDerivAlongAt.const _).smul hd)).of_eq (by simp)
  have k := step.after _ (hf.regAt (op.mem_nhds (v.labels rg hp hz)))
  simpa only [cds_singleton, zero_smul,
    zero_add] using ((HasRegularDerivAlongAt.const (s.weight z)).smul k).eqn

lemma reg (hf : RegularOn f (g.labels b)) : RegularOn (s.run f) (g.labels b) :=
  (v.joints rg hf).intervalIntegral_const_open (g.isOpen_labels rg.toYard.openW b)

lemma vector (hf : g.Vector b h f) (u)
    (jets : ∃ C, ∀ p ∈ g.labels b, JetBound (Deck.cap b u) (s.run f) p C) :
    g.Vector b u (s.run f) where
  reg := v.reg rg hf.reg
  jet := jets
  periodic i p hp := intervalIntegral_congr fun z hz => by rw [s.angle,
    hf.periodic i _ (v.labels rg hp hz)]
  quiet t ht x hx _ _ := intervalIntegral_congr fun z hz => congrArg (_ • ·)
    (hf.quiet t ht _ ⟨v.maps rg.toYard.wide hx.1 (v.reach hz),
      v.maps rg.lanes.compl hx.2 (v.reach hz)⟩ _ _)
  tame p hp i := by
    let F (ξ z) : 𝓡 := (s.weight z • f (s.shift (Deck.roll p ξ) z)) i
    rw [show (fun ξ => Deck.cycle (s.run f) p ξ i) = (fun ξ => intervalIntegral s.l radius (F ξ)) from
      funext fun ξ =>
        ((v.has rg hf.reg (p := Deck.roll p ξ) ⟨hp.1, hp.2.1, trivial⟩).get i).eq.symm]
    refine ChordBandR.ci ?_ ?_
    · exact ((v.joints rg hf.reg).ni.compLeft
        (Deck.regular_roll.ni.after ((NearlyInternalOn.const p).prod NearlyInternalOn.id))
        (fun _ _ => ⟨hp.1, hp.2.1, trivial⟩)).apply i
    · simp only [F, s.cycle]
      exact fun z hz => StdBandR.mul (StdBandR.const _) (hf.tame _ (v.labels rg hp hz) i)

lemma debt (reg : RegularOn f (g.labels b)) {d} (hf : g.Debt f d)
    {W} (hw : ∀ z ∈ s.I, ‖s.weight z‖ ≤ W) :
    g.Debt (s.run f) (‖radius - s.l‖ * (W * d)) := by
  apply Deck.Debt.integral
  · exact (v.joints rg reg).ni.swapPair.mono <| prod_mono_right (g.here_labels b)
  intro z hz p hp
  let q := s.shift p z
  have hq : q ∈ g.here := ⟨hp.1, v.maps rg.toYard.wide hp.2.1 (v.reach hz), trivial⟩
  have localize : g.delta (q.1, q.2.1) = g.delta (p.1, p.2.1) := by
    exact rg.locality _ _ (v.near p hz) _
  change Rate _ (fun ξ => s.weight z • f (s.shift (Deck.roll p ξ) z)) _
  simp_rw [s.cycle, ← localize]
  exact ((hf q hq).smul _).mono (mul_le_mul_of_nonneg_right (hw z hz) (hf q hq).nonneg)

/-- Vertical or angular smoothing by sliding a sweep. Compute the
jet of `s.run f ∘ p` at `x`. On this affine slice the sweep direction
is fixed; the affine "slide" `c` determines the payment split. -/
lemma slide {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    (rim : ∀ z, ‖z - s.l‖ < D ∨ ‖z - radius‖ < D → s.weight z = 0)
    {W F P Q V} (w : ∀ z, JetBound P s.weight z W)
    (reg : RegularOn f (g.labels b)) (j : ∀ p ∈ g.labels b, JetBound Q f p F)
    {x : X} (p L : X → Pt) (hx : p x ∈ g.labels b) (aff : IsAffine p L)
    (d : Pt) (fixed : ∀ y, s.dir ((p y).2.1 2) = d)
    (c : X → 𝓡) (lin : IsAffine c c)
    (pay : ∀ u ∈ V, c u ∈ P ∧ L u + c u • d ∈ Q) :
    JetBound V (fun y => s.run f (p y)) x (‖radius - s.l‖ * (W * F)) := by
  let slide y z := (c y - c x) + z
  let U := p ⁻¹' g.labels b ∩ {y | ‖c y - c x‖ < D}
  have hp := continuousOn_univ.mp aff.reg.diff.continuousOn
  have hc := continuousOn_univ.mp lin.reg.diff.continuousOn
  have op : IsOpen U :=
    ((g.isOpen_labels rg.toYard.openW b).preimage hp).inter
      (isOpen_lt (hc.sub continuous_const).norm continuous_const)
  have xU : x ∈ U := ⟨hx, by simpa using inv_pos.mpr (Real.exp_pos _)⟩
  have small {y z} (hy : y ∈ U) (hz : z ∈ s.I) : ‖slide y z‖ ≤ D :=
    um_add (le_of_lt hy.2) (v.reach hz)
  have joint := v.reg_ball rg reg
  let G y z := s.weight (slide y z) • f (s.shift (p y) (slide y z))
  have new : RegularOn (fun q : X × 𝓡 => G q.1 q.2) (U ×ˢ s.I) :=
    joint.comp ((aff.reg.after RegularOn.id.fst).prod
      (((lin.reg.after RegularOn.id.fst).sub (.const _)).add RegularOn.id.snd))
      (fun _ h => ⟨h.1.1, small h.1 h.2⟩)
  refine (JetBound.ci new op xU ?_).congr ?_
  · intro z hz
    have ha : IsAffine (slide · z) c := by
      intro y t u
      dsimp only [slide]
      rw [lin y t u]
      abel
    refine (along _ _ (w _) ha (fun u hu => (pay u hu).1)).smul ?_
    refine along (fun y => s.shift (p y) (slide y z)) _
      (j _ (v.shift_mem rg hx (small xU hz))) ?_ (fun u hu => (pay u hu).2)
    intro y t u
    simp only [shift_eq, fixed]
    have E := ha y t u
    beta_reduce at E
    rw [E, aff y t u, add_smul, smul_eq_mul, mul_smul, smul_add]
    abel
  · filter_upwards [op.mem_nhds xU] with y hy
    exact recenter (joint.ni.holdLeft hy.1)
      v.left norm_radius.le (fun z h => by simp [rim z h]) hy.2

end Valid
end Sweep

/-! ## Vertical low pass as sweep -/

/-- Sweep cutting to vertical log-frequency u. -/
def sieve (u : ℝ) : Sweep where
  l := -radius
  weight := kernel (cpowN u)
  move _ := asymptoticUnitVec 2
  shake := 0

lemma sieve_shift (u p z) : (sieve u).shift p z = up p z := by simp [sieve, Sweep.shift, up]

lemma sieve_weight (u z) : ‖(sieve u).weight z‖ ≤ exp u := by
  rw [← norm_cpowN]
  exact (kernel_jet (cpowN_pos _) z).norm

lemma valid_sieve (u) : (sieve u).Valid where
  left := by simp [sieve, norm_radius]
  weight := kernel_regular (cpowN_pos _)
  move := RegularOn.const _
  size _ := by simp [sieve, norm_asymptoticUnitVec]

variable [Separated param]

namespace SieveOps

variable (rg : Range e g b) {u : ℝ}

private lemma big (hu : lo ≤ u) : ‖aperture‖ < ‖cpowN u‖ := by
  rw [norm_aperture, norm_cpowN]
  exact Real.exp_lt_exp.mpr (lt_of_lt_of_le (by separate) hu)

private lemma rim (hu : lo ≤ u) {z}
    (hz : ‖z - (sieve u).l‖ < D ∨ ‖z - radius‖ < D) :
    (sieve u).weight z = 0 := by
  have high : ‖z‖ = D := hz.elim (um_eq (by simp [sieve, norm_radius])) (um_eq norm_radius)
  exact short_kernel (cpowN_pos _) (by trop [high, big hu, norm_aperture])

lemma eq (w : Ship.Wide g.W) (hf : g.Weft h f) (hu : lo ≤ u) {p} (hp : p ∈ g.here) :
    (sieve u).run f p = low (cpowN u) (ray f p) := by
  simp only [Sweep.run, sieve_shift]
  exact (low_ci (cpowN_pos _) aperture_pos (big hu)
    ((line w hf p hp).ni (by trop [norm_aperture]))).eq

include rg

lemma vector (hu : lo ≤ u) (hf : g.Vector b h f) :
    g.Vector b u ((sieve u).run f) := by
  apply (valid_sieve u).vector rg hf
  obtain ⟨C, j⟩ := hf.jet
  refine ⟨_, fun p hp => (valid_sieve u).slide rg (fun _ => rim hu)
    (kernel_jet (cpowN_pos _)) hf.reg j id id hp (fun _ _ _ => rfl)
    (0, asymptoticUnitVec 2, 0) (fun _ => rfl)
      (fun q => -q.2.1 2) (by intro x t v; simp [add_comm]) ?_⟩
  intro v hv
  constructor
  · change ‖_‖ * _ ≤ _
    rw [norm_neg, norm_cpowN]
    have bound : ‖v.2.1 2‖ ≤ exp (-u) := hv.1.2 2
    trop [bound]
  · refine ⟨⟨by simpa using hv.1.1, fun i => ?_⟩, by simpa using hv.2⟩
    by_cases hi : i = 2
    · simp [hi, asymptoticUnitVec, (Real.exp_pos _).le]
    · simpa [hi, asymptoticUnitVec] using hv.1.2 i

end SieveOps

abbrev cut := sieve vert
abbrev base := sieve lo

omit [Scale] in
lemma lt_vert : lo < vert := by separate

section
variable (rg : Range e g b)
include rg

/-- Reproduction, only needed on the span. -/
lemma cut_low (hf : g.Symbol b lo f) :
    EqOn (cut.run f) f g.here := by
  intro p hp
  have w := rg.toYard.wide
  rw [SieveOps.eq w hf.weft lt_vert.le hp, (line w hf.weft p hp).reproduce (cpowN_pos _)]
  · simp [ray, up_zero]
  · rw [norm_cpowN]
    trop []
  · rw [norm_cpowN]
    exact Real.exp_lt_exp.mpr lt_vert

lemma cut_dirDerivWithin (hf : RegularOn f (g.labels b)) {p} (hp : p ∈ g.labels b) (d) :
    HasCI cut.l radius (fun z => cut.weight z • dirDerivWithin univ d f (cut.shift p z))
      (dirDerivWithin univ d (cut.run f) p) := by
  apply (valid_sieve _).dirDerivWithin_has rg hf hp d
  exact dirDerivWithin_const _ _

lemma cut_debt (reg : RegularOn f (g.labels b)) {d} (hd : 0 ≤ d) (hf : g.Debt f d) :
    g.Debt (cut.run f) (ShearAmplifier.cap 812 * d) := by
  refine ((valid_sieve _).debt rg reg hf (fun z _ => sieve_weight vert z)).mono
    (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hd) ?_)
  trop [(valid_sieve vert).left, norm_radius]

end

/-! ## High bands from packet tests -/

namespace Hear

open Sieve

private def win (x : 𝓡) : 𝓒 := window x

omit [Params] [Separated param] in
private lemma win_ok : Window win where
  reg := window_regular.onSet.ofReal
  jet x _ := (window_jet x).ofReal
  supp x _ h := by simp [win, window_zero h.le]

variable {L : 𝓡}

omit [Params] [Separated param] in
private lemma test_eq {p} (ni : NearlyInternalOn (ray f p) (zone L)) (hL : 0 < L) (ξ) :
    signal L ξ (ray f p) = L⁻¹ • test ξ L win f p := by
  let I x := (cre (AsymptoticField.wave (-ξ * x)) * window (L * x)) • ray f p x
  have niI : NearlyInternalOn I (strip L) := by
    unfold I
    refine .smul (.mul ?_ (window_regular.ni.after (.mul (.const _) .id)))
      (ni.mono (fun _ => mem_zone))
    exact ((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave.cre
  have e := intervalIntegral_comp_mul_right (f := I) (a := -1) (b := 1) (d := L⁻¹)
  simp only [neg_mul, one_mul] at e
  specialize e niI
  change intervalIntegral _ _ I = _
  rw [← e, test]
  congr 2
  funext x
  have hx : L * (x / L) = x := by field_simp
  rcases p with ⟨t, y, θ⟩
  simp [I, win, cre_mul, ← div_eq_mul_inv, hx, ray, up]

/-- Stability property to pass through synthesis. -/
def Hit (g : Deck) (Z : Set AsymptoticVector3) (d : ℝ) (f : Pt → AsymptoticVector3) : Prop :=
  g.Debt f d ∧ ∀ p ∈ g.here, p.2.1 ∈ Z → f p = 0

private def Sounding (g : Deck) (Z : Set AsymptoticVector3)
    (d floor : ℝ) (f : Pt → AsymptoticVector3) : Prop :=
  ∀ ξ L, Fits floor ξ L → NearlyInternalOn (test ξ L win f) g.here →
    Hit g Z (ShearAmplifier.cap 855 * d) (test ξ L win f)

variable {Z : Set AsymptoticVector3} {d floor : ℝ}

omit [Params] [Separated param] in
private lemma Hit.add {F G} (h : Hit g Z d F) (k : Hit g Z d G) : Hit g Z d (F + G) :=
  ⟨h.1.add k.1, fun p hp hx => by rw [Pi.add_apply, h.2 p hp hx, k.2 p hp hx, add_zero]⟩

private abbrev margin := param.B 811.94
private abbrev step := param.B 800

omit [Scale] in
private lemma fit_r {u} (hu : lo ≤ u) : (exp (u - margin))⁻¹ < R := by
  rw [← Real.exp_neg]
  apply Real.exp_lt_exp.mpr
  exact lt_of_le_of_lt (neg_le_neg (sub_le_sub_right hu _)) (by separate)

/-- One-bin synthesis. To pass the tests to the integral, the length factor
L⁻¹ from physical signal normalization compensates the bin width (up to
fixed loss). -/
private lemma scan (w : Ship.Wide g.W) (hf : g.Weft h f)
    (pay : Sounding g Z d floor f) (hd : 0 ≤ d)
    {u v : ℝ} (hu : lo ≤ u) (hv : v ≤ u + step)
    {k : Bin} (hk : k.Ok v)
    (high : ∀ ξ ∈ k.I, exp u ≤ max floor ‖ξ‖)
    {F} (eq : ∀ p ∈ g.here, F p = k.scan (cpowN (u - margin)) (ray f p)) :
    Hit g Z (ShearAmplifier.cap 856 * d) F := by
  let L := cpowN (u - margin)
  have hL : 0 < L := cpowN_pos _
  have norm : ‖L‖ = exp (u - margin) := norm_cpowN _
  have fit : ‖L‖⁻¹ < R := by rw [norm]; exact fit_r hu
  let s ξ p := signal L ξ (ray f p)
  have n : NearlyInternalOn (fun z : 𝓡 × Pt => s z.1 z.2) (k.I ×ˢ g.here) := by
    apply ni_signal _ NearlyInternalOn.id.fst
    exact hf.ni.comp (up_regular.ni.after (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      (fun _ hz => up_here w hz.1.2 (le_trans hz.2 fit.le))
  have test_s (ξ) (p) (hp : p ∈ g.here) : s ξ p = L⁻¹ • test ξ L win f p :=
    test_eq ((line w hf p hp).ni fit) hL ξ
  have tested (ξ) (hx : ξ ∈ k.I) : Hit g Z (ShearAmplifier.cap 855 * d) (test ξ L win f) := by
    apply pay
    · constructor
      · rw [norm]
        exact Real.exp_le_exp.mpr (le_trans (by separate) (sub_le_sub_right hu _))
      · rw [norm, ShearAmplifier.cap, ← Real.exp_add]
        simpa [margin] using high ξ hx
    · refine ((NearlyInternalOn.const L).smul (n.holdLeft hx)).congr fun p hp => ?_
      dsimp only
      rw [test_s ξ p hp, smul_inv_smul₀ hL.ne']
  constructor
  · have pass (ξ) (hx : ξ ∈ k.I) : g.Debt (fun p => k.amp ξ • s ξ p)
      (‖L⁻¹‖ * (ShearAmplifier.cap 855 * d)) := by
      have st : g.Debt (s ξ) (‖L⁻¹‖ * (ShearAmplifier.cap 855 * d)) :=
        Deck.Debt.congr (f := fun p => L⁻¹ • test ξ L win f p)
          (fun p hp => ((tested ξ hx).1 p hp).smul L⁻¹) (fun p hp => test_s ξ p hp)
      exact fun p hp => ((st p hp).smul _).mono
        (mul_le_of_le_one_left (st p hp).nonneg (hk.cost ξ))
    have bill := Deck.Debt.integral ((hk.weight.after NearlyInternalOn.id.fst).smul n) pass
    refine (bill.mono ?_).congr (fun p hp => eq p hp)
    rw [norm_inv, norm]
    trop [hk.mass, hd, lin% hv]
  · intro p hp hz
    rw [eq p hp]
    apply intervalIntegral_eq_zero_of_uIcc
    intro ξ hx
    change k.amp ξ • s ξ p = 0
    rw [test_s ξ p hp, (tested ξ hx).2 p hp hz, smul_zero, smul_zero]

private lemma top (w : Ship.Wide g.W) (hf : g.Weft h f)
    (pay : Sounding g Z d floor f) (hd : 0 ≤ d) {u} (hu : lo ≤ u) :
    Hit g Z (ShearAmplifier.cap 856 * d) (f - (sieve u).run f) := by
  refine tail (step := step) (P := Hit g Z _)
    (line w hf) (fit_r hu) (by separate) (by separate) ?_ (fun _ _ => Hit.add) ?_
  · exact fun _ h _ hk hi _ eq => scan w hf pay hd (hu.trans h) le_rfl hk
      (fun ξ hx => (hi ξ hx).trans (le_max_right ..)) eq
  · intro p hp
    simp [SieveOps.eq w hf hu hp, ray, up_zero]

private lemma all (w : Ship.Wide g.W) (hf : g.Weft h f)
    (pay : Sounding g Z d (exp vert) f) (hd : 0 ≤ d) :
    Hit g Z (ShearAmplifier.cap 856 * d) f := by
  have hu := lt_vert.le
  rw [← sub_add_cancel f (cut.run f)]
  refine (top w hf pay hd hu).add <| scan w hf pay hd hu
    (le_add_of_nonneg_right (by separate)) (Bin.floor_ok vert)
    (fun _ _ => le_max_left ..) fun p hp => ?_
  rw [SieveOps.eq w hf hu hp]
  exact (line w hf p hp).floor _ (cpowN_pos _)
    (by rw [norm_cpowN]; exact fit_r hu)
    (by rw [norm_cpowN]; exact Real.exp_lt_exp.mpr (sub_lt_self _ (by separate)))

private lemma small (w : Ship.Wide g.W) (hf : g.Weft h f)
    (pay : Slices g d f) (hd : 0 ≤ d) :
    g.Small (ShearAmplifier.cap 878 * d) f := by
  -- Skim uses unit oscillation factor, so costs here are just a uniform bound.
  let g' := g.skim g.stop
  have ears : g'.Weft h f := ⟨hf.ni, hf.reg, hf.jet, hf.periodic⟩
  have slices : Sounding g' ∅ d (exp vert) f := by
    intro ξ L fit ni
    refine ⟨fun p hp => Rate.of_bound zero_le_one (Deck.cycle_ni ni hp) ?_,
      fun _ _ hp => hp.elim⟩
    intro x
    change _ ≤ min _ (1 * _)
    rw [one_mul, min_self]
    exact pay fit win_ok _ ⟨hp.1, hp.2.1, trivial⟩
  intro p hp
  have bound := (all (g := g') w ears slices hd).1.bound hp
  change _ ≤ max _ (1 * _) at bound
  rw [one_mul, max_self] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by separate)) hd)

lemma high {focus} (y : e.Yard g) (tests : Tested g focus)
    (hh : vert ≤ h) : High g focus h := by
  intro m hm l u a q hmq d hd bd
  obtain ⟨ta, tq⟩ := tests m hm l u h hh a q hmq d hd bd
  exact ⟨small y.wide hmq.mode_a.sym ta hd, small y.wide hmq.mode_q.sym tq hd⟩

lemma high_tail (r : Range e g b) (hf : g.Symbol b h f)
    (pay : Tail g d f) (hd : 0 ≤ d) {u} (hu : lo ≤ u) :
    Hit g g.coreᶜ (ShearAmplifier.cap 856 * d) (f - (sieve u).run f) :=
  top (floor := 0) r.toYard.wide hf.weft (fun _ _ hh n =>
    (pay hh win_ok).imp (·.debt r.ok n) id) hd hu

end Hear

end PressureFeedback.Vertical.Shannon.Restore

end

end OAI.MathematicalPhysics.NavierStokes
