module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Tests.LocalEstimate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RRCost


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Tests

open Relay PressureFeedback Analysis.AsymptoticField Set Sieve
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-!
## Local tube and coefficient control for the packet test
-/

section
variable [param : Params]
open Relay.Ship Filter
open Real (exp)
open scoped Topology

abbrev radius := param.B 811.99

/-- Anisotropic tube about the center x. -/
def tube (x : AsymptoticVector3) := {y | (0, y-x) ∈ dirs 0 radius}

variable {x y : AsymptoticVector3} {e : Ship} {g : Deck} {L : 𝓡}

lemma center : x ∈ tube x := by
  change (0, x-x) ∈ dirs 0 radius
  rw [sub_self]
  exact zero_mem_dirs

lemma close (hy : y ∈ tube x) : ‖y 2 - x 2‖ ≤ exp (-radius) :=
  (hy.2 2).trans (by simp)

private lemma plus (hy : y ∈ tube x) {v} (hv : (0, v) ∈ dirs 0 radius) : y+v ∈ tube x := by
  change (0, y+v-x) ∈ dirs 0 radius
  rw [add_sub_right_comm]
  simpa using dirs_add hy hv

lemma openTube : IsOpen (tube x) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have lim : Tendsto (fun z => ((0 : 𝓡), z-y)) (𝓝 y) (𝓝 0) := by
    rw [show (0 : Tx) = (0, y-y) by rw [sub_self]; rfl]
    exact tendsto_const_nhds.prodMk_nhds (tendsto_id.sub tendsto_const_nhds)
  exact (lim.eventually (dirs_nhds (b := 0) (h := radius))).mono
    fun z hz => show z ∈ tube x by simpa using plus hy hz

private lemma planar_sub {h} : planar ⊆ {v | (0, v) ∈ Deck.cap 0 h} := by
  rintro v ⟨⟨⟨n, d⟩, e⟩, z⟩
  refine ⟨⟨n, fun i => ?_⟩, e⟩
  by_cases k : i = 2
  · simp [k, z, Real.exp_nonneg]
  · simpa [k] using d i

lemma tubeStep : JetStep (Box (tube x)) planar := by
  refine JetThick.step fun p hp v hv t ht => ⟨plus hp.1 ?_, trivial⟩
  simpa using dirs_smul ((planar_sub (h := radius)) hv).1 ht.le

omit param in
lemma intervalBall : interval ⊆ ball :=
  fun s hs => by
    simpa using norm_le_of_abs_le (abs_lt.mpr hs).le

variable [Separated param]

lemma inside {S} (w : Wide S) (hx : x ∈ S) : tube x ⊆ S := by
  intro y hy
  simpa using w x hx (y-x) (dirs_mono le_rfl (by separate) hy)

lemma uniform {S} (w : Wide S) (hy : y ∈ tube x) : y ∈ S ↔ x ∈ S :=
  ⟨fun h => of_not_not fun hn => inside w.compl hn hy h, fun h => inside w h hy⟩

abbrev Enough (L : 𝓡) := ShearAmplifier.cap 811.992 ≤ ‖L‖

private lemma stepNorm (h : Enough L) {s : 𝓡} (hs : s ∈ ball) :
    ‖s • L⁻¹ • vertDir‖ ≤ exp (-radius) := by
  change ‖s‖ ≤ 1 at hs
  have n : ‖vertDir‖ = 1 := by simp [vertDir, Prod.norm_mk, norm_asymptoticUnitVec]
  unfold Enough at h
  trop [h, hs, n]

lemma openBox (h : Enough L) : OpenBox L (tube x) where
  nz := norm_pos_iff.mp ((Real.exp_pos _).trans_le h)
  room := openTube.prod isOpen_univ
  lines := fun _ hp _ hs =>
    ⟨plus hp.1 (dirs_space ((norm_fst_le _).trans (stepNorm h (intervalBall hs))) le_rfl
      (by separate)), trivial⟩

/-! ### Coarse jets (including in the vertical) -/

abbrev coarse := exp (-boom)
abbrev directions := Metric.closedBall (0 : Plane) coarse

/-- Estimates with all directions, including vertical, at the coarse scale. -/
structure RoughJet (U : Set AsymptoticVector3) (f : Fn) (A : ℝ) : Prop where
  reg : RegularOn f (Box U)
  jet : ∀ p ∈ Box U, JetBound directions f p A

omit param [Separated param] in
/-- To improve a jet bound on this interval it suffices to improve order zero. -/
lemma Slow.diff {b b' A A' C} (u : Slow b A) (u' : Slow b' A')
    (d : ∀ s ∈ interval, ‖b s - b' s‖ ≤ C) : Slow (fun s => b s - b' s) C := by
  have step : JetStep interval ball := JetStep.of_ordConnected ordConnected_Ioo
    fun _ hv => ⟨0, by constructor <;> norm_num, 1, path_sub right_mem_uIcc, by simpa⟩
  have r := u.reg.sub u'.reg
  exact ⟨r, r.interp isOpen_Ioo subset_rfl step
    (fun s hs => (u.jet s hs).sub (u'.jet s hs)) d⟩

namespace RoughJet

variable {U : Set AsymptoticVector3} {f : Fn} {A : ℝ} {p : Plane}

private lemma stay (w : Wide U) (hp : p ∈ Box U) {v : Plane} (hv : ‖v‖ ≤ coarse) :
    p + v ∈ Box U :=
  ⟨w.ball hp.1 ((norm_fst_le v).trans hv), trivial⟩

private lemma stay_smul (w : Wide U) (hp : p ∈ Box U) {v : Plane} (hv : ‖v‖ ≤ coarse)
    {t : 𝓡} (ht : ‖t‖ ≤ 1) : p + t • v ∈ Box U := by
  refine stay w hp ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv

lemma interp (j : RoughJet U f A) (w : Wide U)
    {C} (b : ∀ p ∈ Box U, ‖f p‖ ≤ C) : RoughJet U f C :=
  ⟨j.reg, j.reg.interp (w.isOpen.prod isOpen_univ) subset_rfl
    (JetThick.step fun _ hp _ hv _ ht =>
      stay_smul w hp (mem_closedBall_zero_iff.mp hv) ht.le) j.jet b⟩

omit [Scale] in
private lemma lo : exp (-radius) ≤ coarse := Real.exp_le_exp.mpr (by separate)

lemma line_mem (h : Enough L) (w : Wide U) (hp : p ∈ Box U) :
    MapsTo (line L p) interval (Box U) :=
  fun _ hs => stay w hp ((stepNorm h (intervalBall hs)).trans lo)

lemma along (j : RoughJet U f A) (h : Enough L) (w : Wide U) (hp : p ∈ Box U) :
    Slow (fun s => f (line L p s)) A where
  reg := j.reg.comp ((RegularOn.const _).add (.smul .id (.const _))) (line_mem h w hp)
  jet s hs := by
    exact JetBound.comp_affine p (.toSpanSingleton 𝓡 (L⁻¹ • vertDir))
      (j.jet _ (line_mem h w hp hs))
      (fun _ hv => mem_closedBall_zero_iff.mpr ((stepNorm h hv).trans lo))

lemma drift (j : RoughJet U f A) (h : Enough L) (w : Wide U) (hp : p ∈ Box U) :
    Slow (fun s => f (line L p s) - f p) (exp (-radius) * (A / coarse)) := by
  refine (j.along h w hp).diff ⟨.const _, fun _ _ => .const _⟩ fun s hs => ?_
  have b : ‖line L p s - p‖ ≤ exp (-radius) := by simpa [line] using stepNorm h (intervalBall hs)
  exact (j.reg.lip_of_cjet (w.isOpen.prod isOpen_univ)
    (fun t ht => stay_smul w hp (b.trans lo)
      ((norm_mono ht.1 ht.2).trans_eq norm_one)) (Real.exp_pos _) j.jet).trans
    (mul_le_mul_of_nonneg_right b (div_nonneg (j.jet _ hp).nonneg (Real.exp_pos _).le))

/-- Small drift on vertical segments + uniformly tiny probe-dependence.
No jets in the oscillation hypothesis. -/
lemma coefficient {C} (j : RoughJet U f (ShearAmplifier.cap 811.81)) (h : Enough L)
    (w : Wide U) (sub : C ⊆ U) (osc : ∀ p ∈ Box U, ‖f p - f (reset p)‖ ≤ tau) :
    Coefficient C L loss tau f := by
  have m : Box C ⊆ Box U := prod_mono sub subset_rfl
  refine ⟨j.reg.ni.mono m, fun _ hp => (j.drift h w (m hp)).mono (by unfold coarse loss; trop),
    fun p hp => (j.along h w (m hp)).diff (j.along h w (reset_mem (m hp))) fun s hs => ?_⟩
  rw [← reset_line]
  exact osc _ (line_mem h w (m hp) hs)

end RoughJet

/-! ### From coefficients of the deck to the setup -/

variable {t : 𝓡} {b : ℝ}

private lemma coarseDirs {v} (hv : v ∈ directions) : (0, v) ∈ Deck.cap b boom := by
  have nv := mem_closedBall_zero_iff.mp hv
  refine ⟨dirs_space ((norm_fst_le v).trans nv) le_rfl (by separate), fun i =>
    ((norm_le_pi_norm v.2 i).trans ((norm_snd_le v).trans nv)).trans
      (Real.exp_le_exp.mpr ?_)⟩
  unfold Deck.angleRate; split <;> separate

lemma coarseJet {f : Pt → 𝓡} (a : g.Symbol b boom f) (ht : t ∈ g.span) :
    ∃ C, RoughJet g.W (fun p => f (t, p)) C := by
  have mem : MapsTo (fun p => (t, p)) (Box g.W) (g.labels b) :=
    fun _ hp => g.here_labels b ⟨ht, hp⟩
  obtain ⟨C, j⟩ := a.jet
  exact ⟨C, (a.reg.holdLeft (g.span_subset_sea b ht)).ofReal,
    fun p hp => ((j _ (mem hp)).right (fun _ => coarseDirs)).ofReal⟩

omit [Separated param] in
private lemma matEntry {M : Pt → AsymptoticMatrix3} (m : g.Symbol b boom M) (i j) :
    g.Symbol b boom (fun z => M z i j) :=
  m.post (fun x => x i j) (m.reg.entry i j) (m.jet.imp fun _ h z hz => (h z hz).entry i j)

private lemma matrixCoeff {M : Pt → AsymptoticMatrix3} (m : g.Symbol b boom M) (ht : t ∈ g.span)
    (w : Wide g.W) (hx : x ∈ g.W) (h : Enough L)
    (bound : ∀ p ∈ Box g.W, ‖M (t, p)‖ ≤ ShearAmplifier.cap 811.81)
    (osc : ∀ p ∈ Box g.W, ‖M (t, p) - M (t, reset p)‖ ≤ tau) (i j) :
    Coefficient (tube x) L loss tau (fun p => M (t, p) i j) := by
  obtain ⟨_, c⟩ := coarseJet (matEntry m i j) ht
  refine (c.interp w ?_).coefficient h w (inside w hx) ?_
  · intro p hp
    simpa using (Matrix.norm_entry_le_entrywise_sup_norm
      (i := i) (j := j) _).trans (bound p hp)
  · intro p hp
    rw [← map_sub, norm_algebraMap']
    simpa using (Matrix.norm_entry_le_entrywise_sup_norm
      (i := i) (j := j) _).trans (osc p hp)

omit [Separated param] in
private lemma coatOsc {M : Pt → AsymptoticMatrix3} (c : Coat g M) (ht : t ∈ g.span)
    {p} (hp : p ∈ Box g.W) : ‖M (t, p) - M (t, reset p)‖ ≤ matte := by
  rw [norm_sub_rev]
  rw [reset_eq, turn_pair]
  exact c.osc (t, p) ⟨ht, hp⟩ _

private lemma coeffB (r : Range e g b) (hx : x ∈ g.W) (h : Enough L) (ht : t ∈ g.span)
    (i j) : Coefficient (tube x) L loss tau (B g t i j) :=
  matrixCoeff r.B ht r.toYard.wide hx h
    (fun _ hp => (r.coatB.bound _ ⟨ht, hp⟩).trans (Real.exp_le_exp.mpr (by separate)))
    (fun _ hp => (coatOsc r.coatB ht hp).trans (Real.exp_le_exp.mpr (by separate))) i j

private lemma gramOsc {M N : AsymptoticMatrix3}
    (a : ‖M‖ ≤ ShearAmplifier.cap 811.8) (b : ‖N‖ ≤ ShearAmplifier.cap 811.8) (d : ‖M - N‖ ≤ matte) :
    ‖Mᵀ * M - Nᵀ * N‖ ≤ tau := by
  rw [show Mᵀ * M - Nᵀ * N = Mᵀ * (M - N) + (M - N)ᵀ * N by
    rw [mul_sub, Matrix.transpose_sub, sub_mul, sub_add_sub_cancel]]
  unfold matte at d
  unfold tau
  trop [a, b, d, norm_matMul_le Mᵀ (M-N), norm_matMul_le (M-N)ᵀ N,
    Matrix.norm_transpose M, Matrix.norm_transpose (M-N)]

private lemma coeffG (r : Range e g b) (hx : x ∈ g.W) (h : Enough L) (ht : t ∈ g.span)
    (i j) : Coefficient (tube x) L loss tau (G g t i j) := by
  have bnd {p} (hp : p ∈ Box g.W) := r.coatF.bound (t, p) ⟨ht, hp⟩
  refine matrixCoeff (r.F.transpose.matMul r.F) ht r.toYard.wide hx h ?_
    (fun _ hp => gramOsc (bnd hp) (bnd (reset_mem hp)) (coatOsc r.coatF ht hp)) i j
  intro p hp
  refine (norm_matMul_le ..).trans ?_
  rw [Matrix.norm_transpose]
  trop [bnd hp]

variable [FinalInsertion.Master.Law]

private lemma slopeJet (r : Range e g b) (j i) :
    RoughJet g.W (slope e j i) (ShearAmplifier.cap 801 / ‖FinalInsertion.Master.pitch i‖) := by
  have w := FinalInsertion.Master.Law.works _ r.reed
  refine ⟨(((w.grad_regular i).after RegularOn.id.fst).apply j).ofReal,
    fun p hp => (((w.grad_jet i (r.radius _ hp.1)).comp_fst ?_).apply j).ofReal⟩
  · intro v hv
    have n := (norm_fst_le v).trans (mem_closedBall_zero_iff.mp hv)
    exact ⟨(norm_hor_le v.1).trans (n.trans (Real.exp_le_one_iff.mpr (by separate))),
      (norm_le_pi_norm v.1 2).trans (n.trans (Real.exp_le_exp.mpr (by separate)))⟩

/-- A single tube works for testing and horizontal interpolation;
only its vertical thickness needs to be adapted to large frequencies. -/
lemma setup (r : Range e g b) (hx : x ∈ g.W) (h : Enough L) :
    Setup e g (tube x) L where
  toOpenBox := openBox h
  step := tubeStep
  lanes _ hy a _ hz b := a ((uniform r.lanes hy).mpr ((uniform r.lanes hz).mp b))
  short := r.short
  slopes j i y hy :=
    ((slopeJet r j i).drift (p := (y, 0)) h r.toYard.wide
      ⟨inside r.toYard.wide hx hy, trivial⟩).mono (by unfold coarse loss; trop)
  metric _ := coeffG r hx h
  flux _ := coeffB r hx h

end

/-!
## Real profiles and their tests

Common translation for both parts of the sieve theorem.
-/

section

abbrev RealField := Pt → AsymptoticVector3

/-- Complex scalarized profile. -/
def parts (a : RealField) : Profile :=
  fun t i p => a (t, p) i

variable {g : Deck} {a q : RealField} {t ξ L : 𝓡} {U : Set AsymptoticVector3}

/-- Ingredients on a slice for projection. -/
structure Slice (U : Set AsymptoticVector3) (t : 𝓡) (a : RealField) : Prop where
  ni : NearlyInternalOn (fun p => a (t, p)) (Box U)
  shift (k) : ∀ p ∈ Box U, a ((t, p) + (0, angle k)) = a (t, p)

namespace Slice

lemma wrapped (s : Slice U t a) (i) : Wrap U (parts a t i) := by
  intro k p hp
  have e : (t, p + angle k) = (t, p) + (0, angle k) := by ext <;> simp
  rw [parts, parts, e, s.shift k p hp]

lemma partsNI (s : Slice U t a) (i) : NearlyInternalOn (parts a t i) (Box U) :=
  (s.ni.apply i).ofReal

lemma sub (s : Slice U t a) (s' : Slice U t q) : Slice U t (a-q) :=
  ⟨s.ni.sub s'.ni, fun k p hp => by rw [Pi.sub_apply, s.shift k p hp, s'.shift k p hp]; rfl⟩

end Slice

lemma slice [Params] {h} (j : g.Weft h a) (s : U ⊆ g.W) (ht : t ∈ g.span) :
    Slice U t a :=
  ⟨(j.reg t ht).ni.mono (prod_mono s subset_rfl),
    fun k p hp => j.periodic k (t, p) ⟨ht, s hp.1, trivial⟩⟩

section Input
variable [param : Params] {h : ℝ}

private lemma valid (j : g.Weft h a) (s : U ⊆ g.W) {D : Set 𝓡}
    (b : ∀ t ∈ g.span, ∀ i, Band D U (parts a t i))
    (qu : ∀ t ∈ g.span, ∀ x ∈ U, x ∉ g.lanes →
      ∀ θ η, a (t, x, θ) = a (t, x, η)) :
    Valid g D U (parts a) where
  ni i := (j.ni.apply i).ofReal.mono (prod_mono subset_rfl (prod_mono s subset_rfl))
  reg t ht i := ((j.reg t ht).apply i).ofReal.mono (prod_mono s subset_rfl)
  jet := j.jet.imp fun _ h t ht i p hp =>
    (((h t ht p ⟨s hp.1, trivial⟩).apply i).ofReal).mono_set planar_sub
  band := b
  quiet t ht _ x hx out θ η := by rw [parts, parts, qu t ht x hx out θ η]

lemma vector {b} (v : g.Vector b h a) (s : U ⊆ g.W) :
    Valid g standard U (parts a) := by
  have j := v.toSymbol.weft
  refine valid j s (fun t ht i =>
    band_standard ((slice j s ht).partsNI i) ((slice j s ht).wrapped i) fun p hp => ?_)
    (fun t ht x hx out => v.quiet _ (g.span_subset_sea b ht) x ⟨s hx, out⟩)
  simp only [turn_pair]
  exact v.tame (t, p) (g.here_labels b ⟨ht, s hp.1, trivial⟩) i

lemma mode {m} (hm : m ∈ cInt) (v : g.Mode h m a) (s : U ⊆ g.W) :
    Valid g {m, -m} U (parts a) := by
  refine valid v.sym s (fun t ht i =>
    band_pair hm ((slice v.sym s ht).partsNI i) ((slice v.sym s ht).wrapped i) fun p hp => ?_)
    (fun t ht x hx out _ _ =>
      (v.inside _ ⟨ht, s hx, trivial⟩ out).trans (v.inside _ ⟨ht, s hx, trivial⟩ out).symm)
  obtain ⟨c, hc⟩ := v.mode (t, p) ⟨ht, s hp.1, trivial⟩ i
  refine ⟨c, fun z => ?_⟩
  rw [turn_pair]
  exact congrArg (algebraMap 𝓡 𝓒) (hc z)

/-! #### Constraints -/

variable {e : Ship}

private lemma total_eq (y : e.Yard g) (j : g.Weft h a)
    (ht : t ∈ g.span) {p} (hp : p ∈ Box g.W) (k i) :
    total e k (parts a t i) p = e.D k a (t, p) i := by
  calc
    _ = dirDerivWithin univ (asymptoticUnitVec k, e.sail k p.1) (parts a t i) p := by
      have decomp (v : Ang) : (asymptoticUnitVec k, v) =
        (asymptoticUnitVec k, 0) + ∑ l, v l • angle l := by
        apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, smul_angle, Finset.univ_sum_single]
      rw [decomp]
      simp [total, dirDerivWithin, slope, Finset.sum_apply, Ship.sail, ← Algebra.smul_def]
    _ = _ := by
      have r := (j.reg t ht).regAt ((y.openW.prod isOpen_univ).mem_nhds hp)
      exact ((r.apply i).cdr.dirDerivWithin_ofReal _).trans (by rw [r.cdr.dirDerivWithin_apply]; rfl)

/-- The div/curl constraints in real profiles give the corresponding
constraints with total derivatives, componentwise. -/
lemma constraints [FinalInsertion.Master.Law] (y : e.Yard g) (s : U ⊆ g.W)
    (v : g.Weft h a) (v' : g.Weft h q)
    (d : ∀ θ, ∀ t ∈ g.span, ∀ x ∈ g.W, cdiv univ (MovingDomain.freeze (g.sect θ a) t) x = 0)
    (c : ∀ θ, ∀ t ∈ g.span, ∀ x ∈ g.W, ccurl univ (MovingDomain.freeze (g.sect θ q) t) x = 0) :
    Constraints e g U (parts a) (parts q) where
  div t ht := by
    rintro ⟨x, θ⟩ ⟨hx, _⟩
    have hp : (x, θ) ∈ Box g.W := ⟨s hx, trivial⟩
    have e := (y.div_iff (v.reg t ht) hp.1).mp (fun _ => d _ t ht x hp.1) θ
    simp only [Finset.sum_apply, total_eq y v ht hp, Pi.zero_apply]
    rw [← map_sum, e, map_zero]
  curl t ht i j := by
    rintro ⟨x, θ⟩ ⟨hx, _⟩
    have hp : (x, θ) ∈ Box g.W := ⟨s hx, trivial⟩
    have e := (y.curl_iff (v'.reg t ht) hp.1).mp (fun _ => c _ t ht x hp.1) θ i j
    rw [total_eq y v' ht hp, total_eq y v' ht hp, e]

end Input

/-! ### Returning to real tests -/

variable {φ : 𝓡 → 𝓒} {p : Plane} {D : Set 𝓡}

private lemma read_intervalIntegral {l r} {v : 𝓡 → AsymptoticVector3} {f : Fin 3 → 𝓡 → 𝓒}
    (n : ∀ i, NearlyInternalOn (f i) (uIcc l r)) (e : ∀ s i, v s i = cre (f i s)) (i) :
    intervalIntegral l r v i = cre (intervalIntegral l r (f i)) := by
  rw [show v = _ from funext fun s => funext (e s)]
  exact (intervalIntegral_clm (.pi fun j => (n j).cre) (.proj i)).symm.trans
    (intervalIntegral_clm (n i) cre)

lemma point_line (t : 𝓡) (p : Plane) (s L) :
    (t, p) + (0, (s/L) • asymptoticUnitVec 2, 0) = (t, line L p s) := by
  rw [line_pair]; ext <;> simp

section Output
variable [param : Params] (v : Valid g D U (parts a)) (o : OpenBox L U)
variable (h : Window φ) (ht : t ∈ g.span)
include v o h ht

lemma test_eq (hp : p ∈ Box U) (i) :
    test ξ L φ a (t, p) i = cre (W ξ L φ (parts a t i) p) := by
  have k := o.packet (ξ := ξ) h
  have n i := (v.band t ht i).ni
  rw [test, k.formula (n i) hp]
  refine read_intervalIntegral (fun j => k.ni_line (n j) hp) (fun s j => ?_) i
  rw [point_line, show -ξ * (s/L) = -(ξ/L)*s by ring]
  change cre (tone _ _ s) * _ = cre (tone (ξ/L) φ s * a (t, line L p s) j)
  rw [mul_comm (tone _ _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma mean_eq (hp : p ∈ Box U) (i) :
    intervalIntegral 0 1 (Deck.cycle (test ξ L φ a) (t, p)) i = cre (Y ξ L φ 0 (parts a t i) p) := by
  have n i := (o.packet (ξ := ξ) h).ni (v.band t ht i).ni
  rw [Y_apply, P_mean (n i) hp]
  refine read_intervalIntegral (fun j => (ni_turn (n j) hp).mono (subset_univ _)) (fun s j => ?_) i
  rw [← test_eq v o h ht (turn_mem hp s), turn_pair]
  rfl

variable (r : Recover D) {w : Weight} {X} (c : Cheap g U D w ξ L (parts a) X)
include r c

lemma test_bound (hp : p ∈ Box U) {A} (ha : 0 ≤ A) (b : ∀ m ∈ D, X * w m t ≤ A) :
    ‖test ξ L φ a (t, p)‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_
  rw [test_eq v o h ht hp]
  exact (norm_cre_le _).trans (((v.band t ht i).op (o.packet h)).bound r hp
    fun m hm => (c _ ht i m hm φ h p hp).trans (b m hm))

lemma test_cost (hp : p ∈ Box U) {A B} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (z : 0 ∈ D) (b0 : X * w 0 t ≤ A) (b : ∀ m ∈ D, m ≠ 0 → X * w m t ≤ B) :
    let av := intervalIntegral 0 1 (Deck.cycle (test ξ L φ a) (t, p))
    ‖av‖ ≤ A ∧ ‖test ξ L φ a (t, p) - av‖ ≤ B := by
  refine ⟨(pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_⟩
  · rw [mean_eq v o h ht hp]
    exact (norm_cre_le _).trans ((c _ ht i _ z φ h p hp).trans b0)
  · rw [Pi.sub_apply, mean_eq v o h ht hp, test_eq v o h ht hp, ← map_sub]
    exact (norm_cre_le _).trans (((v.band t ht i).op (o.packet h)).osc r hp hb
      fun m hm ne => (c _ ht i m hm φ h p hp).trans (b m hm ne))

end Output

/-! ### Equation in real profiles -/

/-- Left-hand side of the equation on the original profiles. -/
def lhs (g : Deck) (δ : Sound.Discount) (a q : RealField) (z : Pt) :=
  (g.F z)ᵀ *ᵥ (g.F z *ᵥ a z) + q z +
    g.B z *ᵥ intervalIntegral g.start z.1 (fun s => δ z.1 s • a (s, z.2))

lemma parts_intervalIntegral {l r} {v : 𝓡 → AsymptoticVector3}
    (n : NearlyInternalOn v (uIcc l r)) (i) :
    intervalIntegral l r (fun s => (v s i : 𝓒)) = intervalIntegral l r v i :=
  intervalIntegral_clm n (cOfRealCLM.comp (.proj i))

variable {δ : Sound.Discount}

lemma residual_eq (n : NearlyInternalOn a (g.span ×ˢ Box U))
    (ht : t ∈ g.span) (d : NearlyInternalOn (δ t) (uIcc g.start t))
    (hp : p ∈ Box U) (i) :
    residual g δ (parts a) (parts q) t i p = parts (lhs g δ a q) t i p := by
  have mem (j) : memory g δ (parts a) t j p =
      (intervalIntegral g.start t (fun s => δ t s • a (s, p)) j : 𝓒) := by
    rw [memory, ← parts_intervalIntegral (d.smul ((n.holdRight hp).mono (sub_span ht))) j]
    exact intervalIntegral_congr fun s _ => (map_mul _ (δ t s) (a (s, p) j)).symm
  rw [parts, lhs, Matrix.mulVec_mulVec]
  simp [residual, Finset.sum_apply, G, B, parts, mem, Matrix.mulVec, dotProduct]

lemma lhsSlice [Params] {e : Ship} {b h} (r : Range e g b) (s : U ⊆ g.W)
    (j : g.Weft h a) (k : g.Weft h q) (ht : t ∈ g.span)
    (d : NearlyInternalOn (δ t) (uIcc g.start t)) :
    Slice U t (lhs g δ a q) := by
  have here : MapsTo (fun p => (t, p)) (Box U) g.here := fun _ hp => ⟨ht, s hp.1, trivial⟩
  have f := r.coatF.ni.comp (.prod (.const _) .id) here
  have b' := r.coatB.ni.comp (.prod (.const _) .id) here
  have v := slice j s ht
  have q' := slice k s ht
  constructor
  · refine ((f.transpose.mulVec (f.mulVec v.ni)).add q'.ni).add
      (b'.mulVec (.intervalIntegral_const ?_))
    exact d.liftRight.smul (j.ni.swapPair.mono
      (fun _ hz => ⟨⟨s hz.1.1, trivial⟩, sub_span ht hz.2⟩))
  · intro l p hp
    have lab := g.here_labels b (here hp)
    rw [lhs, lhs, v.shift l p hp, q'.shift l p hp, angle,
      r.F.periodic l _ lab, r.B.periodic l _ lab, Prod.fst_add]
    dsimp only
    rw [add_zero]
    congr 2
    refine intervalIntegral_congr fun u hu => ?_
    have e := (slice j s (sub_span ht hu)).shift l p hp
    simpa [angle] using congrArg (δ t u • ·) e

/-! ### Fourier estimate from oscillation -/

lemma Slice.mean (s : Slice U t a) (hp : p ∈ Box U) (i) :
    P 0 (parts a t i) p = intervalIntegral 0 1 (Deck.cycle a (t, p)) i := by
  have n : NearlyInternal (Deck.cycle a (t, p)) := by
    refine .pi fun j => ?_
    have n := (ni_turn (s.partsNI j) hp).cre
    simp only [parts, cre_ofReal, turn_pair] at n
    exact n
  rw [P_mean (s.partsNI i) hp]
  simp only [turn_pair]
  exact parts_intervalIntegral (n.mono (subset_univ _)) i

private lemma proj_osc {f : Fn} (n : NearlyInternalOn f (Box U)) (w : Wrap U f)
    {A : ℝ} (b : ∀ p ∈ Box U, ‖f p - P 0 f p‖ ≤ A)
    (hp : p ∈ Box U) {m} (hm : m ∈ cInt) (z : m ≠ 0) :
    ‖P m f p‖ ≤ A := by
  rw [← (project_osc n w hp hm).trans (ite_eq_right z)]
  exact (proj m).norm (n.sub ((proj 0).ni n)) hp (fun x _ => b _ (turn_mem hp x))

lemma Slice.proj_bound (s : Slice U t a) {A B : ℝ}
    (b : ∀ p ∈ Box U,
      let av := intervalIntegral 0 1 (Deck.cycle a (t, p))
      ‖av‖ ≤ A ∧ ‖a (t, p) - av‖ ≤ B)
    {m} (hm : m ∈ cInt) (i) (hp : p ∈ Box U) :
    ‖P m (parts a t i) p‖ ≤ if m = 0 then A else B := by
  split
  · subst m
    rw [s.mean hp i, norm_algebraMap']
    exact (norm_le_pi_norm _ i).trans (b _ hp).1
  · refine proj_osc (s.partsNI i) (s.wrapped i) (fun p hp => ?_) hp hm ‹_›
    rw [s.mean hp i, parts, ← map_sub, norm_algebraMap', ← Pi.sub_apply]
    exact (norm_le_pi_norm _ i).trans (b _ hp).2

/-- Real-profile form of the local estimate. -/
lemma local_real [param : Params] [Separated param]
    {e : Ship} {w floor} (s : Setup e g U L)
    (r : Rates e g U D δ w floor) (fit : Fits floor ξ L)
    (v : Valid g D U (parts a)) (v' : Valid g D U (parts q))
    (c : Constraints e g U (parts a) (parts q))
    {d : ℝ} (hd : 0 ≤ d)
    (h : Cheap g U D w ξ L (parts (lhs g δ a q)) d) :
    Cheap g U D w ξ L (parts a) (amp * d) ∧ Cheap g U D w ξ L (parts q) (amp * d) := by
  refine local_estimate s r fit v v' c hd fun t ht i m hm φ win p hp => ?_
  have n : NearlyInternalOn a (g.span ×ˢ Box U) := .pi fun j => by
    simpa only [parts, cre_ofReal] using (v.ni j).cre
  have eq : EqOn (residual g δ (parts a) (parts q) t i) (parts (lhs g δ a q) t i) (Box U) :=
    fun _ hz => residual_eq n ht (r.cut t ht).1 hz i
  rw [s.toOpenBox.congr win eq hp]
  exact h t ht i m hm φ win p hp

end

end PressureFeedback.Vertical.Tests

end

end OAI.MathematicalPhysics.NavierStokes
