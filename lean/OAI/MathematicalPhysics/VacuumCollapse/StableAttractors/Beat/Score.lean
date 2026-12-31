module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Venue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual

/-!
# Reading off vacuum and ray equations on the beat jets

The score is the system of exact equations on two-probe jets that will drive
the beat argument. Here we compile it from the actual signals of Beat.Signal
using the transfer rules `Tx`, `Rx` of Beat.Transfer, including through
curvature computations. We work with the physical metric, separating the
primal metric from its variation as in Beat.Shell.

* `Projects` is our handle on spacetime jets: of the metric pair `g`
  and `u = g⁻¹`, and of the variation `w`. In particular we transfer
  vacuum (`Projects.sol`, for both primal and variation).
* `Tracks` gives us phase-space jets: of the metric data again (by
  pullback), also the Hamiltonian and the phase variation; we transfer
  the ray equation. Moreover, at endpoints we can read linearity of
  phase through jets (even without bounds on coefficients of linearity
  of the inputs).
* `Sounds` reads the waveform estimates on metric slots.

See Beat.Parallel for a first application just at base (no probes).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak ER
open scoped Accelerate FastAdditive

section
variable {E : Type} [TopologicalSpace E] {S : Set E} {p : ℋ (E → Prop)}

lemma Wide.of_across (h : ∀ x ∈ S, Across x p) : Wide S p := by
  refine along_iff.mpr fun x hx => ?_
  obtain ⟨_, m, e⟩ := h x hx
  exact (patches_subset m).mono fun _ s => e.mono fun t y hy => t y (s hy)

end

/-! ## Transmitting tensor equations

For convenience, derivative rules for the specific tensor arities
needed here (matching actual derivatives, not just scalar derivatives
of components). -/

section
open scoped Room
variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {S : Set E} {l : Step K}

private lemma pd_m {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → i4 → i4 → F} (k : ι)
    (h : ∀ a b, DifferentiableAt ℝ (fun y => f y a b) x) (a b : i4) :
    pd k (fun y => f y a b) x = pd k f x a b := by
  rw [pd_apply, pd_apply]
  · exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i)
  · exact differentiableAt_pi.mpr (h a)

private lemma pd_t {x : E} {f : E → i4 → i4 → i4 → ℝ} (k : ι)
    (h : ∀ a b c, DifferentiableAt ℝ (fun y => f y a b c) x) (a b c : i4) :
    pd k (fun y => f y a b c) x = pd k f x a b c := by
  rw [pd_apply, pd_m]
  · exact fun _ _ => differentiableAt_pi.mpr (h _ _)
  · exact differentiableAt_pi.mpr (h a b)

lemma Tx.pd_m {f : ℋ (Cube (E → i4 → i4 → ℝ))}
    {p : i4 → i4 → Jet (A K S)}
    (h : ∀ a b, Tx l (fun i j x => f i j x a b) (p a b)) (k : ι) (a b : i4) :
    Tx l (fun i j x => pd k (f i j) x a b) (Beat.d.onJets k (p a b)) := by
  refine ((h a b).d k).matching fun i j => ?_
  have ww := wide_all fun a => wide_all fun b => (h a b).smooth i j
  exact ww.mono fun _ z => Beat.pd_m k (fun a b => (z a b).diff le_top) a b

private lemma Rx.pd_m {f : ℋ (𝒲 (Cube (E → i4 → i4 → ℝ)))}
    {p : i4 → i4 → Jet (A K S)}
    (h : ∀ a b, Rx l (fun i j x => f i j x a b) (p a b)) (k : ι) (a b : i4) :
    Rx l (fun i j x => pd k (f i j) x a b) (Beat.d.onJets k (p a b)) := by
  refine ((h a b).d k).matching fun i j => ?_
  have ww := wide_all fun a => wide_all fun b => (h a b).smooth i j
  exact ww.mono fun _ z _ => Beat.pd_m k (fun a b => (z a b).diff le_top) a b

private lemma Tx.pd_t {f : ℋ (Cube (E → i4 → i4 → i4 → ℝ))}
    {p : i4 → i4 → i4 → Jet (A K S)}
    (h : ∀ a b c, Tx l (fun i j x => f i j x a b c) (p a b c)) (k : ι) (a b c : i4) :
    Tx l (fun i j x => pd k (f i j) x a b c) (Beat.d.onJets k (p a b c)) := by
  refine ((h a b c).d k).matching fun i j => ?_
  have ww := wide_all fun a => wide_all fun b => wide_all fun c => (h a b c).smooth i j
  exact ww.mono fun _ z => Beat.pd_t k (fun a b c => (z a b c).diff le_top) a b c

private lemma Rx.pd_t {f : ℋ (𝒲 (Cube (E → i4 → i4 → i4 → ℝ)))}
    {p : i4 → i4 → i4 → Jet (A K S)}
    (h : ∀ a b c, Rx l (fun i j x => f i j x a b c) (p a b c)) (k : ι) (a b c : i4) :
    Rx l (fun i j x => pd k (f i j) x a b c) (Beat.d.onJets k (p a b c)) := by
  refine ((h a b c).d k).matching fun i j => ?_
  have ww := wide_all fun a => wide_all fun b => wide_all fun c => (h a b c).smooth i j
  exact ww.mono fun _ z _ => Beat.pd_t k (fun a b c => (z a b c).diff le_top) a b c

lemma Rx.pd_v {f : ℋ (𝒲 (Cube (E → i4 → ℝ)))}
    {p : i4 → Jet (A K S)}
    (h : ∀ a, Rx l (fun i j x => f i j x a) (p a)) (k : ι) (a : i4) :
    Rx l (fun i j x => pd k (f i j) x a) (Beat.d.onJets k (p a)) := by
  refine ((h a).d k).matching fun i j => ?_
  have ww := wide_all fun a => (h a).smooth i j
  exact ww.mono fun _ z _ => pd_apply k (differentiableAt_pi.mpr fun b => (z b).diff le_top) a

private lemma Tx.bit (p : Prop) [Decidable p] :
    Tx l (fun _ _ _ => if p then 1 else 0) (if p then 1 else 0 : Jet (A K S)) := by
  by_cases h : p <;> simp [h, Tx.one, Tx.zero]
end

abbrev J (K : Scale) {E ι : Type} [Fintype ι] [Room E ι] (S : Set E) := Jet (A K S)

variable {K : Scale} {l : Step K} {S T : Set ST} {P Q : Set Z}
local notation "dj" => d.onJets

lemma by2 (x : ℝ) : x/2 = x * algebraMap ℚ ℝ (1/2) := by norm_num; ring

section
variable {g u w : M4 (J K S)} {G : ℋ (Cube (ST → Mat 4))} {W : ℋ (𝒲 (Cube (ST → Mat 4)))}
  (hg : ∀ a b, Tx l (fun i j x => G i j x a b) (g a b))
  (hu : ∀ a b, Tx l (fun i j x => (G i j x).inv a b) (u a b))
  (hw : ∀ a b, Rx l (fun i j x => W i j x a b) (w a b))

include hg hu
private lemma tx_chr (a b c) :
    Tx l (fun i j x => christ (G i j) x a b c) ((dj).christ g u a b c) := by
  simp only [christ, Diff.christ, by2]
  have g := Tx.pd_m hg
  exact Tx.sum fun i =>
    ((hu a i).mul (((g b c i).add (g c b i)).sub (g i b c))).mul (.rat _)

private lemma tx_ric (a b) :
    Tx l (fun i j x => ric (G i j) x a b) ((dj).ric g u a b) := by
  have h := tx_chr hg hu
  unfold ric Diff.ric curvature Diff.curvature
  have dh := Tx.pd_t h
  exact Tx.sum fun k =>
    ((dh k k b a).sub (dh b k k a)).add (Tx.sum fun i =>
      ((h k k i).mul (h i b a)).sub ((h k b i).mul (h i k a)))

private lemma tx_ein (a b) :
    Tx l (fun i j x => ein (G i j) x a b) ((dj).ein g u a b) := by
  simp only [ein, Diff.ein, scal, Diff.scal, Mat.trace, Diff.trace, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, by2]
  have r := tx_ric hg hu
  have s := Tx.sum fun i => Tx.sum fun j => (hu i j).mul (r i j)
  exact (r a b).sub ((s.mul (.rat _)).mul (hg a b))

include hw

omit hg in
private lemma rx_inv (a b) :
    Rx l (fun i j x => (G i j x).dInv (W i j x) a b) (Diff.dInv u w a b) := by
  simp only [Mat.dInv, Pi.neg_apply, Mat.mm, Diff.dInv, Finset.mul_sum, mul_assoc]
  exact .neg (.sum fun i => .sum fun j => ((hw i j).mul_right (hu j b)).mul_left (hu a i))

private lemma rx_chr (a b c) :
    Rx l (fun i j x => dChrist (G i j) (W i j) x a b c) ((dj).dChrist g u w a b c) := by
  rw [Diff.dChrist, add_comm]
  simp only [dChrist, Finset.sum_add_distrib, by2, Diff.christ]
  have g := Tx.pd_m hg
  have w := Rx.pd_m hw
  apply Rx.add
  · exact Rx.sum fun i =>
      ((rx_inv hu hw a i).mul_right
        (((g b c i).add (g c b i)).sub (g i b c))).mul_right (.rat _)
  · exact Rx.sum fun i =>
      ((((w b c i).add (w c b i)).sub (w i b c)).mul_left (hu a i)).mul_right (.rat _)

private lemma rx_ric (a b) :
    Rx l (fun i j x => dRic (G i j) (W i j) x a b) ((dj).dRic g u w a b) := by
  have h := rx_chr hg hu hw
  unfold dRic Diff.dRic dCurvature Diff.dCurvature
  have dh := Rx.pd_t h
  have g := tx_chr hg hu
  exact Rx.sum fun k =>
    ((dh k k b a).sub (dh b k k a)).add (Rx.sum fun i =>
      ((((h i b a).mul_left (g k k i)).add ((h k k i).mul_right (g i b a))).sub
        ((h i k a).mul_left (g k b i))).sub ((h k b i).mul_right (g i k a)))

private lemma rx_ein (a b) :
    Rx l (fun i j x => dEin (G i j) (W i j) x a b) ((dj).dEin g u w a b) := by
  simp only [dEin, Diff.dEin, dScal, Diff.dScal, scal, Diff.scal, Mat.trace, Diff.trace,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, by2]
  have r := tx_ric hg hu
  have w := rx_ric hg hu hw
  have s := Tx.sum fun i => Tx.sum fun j => (hu i j).mul (r i j)
  have ds := (Rx.sum fun i => Rx.sum fun j => (rx_inv hu hw i j).mul_right (r i j)).add
    (Rx.sum fun i => Rx.sum fun j => (w i j).mul_left (hu i j))
  exact ((w a b).sub ((ds.mul_right (.rat _)).mul_right (hg a b))).sub
    ((hw a b).mul_left (s.mul (.rat _)))
end

lemma Sol.of_ein {R : Type} [CommRing R] [Algebra ℚ R] {F : Diff i4 R}
    {m : GPair R} {w : M4 R} (hs : Diff.Symm w)
    (h : F.ein m.g m.u = 0) (k : F.dEin m.g m.u w = 0) :
    Sol F m w := by
  apply (vacuum_dual (hs := hs)).mp
  apply Vacuum.of_ein
  change F.onDual.ein (Diff.dual2 _ _) (Diff.dual2 _ _) = 0
  rw [Diff.ein_dual, h, k]
  rfl

/-! ## Reading the metric from signals -/

variable {u : Dark} {v : ℋ (Cube Dark)} {z : Z} {x : ST}

/-- The signals project onto S. -/
def Sounded (u : Dark) (l : Step K) (v : ℋ (Cube Dark)) (S : Set ST) : Prop :=
  ∀ x ∈ S, ∃ p, Signal u K l.δ v (x, p)

private lemma Across.here {E : Type} [TopologicalSpace E] {x : E} {p : ℋ (E → Prop)}
    (h : Across x p) : Ev (p x) := by
  obtain ⟨_, m, e⟩ := h
  exact e.mono fun t => t x (mem_of_mem_nhds m)

lemma Signal.eq_g {δ : ℋ ℝ} (h : Signal u K δ v z) : Ev (u.g = v.center.g) :=
  h.same.here.mono fun e => e.metric

lemma Signal.base {δ : ℋ ℝ} (h : Signal u K δ v z) :
    (∀ᶠ x in 𝓝 z.1, TemporalAt ⊤ u.G x) ∧ z.2 ≠ 0 := by
  obtain ⟨_, e, r⟩ := Eventually.exists (h.eq_g.and h.readings.here)
  have g := r none none
  unfold Dark.G
  rw [e]
  exact ⟨g.temporal, g.nonzero⟩

lemma Sounded.base (h : Sounded u l v S) : ∀ᶠ x in 𝓝ˢ S, TemporalAt ⊤ u.G x :=
  eventually_nhdsSet_iff_forall.mpr fun x hx => (h x hx).choose_spec.base.1

lemma Sounded.same (h : Sounded u l v S) :
    Wide S (fun x => u.g = v.center.g ∧ WEq u.w v.center.w x) := by
  refine Wide.of_across fun x hx => ?_
  obtain ⟨p, a⟩ := h x hx
  obtain ⟨U, m, e⟩ := a.same
  exact ⟨_, (continuousAt_id.prodMk_nhds continuousAt_const) m, e.mono fun t y hy =>
    ⟨(t (y, p) hy).metric, (t (y, p) hy).field⟩⟩

private lemma Sounded.ok (h : Sounded u l v S) (i j) :
    Wide S (fun x => TemporalAt ⊤ (v i j).G x ∧ WAt (v i j).w x ∧ (v i j).Vac x) := by
  refine Wide.of_across fun x hx => ?_
  obtain ⟨p, a⟩ := h x hx
  obtain ⟨U, m, e⟩ := a.readings
  obtain ⟨V, n, f⟩ := a.vacuum
  refine ⟨_, inter_mem ((continuousAt_id.prodMk_nhds continuousAt_const) m) n,
    (e.and f).mono fun t y hy => ?_⟩
  have r := t.1 (y, p) hy.1 i j
  exact ⟨r.temporal.self_of_nhds, r.field, t.2 y hy.2 i j⟩

/-- Representation on spacetime jets: metric pair `m` and variation `w`. -/
structure Projects (u : Dark) (l : Step K) (v : ℋ (Cube Dark))
    (m : GPair (J K S)) (w : M4 (J K S)) : Prop where
  cover : Sounded u l v S
  g (a b : i4) : Tx l (fun i j x => phys (v i j).g x a b) (m.g a b)
  inv (a b : i4) : Tx l (fun i j x => (phys (v i j).g x).inv a b) (m.u a b)
  field (a b : i4) : Rx l (fun i j x => phys (v i j).w x a b) (w a b)

lemma tells_size (K S) : Tells size (tell K S size) :=
  tells K (Eventually.of_forall fun _ => size_reg)

lemma Sounded.tx_g (h : Sounded u l v S) (a b : i4) :
    ∃ g : J K S, Tx l (fun i j x => (v i j).G x a b) g :=
  Tx.exists (along_iff.mpr fun x hx => (h x hx).choose_spec.metric.mono fun _ p => p.clm (leaf a b))

lemma Signal.metric_mat {δ : ℋ ℝ} (h : Signal u K δ v z) :
    ∀ᶠ U in patches z.1, CubePoly K δ U (fun i j => (v i j).G) :=
  h.metric.mono fun _ p => p.clm unpackCLM

private lemma Sounded.tx_inv (h : Sounded u l v S) (a b : i4) :
    ∃ g : J K S, Tx l (fun i j x => (phys (v i j).g x).inv a b) g := by
  obtain ⟨_, ht, -⟩ := (tells_size K S).inv fun _ _ => size_ne
  suffices ∃ g : J K S, Tx l (fun i j x => ((v i j).G x).inv a b) g by
    obtain ⟨_, e⟩ := this
    simp only [phys_inv]
    exact ⟨_, (ht.tx l).mul e⟩
  refine Tx.exists (along_iff.mpr fun x hx => ?_)
  obtain ⟨p, r⟩ := h x hx
  have he : ∀ᶠ U in patches x, Ev (U.EqOn u.G v.center.G) := Eventually.of_forall fun _ =>
    r.eq_g.mono fun e => by unfold Dark.G; rw [e]; exact fun _ _ => rfl
  have hh := r.base.1
  have hn := Mat.continuous_det.continuousAt.eventually_ne hh.self_of_nhds.temporal.lorentz.det
  exact (CubePoly.post_near r.metric_mat l.ok he (hh.mono fun _ d => d.smooth)
    (hn.mono fun _ => Mat.smoothAt_inv)).mono fun _ d => (d.clm (.proj a)).clm (.proj b)

/-- We always have such a representation with enough coverage. -/
lemma Sounded.projects (h : Sounded u l v S) : ∃ m : GPair (J K S), ∃ w, Projects u l v m w := by
  have ht := (tells_size K S).tx l
  have g (a b : i4) : ∃ c : J K S, Tx l (fun i j x => phys (v i j).g x a b) c :=
    ⟨_, ht.mul (h.tx_g a b).choose_spec⟩
  have f (a b : i4) : ∃ c : J K S, Rx l (fun i j x => phys (v i j).w x a b) c := by
    have e : ∃ c : J K S, Rx l (fun i j x => tensor (v i j).w x a b) c :=
      Rx.exists (along_iff.mpr fun x hx =>
        (h x hx).choose_spec.field.mono fun _ p => p.clm (leaf a b))
    exact ⟨_, e.choose_spec.mul_left ht⟩
  choose g hg using g
  choose w hw using f
  choose inv hi using h.tx_inv
  refine ⟨⟨g, inv, ?_⟩, w, h, hg, hi, hw⟩
  constructor
  · intro a b
    exact (hg a b).eq (hg b a) fun i j =>
      (h.ok i j).mono fun _ _ => tensor_symm _ _ a b
  · intro a b
    exact (hi a b).eq (hi b a) fun i j =>
      (h.ok i j).mono fun _ _ => (tensor_symm _ _).inv a b
  · intro a b
    refine (Tx.sum (fun k => (hg a k).mul (hi k b))).eq (.bit _) ?_
    exact fun i j => (h.ok i j).mono fun _ r =>
      Mat.mm_inv_sum (physical_temporal r.1.temporal).lorentz.det a b

variable {m : GPair (J K S)} {w : M4 (J K S)}

namespace Projects
variable (h : Projects u l v m w)
include h

lemma res (r : T ⊆ S) : Projects u l v (m.map (jmap (res r))) (mmap (jmap (res r)) w) where
  cover _ hx := h.cover _ (r hx)
  g a b := (h.g a b).res r
  inv a b := (h.inv a b).res r
  field a b := (h.field a b).res r

/-- The vacuum equations (primal and linearized) on jets. -/
lemma sol : Sol dj m w := by
  apply Sol.of_ein
  · intro a b
    refine Rx.unique ((h.field a b).matching ?_) (h.field b a)
    exact fun i j => (h.cover.ok i j).mono fun _ _ _ => tensor_symm _ _ _ _
  · funext a b
    refine (tx_ein h.g h.inv a b).eq Tx.zero ?_
    intro i j
    refine (h.cover.ok i j).mono fun x r => ?_
    rw [← unpack_einPhys ((cAt_tensor_iff.mp r.1.smooth).lower le_top)
      r.1.temporal.lorentz.det log_reg, r.2.2.value.eq_of_nhds]
    rfl
  · funext a b
    have e : Rx l (fun i j x => tensor (linEinPhys logScale (v i j).g (v i j).w) x a b)
        ((dj).dEin m.g m.u w a b) := by
      refine (rx_ein h.g h.inv h.field a b).matching fun i j =>
        (h.cover.ok i j).mono fun x r _ => ?_
      rw [← unpack_linEinPhys ((cAt_tensor_iff.mp r.1.smooth).lower le_top)
        r.1.temporal.lorentz.det log_reg (r.2.1.smooth.lower le_top)]
      rfl
    refine e.wEq Rx.zero fun i j => ?_
    exact (h.cover.ok i j).mono fun _ r => r.2.2.variation.clm (leaf a b)

end Projects

/-- Back to describing the fixed spacetime fields. -/
structure Background (u : Dark) (m : GPair (A K S)) (w : M4 (A K S)) : Prop where
  temp : ∀ᶠ x in 𝓝ˢ S, TemporalAt ⊤ u.G x
  g (a b : i4) : Tells (fun x => phys u.g x a b) (m.g a b)
  inv (a b : i4) : Tells (fun x => (phys u.g x).inv a b) (m.u a b)
  field (a b : i4) : Hears (fun x => phys u.w x a b) (w a b)

lemma Projects.base (h : Projects u l v m w) :
    Background u (m.map jb) (mmap jb w) where
  temp := h.cover.base
  g a b := (h.g a b).tells (h.cover.same.mono fun _ r => by rw [r.1])
  inv a b := (h.inv a b).tells (h.cover.same.mono fun _ r => by rw [r.1])
  field a b := (h.field a b).hears (h.cover.same.mono fun _ r =>
    (r.2.symm.smul (Eventually.of_forall fun _ => size_reg)).clm (leaf a b))

/-! ## The phase equation
-/

/-! ### Existence of phase-space jets -/

private lemma ham_near {p : Ten ℝ × X 3} (ht : Temporal (unpack p.1)) (hn : p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, CAt ⊤ (fun t => Ray.ham (unpack t.1) 0 t.2) q := by
  have b (q : Ten ℝ × X 3) : CAt ⊤ (fun p => unpack p.1) q := CAt.clm contDiffAt_fst unpackCLM
  filter_upwards [(b p).continuousAt.eventually ht.eventually,
    continuousAt_snd.eventually_ne hn] with q h n
  have hp := h (unpack_swap _)
  exact (Ray.ham_reg hp ((Ray.radicand_zero_pos hp).mpr n)).comp q
    ((b q).prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma Signal.poly_H (h : Signal u K l.δ v z) :
    ∀ᶠ U in patches z, CubePoly K l.δ U (fun i j => hamilton (v i j).G) := by
  let f (u : Dark) (z : Z) := (u.g z.1, z.2)
  have a : ∀ᶠ U in patches z, CubePoly K l.δ U (fun i j => f (v i j)) := by
    obtain ⟨T, ho, hm, hg⟩ := get_patch h.metric
    filter_upwards [patches_subset (continuousAt_fst (p := z) (ho.mem_nhds hm)),
      Bound.near K (x := z) (Eventually.of_forall fun _ => contDiffAt_snd)] with U m s
    have h1 := hg.pre (U' := U) (ContinuousLinearMap.fst ℝ ST (X 3)) (fun _ h => m h)
    have h2 := h1.prod (.const (s.cap zero_le_one).poly)
    exact h2

  have step := CubePoly.post_near (f₀ := f u) a l.ok
    (Eventually.of_forall fun _ => h.eq_g.mono fun e _ _ => by unfold f; rw [e])
    (by
      filter_upwards [(continuousAt_fst (p := z)).eventually h.base.1] with q t
      exact ((cAt_tensor_iff.mp t.smooth).comp q contDiffAt_fst).prodMk contDiffAt_snd)
    (ham_near (p := f u z) h.base.1.self_of_nhds.temporal h.base.2)
  exact step

/-- Like `Projects`, but tracking phase-space fields. Same transfer
of metric data (pulled back to phase space), plus `p`, Hamiltonian `H`
and variation of phase `y`. -/
structure Tracks (u : Dark) (l : Step K) (v : ℋ (Cube Dark))
    (s : Shell (J K P)) (w : M4 (J K P)) (y : J K P) : Prop where
  signal : ∀ z ∈ P, Signal u K l.δ v z
  g (a b : i4) : Tx l (fun i j z => phys (v i j).g z.1 a b) (s.g a b)
  inv (a b : i4) : Tx l (fun i j z => (phys (v i j).g z.1).inv a b) (s.u a b)
  field (a b : i4) : Rx l (fun i j z => phys (v i j).w z.1 a b) (w a b)
  p (a : i3) : Tx l (fun _ _ z => z.2 a) (s.p a)
  ham : Tx l (fun i j => hamilton (v i j).G) s.H
  transform : Rx l v.transform y

lemma tells_p (K : Scale) (P : Set Z) (a : i3) :
    Tells (fun z => z.2 a) (tell K P (fun z => z.2 a)) :=
  tells K (Eventually.of_forall fun _ => contDiffAt_pi.mp contDiffAt_snd a)

lemma above_singleton (z : Z) : Above {z} {z.1} := by rintro _ rfl; rfl

lemma hom_air (r : Above P S) : Hom d (dx d) (air (K := K) r) := air_d r

lemma Projects.tracks (h : Projects u l v m w) (r : Above P S)
    (hp : ∀ z ∈ P, Signal u K l.δ v z) :
    ∃ s : Shell (J K P), ∃ y, Tracks u l v s (mmap (jmap (air r)) w) y := by
  obtain ⟨_, ham⟩ := Tx.exists (along_iff.mpr fun z hz => Signal.poly_H (l := l) (hp z hz))
  obtain ⟨_, hy⟩ := Rx.exists (l := l) (along_iff.mpr fun z hz => (hp z hz).transform)
  exact ⟨⟨m.map (jmap (air r)), _, _⟩, _, hp, fun a b => (h.g a b).air r,
    fun a b => (h.inv a b).air r, fun a b => (h.field a b).air r,
    fun a => (tells_p K P a).tx l, ham, hy⟩

/-! ### Transferring the phase equation, shell laws and linearity -/

private lemma neg_lap {R} [CommRing R] (D : Diff iZ R) (x) : lap D (-x) = -lap D x := by
  simp [lap, Diff.neg]

private lemma d_unit {R} [CommRing R] (x : DualNumber R) :
    IsUnit x ↔ IsUnit x.fst :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

private lemma jb_unit {R} [CommRing R] {x : Jet R} :
    IsUnit x ↔ IsUnit (jb x) :=
  (d_unit (R := DualNumber R) x).trans (d_unit _)

namespace Tracks
variable {s : Shell (J K P)} {w' : M4 (J K P)} {y : J K P}
  (h : Tracks u l v s w' y)

include h

lemma metric (b : Projects u l v m w) (r : Above P S) :
    m.map (jmap (air r)) = s.toGPair :=
  GPair.ext (funext fun i => funext fun j => ((b.g i j).air r).unique (h.g i j))

private lemma reads (i j) : Wide P (fun z => (v i j).Reads z) :=
  (Wide.of_across (fun z hz => (h.signal z hz).readings)).mono fun _ e => e i j

lemma same : Wide P (fun z => u.Same v.center z) :=
  Wide.of_across fun z hz => (h.signal z hz).same

lemma res (r : Q ⊆ P) :
    Tracks u l v (s.map (jmap (res r))) (mmap (jmap (res r)) w') (jmap (res r) y) where
  signal z hz := h.signal z (r hz)
  g i j := (h.g i j).res r
  inv i j := (h.inv i j).res r
  field i j := (h.field i j).res r
  p i := (h.p i).res r
  ham := h.ham.res r
  transform := h.transform.res r

lemma pinned : s.Pinned := by
  intro a
  rw [(h.p a).unique ((tells_p K P a).tx l)]
  rfl

lemma q (a) : Tx l (fun i j z => z.q (v i j).G a) (s.q a) := by
  induction a using Fin.cases with
  | zero => exact h.ham.neg
  | succ a => exact h.p a

lemma ell (a) : Tx l (fun i j z => tangent (v i j).g z a) (s.ell a) :=
  Tx.sum (fun b => (h.inv a b).mul (h.q b))

lemma tells_q (a) : Tells (fun z => z.q u.G a) ((s.map jb).q a) := by
  rw [Shell.map_q]
  exact (h.q a).tells (h.same.mono fun _ e => by unfold Dark.G; rw [e.metric])

lemma tells_ell (a) : Tells (fun z => tangent u.g z a) ((s.map jb).ell a) := by
  rw [Shell.map_ell]
  exact (h.ell a).tells (h.same.mono fun _ e => by rw [e.metric])

lemma tells_H : Tells (hamilton u.G) (jb s.H) :=
  h.ham.tells (h.same.mono fun _ e => by unfold Dark.G; rw [e.metric])

lemma hears_y : Hears u.y (jb y) :=
  h.transform.hears (h.same.mono fun _ e => e.transform.symm)

lemma ray : Rx l (fun i j => D (v i j).g (v i j).y) (rayD dj s.H y) := by
  have y := h.transform
  have e := (y.d (hx 0)).add (Rx.sum fun j : i3 =>
    ((y.d (hx j.succ)).mul_left (h.ham.d (vp j))).sub
      ((y.d (vp j)).mul_left (h.ham.d (hx j.succ))))
  refine e.matching ?_
  exact fun i j => (h.reads i j).mono fun _ e _ =>
    (ray_apply e.temporal.self_of_nhds e.nonzero (v i j).y).symm

lemma scan : s.Scan dj w' y := by
  unfold Shell.Scan Diff.bil
  have two : Tx l (fun _ _ _ => 2) (2 : J K P) := by
    simpa [map_ofNat] using (Tx.rat (l := l) (S := P) 2)
  refine (h.ray.mul_left (two.mul (h.ell 0))).wEq
    (Rx.sum (fun a => Rx.sum (fun b => ((h.field a b).mul_right (h.ell a)).mul_right (h.ell b)))) ?_
  exact fun i j => (h.reads i j).mono fun _ e => e.scan

lemma trace_tx : Tx l (fun i j => traceP (timeQ (v i j).G)) (lap dj (-s.H)) :=
  Tx.sum fun a => (h.ham.neg.d (vp a)).d (vp a)

private lemma trace_inv : ∃ c : J K P, Tx l (fun i j z => (traceP (timeQ (v i j).G) z)⁻¹) c := by
  refine Tx.exists (along_iff.mpr fun z hz => ?_)
  have hg := h.signal z hz
  have hb : ∀ᶠ w in 𝓝 z, bent (timeQ u.G) w :=
    ((continuousAt_fst.eventually hg.base.1).and (continuousAt_snd.eventually_ne hg.base.2)).mono
      fun _ t => bent_of_temporal t.1 t.2
  exact CubePoly.post_near (f₀ := traceP (timeQ u.G))
    (along_iff.mp h.trace_tx.poly z hz) l.ok
    (Eventually.of_forall fun _ => hg.eq_g.mono fun e _ _ => by unfold Dark.G; rw [e])
    (hb.mono fun _ t => traceP_reg t.1) (g := (·⁻¹))
    ((eventually_ne_nhds hb.self_of_nhds.2).mono fun _ r => contDiffAt_id.inv r)

lemma laws : s.Laws dj where
  base a b i := by
    refine ((h.g a b).d (vp i)).eq Tx.zero fun r t => ((h.g a b).smooth r t).mono fun z hz => ?_
    rw [pd_inr i (hz.diff le_top)]
    simp
  dx_p i a := by
    refine ((h.p a).d (hx i)).eq Tx.zero fun r t => ((h.p a).smooth r t).mono fun z hz => ?_
    rw [pd_inl i (hz.diff le_top)]
    simp
  dp_p a b := by
    refine ((h.p b).d (vp a)).eq (.bit _) fun r t => ((h.p b).smooth r t).mono fun z hz => ?_
    rw [pd_inr a (hz.diff le_top), pd_apply a differentiableAt_id]
    simp [pd, axis_apply, eq_comm]
  null := by
    have e := Tx.sum (fun a => Tx.sum (fun b => ((h.inv a b).mul (h.q a)).mul (h.q b)))
    refine e.eq Tx.zero ?_
    exact fun i j => (h.reads i j).mono fun _ k =>
      q_phys_null k.temporal.self_of_nhds.temporal k.nonzero
  up := by
    have t := h.tells_ell 0
    rw [Shell.map_ell] at t
    obtain ⟨c, -, hc⟩ := t.inv fun z hz =>
      (tangent_pos (h.signal z hz).base.1.self_of_nhds.temporal (h.signal z hz).base.2).ne'
    rw [jb_unit]
    exact isUnit_iff_exists_inv.mpr ⟨c, hc⟩
  bend := by
    obtain ⟨c, hc⟩ := h.trace_inv
    have e : IsUnit (lap dj (-s.H)) := by
      refine isUnit_iff_exists_inv.mpr ⟨c, (h.trace_tx.mul hc).eq Tx.one ?_⟩
      exact fun i j => (h.reads i j).mono fun _ k => mul_inv_cancel₀ k.bend.self_of_nhds.2
    simpa [neg_lap] using e

/-- Construct linear coefficients from the phase, via the parse operator
of Beat.Bending. Thus they transfer without assuming bounds separately. -/
private lemma parsed (a) : ∃ c : J K P,
    Rx l (fun i j z => parse (timeQ (v i j).G) (v i j).y z a) c := by
  obtain ⟨_, t⟩ := h.trace_inv
  have r := h.transform
  have t0 := (Rx.sum (fun a => (r.d (vp a)).d (vp a))).mul_left t
  induction a using Fin.cases with
  | zero => exact ⟨_, t0⟩
  | succ a => exact ⟨_, (r.d (vp a)).sub (t0.mul_left (h.ham.neg.d (vp a)))⟩

lemma linear (hl : ∀ z ∈ P, AllLinear v z) :
    ∃ n, (∀ i, pr (n i) = 0) ∧ s.Linear dj n y := by
  choose n p using h.parsed
  have tests (i j) := ((h.reads i j).and (Wide.of_across hl)).mono fun z e =>
    Dark.parse_tests e.1.bend (e.2 i j).choose_spec.2
  refine ⟨n, fun i => (p i).null, fun a b => ?_, ?_⟩
  · refine (Rx.pd_v p (vp b) a).wEq Rx.zero fun i j => ?_
    exact (tests i j).mono fun _ k => wEq_each.mp (k.2 b) a
  · refine (Rx.sum (fun a => (p a).mul_left (h.q a))).wEq h.transform fun i j => ?_
    exact (tests i j).mono fun _ k => k.1
end Tracks

/-! ## Metric waveforms -/

/-- The displayed (unscaled) tone represents a physical slot. -/
def Sounds (p : ℋ Tone) (b : M4 (A K S)) : Prop :=
  ∀ i j, ∃ a, Shows (fun x => unpack (p x) i j) a ∧ tell K S size * a = b i j

lemma Projects.single_mode (h : Projects u l v m w) (c) :
    Sounds (single l.δ v.metric c) (mmap (js c) m.g) := by
  intro i j
  obtain ⟨a, r⟩ := h.cover.tx_g i j
  refine ⟨js c a, ?_, ?_⟩
  · cases c
    · have t := r.raw.left
      simp only [Cube.left, Cube.cdiff1, Cube.diff1, sub_self, smul_zero, add_zero] at t
      exact t
    · have t := r.raw.right
      simp only [Cube.right, Cube.cdiff1, Cube.diff1, sub_self, smul_zero, add_zero] at t
      exact t
  · have e := (((tells_size K S).tx l).mul r).unique (h.g i j)
    simpa [js_mul] using congrArg (js c) e

lemma Projects.mixed_mode (h : Projects u l v m w) :
    Sounds (mixed l.δ v.metric) (mmap jc m.g) := by
  intro i j
  obtain ⟨a, r⟩ := h.cover.tx_g i j
  refine ⟨jc a, ?_, ?_⟩
  · have t := r.raw.beat
    simp only [Cube.beat, Cube.cdiff1, Cube.diff1, sub_self, smul_zero, add_zero] at t
    exact t
  · have e := (((tells_size K S).tx l).mul r).unique (h.g i j)
    simpa [jc_mul] using congrArg jc e

namespace Sounds
variable {b : M4 (A K S)} {p : ℋ Tone} {φ : ScalF} {k : V4 (A K S)} {e g : A K S}
  {a : A K S} {i j : i4}

private lemma channel_zero (r : Shows (fun x => unpack (p x) i j) a)
    (hp : ∀ᶠ U in along S, Tiny K U p) : a = 0 := by
  rw [r.eq .zero]
  simp only [sub_zero]
  exact hp.mono fun _ t m => (t m).clm (.proj s(i, j))

lemma zero (h : Sounds p b) (hp : ∀ᶠ U in along S, Tiny K U p) : b = 0 := by
  funext i j
  obtain ⟨a, r, ha⟩ := h i j
  rw [← ha, channel_zero r hp, mul_zero]; rfl

private lemma shows_mute (r : Shows (fun x => unpack (p x) i j) a) (hp : Pitch φ k e g) :
    Shows (fun x => unpack (mute K.val φ p x) i j) (g*a) := by
  refine (hp.minus.mul r).congr (Eventually.of_forall fun _ => Ev.all ?_)
  intro _ x _
  simp only [mute, unpack, chirp, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
  ring_nf

lemma slow (h : Sounds p b) (hp : Pitch φ k e g)
    (hc : ∀ x ∈ S, Carries K p φ x ∨ (∀ᶠ U in patches x, Tiny K U p))
    (i j) : Slow (g * b i j) := by
  obtain ⟨_, r, ha⟩ := h i j
  rw [← ha, mul_left_comm]
  refine (tells_size K S).slow.mul ?_
  refine low_here.mpr fun x hx => ?_
  let hx' : {x} ⊆ S := Set.singleton_subset_iff.mpr hx
  rcases hc x hx with w | w
  · apply ((shows_mute r hp).res hx').low.mpr
    rw [along_singleton]
    exact w.mono fun _ t => t.clm (.proj s(i, j))
  · rw [here, map_mul, channel_zero (r.res hx') (by rwa [along_singleton]), mul_zero]
    exact .zero

lemma seeds {t : Target} {b : M4 (A K {x})} {k : V4 (A K {x})} {e g : A K {x}} (h : Sounds p b)
    (hp : Pitch (t.wave • φ) k e g) (hh : Hits K p t φ x) :
    ∃ a, t.Match (grad4 φ x) a ∧ ∀ i j,
      Seeds x (↑(size x) * unpack a i j) (g * b i j) := by
  obtain ⟨a, ha, ht⟩ := hh
  refine ⟨_, ha, fun i j => ?_⟩
  obtain ⟨c, r, hc⟩ := h i j
  rw [← hc, mul_left_comm]
  refine ((tells_size _ _).seeds x).mul ?_
  let p' y := unpack (a y) i j
  have reg : ∀ᶠ y in 𝓝 x, CAt ⊤ p' y := by
    obtain ⟨_, o, hx, h, -⟩ := get_patch ht
    exact eventually_of_mem (o.mem_nhds hx) fun y hy => (h y hy).clm (.proj s(i, j))
  have poly : ∀ᶠ U in along {x}, Poly K U p' := by
    rw [along_singleton]
    exact (Bound.near K reg).mono fun _ r => (r.cap zero_le_one).poly
  have t' := Shows.mk poly
  refine ⟨_, _, t', ((shows_mute r hp).sub t').low.mpr ?_, rfl⟩
  rw [along_singleton]
  exact ht.mono fun _ e => e.2.clm (.proj s(i, j))

end Sounds

lemma Tracks.beat {s : Shell (J K P)} {w : M4 (J K P)} {y}
    (h : Tracks u l v s w y) :
    WShows (mixedPhase l.δ v) (jc y) := by
  have t := h.transform.raw.beat
  simp only [Cube.beat, Cube.cdiff1, Cube.diff1, sub_self, smul_zero, add_zero] at t
  exact t

lemma Projects.quiet (h : Projects u l v m w) (hp : ∀ x ∈ S, Quiet K l.δ v.metric x) :
    (∀ c, mmap (js c) m.g = 0) ∧ mmap jc m.g = 0 :=
  ⟨fun c => (h.single_mode c).zero ((along_iff.mpr hp).mono fun _ p => p.1 c),
    h.mixed_mode.zero ((along_iff.mpr hp).mono fun _ p => p.2)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
