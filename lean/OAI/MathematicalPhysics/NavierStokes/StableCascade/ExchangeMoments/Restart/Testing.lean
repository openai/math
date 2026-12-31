module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Restart.Preparation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.Kernel
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chamber.Material.ClosingMaterialEstimates
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.Taylor
import Mathlib.Analysis.Normed.Group.Ultra


open OAI.Analysis.AsymptoticField Hyperfinite
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments.Restart

open Chamber Set Filter
open scoped ContDiff FastVector FastCol

section

open Material LocalizedVorticity.Shield Topology

abbrev Points := ℝ × R3

def aperture (B : ℝ) := 1 / B ^ 512
def rangeUnit (r C : ℝ) := r / C / 8

def beam (B L r C : ℝ) (w : Movie) (q : Points) :=
  far L r (w (aperture B * q.1)) (rangeUnit r C • q.2)

def beamPrice (m : ℕ) (B L r C : ℝ) :=
  readPrice m * (C / r) ^ 2 * B ^ 2 * L ^ 3

private theorem offset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → R3}
    {m : ℕ} {σ : ℝ} {x} {r A : ℝ} (h : JetBoundAt m σ r (fun y => f (x + y)) 0 A) :
    JetBoundAt m σ r f x A := by
  rw [← neg_add_cancel x] at h
  exact h.shift.congr (.of_forall fun y => congrArg f (add_neg_cancel_left x y).symm)

variable {k : ℕ} {B L r C ν : ℝ} {H w : Movie}

theorem ambient_space {σ : ℝ} (hb : 0 < B) {s a : ℝ}
    (h : ∀ x, JetBoundAt k σ 1 (fun p : Points =>
      H (s + a * p.1) (x + B⁻¹ • p.2)) 0 B) :
    JetBoundOn k σ B⁻¹ (H s) univ B := by
  simpa using spatial_slice (inv_pos.mpr hb) (fun t => H (s + a * t)) h

private theorem test {g} (h : Kernel ℝ C L r g)
    (hb : 0 < B) (he : B⁻¹ ≤ rangeUnit r C) (x y : R3) :
    JetBoundAt k 2 4 (fun z : Points × R3 =>
      g (y + rangeUnit r C • z.1.2 - (x + B⁻¹ • z.2))) 0 ((C / r) ^ 2) := by
  let M : Points × R3 →L[ℝ] R3 :=
    rangeUnit r C • ((ContinuousLinearMap.snd ℝ ℝ R3).comp
      (ContinuousLinearMap.fst ℝ Points R3)) - B⁻¹ • (ContinuousLinearMap.snd ℝ Points R3)
  have cost : ‖M‖ * 4 ≤ r / C := by
    have bp := (inv_pos.mpr hb).le
    have hp := bp.trans he
    suffices le : ‖M‖ ≤ rangeUnit r C + B⁻¹ by
      unfold rangeUnit at *
      linarith only [le, he]
    apply M.opNorm_le_bound (add_nonneg hp bp)
    intro z
    change ‖rangeUnit r C • z.1.2 - B⁻¹ • z.2‖ ≤ _
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg bp, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_max_right ..).trans (le_max_left ..)) hp)
      (mul_le_mul_of_nonneg_left (le_max_right ..) bp)
  refine (((h.jets k).everywhere ((y - x) + M 0)).shift.precomp M cost).congr ?_
  exact .of_forall fun z => congrArg g (add_sub_add_comm ..)

/-- Moment estimate in the chart. -/
private theorem hear {m : ℕ} {q : Points}
    (h : Reads k B L ν 1 (aperture B * q.1) (aperture B) w (B ^ 2))
    (hb : 0 < B) (hm : 2 * m ≤ k) (he : B⁻¹ ≤ rangeUnit r C)
    (time : aperture B * q.1 ∈ Ioo (-1) 1)
    (hw : CxPer ∞ L w slab) {g} (hk : Kernel ℝ C L r g) :
    JetBoundAt m 2 1 (beam B L r C w) q (beamPrice m B L r C) := by
  let x := rangeUnit r C • q.2
  let testfn := fun (p : Points) (y : R3) => g (x + rangeUnit r C • p.2 - y)
  have per (p) : IsPer L (testfn p) := by
    intro i y
    dsimp only [testfn]
    rw [← sub_sub, hk.periodic.sub_period]
  refine offset ((h.moment hm (.of_forall per) (fun y => test hk hb he y x)).congr ?_)
  have safe : ∀ᶠ p : Points in 𝓝 0, aperture B * (q + p).1 ∈ slab := by
    refine ((continuous_const.mul (continuous_const.add continuous_id').fst).continuousAt)
      (Icc_mem_nhds ?_ ?_) <;> simp only [Pi.mul_apply, Pi.add_apply, add_zero]
    · linarith only [time.1]
    · linarith only [time.2]
  filter_upwards [safe] with p hp
  rw [beam, far, Pi.sub_apply, hk.integral (hw.slice _ hp).continuous (hw.slice _ hp).per]
  simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add]
  rfl

/-- Globally smooth solenoidal ambient. -/
structure Clear (L : ℝ) (H : Movie) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry H)
  per (t) : IsPer L (H t)
  sol (t) : coordDivergence (H t) = 0

theorem Clear.cx (h : Clear L H) : CxPer ∞ L H univ :=
  ⟨cxOn_of_contDiff h.smooth, fun t _ => h.per t⟩

theorem Clear.ambient {p : Pick} (h : Clear L p.G) : Clear L p.ambient := by
  refine ⟨?_, ?_, ?_⟩
  · have t : ContDiff ℝ ∞ (fun x : Points => (p.time x.1, x.2)) := by
      unfold Pick.time
      fun_prop
    exact contDiff_const.smul (h.smooth.comp t)
  · intro t i y
    exact congrArg (p.d • ·) (h.per _ i y)
  · intro t
    funext x
    change coordDivergence (fun y => p.d • p.G (p.time t) y) x = 0
    rw [coordDivergence_op.const_smul, h.sol _, Pi.zero_apply, smul_zero]

private theorem solution (hL : 0 < L) (cl : Clear L H) (v : Valid L ν H w) :
    Solution L ν (Ioo (-2) 2) H (induced L H w) w :=
  ⟨hL, isOpen_Ioo, ordConnected_Ioo,
    ⟨fun _ _ _ => cl.smooth.contDiffAt, fun t _ => cl.per t⟩,
    v.cx.mono Ioo_subset_Icc_self, fun _ _ => rfl, fun t _ => cl.sol t,
    fun _ ht => v.sol _ (Ioo_subset_Icc_self ht),
    v.eqn.mono Ioo_subset_Icc_self⟩

/-- Testing the actual restart on the unit chart. -/
theorem beam_jet (hL : 1 ≤ L) (cl : Clear L H) (v : Valid L ν H w)
    (hv : ν ∈ Ioc 0 1) (log : Real.log (L / ν) ≤ B)
    (mat : MaterialBounds B) (hr : r ∈ Ioc 0 1) (he : B⁻¹ ≤ rangeUnit r C)
    (law : KernelLaw C) (ord : 2 ≤ k) (ok : (k : ℝ) ≤ B)
    (joint : ∀ s ∈ slab, Ambient k B s (aperture B) H B)
    {m : ℕ} (hm : 2 * m ≤ k) {q : Points} (time : aperture B * q.1 ∈ Ioo (-1) 1) :
    JetBoundAt m 2 1 (beam B L r C w) q (beamPrice m B L r C) := by
  have two : 2 ≤ B := le_trans (by exact_mod_cast ord) ok
  have one := one_le_two.trans two
  have hb := zero_lt_one.trans_le one
  have sub : Icc (aperture B * q.1 - 1) (aperture B * q.1) ⊆ Ioo (-2) 2 :=
    Icc_subset_Ioo (by linarith only [time.1]) (by linarith only [time.2])
  have fit := sub.trans Ioo_subset_Icc_self
  have here := fit (right_mem_Icc.mpr (sub_le_self _ zero_le_one))
  obtain ⟨_, ker⟩ := law ℝ hr.1 (hr.2.trans hL)
  refine hear (mat (H := H) (I := Ioo (-2) 2) (ν := ν) (v := induced L H w) ?_).1
    hb hm he time v.cx ker
  exact ⟨solution (zero_lt_one.trans_le hL) cl v, ord, ok, hL, hv.1, zero_lt_one,
    le_rfl, (mul_one _).trans_le hv.2, by rwa [mul_one],
    div_pos zero_lt_one (pow_pos hb _), le_rfl, sub,
    fun t ht x => (v.low t (fit ht) x).trans one,
    fun x => ((v.flow _ here).everywhere x).norm_le.trans two,
    fun t ht x => (gradient (v.flow t (fit ht)) x).trans two,
    fun t ht => ambient_space (H := H) hb (joint _ (fit ht)), joint _ here⟩

end

/-!

## Restart schedule; assembling local regularity

At an interior time s, the restart uses the window
$s+d[-2,2]$, with $d$ chosen so that $d$ times the smaller
aperture inside the restart slab gives precisely our target chart
width $β$.

We reduce the goal to **local** charts only: give regularity of
the plate on $|t-s|<|β|$ and jet price at s. Interiority gives
positive chart width. No locally finite cover is required:
joint NI and jet control on a family of translated unit balls
give NI of global derivatives on the interior.
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

namespace Goal
variable (z : Goal)

abbrev times := Ioo z.a.col z.b.col

def edge (s) := min (s - z.a.col) (z.b.col - s)

def β (s) := cpowN (Real.log z.R) * z.edge s

def boost := (Ample z.P) ^ 512

def d (s) := z.β s * z.boost

def α := 1 / z.boost

def patch (s : 𝓡) : Set (𝓡 × AsymptoticVector3) := {x | ‖x.1 - s‖ < ‖z.β s‖}

structure Chart (s : 𝓡) : Prop where
  reg : RegularOn z.plate (z.patch s)
  jet (x : AsymptoticVector3) : JetBound (taps2 z.a z.b z.R z.P⁻¹ s) z.plate (s, x) z.P

theorem ppos : 0 < z.P := zero_lt_one.trans z.n.pay

theorem margin' (n : ℕ) (hn : n ≤ 20000) :
    z.R * z.P ^ n < 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z.n.pay.le hn) z.n.rate.le).trans_lt z.n.small

theorem boost_pos : 0 < z.boost := pow_pos (cpowN_pos _) _

theorem boost_norm : ‖z.boost‖ = z.P ^ 1024 := by
  rw [boost, norm_pow, ample_norm z.n.pay, ← pow_mul]

theorem α_represents : Represents (fun i => aperture (z.budget i)) z.α :=
  Represents.one.div ((ample_represents z.P).pow _) z.boost_pos.ne'

theorem α_size : ‖z.α‖ < 1 := by
  rw [α, one_div, norm_inv, z.boost_norm]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ z.n.pay (by decide))

theorem tick (s) : z.d s * z.α = z.β s := by
  rw [α, one_div, d, mul_inv_cancel_right₀ z.boost_pos.ne']

theorem β_ni : NearlyInternalOn z.β univ :=
  ⟨fun i s => scalePower (Real.log z.R) i * min (s - z.w.a i) (z.w.b i - s),
   fun _ _ _ hx => (represents_cpowN _).mul ((hx.sub z.arep).min (z.brep.sub hx))⟩

variable {s : 𝓡}

theorem edge_pos (hs : s ∈ z.times) : 0 < z.edge s :=
  lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)

theorem small (hs : s ∈ z.times) (r : ℝ) :
    tiny z.a z.b r s = r * ‖z.edge s‖ := by
  rw [tiny, norm_sub_rev s z.b.col, edge]
  rcases le_total (s - z.a.col) (z.b.col - s) with h | h
  · rw [min_eq_left h, min_eq_left (norm_mono (sub_pos.mpr hs.1).le h)]
  · rw [min_eq_right h, min_eq_right (norm_mono (sub_pos.mpr hs.2).le h)]

theorem β_pos (hs : s ∈ z.times) : 0 < z.β s :=
  mul_pos (cpowN_pos _) (z.edge_pos hs)

theorem d_pos (hs : s ∈ z.times) : 0 < z.d s :=
  mul_pos (z.β_pos hs) z.boost_pos

theorem β_size (hs : s ∈ z.times) : ‖z.β s‖ = tiny z.a z.b z.R s := by
  rw [β, norm_mul, norm_cpowN_log z.n.rate, z.small hs]

theorem margin_β (hs : s ∈ z.times) (n : ℕ) (hn : n ≤ 20000) :
    ‖z.β s‖ * z.P ^ n < 1 := by
  rw [z.β_size hs]
  exact (mul_le_mul_of_nonneg_right (z.span.tiny_le z.n.rate.le (Ioo_subset_Icc_self hs))
    (pow_nonneg z.ppos.le _)).trans_lt (z.margin' n hn)

theorem β_floor (hs : s ∈ z.times) : ‖z.β s‖ ≤ z.P⁻¹ := by
  rw [← one_div, le_div_iff₀ z.ppos]
  simpa using (z.margin_β hs 1 (by decide)).le

theorem short (hs : s ∈ z.times) : ‖z.d s‖ * z.P ^ 5 < 1 := by
  rw [d, norm_mul, z.boost_norm, mul_assoc, ← pow_add]
  exact z.margin_β hs _ (by decide)

theorem shift (hs : s ∈ z.times) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    s + z.d s * t ∈ z.times ∧ tiny z.a z.b z.R (s + z.d s * t) = ‖z.β s‖ := by
  have h : ‖z.d s * t‖ < tiny z.a z.b 1 s := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt ?_
    rw [d, norm_mul, z.boost_norm, z.β_size hs, z.small hs, z.small hs, mul_right_comm]
    exact mul_lt_mul_of_pos_right (z.margin' _ (by decide))
      (norm_pos_iff.mpr (z.edge_pos hs).ne')
  obtain ⟨s', e⟩ := tap_shift le_rfl hs h
  rw [z.small s', z.small hs, one_mul, one_mul] at e
  exact ⟨s', by rw [z.β_size hs, z.small s', z.small hs, e]⟩

theorem inside_step (hs : s ∈ z.times) {t : 𝓡} (ht : ‖t‖ < 1) :
    s + z.β s * t ∈ z.times ∧ tiny z.a z.b z.R (s + z.β s * t) = ‖z.β s‖ := by
  rw [← z.tick, mul_assoc, z.tick]
  apply z.shift hs
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht.le).trans z.α_size.le

end Goal

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Local-to-global via jets on variable balls. -/
private theorem reg_ball {f : X → Y} {S : Set X} (hs : IsOpen S) {r : X → 𝓡}
    (hr : NearlyInternalOn r S) (hp : ∀ x ∈ S, r x ≠ 0)
    (hf : NearlyInternalOn f S) (ha : ∀ x ∈ S, RegularAt f x) {M : ℝ}
    (local_ball : ∀ x ∈ S,
      MapsTo (fun q => x + r x • q) (Metric.ball 0 1) S ∧
      RegularOn (fun q => f (x + r x • q)) (Metric.ball 0 1) ∧
      ∀ q ∈ Metric.ball 0 1, JetBound {v | ‖v‖ ≤ 1} (fun q => f (x + r x • q)) q M) :
    RegularOn f S := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  let g := fun q x => f (x + r x • q)
  let B : Set X := Metric.ball 0 1
  have joint : NearlyInternalOn (fun p => g p.1 p.2) (B ×ˢ S) := by
    have h : NearlyInternalOn (fun p : X × X => p) (B ×ˢ S) := by fun_prop
    exact hf.comp (h.snd.add ((hr.comp h.snd (fun _ h => h.2)).smul h.fst))
      (fun _ h => (local_ball _ h.2).1 h.1)
  have nh : {v : X | ‖v‖ ≤ 1} ∈ 𝓝 0 := by
    simpa [Metric.closedBall] using Metric.closedBall_mem_nhds (0 : X) zero_lt_one
  apply (regularOn_iff_cds hs.uniqueDiffOn).mpr
  intro vs
  constructor
  · -- Joint NI of the derivatives in q, by Taylor and the unit jet bounds.
    have j := joint.cds_cjet (g := g) (fun _ h => (local_ball _ h).2.1) Metric.isOpen_ball nh
      (JetThick.ball _ _) (fun _ h => (local_ball _ h).2.2) vs
    -- Read them at q = 0 to get cds of f, up to powers of r.
    have j0 := j.comp (f := fun x => (0, x)) (by fun_prop)
      (fun _ (h : _ ∈ S) => ⟨Metric.mem_ball_self zero_lt_one, h⟩)
    have nz (x) (hx : x ∈ S) := pow_ne_zero vs.length (hp x hx)
    refine (((hr.pow _).inv nz).smul j0).congr ?_
    intro x hx
    let L := r x • ContinuousLinearMap.id 𝓡 X
    have cdr := (ha x hx).cdr
    change cds S vs f x = (r x ^ vs.length)⁻¹ • cds univ vs (fun q => f (x + L q)) 0
    rw [CDR.cds_comp_affine _ _ (by rw [map_zero, add_zero]; exact cdr),
      map_zero, add_zero, cds_of_mem_nhds (hs.mem_nhds hx)]
    change _ = _ • cds _ (vs.map (fun y => r x • y)) f x
    rw [cdr.cds_smul_dirs, inv_smul_smul₀ (nz x hx)]
  · have d : DifferentiableOn 𝓡 (cds univ vs f) S :=
      fun _ hx => ((ha _ hx).cds vs).cdr.diff.mono (subset_univ _)
    exact d.congr (fun _ hx => cds_of_mem_nhds (hs.mem_nhds hx) vs)

end

/-- Charts for every interior time suffice for the desired warp. -/
theorem Goal.win [KernelTheory] (z : Goal) (h : ∀ s ∈ z.times, z.Chart s) :
    Receipt z.a z.b (z.w.echo z.r) z.P z.R := by
  have jet (x) (hx : x ∈ z.inside) : JetBound (taps2 z.a z.b z.R z.P⁻¹ x.1) z.plate x z.P :=
    (h _ hx.1).jet x.2
  have span := z.span.toSpan
  refine ⟨span, fun t x => z.plate (t.col, x), ?_, warpFee_mk span
    (by intros; rfl) z.ni ?_ (fun _ hs => (h _ hs).jet)⟩
  · intro t ht x X hx
    apply z.plate_represents _ (Hyper.projectsTo_mk.mp (span.mod ht).represents) hx
    exact (raw_Ico.mp ht).mono fun _ g => Ico_subset_Icc_self g
  -- Use isotropic balls (time chart unit in all directions) to invoke `reg_ball`.
  refine reg_ball (isOpen_Ioo.prod isOpen_univ)
    (z.β_ni.comp (f := Prod.fst) (by fun_prop) (mapsTo_univ ..))
    (fun _ hx => (z.β_pos hx.1).ne')
    (z.ni.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) (fun x hx => (jet x hx).reg)
    (M := z.P) ?_
  intro x hx
  have qfst (q : 𝓡 × AsymptoticVector3) (hq : q ∈ Metric.ball 0 1) : ‖q.1‖ < 1 :=
    (norm_fst_le q).trans_lt (by simpa using hq)
  have maps : MapsTo (fun q => x + z.β x.1 • q) (Metric.ball 0 1) z.inside :=
    fun _ hq => ⟨(z.inside_step hx.1 (qfst _ hq)).1, trivial⟩
  have pos := norm_pos_iff.mpr (z.β_pos hx.1).ne'
  refine ⟨maps, (h _ hx.1).reg.comp (by fun_prop) ?_, ?_⟩
  · intro q hq
    change ‖x.1 + z.β x.1 * q.1 - x.1‖ < _
    rw [add_sub_cancel_left, norm_mul]
    exact mul_lt_of_lt_one_right pos (qfst _ hq)
  · intro q hq
    apply (jet _ (maps hq)).comp (f := fun y => x + z.β x.1 • y)
    refine ((PositiveOrderJetBound.id (by simp) Subset.rfl).const_smul (z.β x.1) ?_).const_add x
    intro v hv
    have le : ‖z.β x.1 • v‖ ≤ ‖z.β x.1‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right pos.le hv
    refine ⟨((norm_fst_le _).trans le).trans_eq ?_,
      ((norm_snd_le _).trans le).trans (z.β_floor hx.1)⟩
    exact (z.inside_step hx.1 (qfst _ hq)).2.symm

end

/-!

## Chart descent from an active restart

With a suitable frozen ambient available, this step combines
validation with material moment bounds. It descends the reading
on one chart, then reprices there (the restart vorticity carried
a scalar $dσ$).
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

open Material LocalizedVorticity.Shield

/-- An active restart with ambient jet bounds in the required chart. -/
structure Focus (z : Goal) (p : RepresentativeSequence Pick)
    (s : 𝓡) : Prop extends Active z p (z.d s) where
  center : Represents (fun i => (p i).center) s
  clear : Ev i, Clear (z.w.L i) (p i).G
  joint (k : ℕ) : Ev i, ∀ t ∈ slab,
    Ambient k (z.budget i) t (aperture (z.budget i)) (p i).ambient (z.budget i)

abbrev Col3 := Col R3

/-- Change spatial coordinates for easy descent. -/
def visor : Col3 ≃ₗᵢ[𝓡] AsymptoticVector3 := toVc

abbrev Q := 𝓡 × Col3
def disc : Set Q := {q | ‖q.1‖ < 1}
def probes : Set Q := {v | ‖v‖ ≤ 1}

theorem probes_prod : probes = {v | ‖v‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ 1} := by
  ext; simp [probes, Prod.norm_def]

namespace Goal

variable (z : Goal)

/-- Spatial chart unit. -/
def γ (C : ℝ) : 𝓡 := z.radius / fixed C / fixed (8 : ℝ)

/-- Readout on the chart (without the scalar). -/
def chart (s : 𝓡) (C : ℝ) (q : Q) :=
  z.plate (s + z.β s * q.1, z.γ C • visor q.2)

theorem γ_represents {C : ℝ} (hc : 0 < C) :
    Represents (fun i => rangeUnit (z.r i) C) (z.γ C) :=
  have nz {x : ℝ} (hx : 0 < x) := (fixed_zero.symm.trans_lt (fixed_lt.mpr hx)).ne'
  (z.rrep.div (represents_fixed C) (nz hc)).div (represents_fixed _) (nz (by norm_num))

theorem γ_size {C} (hc : 0 < C) : z.P⁻¹ ≤ ‖z.γ C‖ := by
  rw [γ, norm_div, norm_div, norm_fixed hc.ne', norm_fixed (by norm_num), div_one, div_one]
  exact z.rsafe

private theorem range {C} (hc : 0 < C) :
    Ev i, (z.budget i)⁻¹ ≤ rangeUnit (z.r i) C := by
  have spent := ample_spend z.n.pay (z.n.floor.const_mul (8 * C))
  filter_upwards [z.n.hear, spent, z.budget_top.eventually (eventually_gt_atTop 0)] with i r h hp
  rw [rangeUnit, inv_le_comm₀ hp (div_pos (div_pos r.1 hc) (by norm_num))]
  rw [inv_div, div_div_eq_mul_div, div_eq_mul_inv]
  exact h

private theorem powFee {f M} (h : Fee f M) (n : ℕ) : Fee (fun i => (f i) ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using Fee.fixed 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

/-- Orders paid at uniform price (readPrice contributes no power). -/
private theorem price (C : ℝ) :
    ∃ a : ℝ, ∀ m b, a < b → Ev i,
      beamPrice m (z.budget i) (z.w.L i) (z.r i) C ≤ scalePower b i := by
  let M := (z.P ^ 2) * (z.P ^ 2) ^ 2 * ‖DCol.lift z.w.L‖ ^ 3
  refine ⟨M, ?_⟩
  intro m b hb
  have v := z.n.floor.const_mul C
  have l := Fee.ofRep (DCol.represents_lift z.log.per)
  have paid : Fee (fun i => beamPrice m (z.budget i) (z.w.L i) (z.r i) C) M := by
    simp only [beamPrice, div_eq_mul_inv]
    exact (((powFee v 2).const_mul _).mul (powFee z.budget_fee 2)).mul (powFee l 3)
  obtain ⟨_, r, h⟩ := paid
  have lt := h.trans_lt (hb.trans (by linarith [Real.add_one_le_exp b] : b < Real.exp b))
  exact (r.eventually_lt lt).mono fun _ g => (le_abs_self _).trans g.le

end Goal

theorem width_le_one {z : Goal} {s} (hs : s ∈ z.times) {d} (h : Represents d (z.d s)) :
    Ev i, d i ≤ 1 := by
  have lt : ‖z.d s‖ < Real.exp 0 := (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ z.n.pay.le)).trans_lt ((z.short hs).trans_eq (Real.exp_zero).symm)
  filter_upwards [h.eventually_lt lt] with i hi
  rw [scalePower_zero] at hi
  exact (le_abs_self _).trans hi.le

namespace Focus

open Run

variable {z : Goal} {s : 𝓡} {p : RepresentativeSequence Pick}

private def signal (z : Goal) (p : RepresentativeSequence Pick) (C : ℝ) (i : ℕ) :=
  beam (z.budget i) (z.w.L i) (z.r i) C (actual z p i)

private def target (z : Goal) (s : 𝓡) (C : ℝ) (q : Q) : Col3 :=
  visor.symm ((z.d s * z.σ) • z.chart s C q)

private theorem live {q : Q} {x} (z : Goal) (hq : q ∈ disc) (hx : Represents x q) :
    Ev i, aperture (z.budget i) * (x i).1 ∈ Ioo (-1) 1 := by
  have size : ‖z.α * q.1‖ < Real.exp 0 := by
    rw [Real.exp_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.α_size.le).trans_lt hq
  filter_upwards [(z.α_represents.mul hx.fst).eventually_lt size] with i hi
  rw [scalePower_zero] at hi
  exact abs_lt.mp hi

private theorem coeff (h : Focus z p s) (hs : s ∈ z.times) :
    Ev i, (p i).visc ∈ Ioc 0 1 ∧ Real.log (z.w.L i / (p i).visc) ≤ z.budget i := by
  have visc : Ev i, (p i).visc ∈ Ioc 0 1 := by
    filter_upwards [h.fits, h.ranges, width_le_one hs h.width] with i g r w
    exact ⟨mul_pos g.short g.pos, (mul_le_of_le_one_right g.short.le r.1).trans w⟩
  have poly : PolyGrowth (fun i => z.w.L i / (p i).visc) := by
    simp only [div_eq_mul_inv]
    exact z.log.per.mul (h.visc.inv (mul_pos h.pos z.fees.nu_pos).ne').poly
  have log := fee_log poly ((visc.and z.length).mono fun _ g =>
    (one_le_div g.1.1).mpr (g.1.2.trans g.2))
  exact visc.and (ample_spend z.n.pay (log.mono z.n.pay.le))

private theorem disc_open : IsOpen disc :=
  isOpen_lt continuous_fst.norm continuous_const

private theorem visible (h : Focus z p s) : z.d s * z.σ ≠ 0 := by
  have le : fixed ((1 : ℝ) / 2) ≤ z.σ :=
    (represents_fixed _).le h.speed (h.ranges.mono fun _ g => g.2.1)
  exact (mul_pos h.pos ((fixed_zero.symm.trans_lt (fixed_lt.mpr (by norm_num))).trans_le le)).ne'

private theorem disc_thick : JetThick disc probes := by
  have : IsUltrametricDist 𝓡 := ModelVectorSpace.ultraDist
  intro x hx v hv t ht
  have lt : ‖t • v.1‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_fst_le v).trans hv)).trans_lt ht
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx lt)

variable [KernelTheory] [Chamber.VarPairTheory] [Chamber.ViscousTheory]

/-- The exact restart beam represents the scaled echo on the chart. -/
private theorem paid (h : Focus z p s) {C} (hc : 0 < C) :
    RepOn (signal z p C) (target z s C) disc := by
  intro x q hq hx
  have t := h.center.add (h.width.mul (z.α_represents.mul hx.fst))
  rw [← mul_assoc, z.tick] at t
  have inside : Ioo (-1 : ℝ) 1 ⊆ slab :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  exact (h.read h.win ((live z hq hx).mono fun _ g => inside g) t
    (VRep.smul hx.snd.vc (z.γ_represents hc))).rep

/-- First jet estimate from raw moments. -/
private theorem chart_test (h : Focus z p s) (hs : s ∈ z.times) {C} (hc : 0 < C)
    (law : KernelLaw C) :
    RegularOn (target z s C) disc ∧
      ∃ A, ∀ q ∈ disc, JetBound probes (target z s C) q A := by
  obtain ⟨a, price⟩ := z.price C
  refine (jetNorm_descendOn Col3 (g := signal z p C) (a := a) (r := 0)
    (σ := 2) disc_open ?_).elim ?_
  · intro q hq x hx m b hb
    rw [scalePower_zero]
    let k := 2 * m + 2
    have ok := z.budget_top.eventually (eventually_ge_atTop (k : ℝ))
    have mat := z.budget_top.eventually eventually_material
    filter_upwards [z.length, h.clear, h.win.valid, h.coeff hs, mat, z.n.hear, z.range hc,
      ok, h.joint k, live z hq hx, price m b hb] with
      i per clear valid coeff mat rad wide ok joint time price
    exact (beam_jet per clear.ambient valid coeff.1 coeff.2 mat rad wide law
      (by dsimp [k]; omega) ok joint (by omega) time).weaken price
  · rintro f ⟨g, j⟩
    have e : EqOn (target z s C) f disc := fun q hq =>
      have hx := represents_reprSeq q
      (h.paid hc hq hx).eq (g.repOn hq hx)
    rw [Real.exp_zero] at j
    exact ⟨g.regOn.congr e, _, fun q hq =>
      (j q hq).congr (e.eventuallyEq_of_mem (disc_open.mem_nhds hq))⟩

/-- Undo scalar and reprice. -/
private theorem chart_pay (h : Focus z p s) (hs : s ∈ z.times) {C} (hc : 0 < C)
    (law : KernelLaw C) :
    RegularOn (z.chart s C) disc ∧ ∀ q ∈ disc, JetBound probes (z.chart s C) q z.P := by
  obtain ⟨r, A, j⟩ := h.chart_test hs hc law
  let L : Col3 →L[𝓡] AsymptoticVector3 :=
    (z.d s * z.σ)⁻¹ • visor.toContinuousLinearEquiv.toContinuousLinearMap
  have e : (fun q => L (target z s C q)) = z.chart s C := by
    funext q
    change (z.d s * z.σ)⁻¹ • visor (visor.symm ((z.d s * z.σ) • z.chart s C q)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, inv_smul_smul₀ h.visible]
  have g := r.clm L
  rw [e] at g
  refine ⟨g, g.interp disc_open Subset.rfl disc_thick.step (fun q hq => e ▸ (j q hq).clm L) ?_⟩
  exact fun _ hq => z.sup (z.inside_step hs hq).1 _

/-- Recover desired jet and regularity, composing with inverse chart map. -/
theorem chart (h : Focus z p s) (hs : s ∈ z.times) : z.Chart s := by
  obtain ⟨C, C1, law⟩ := kernel_exists
  have hc := zero_lt_one.trans_le C1
  obtain ⟨r, j⟩ := h.chart_pay hs hc law
  have β := (z.β_pos hs).ne'
  have γ := norm_pos_iff.mp ((inv_pos.mpr z.ppos).trans_le (z.γ_size hc))
  let φ := fun x : 𝓡 × AsymptoticVector3 =>
    ((z.β s)⁻¹ * (x.1 - s), visor.symm ((z.γ C)⁻¹ • x.2))
  have maps : MapsTo φ (z.patch s) disc := by
    intro x hx
    change ‖(z.β s)⁻¹ * (x.1 - s)‖ < 1
    rw [norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.mpr β)]
    exact hx
  have e : z.chart s C ∘ φ = z.plate := by
    funext x
    simp [Goal.chart, φ, β, smul_inv_smul₀ γ]
  let V := visor.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, fun x => ?_⟩
  · rw [← e]
    apply r.comp _ maps
    have id : RegularOn (fun x => x) (z.patch s) := .id
    exact ((RegularOn.const _).mul (id.fst.sub (.const _))).prod
      (((RegularOn.const _).smul id.snd).clm V)
  · have center : (s, x) ∈ z.patch s := by
      change ‖s - s‖ < _
      rw [sub_self, norm_zero]; exact norm_pos_iff.mpr β
    rw [← e]
    apply (j _ (maps center)).comp
    let taps := taps2 (X := AsymptoticVector3) z.a z.b z.R z.P⁻¹ s
    have id : PositiveOrderJetBound taps (fun x => x) (s, x) taps :=
      .id ⟨norm_zero.trans_le (tiny_nonneg z.n.rate.le),
        norm_zero.trans_le (inv_pos.mpr z.ppos).le⟩ Subset.rfl
    rw [probes_prod]
    refine ((id.fst.sub_const _).const_smul (z.β s)⁻¹ ?_).prod
      ((id.snd.const_smul (z.γ C)⁻¹ (R := {v | ‖v‖ ≤ 1}) ?_).clm V ?_)
    · intro v hv
      change ‖(z.β s)⁻¹ * v‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr β), z.β_size hs]
      exact hv
    · intro v hv
      rw [mem_ofPred, norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr γ)]
      exact le_trans hv (z.γ_size hc)
    · exact fun v hv => (visor.symm.norm_map v).trans_le hv

end Focus

end

end StableCascade.ExchangeMoments.Restart

end

end OAI.MathematicalPhysics.NavierStokes
