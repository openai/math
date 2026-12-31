module

public import OAI.NumberTheory.Langlands.BlochKato.Calibrate
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.DetectAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Locate
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Bases
import OAI.NumberTheory.Langlands.BlochKato.CornerPush
import OAI.Analysis.Langlands.Age.Tile

/-! # Gauge calibration -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands Probability.Langlands

open Section Fam _root_.MeasureTheory TimeGroup Meter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [F.Sound] [BasicAPI] [OrdinaryAPI]

private def gauge (r : Place F) (d : B.D) : Gauge F :=
  ⟨r.val,d,r.ht⟩

private lemma fits {Ω : Type} [MeasurableSpace Ω]
    {sym : F.Aut → Prop} {μ : Measure Ω} {i} {r} {g : Ω → Place F}
    (h : Priced sym i μ r g)
    {d : Ω → B.D} (hd : ∀ z, 0 ≤ d z) (he : ∀ z, (g z).val (d z) = 1)
    (u : ℕ → B.D) {k : Ω → ℕ} (mk : Measurable k) (ae : ∀ᵐ z ∂μ, d z = u (k z)) :
    Gauge.Fits sym i μ (fun e z => r z e) (fun z => gauge (g z) (d z)) :=
  ⟨fun z => (g z).reads (hd z) (he z), h.val, h.invariant, h.dominates,
    ⟨u,k,mk,ae⟩, h.integrable, h.cost⟩

variable [AxisAPI]

private def pull {p} (c : Corner F p) (r : Place c.world) : Place F where
  val := r.val.comp (B.push p)
  ht M := r.ht (c.inc.push M)
  origin := by rw [c.inc.push_free, r.origin]
  mono := r.mono.comp c.inc.push_mono
  mod_add M N := by rw [c.inc.push_sup, c.inc.push_inf, r.mod_add]
  response M {d} hd {x} hx := by
    have he := (B.push p).nonneg hd
    obtain ⟨y,hy,k,l⟩ := c.inc.probe_push hx M hd he (c.twist_push ..) (B.deg_push ..)
    rw [l, r.response _ he hy, k, LHom.comp_apply]

private lemma pull_ok {p} (c : Corner F p) (sym : F.Aut → Prop)
    (lift : ∀ σ, sym σ → ∃ τ, c.Over σ τ)
    {i} {g : Phase G p → Place c.world}
    (h : Priced (fun _ => True) i (phaseMeasure G p) (axisRead (B.corner p) i p) g) :
    Priced sym i (phaseMeasure G p) (axisRead B i p) (fun z => pull c (g z)) where
  val d := by simpa [pull, read_axis] using h.val (B.push p d)
  invariant z {σ} hσ M := by
    obtain ⟨τ,e⟩ := lift σ hσ
    simp [pull, c.inc.push_aut σ τ e, h.invariant z trivial]
  dominates z _ _ le e :=
    h.dominates z (c.inc.push_mono le) (by simpa [c.inc.charges_push])
  integrable M := h.integrable _
  cost le := by simpa only [pull, c.inc.charges_push] using h.cost (c.inc.push_mono le)

omit [AxisAPI] in
private lemma constant {i p} {sym} {g : Phase G p → Place F}
    (h : Priced sym i (phaseMeasure G p) (axisRead B i p) g)
    (he : ∀ z, (g z).val (axial B i p).bar = 1) :
    Gauge.AxisFits sym i p (fun z => gauge (g z) (axial B i p).bar) :=
  fits h (fun _ => (axial B i p).nonneg) he (fun _ => (axial B i p).bar)
    (k := fun _ => 0) measurable_const (.of_forall fun _ => rfl)

variable [SecondCountableTopology G] [Machine.API] [PointLift.API.{0}]

private lemma axis {p} (c : Corner F p) (sym : F.Aut → Prop)
    (lift : ∀ σ, sym σ → ∃ τ, c.Over σ τ) (i) :
    ∃ a, Gauge.AxisFits sym i p a ∧ ∃ b : Phase G p → Gauge c.world,
      Gauge.AxisFits (fun _ => True) i p b ∧ ∀ z M, (a z).ht M = (b z).ht (c.inc.push M) := by
  have : NeZero (phaseMeasure G p) := by
    refine ⟨fun h => ?_⟩
    have eq := phaseMeasure_real_univ G p
    rw [h] at eq
    exact (logPrime_pos p).ne (by simpa using eq)
  obtain ⟨g,h,e⟩ := (axial (B.corner p) i p).locate (F := c.world)
  simp_rw [axial_τ] at e
  refine ⟨_,constant (pull_ok c sym lift h) ?_, _, constant h e, fun _ _ => rfl⟩
  intro z
  change (g z).val (B.push p (B.lane i p (Mask.const 1))) = _
  rw [B.push_lane_const]
  exact e z

private lemma relative_gauge (sym : F.Aut → Prop) : ∃ a, Gauge.RelFits sym a := by
  classical
  obtain ⟨g,h,e⟩ := (relative B).locate (F := F)
  let b := (relative B).bar
  let s (n : ℕ) := {z : TimeGroup G | z.1.toAdd ∈ Set.Ioc (-(n:ℝ)) n}
  have tile n : Age.Tile (s n) := Age.Tile.pitch_Ioc ..
  have hit z : ∃ n, z ∈ s n := by
    obtain ⟨n,hn⟩ := exists_nat_gt |z.1.toAdd|
    exact ⟨n,(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  let k z := Nat.find (hit z)
  let u n := B.rel (tile n).flag
  have exact_unit : ∀ᵐ z ∂kappa G, (g z).val (u (k z)) = 1 := by
    filter_upwards [ae_all_iff.mpr (fun n => h.val (u n))] with z hz
    rw [hz]
    change B.age (B.rel _) z = 1
    rw [B.age_rel]
    exact (tile _).flag_mem (Nat.find_spec (hit z))
  let d z := if (g z).val (u (k z)) = 1 then u (k z) else ((relative B).τ z)⁻¹ • b
  have hh : Priced sym false (kappa G) (relative B).read g :=
    { h with invariant := fun z _ _ => h.invariant z trivial }
  refine ⟨_,fits hh (d := d) ?_ ?_ u
    (measurable_find hit (fun n => (tile n).measurableSet)) ?_⟩
  · intro z
    unfold d
    split
    · exact B.rel.nonneg (tile _).flag_nonneg
    · exact smul_nonneg (inv_nonneg.mpr ((relative B).pos _).le) (relative B).nonneg
  · intro z
    unfold d
    split
    · assumption
    · rw [map_smul, smul_eq_mul, e, inv_mul_cancel₀ ((relative B).pos _).ne']
  · exact exact_unit.mono fun _ hz => ite_eq_left hz

public lemma calibration (c : Corners F) :
    ∃ r a, Gauge.Calibrated c c.Lifts r a := by
  classical
  obtain ⟨r,hr⟩ := relative_gauge c.Lifts
  choose b hb hcorner using
    fun p => axis (c.atPrime p) c.Lifts (fun σ h => h p)
  let a (i) (p) : Phase G p → Gauge F :=
    if hp : p ∈ B.good then b ⟨p,hp⟩ i else fun _ => r 1
  refine ⟨r,a,hr,fun i p hp => ?_, fun i p => ?_⟩
  · simpa [a,hp] using hb ⟨p,hp⟩ i
  · simpa only [a, dite_eq_left p.prop] using hcorner p i

end OAI.NumberTheory.Langlands.BlochKato.Transverse
