module

public import OAI.NumberTheory.BSD.C11.Tape
public import OAI.NumberTheory.BSD.C11.G.Bridge.Batch
public import OAI.NumberTheory.BSD.C11.G.Bridge.Eval
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
import OAI.NumberTheory.BSD.C11.Tag.Basic
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Cat.Conj
import OAI.NumberTheory.BSD.C11.F.Resolve
import OAI.NumberTheory.BSD.C11.F.Resolve.Chart
import OAI.NumberTheory.BSD.C11.F.Resolve.Pi
import OAI.NumberTheory.BSD.C11.D.Joint.ChartRepeat

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory Set
open scoped ENNReal

variable {C : Stage} [C.Full] {X : C.Obj} {α : Type} [MeasurableSpace α]
  {x : Label X.Cut α} {ι : Type} [Fintype ι] {s : ι → Set α}

private lemma mass_eq_sum {μ : Measure α} (hx : x.mass = μ)
    (hs : ∀ i, MeasurableSet (s i)) (h : Diag fun i => x.proj (s i)) :
    μ = Measure.sum fun i => μ.restrict (s i) := by
  subst μ
  have hd : Pairwise (fun i j => AEDisjoint x.mass (s i) (s j)) := by
    intro i j hij
    rw [AEDisjoint, ← x.ev_eq_bot, ← x.range_proj, x.proj_inter (hs j), h.orth hij]
    exact Hom.zero_map _
  have he : x.proj (⋃ i, s i) = 1 := by
    apply h.ext_right
    intro i
    simp only [← x.proj_inter (hs i),
      inter_eq_self_of_subset_right (subset_iUnion s i), one_mul]
  rw [← Measure.restrict_iUnion_ae hd (fun i => (hs i).nullMeasurableSet)]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [← x.ev_eq_top (MeasurableSet.iUnion hs), ← x.range_proj, he]
  exact Hom.id_map _

lemma withDensity_eq_sum {μ : Measure α} (hx : x.mass = μ)
    (hs : ∀ i, MeasurableSet (s i)) (h : Diag fun i => x.proj (s i))
    (r : ι → ℝ≥0∞) (w : α → ℝ≥0∞) (hw : ∀ i a, a ∈ s i → w a = r i) :
    μ.withDensity w = ∑ i, (r i • μ).restrict (s i) := by
  conv_lhs => rw [mass_eq_sum hx hs h, withDensity_sum, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_smul, ← withDensity_const]
  exact withDensity_congr_ae ((ae_restrict_mem (hs i)).mono fun a ha => hw i a ha)

end OAI.NumberTheory.BSD.C11.G.Bridge

namespace OAI.NumberTheory.BSD.C11.G.Splice.Parts
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory Set
open scoped ENNReal

variable {C : ShaFiniteness.Stage} [C.Full] {P : Palette C} {R : P.Domain}
  {ι : Type} [Fintype ι] (A : Parts R ι)
  {α : Type} [MeasurableSpace α] (y : (i : ι) → Label (A.X i).Cut α)
  {s : ι → Set α} (hp : ∀ i, (A.p i).range = (y i).ev (s i))

private def bitLabel (i : ι) : Label (A.bit i).Cut α := (y i).sub _

/-- Label on the pieced object. -/
def label : Label A.obj.Cut α := Label.pi (A.bitLabel y)

include hp

omit [Fintype ι] in
private lemma bitPres (i) : (y i).Preserves (A.p i).range := by
  rw [hp]
  apply Label.preserves_ev

omit [Fintype ι] in
private lemma bitMass (i) : (A.bitLabel y i).mass = (y i).mass.restrict (s i) := by
  rw [bitLabel, (A.bitPres y hp i).mass_sub, hp, Label.massOn_ev]

lemma mass_label {X : C.Obj} {x : Label X.Cut α} {μ : Measure α} (hx : x.mass = μ)
    (hs : ∀ i, MeasurableSet (s i)) (h : Diag fun i => x.proj (s i))
    (r : ι → ℝ≥0∞) (hy : ∀ i, (y i).mass = r i • μ)
    (w : α → ℝ≥0∞) (hw : ∀ i a, a ∈ s i → w a = r i) :
    (A.label y).mass = μ.withDensity w := by
  rw [label, Label.mass_pi, Bridge.withDensity_eq_sum hx hs h r w hw]
  simp_rw [A.bitMass y hp, hy]

lemma resolved [Nonempty P.Expr] (hs : ∀ i, MeasurableSet (s i))
    (D : Chart P) (h : R ≤ D.domain)
    (f : ι → α → ℝ) (hy : ∀ i, (D.window h (A.x i)).Resolved (y i) (f i))
    (g : α → ℝ) (hfg : ∀ i a, a ∈ s i → f i a = g a) :
    (D.window h A.win).Resolved (A.label y) g := by
  refine Degree.Resolved.pi (A.isPi D h).piSplit fun i => ?_
  have hr : (D.window h (A.bitWin i)).Resolved (A.bitLabel y i) (f i) :=
    (D.satMono_sub h (A.x i) _ (A.reg i)).resolved (A.bitPres y hp i).incl (s := s i)
      (by simpa using hp i) (hy i)
  refine hr.congr ?_
  rw [A.bitMass y hp i]
  exact (ae_restrict_mem (hs i)).mono fun a ha => hfg i a ha

end OAI.NumberTheory.BSD.C11.G.Splice.Parts

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness ShaFiniteness.Stage Palette Cross AuxGeom AG MeasureTheory
open scoped ENNReal

variable {ι ℓ α Ω : Type} [Fintype ι] [MeasurableSpace α] [MeasurableSpace Ω]
  {C : Stage} [C.Full] {W : C.Obj} {G : Gauge W ι}

/-- Centered gauge image representation with a label ("tape") refining
the uncentering tags. `D` is centered, `E` uncentered. -/
structure Track (D E : QColumn ι W) (x : Label W.Cut α) (t : α → QHerm ι)
    {G : Gauge W ι} (A : G.F.Rep D.domain) (y : Label G.F.base.Cut Ω) (p : Ω → α) : Prop where
  framed : G.QFramed A D.port D.win
  unc : D.Uncenters E x t
  homRank : G.F.HomRank
  act : G.F.Act y
  meas : Measurable p
  tags : y.map p = x.sheetWindow A.base

namespace Track

variable {D E : QColumn ι W} {x : Label W.Cut α} {t : α → QHerm ι} {A : G.F.Rep D.domain}
  {y : Label G.F.base.Cut Ω} {p : Ω → α} (k : Track D E x t A y p)
include k

lemma map_mass : y.mass.map p = x.mass := by
  rw [← Label.mass_map _ k.meas, k.tags, k.unc.mass_base k.framed]

lemma label_tags [Nonempty Ω] [Nonempty α] (U) :
    (G.F.label y U).map p = x.sheetWindow (A.obj U) := by
  rw [← k.act.label_map k.homRank k.meas, k.tags, k.unc.label k.framed.valid k.homRank]

variable {s : ℓ → Set α} (hs : Diag fun l => x.proj (s l))
  (V : ℓ → VB (pow ι).sp)
include hs

lemma diag_base [Finite ℓ] (hm : ∀ l, MeasurableSet (s l)) :
    Diag fun l => y.proj (p ⁻¹' s l) := by
  have hi := k.unc.base_intertwines k.framed
  rw [← k.tags] at hi
  have eq l : y.proj (p ⁻¹' s l) = G.gaugeBase.conj.symm (x.proj (s l)) := by
    apply G.gaugeBase.conj.injective
    rw [RingEquiv.apply_symm_apply, Obj.Iso.conj_eq_iff, Label.proj, ← y.cell_map k.meas (hm l)]
    exact hi.square _
  simp_rw [eq]
  exact hs.map G.gaugeBase.conj.symm.toRingHom

/-- The middle, spliced from evaluations, one per color. -/
abbrev parts : Splice.Parts D.domain ℓ :=
  (k.unc.colors hs).parts (fun l => A.on (V l))

private lemma ranges [Nonempty Ω] [Nonempty α] (hm : ∀ l, MeasurableSet (s l)) (l) :
    ((k.parts hs V).p l).range = (G.F.label y (.ofVB (V l))).ev (p ⁻¹' s l) := by
  rw [← Label.ev_map _ k.meas (hm l), k.label_tags]
  exact (x.sheetWindow (A.on (V l))).range_proj _

variable [Nonempty Ω] [Fintype ℓ]

/-- Tape on the middle object. -/
def label : Label (k.parts hs V).obj.Cut Ω :=
  (k.parts hs V).label (fun l => G.F.label y (.ofVB (V l)))

variable (hm : ∀ l, MeasurableSet (s l))
include hm

lemma mass_label (w : Ω → ℝ≥0∞)
    (hw : ∀ l a, p a ∈ s l → w a = (V l).rank) :
    (k.label hs V).mass = y.mass.withDensity w := by
  have : Nonempty α := Nonempty.map p inferInstance
  exact (k.parts hs V).mass_label _ (k.ranges hs V hm) rfl
    (fun l => k.meas (hm l)) (k.diag_base hs hm) (fun l => (V l).rank)
    (fun l => k.act.label_mass k.homRank _) w hw

lemma resolved_raw (z)
    (f : ℓ → Ω → ℝ)
    (hr : ∀ l, ((E.chart.window k.unc.domain.ge (A.on (V l))).probe z).Resolved
      (G.F.label y (.ofVB (V l))) (f l))
    (g : Ω → ℝ) (hfg : ∀ l a, p a ∈ s l → f l a = g a) :
    ((E.chart.window k.unc.domain.ge (k.parts hs V).win).probe z).Resolved (k.label hs V) g := by
  have : Nonempty α := Nonempty.map p inferInstance
  rw [QChart.probe_window]
  refine (k.parts hs V).resolved _ (k.ranges hs V hm) (fun l => k.meas (hm l))
    _ _ f (fun l => ?_) g hfg
  have h := hr l
  rw [QChart.probe_window] at h
  exact h

lemma resolved (z)
    (f : ℓ → Ω → ℝ)
    (hr : ∀ l, ((D.wd (A.on (V l))).probe z).Resolved
      (G.F.label y (.ofVB (V l))) (f l))
    (g : Ω → ℝ) (hfg : ∀ l a, p a ∈ s l → f l a + (t (p a)).eval z = g a) :
    ((E.chart.window k.unc.domain.ge (k.parts hs V).win).probe z).Resolved (k.label hs V) g := by
  have : Nonempty α := Nonempty.map p inferInstance
  exact k.resolved_raw hs V hm z (fun l a => f l a + (t (p a)).eval z)
    (fun l => (hr l).uncenter p k.meas (k.label_tags _) ((k.unc.wd _).probe z)) g hfg

end Track
end OAI.NumberTheory.BSD.C11.G.Bridge

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness ShaFiniteness.Stage Palette Cross AuxGeom AG MeasureTheory Filter
open scoped Matrix ENNReal

variable {J ℓ : Type} [Fintype J] [DecidableEq J]
  {C : Stage} [C.Full] {W : C.Obj} {C₀ : ℕ → Stage} [∀ n, (C₀ n).Full] {W₀ : ∀ n, (C₀ n).Obj}

-- Cache relatively costly instance synthesis on Tape in this section.
@[reducible, expose] def tapeMeasurable (J : Type) [Fintype J] : MeasurableSpace (Tape J) := inferInstance
attribute [local instance] tapeMeasurable

@[expose] def layer (T : ℓ → MatZ) (l : J → ℓ) : Set (J → Tag) :=
  {t | ∀ i, (t i).T = (T (l i)).cast ℝ}

@[expose] def blockShift (t : J → Tag) : QHerm (J × Fin 2) :=
  QHerm.blocks (.refl _) fun i => QHerm.ofReal (t i).g

@[expose] def HighZero (O : Offset (J × Fin 2) ℓ)
    (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) (J × Fin 2))
    (E : QColumn (J × Fin 2) W) : Prop :=
  ∀ w, (∀ i, Prim (atRow w i)) →
    ∀ᶠ d in atTop, O.Positive w d → ∀ t H, Deg H d →
      ∀ S, O.Large w d S →
        ∀ z : QCol (J × Fin 2), (∀ i, zᴴ * QCol.ofInt (oneRow i (atRow w i)) = 0) →
          ((E.copies S).probe z).d (g.code G₀ t w H S) = 0

/-- Track the tag, gauge and tape through grading and centering,
with already-resolved scores for the surface bundles. -/
structure Plate (E : QColumn (J × Fin 2) W)
    (D₀ : ∀ n, QColumn (J × Fin 2) (W₀ n)) (g : GrLim W₀ W)
    (x : Label W.Cut (J → Tag)) (T : ℓ → MatZ) where
  D : QColumn (J × Fin 2) W
  gauge : Gauge W (J × Fin 2)
  A : gauge.F.Rep D.domain
  gauge₀ (n) : Gauge (W₀ n) (J × Fin 2)
  y : Label gauge.F.base.Cut (Tape J)
  k : C.Scalars Kalg
  k₀ (n) : (C₀ n).Scalars Kalg
  u : Ultrafilter ℕ
  word : gauge.Word k k₀ u g gauge₀ (offset J T) (fun l => x.proj (layer T l))
  track : Track D E x blockShift A y Prod.snd
  highZero : HighZero (offset J T) g gauge₀ E
  badge (n) : (gauge₀ n).Badged (D₀ n).Integral
  zero (n) : (D₀ n).base.d ⊤ = 0
  integrable (ε) : Integrable (Tape.signed ε) y.mass
  nonneg (ε) : ∀ᵐ a ∂y.mass, 0 ≤ Tape.signed ε a
  surface (ε) (V : VB surf.sp) (Q : Plane) (h : Semi V Q.mat) (z) :
    ((D.wd (A.on (rowPull ε V))).probe (broadcast J z)).Resolved
      (gauge.F.label y (.ofVB (rowPull ε V))) (fun a => Tape.signed ε a * Q.quad z)

namespace Plate

variable {E : QColumn (J × Fin 2) W} {D₀ : ∀ n, QColumn (J × Fin 2) (W₀ n)}
  {g : GrLim W₀ W} {x : Label W.Cut (J → Tag)} {T : ℓ → MatZ}
  (P : Plate E D₀ g x T) {ε : J → ℤ} {flip : Bool}

lemma map_mass : P.y.mass.map Prod.snd = x.mass :=
  P.track.map_mass

/-- Crossing batch with path-code match and transverse degree zero. -/
structure Fits (B : Batch flip ε ℓ) (low : ℤ) (N : ℕ) : Prop extends B.Valid T low N where
  agree (pos pm i) : P.gauge.Agree g P.gauge₀ (offset J T) (fun l => x.proj (layer T l))
    ((B.R.path pos pm).t i) (dir flip ε pos pm) (B.H pos pm i) ((B.R.path pos pm).samples i)
  vanishing (pos pm) :
    ((E.copies _).probe (broadcast J (Plane.transverse flip pos pm))).d
      (g.cut (fun n => (B.R.path pos pm).edge (P.gauge₀ n) (B.H pos pm))) = 0

lemma eventually_fits [API] [Curve.CubeAPI] [Finite ℓ]
    (he : ∀ i, ε i = 1 ∨ ε i = -1) (flip : Bool) :
    ∀ᶠ N in atTop, ∃ (B : Batch flip ε ℓ) (low : ℤ), P.Fits B low N := by
  have prim pos pm i : Prim (atRow (dir flip ε pos pm) i) := prim_twoCol he flip pos pm i
  have good pos pm := (P.highZero _ (prim pos pm)).and
    (P.word.matches_dir _ (fun i => .inl (prim pos pm i)))
  obtain ⟨low,hl⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℤ)).and
      (eventually_all.mpr fun pos => eventually_all.mpr (good pos)))
  filter_upwards [exists_batch_eventually he T (hl low le_rfl).1 flip]
    with N ⟨B,hB⟩
  have h pos pm := (hl _ (hB.ge pos pm)).2 pos pm
  refine ⟨B,low,hB,fun pos pm i => ?_, fun pos pm => ?_⟩
  · exact (h pos pm).2 _ _ ((hB.good pos pm).deg i) _ (hB.large pos pm i)
  · let z := broadcast J (Plane.transverse flip pos pm)
    rw [← E.copies_probe]
    refine Paths.d_grade _ (E.probe z) P.word.grGood fun i => ?_
    rw [E.copies_probe]
    exact (h pos pm).1 (hB.positive pos pm) _ _ ((hB.good pos pm).deg i)
      _ (hB.large pos pm i) z (transverse_broadcast ε flip pos pm)

lemma tagLaw {a} (h : TagLaw a x.mass (fun t => ∑ i, t i)) : TagLaw a P.y.mass Tape.tag :=
  h.pull ⟨measurable_snd,P.map_mass⟩

lemma probability [IsProbabilityMeasure x.mass] : IsProbabilityMeasure P.y.mass := by
  constructor
  have := Measure.map_apply (μ := P.y.mass) measurable_snd MeasurableSet.univ
  simpa only [P.map_mass, Set.preimage_univ, measure_univ] using this.symm

lemma penalty (β) :
    ∫ a, Plane.penalty β (Tape.tag a).g ∂P.y.mass =
    ∫ t, Plane.penalty β (∑ i, t i).g ∂x.mass := by
  have hc : Continuous (fun t : J → Tag => Plane.penalty β (∑ i, t i).g) := by
    unfold Plane.penalty Tag.g
    fun_prop
  rw [← P.map_mass, integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]
  rfl

omit [DecidableEq J] in
lemma measurable_layer (l : J → ℓ) : MeasurableSet (layer T l) := by
  simp only [layer, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i).snd measurable_const

omit [DecidableEq J] in
lemma total_tag {l : J → ℓ} {a : Tape J} (ha : a.2 ∈ layer T l) :
    (Tape.tag a).T = total T l := by
  rw [Tape.tag, Tag.T, Prod.snd_sum, total, Herm.cast_sum]
  exact Finset.sum_congr rfl fun i _ => ha i

/-- On its assigned color, the semi score plus uncentering
is precisely the shifted score. -/
lemma piece_score (ε : J → ℤ) (flip : Bool) (N : ℕ)
    {l : J → ℓ} {a : Tape J} (ha : a.2 ∈ layer T l) (z) :
    Tape.signed ε a * (drift flip N T l).quad z +
      (blockShift a.2).eval (broadcast J z) =
      (Shift.score flip N (Tape.tag a) (Tape.signed ε a)).quad z := by
  rw [blockShift, eval_blocks_broadcast, Shift.score, total_tag ha, drift,
    Herm.quad_sub, Herm.quad_neg, Herm.quad_smul, mul_neg, smul_eq_mul,
    sub_eq_add_neg, add_comm]
  rfl

variable [Fintype ℓ] {low : ℤ} {N : ℕ} {B : Batch flip ε ℓ}

/-- Middle object and window. -/
abbrev mid (B : Batch flip ε ℓ) := P.track.parts P.word.diag B.middle

/-- Tape on the middle. -/
abbrev label (B : Batch flip ε ℓ) : Label (P.mid B).obj.Cut (Tape J) :=
  P.track.label P.word.diag B.middle

variable {P}

lemma Fits.mass (hB : P.Fits B low N) :
    (P.label B).mass = Shift.weight flip N P.y.mass Tape.tag := by
  refine P.track.mass_label P.word.diag B.middle measurable_layer _ fun l a ha => ?_
  rw [total_tag ha, ← hB.rank, ENNReal.ofReal_natCast]

lemma Fits.mid_vol (hB : P.Fits B low N)
    (hm : Shift.weight flip N P.y.mass Tape.tag Set.univ = N^2) :
    (P.mid B).obj.vol = ((N^2 : ℕ) : ℝ) := by
  rw [← hB.mass, Label.mass_univ] at hm
  refine (ENNReal.ofReal_eq_ofReal_iff (P.mid B).obj.vol_nonneg (by positivity)).mp ?_
  rw [ENNReal.ofReal_natCast, Nat.cast_pow]
  exact hm

lemma Fits.resolved (hB : P.Fits B low N) (z) :
    ((E.chart.window P.track.unc.domain.ge (P.mid B).win).probe (broadcast J z)).Resolved
      (P.label B)
      (fun a => (Shift.score flip N (Tape.tag a) (Tape.signed ε a)).quad z) :=
  P.track.resolved P.word.diag B.middle measurable_layer _
    (fun l a => Tape.signed ε a * (drift flip N T l).quad z)
    (fun l => P.surface ε _ _ (hB.semi l) z) _
    (fun _ _ ha => piece_score ε flip N ha z)

end Plate
end OAI.NumberTheory.BSD.C11.G.Bridge
