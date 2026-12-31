module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIREstimates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import Mathlib.MeasureTheory.Function.L2Space
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Compression on cylinders

Take the block evolution of TorDefs on a torus containing our cylinder.
Switch between two languages:

* `PairIn`: two Fourier data (or source payloads) represent the same
  datum on the domain, captured by the bounded projection `Boundary.cut`.
  Outflow: restriction to the interior. Support: identical supported data.
* Pointwise Cauchy data on the closed spatial domain, represented via
  classical extensions. The `cylTrace` is the canonical representative,
  a projected Fourier datum.

The key invariance is `DomValid.run_pair`: free evolution respects
representatives by wave domain of dependence; feedback respects them
because sensors are local and actuators meet support conditions; now
iterate. Thus the compressed return `mono` is well defined.

For the classical PDE with coefficients known only locally, a `Lift`
to a torus block lets us compute traces by compressed forced evolution
(`trace_forced`; `trace_mono` in the homogeneous case). Conversely
`Solver` constructs a classical solution at high regularity from state
and source, with sup bounds uniform given input estimates. Finally
`energy_estimate` controls traces and physical L² for low-regularity
classical fields, paying for the initial trace and the physical L² of
the residual on the cylinder.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
section

open Set Filter MeasureTheory Torus
open scoped Topology ComplexConjugate

variable {ι : Type} [Fintype ι] {bc : Boundary} {D : Set (X 3)}
  {t u r s : ℝ} {x y : State ι}

/-! ## Representatives -/

namespace CylDomain
variable (hd : CylDomain D)
include hd

lemma cover_ok : (cylCover D).Valid D :=
  Classical.epsilon_spec (p := fun c : ConeCover 3 => c.Valid D)
    ⟨_, hd.lip.valid_localCover (by rw [hd.compact.isClosed.closure_eq]; exact hd.cube)⟩

lemma isProj (bc : Boundary) (ι : Type) [Fintype ι] : (Y ι).IsProj (bc.cut D) :=
  bc.isProj ι hd.cover_ok

lemma cut_bd (bc : Boundary) (ι : Type) [Fintype ι] (s : ℝ) :
    ∃ C, (Y ι).Op s (Y ι) s (bc.cut D) C :=
  (hd.isProj bc ι).bounded s

lemma cut_has (bc : Boundary) (hx : (Y ι).Has s x) : (Y ι).Has s (bc.cut D x) :=
  (hd.cut_bd bc ι s).choose_spec.has hx

lemma cut_val (x : (Y ι).Space s) :
    (bc.cutOp ι s D x).val = bc.cut D x.val :=
  (hd.cut_bd bc ι s).choose_spec.asCLM_val x

end CylDomain

namespace FIR

/-- Two representatives of the same domain datum. -/
structure PairIn (bc : Boundary) (D : Set (X 3)) (s : ℝ) (x y : State ι) : Prop where
  left : (Y ι).Has s x
  right : (Y ι).Has s y
  cut : bc.cut D x = bc.cut D y
  fixed : bc = .supp → bc.cut D x = x ∧ bc.cut D y = y

namespace PairIn
variable (hd : CylDomain D)
include hd

lemma zero : PairIn bc D s (0 : State ι) 0 :=
  ⟨HScale.has_zero .., HScale.has_zero .., rfl,
    fun _ => by rw [(hd.cut_bd bc ι s).choose_spec.zero]; simp⟩

lemma add {v w : State ι} (h : PairIn bc D s x y) (g : PairIn bc D s v w) :
    PairIn bc D s (x + v) (y + w) := by
  obtain ⟨_, op⟩ := hd.cut_bd bc ι s
  refine ⟨h.left.add g.left, h.right.add g.right, ?_, ?_⟩ <;>
    rw [op.add h.left g.left, op.add h.right g.right]
  · rw [h.cut, g.cut]
  · intro e; rw [(h.fixed e).1, (g.fixed e).1, (h.fixed e).2, (g.fixed e).2]; trivial

lemma smul (h : PairIn bc D s x y) (c : ℂ) : PairIn bc D s (c • x) (c • y) := by
  obtain ⟨_, op⟩ := hd.cut_bd bc ι s
  refine ⟨h.left.smul c, h.right.smul c, ?_, ?_⟩ <;>
    rw [op.smul c h.left, op.smul c h.right]
  · rw [h.cut]
  · intro e; rw [(h.fixed e).1, (h.fixed e).2]; trivial

omit hd in
lemma out (hx : (Y ι).Has s x) (hy : (Y ι).Has s y)
    (h : Boundary.out.cut D x = Boundary.out.cut D y) : PairIn .out D s x y :=
  ⟨hx, hy, h, by simp⟩

omit hd in
lemma eq (h : PairIn .supp D s x y) : x = y :=
  (h.fixed rfl).1.symm.trans (h.cut.trans (h.fixed rfl).2)

lemma coeff (h : PairIn bc D s x y) : x.EqIn y D := by
  cases bc
  · exact (Boundary.out_eq_iff hd.cover_ok h.left.reg h.right.reg).mp h.cut
  · rw [h.eq]
    exact ⟨fun _ => .refl _ _, fun _ => .refl _ _⟩

lemma supp (hx : (Y ι).Has s x) (hs : x.SuppIn D) : PairIn .supp D s x x :=
  have e := (Boundary.supp_eq_iff hd.cover_ok hx.reg).mpr hs
  ⟨hx, hx, rfl, fun _ => ⟨e, e⟩⟩

lemma suppIn (h : PairIn .supp D s x y) : x.SuppIn D :=
  (Boundary.supp_eq_iff hd.cover_ok h.left.reg).mp (h.fixed rfl).1

lemma project (hx : (Y ι).Has s x) : PairIn bc D s (bc.cut D x) (bc.cut D x) :=
  have e := (hd.isProj bc ι).fixed hx.reg
  ⟨hd.cut_has bc hx, hd.cut_has bc hx, rfl, fun _ => ⟨e, e⟩⟩

end PairIn

lemma regular_dom (hd : CylDomain D) : closure (interior D) = D :=
  hd.lip.closure_interior.trans hd.compact.isClosed.closure_eq

lemma dom_out (hd : CylDomain D) : interior (outside D) = (orbit D)ᶜ := by
  rw [outside, interior_compl, cell, closure_orbit (hd.compact.isBounded.subset interior_subset),
    regular_dom hd]

lemma orbit_eq {E : Type} {f g : X 3 → E} (pf : Per f) (pg : Per g) (h : EqOn f g D) :
    EqOn f g (orbit D) := by
  rintro x ⟨k, hk⟩
  simpa [pf _ _, pg _ _] using h hk

/-! ## Pointwise interpretation -/

/-- Potential position/velocity fields on one slice. -/
structure SlicePair (f g : X 3 → ι → ℝ) : Prop where
  fst : Continuous f
  snd : Continuous g
  fstPer : Per f
  sndPer : Per g

variable {f g F G : X 3 → ι → ℝ}

section
omit [Fintype ι]

lemma fields_zero : ofRealFields (ι := ι) 0 0 = 0 := by
  rw [show ofRealFields (ι := ι) 0 0 = LF.load 0 0 from payload 0 0, load_zero]
  rfl

lemma SlicePair.zero : SlicePair (ι := ι) 0 0 :=
  ⟨continuous_const, continuous_const, fun _ _ => rfl, fun _ _ => rfl⟩

lemma SlicePair.eq (h : SlicePair f g) (k : SlicePair F G) :
    (ofRealFields f g).EqIn (ofRealFields F G) D ↔
      EqOn f F (interior D) ∧ EqOn g G (interior D) :=
  and_congr (eqIn_fcr_pi_iff h.fstPer h.fst k.fstPer k.fst)
    (eqIn_fcr_pi_iff h.sndPer h.snd k.sndPer k.snd)

lemma SlicePair.supp (h : SlicePair f g) (hd : CylDomain D) :
    (ofRealFields f g).SuppIn D ↔ ∀ x, x ∉ orbit D → f x = 0 ∧ g x = 0 := by
  rw [State.SuppIn, ← fields_zero, h.eq .zero, dom_out hd]
  exact ⟨fun hs _ hx => ⟨hs.1 hx, hs.2 hx⟩, fun hs => ⟨fun _ hx => (hs _ hx).1,
    fun _ hx => (hs _ hx).2⟩⟩

end

/-- A classical datum represented on the torus. -/
structure OnSlice (bc : Boundary) (D : Set (X 3)) (s : ℝ) (f g : X 3 → ι → ℝ) :
    Prop extends SlicePair f g where
  has : (Y ι).Has s (ofRealFields f g)
  supp : bc = .supp → ∀ x, x ∉ orbit D → f x = 0 ∧ g x = 0

private lemma epsilon_eq {α : Type*} [Nonempty α] {p : α → Prop} {x : α}
    (h : p x) (hu : ∀ y, p y → y = x) :
    Classical.epsilon p = x :=
  hu _ (Classical.epsilon_spec ⟨x, h⟩)

namespace OnSlice
variable (hd : CylDomain D) (h : OnSlice bc D s f g) (k : OnSlice bc D s F G)
include hd h

lemma fixed (he : bc = .supp) : bc.cut D (ofRealFields f g) = ofRealFields f g := by
  subst bc
  exact (Boundary.supp_eq_iff hd.cover_ok h.has.reg).mpr
    ((h.toSlicePair.supp hd).mpr (h.supp rfl))

lemma project : PairIn bc D s (ofRealFields f g) (bc.cut D (ofRealFields f g)) :=
  have e := (hd.isProj bc ι).fixed h.has.reg
  ⟨h.has, hd.cut_has bc h.has, e.symm, fun q => ⟨h.fixed hd q, e⟩⟩

include k

lemma pair (hf : EqOn f F D) (hg : EqOn g G D) :
    PairIn bc D s (ofRealFields f g) (ofRealFields F G) := by
  refine ⟨h.has, k.has, ?_, fun e => ⟨h.fixed hd e, k.fixed hd e⟩⟩
  cases bc
  · exact (Boundary.out_eq_iff hd.cover_ok h.has.reg k.has.reg).mpr
      ((h.toSlicePair.eq k.toSlicePair).mpr ⟨hf.mono interior_subset, hg.mono interior_subset⟩)
  · have ex (x) : f x = F x ∧ g x = G x := by
      by_cases hx : x ∈ orbit D
      · exact ⟨orbit_eq h.fstPer k.fstPer hf hx, orbit_eq h.sndPer k.sndPer hg hx⟩
      · rw [(h.supp rfl x hx).1, (h.supp rfl x hx).2, (k.supp rfl x hx).1, (k.supp rfl x hx).2]
        trivial
    rw [show f = F from funext fun x => (ex x).1, show g = G from funext fun x => (ex x).2]

lemma cut_iff :
    bc.cut D (ofRealFields f g) = bc.cut D (ofRealFields F G) ↔ EqOn f F D ∧ EqOn g G D := by
  refine ⟨?_, fun e => (h.pair hd k e.1 e.2).cut⟩
  intro e
  have p : PairIn bc D s _ _ := ⟨h.has, k.has, e, fun he => ⟨h.fixed hd he, k.fixed hd he⟩⟩
  obtain ⟨i, j⟩ := (h.toSlicePair.eq k.toSlicePair).mp (p.coeff hd)
  rw [← regular_dom hd]
  exact ⟨i.closure h.fst k.fst, j.closure h.snd k.snd⟩

omit h k in
lemma data (h : OnSlice bc D 1 F G) (hf : EqOn f F D) (hg : EqOn g G D) :
    cylData bc D f g = bc.cut D (ofRealFields F G) := by
  unfold cylData
  refine epsilon_eq ?_ fun _ hy => hy F G h.fst h.snd h.fstPer h.sndPer h.has h.supp hf hg
  intro U V hu hv pu pv has hs e e'
  exact (h.pair hd ⟨⟨hu, hv, pu, pv⟩, has, hs⟩ (hf.symm.trans e) (hg.symm.trans e')).cut

end OnSlice

/-! ## Local sensors -/

lemma repr_eq {w z : Torus.D 3} (hw : (tor 3).Has 0 w) (hz : (tor 3).Has 0 z)
    (e : EqIn w z D) : ∀ᵐ x ∂μ 3, x ∈ cell D → reprD w x = reprD z x :=
  (eqIn_fc_iff (integrable_reprD _) (integrable_reprD _)).mp
    (by rw [fc_reprD hw, fc_reprD hz]; exact e)

lemma local_pair {w z : Torus.D 3} {q : X 3 → ℝ}
    (hw : (tor 3).Has 0 w) (hz : (tor 3).Has 0 z) (e : EqIn w z D)
    (hq : Continuous q) (hs : ∀ x, q x ≠ 0 → x ∈ interior D) :
    pair w (fcr q) = pair z (fcr q) := by
  have m := memLp_μ (f := fun x => (q x : ℂ)) (by fun_prop) 2
  rw [← fc_reprD hw, ← fc_reprD hz, fcr,
    pair_fc_fc (memLp_reprD _) m, pair_fc_fc (memLp_reprD _) m]
  apply integral_congr_ae
  filter_upwards [repr_eq hw hz e] with x hx
  by_cases h : q x = 0
  · simp [h]
  · rw [hx (interior_subset_cell D (hs x h))]

omit [Fintype ι] in
lemma jet_eqIn (e : x.EqIn y D) (j) (i) : EqIn (x.jet j i) (y.jet j i) D := by
  cases j with
  | none => exact e.1 i
  | some j => exact Fin.cases (e.2 i) (fun k => (e.1 i).dp k) j

lemma jet_has (hs : 1 ≤ s) (hx : (Y ι).Has s x) (j i) : (tor 3).Has 0 (x.jet j i) :=
  ((Y.op_jet s j i).has hx).lower (sub_nonneg.mpr hs)

lemma PairIn.local_test (hd : CylDomain D) (hs : 1 ≤ s) (h : PairIn bc D s x y)
    {q : Sensor ι} (hq : Continuous q) (hsu : ∀ z, q z ≠ 0 → z ∈ interior D) :
    test q x = test q y := by
  unfold test
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    local_pair (jet_has hs h.left j i) (jet_has hs h.right j i)
      (jet_eqIn (h.coeff hd) _ _) (coord_cont hq j i)
      (fun z hz => hsu z (fun e => hz (by rw [e]; rfl)))

end FIR
open FIR

/-! ## Evolution of representatives -/

namespace LinearBlock

variable {b c : LinearBlock ι} {f g v w : ℝ → State ι}

namespace DomValid
variable (hb : b.DomValid s bc D t u)
include hb

lemma act_pair {a : LF ι} (ha : a ∈ b.channels) (hr : r ∈ Icc t u) :
    OnSlice bc D s 0 (slice a.act r) := by
  have q := (hb.channels a ha).actSlices.choose_spec r hr
  refine ⟨⟨continuous_const, q.1.cont, fun _ _ => rfl, q.1.per⟩, ?_, ?_⟩
  · rw [payload]
    exact (bd_loadV q).has
  · exact fun e z hz => ⟨rfl, hb.act e _ ha _ (slab_cons hr z) (by simpa)⟩

lemma reading_eq {a d : LF ι} (ha : a ∈ b.channels) (he : a.sensor = d.sensor)
    (hv : ∀ p ∈ Icc t u, PairIn bc D s (v p) (w p)) :
    a.reading t u v = d.reading t u w := by
  unfold LF.reading
  rw [← he]
  refine setIntegral_congr_fun measurableSet_Icc fun p hp =>
    (hv p hp).local_test hb.domain hb.level (slice_cont (hb.channels a ha).sensorCont hp) ?_
  intro z hz
  simpa using hb.sensor a ha (X.cons p z) (slab_cons hp z) hz

variable (hc : c.DomValid s bc D t u) (hm : BlockMatch (cyl D t u) b c)
include hc hm

lemma feed_pair (hv : ∀ p ∈ Icc t u, PairIn bc D s (v p) (w p)) (hr : r ∈ Icc t u) :
    PairIn bc D s (b.feed t u v r) (c.feed t u w r) := by
  refine list_sum hm.channels (fun l k : ℝ → State ι => PairIn bc D s (l r) (k r))
    (PairIn.zero hb.domain) ?_
  intro a ha d hd e l k ih
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [hb.reading_eq ha e.1 hv, ← payload, ← payload]
  exact PairIn.add hb.domain (PairIn.smul hb.domain
    ((hb.act_pair ha hr).pair hb.domain (hc.act_pair hd hr) (fun _ _ => rfl)
      (fun _ hz => e.2 (cyl_cons hr hz))) _) ih

lemma cell_eq (hr : r ∈ Icc t u) : EqOn (slice b.eqn r) (slice c.eqn r) (cell D) :=
  orbit_eq (hb.eqn.low.choose_spec.bd r hr).1.per (hc.eqn.low.choose_spec.bd r hr).1.per
    (fun _ hx => hm.eqn (cyl_cons hr (interior_subset hx)))

section
variable (h : PairIn bc D s x y)
  (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
  (hg : (Y ι).Intble s g (volume.restrict (Icc t u)))
  (he : ∀ᵐ p ∂volume.restrict (Icc t u), PairIn bc D s (f p) (g p))
include h hf hg he

lemma free_pair (hr : r ∈ Icc t u) :
    PairIn bc D s (b.eqn.run .raw t x f r) (c.eqn.run .raw t y g r) := by
  have hd := hb.domain
  have has := (hb.eqn.cont_run hb.left h.left hf).has hr
  cases bc with
  | out =>
    have has' := (hc.eqn.cont_run hc.left h.right hg).has hr
    refine PairIn.out has has' ((Boundary.out_eq_iff hd.cover_ok has.reg has'.reg).mpr ?_)
    exact hb.eqn.run_out_congr (d := fun _ => D) hb.outflow (fun _ _ => trivial)
      (fun _ _ => ⟨_, hd.cover_ok⟩) hb.left hr hr.1 h.left h.right (h.coeff hd) hf hg
      (he.mono fun _ e => e.coeff hd) hc.eqn (fun _ => hb.cell_eq hc hm)
  | supp =>
    have hs := he.mono fun _ e => e.suppIn hd
    have e : f =ᵐ[volume.restrict (uIcc t r)] g := by
      rw [uIcc_of_le hr.1]
      exact (he.filter_mono (ae_mono (Measure.restrict_mono
        (Icc_subset_Icc_right hr.2) le_rfl))).mono fun _ e => e.eq
    rw [← h.eq, ← LinearEq.run_congr _ e,
      ← hb.eqn.run_supp_congr (d := fun _ => D) hb.outflow (fun _ _ => ⟨_, hd.cover_ok⟩)
        hb.left hr hr.1 h.left (h.suppIn hd) hf hs hc.eqn rfl (fun _ => hb.cell_eq hc hm)]
    exact PairIn.supp hd has (hb.eqn.run_supp (d := fun _ => D) hb.outflow
      (fun _ _ => trivial) (fun _ _ => ⟨_, hd.cover_ok⟩) hb.left hr hr.1 h.left (h.suppIn hd)
      hf hs)

/-- Even with feedback and forcing, the evolution respects domain representatives. -/
lemma run_pair (hr : r ∈ Icc t u) : PairIn bc D s (b.run t u x f r) (c.run t u y g r) := by
  unfold run
  rw [hm.channels.length_eq]
  suffices ∀ n, ∀ p ∈ Icc t u,
      PairIn bc D s ((b.step t u x f)^[n] 0 p) ((c.step t u y g)^[n] 0 p) from this _ _ hr
  intro n
  induction n with
  | zero => exact fun _ _ => PairIn.zero hb.domain
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hb.free_pair hc hm h (hf.add (hb.feed_int _)) (hg.add (hc.feed_int _)) ?_ hp
    filter_upwards [he, ae_restrict_mem measurableSet_Icc] with q e hq
    exact e.add hb.domain (hb.feed_pair hc hm ih hq)

end
end DomValid

/-! ## Compressed evolution -/

def returnRaw (c : LinearBlock ι) (bc : Boundary) (D : Set (X 3)) (t u r : ℝ)
    (x : State ι) : State ι :=
  bc.cut D (c.run t u (bc.cut D x) 0 r)

lemma DomValid.return_bd (hc : c.DomValid s bc D t u) (hr : r ∈ Icc t u) :
    ∃ K, (Y ι).Op s (Y ι) s (c.returnRaw bc D t u r) K := by
  obtain ⟨_, op⟩ := hc.domain.cut_bd bc ι s
  obtain ⟨_, bd⟩ := hc.toTorValid.eventually_bounds.exists
  exact ⟨_, op.comp ((bd.op_run hr).comp op)⟩

namespace DomValid
variable (hb : b.DomValid s bc D t u)
include hb

lemma comp_val (x : (Y ι).Space s) :
    (b.compressed s bc D t u x).val = bc.cut D (b.run t u (bc.cut D x.val) 0 u) :=
  (hb.return_bd hb.right).choose_spec.asCLM_val x

lemma comp_congr (hc : c.DomValid s bc D t u) (hm : BlockMatch (cyl D t u) b c) :
    b.compressed s bc D t u = c.compressed s bc D t u := by
  refine ContinuousLinearMap.ext fun x => HScale.Space.ext ?_
  rw [hb.comp_val, hc.comp_val]
  exact (hb.run_pair hc hm (PairIn.project hb.domain x.2)
    (HScale.intble_zero ..) (HScale.intble_zero ..) (Eventually.of_forall fun _ =>
      PairIn.zero hb.domain) hb.right).cut

lemma clean_has (x : (Y ι).Space s) :
    (Y ι).Has s (b.run t u (bc.cut D x.val) 0 u) :=
  (hb.cont (hb.domain.cut_has bc x.2) (HScale.intble_zero ..)).has hb.right

lemma comp_bar : Function.Commute ((Y ι).reality s).conj (b.compressed s bc D t u) := by
  intro x
  apply HScale.Space.ext
  have h := hb.domain.isProj bc ι
  rw [hb.comp_val]
  change (Y ι).bar (b.compressed s bc D t u x).val = _
  rw [hb.comp_val, h.real (hb.clean_has x).reg]
  congr 1
  refine (hb.bar (hb.domain.cut_has bc x.2) (HScale.intble_zero ..) hb.right).trans ?_
  rw [h.real x.2.reg]
  simp only [Pi.zero_apply]
  rw [show (fun _ : ℝ => (Y ι).bar 0) = 0 from funext fun _ => (Y ι).bar_zero]
  rfl

lemma mono_of_match (hm : BlockMatch (cyl D t u) c b) :
    c.mono s bc D t u = b.compressed s bc D t u := by
  unfold mono
  exact epsilon_eq (fun _ ha he => hb.comp_congr ha (hm.symm.trans he))
    (fun _ hu => hu b hb hm)

end DomValid
end LinearBlock

/-! ## Cylinder traces -/

variable {h H j J : X 4 → ι → ℝ}

namespace FIR

lemma path_eq : path h r = ofRealFields (slice h r) (slice (pd 0 h) r) := rfl

lemma bar_path (h : X 4 → ι → ℝ) (r : ℝ) : (Y ι).bar (path h r) = path h r :=
  Prod.ext (funext fun _ => conjD_fcr _) (funext fun _ => conjD_fcr _)

lemma TorField.slices (hh : TorField 2 t u h) (hr : r ∈ Icc t u) :
    SlicePair (slice h r) (slice (StableAttractors.pd 0 h) r) :=
  let hv := hh.pd 0 (l := 1) le_rfl
  ⟨slice_cont hh.cd.continuousOn hr, slice_cont hv.cd.continuousOn hr, hh.per r hr, hv.per r hr⟩

namespace Model

variable (hh : Model 2 bc D t u h H) (hr : r ∈ Icc t u)
include hh hr

lemma onSlice : OnSlice bc D 1 (slice H r) (slice (pd 0 H) r) := by
  refine ⟨hh.toTorField.slices hr, hh.toTorField.state₁.has hr, fun e y hy => ?_⟩
  have z := hh.toTorField.jet_zero hh.support hh.domain e (slab_cons hr y) (by simpa)
  exact ⟨congrArg (fun z => z.1 none) z, congrArg (fun z => z.1 (some 0)) z⟩

lemma pos : EqOn (slice h r) (slice H r) D := fun _ hx => hh.agree (cyl_cons hr hx)

lemma vel : EqOn (slice (pd 0 h) r) (slice (pd 0 H) r) D :=
  fun _ hx => hh.pds_eq (w := [0]) (by decide) (cyl_cons hr hx)

lemma trace : cylTrace bc D h r = bc.cut D (path H r) :=
  (hh.onSlice hr).data hh.domain (hh.pos hr) (hh.vel hr)

lemma eq_trace {a b p : ℝ} (hj : Model 2 bc D a b j J) (hp : p ∈ Icc a b) :
    cylTrace bc D h r = cylTrace bc D j p ↔
      EqOn (slice h r) (slice j p) D ∧ EqOn (slice (pd 0 h) r) (slice (pd 0 j) p) D := by
  rw [hh.trace hr, hj.trace hp, path_eq, path_eq,
    (hh.onSlice hr).cut_iff hh.domain (hj.onSlice hp)]
  exact ⟨fun e => ⟨(hh.pos hr).trans (e.1.trans (hj.pos hp).symm),
    (hh.vel hr).trans (e.2.trans (hj.vel hp).symm)⟩,
    fun e => ⟨(hh.pos hr).symm.trans (e.1.trans (hj.pos hp)),
      (hh.vel hr).symm.trans (e.2.trans (hj.vel hp))⟩⟩

lemma path_trace_pair : PairIn bc D 1 (path H r) (cylTrace bc D h r) := by
  rw [hh.trace hr]
  exact (hh.onSlice hr).project hh.domain

end Model
end FIR

lemma CylReg.model₂ (hh : CylReg 2 bc D t u h) (hd : CylDomain D) (htu : t < u) :
    ∃ H, Model 2 bc D t u h H :=
  hh.model (n := 2) hd htu

namespace CylReg

variable (hh : CylReg 2 bc D t u h) (hd : CylDomain D) (htu : t < u) (hr : r ∈ Icc t u)
include hh hd htu hr

lemma eq_trace {a b p : ℝ} (hj : CylReg 2 bc D a b j) (hab : a < b) (hp : p ∈ Icc a b) :
    cylTrace bc D h r = cylTrace bc D j p ↔
      EqOn (slice h r) (slice j p) D ∧ EqOn (slice (pd 0 h) r) (slice (pd 0 j) p) D :=
  (hh.model₂ hd htu).choose_spec.eq_trace hr (hj.model₂ hd hab).choose_spec hp

lemma has : (Y ι).Has 1 (cylTrace bc D h r) :=
  ((hh.model₂ hd htu).choose_spec.path_trace_pair hr).right

lemma cut : bc.cut D (cylTrace bc D h r) = cylTrace bc D h r := by
  obtain ⟨_, mh⟩ := hh.model₂ hd htu
  rw [mh.trace hr]
  exact (hd.isProj bc ι).fixed (mh.toTorField.state₁.has hr).reg

lemma bar : (Y ι).bar (cylTrace bc D h r) = cylTrace bc D h r := by
  obtain ⟨_, mh⟩ := hh.model₂ hd htu
  rw [mh.trace hr, (hd.isProj bc ι).real (mh.toTorField.state₁.has hr).reg, bar_path]

end CylReg

namespace FIR

omit [Fintype ι] in
lemma syn_eq (hd : CylDomain D) {z : Torus.D 3} (hz : (tor 3).Has (5 - 1) z)
    {g : X 3 → ι → ℝ} (pg : Per g) (cg : Continuous g) (i)
    (e : EqIn (fcr (fun y => g y i)) z D) :
    EqOn (syn z) (fun y => (g y i : ℂ)) D := by
  have s := hz.tor_summable (by norm_num)
  have c : Continuous (fun y => (g y i : ℂ)) := by fun_prop
  rw [← regular_dom hd]
  refine EqOn.closure ((eqIn_fc_cont_iff (per_syn _) (continuous_syn s)
    (pg.comp (fun v => (v i : ℂ))) c).mp ?_) (continuous_syn s) c
  rw [fc_syn s]
  exact e.symm

end FIR

lemma CylReg.point (hh : CylReg 2 bc D t u h) (hd : CylDomain D) (htu : t < u)
    (hr : r ∈ Icc t u) (hx : (Y ι).Has 5 x) (hs : bc = .supp → bc.cut D x = x)
    (he : cylTrace bc D h r = bc.cut D x) {z : X 3} (hz : z ∈ D) :
    x.value z = (fun i => (slice h r z i : ℂ), fun i => (slice (pd 0 h) r z i : ℂ)) := by
  obtain ⟨H, m⟩ := hh.model₂ hd htu
  have o := m.onSlice hr
  have p : PairIn bc D 1 (path H r) x :=
    ⟨o.has, hx.lower (by norm_num), (m.trace hr).symm.trans he, fun e => ⟨o.fixed hd e, hs e⟩⟩
  rw [m.pos hr hz, m.vel hr hz]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact syn_eq hd ((Y.op_jet _ none i).has hx) o.fstPer o.fst i ((p.coeff hd).1 i) hz
  · exact syn_eq hd ((Y.op_jet _ (some 0) i).has hx) o.sndPer o.snd i ((p.coeff hd).2 i) hz

lemma trace_zero (hd : CylDomain D) (htu : t < u) (hr : r ∈ Icc t u) :
    cylTrace bc D (0 : X 4 → ι → ℝ) r = 0 := by
  rw [(Model.zero hd htu).trace hr, path_eq, show pd 0 (0 : X 4 → ι → ℝ) = 0 by funext; simp [pd]]
  change bc.cut D (ofRealFields 0 0) = _
  rw [fields_zero, (hd.cut_bd bc ι 1).choose_spec.zero]

lemma CylReg.high {n : ℕ} (hh : CylReg n bc D t u h) (hn : 2 ≤ n)
    (hd : CylDomain D) (htu : t < u) (hr : r ∈ Icc t u) :
    (Y ι).Has n (cylTrace bc D h r) := by
  obtain ⟨_, m⟩ := hh.model hd htu
  rw [(m.lower (by exact_mod_cast hn)).trace hr]
  exact hd.cut_has bc ((m.toTorField.state (by omega)).has hr)

/-! ### Linearity of traces -/

namespace FIR
variable {f g F G : X 3 → ι → ℝ}

omit [Fintype ι] in
lemma SlicePair.fields_sub (h : SlicePair f g) (k : SlicePair F G) :
    ofRealFields (f - F) (g - G) = ofRealFields f g - ofRealFields F G := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact fcr_sub ((continuous_apply i).comp h.fst) ((continuous_apply i).comp k.fst)
  · exact fcr_sub ((continuous_apply i).comp h.snd) ((continuous_apply i).comp k.snd)

lemma OnSlice.sub (h : OnSlice bc D s f g) (k : OnSlice bc D s F G) :
    OnSlice bc D s (f - F) (g - G) := by
  refine ⟨⟨h.fst.sub k.fst, h.snd.sub k.snd, h.fstPer.sub k.fstPer, h.sndPer.sub k.sndPer⟩, ?_, ?_⟩
  · rw [h.toSlicePair.fields_sub k.toSlicePair]
    exact h.has.sub k.has
  · intro e y hy
    obtain ⟨a, b⟩ := h.supp e y hy
    obtain ⟨c, d⟩ := k.supp e y hy
    simp [a, b, c, d]

end FIR

lemma CylReg.sub_trace
    (hh : CylReg 2 bc D t u h) (hj : CylReg 2 bc D t u j)
    (hd : CylDomain D) (htu : t < u) (hr : r ∈ Icc t u) :
    cylTrace bc D (h - j) r = cylTrace bc D h r - cylTrace bc D j r := by
  obtain ⟨H, m⟩ := hh.model₂ hd htu
  obtain ⟨J, n⟩ := hj.model₂ hd htu
  have a := m.onSlice hr
  have b := n.onSlice hr
  rw [m.trace hr, n.trace hr, path_eq, path_eq,
    ← (hd.cut_bd bc ι 1).choose_spec.sub a.has b.has,
    ← a.toSlicePair.fields_sub b.toSlicePair]
  refine (a.sub b).data hd ?_ ?_
  · intro y hy; rw [Pi.sub_apply, ← m.pos hr hy, ← n.pos hr hy]; rfl
  intro y hy
  rw [Pi.sub_apply, ← m.vel hr hy, ← n.vel hr hy]
  exact pd_sub 0 ((hh.smooth _ (cyl_cons hr hy)).differentiableAt (by decide))
    ((hj.smooth _ (cyl_cons hr hy)).differentiableAt (by decide))

/-! ## Trace evolution and uniqueness -/

namespace FIR

lemma payload_pair (hc : ContinuousOn h (strip t u)) (hp : SPer (Icc t u) h)
    (hs : Supported bc D t u h) (hr : r ∈ Icc t u) :
    OnSlice bc D 1 0 (slice h r) := by
  refine ⟨⟨continuous_const, slice_cont hc hr, fun _ _ => rfl, hp _ hr⟩, ?_, ?_⟩
  · rw [payload]
    exact (cont_load hc).has hr
  · exact fun e z hz => ⟨rfl, hs e _ (slab_cons hr z) (by simpa)⟩

lemma OnSlice.zero : OnSlice bc D s (0 : X 3 → ι → ℝ) 0 :=
  ⟨.zero, by rw [fields_zero]; exact HScale.has_zero .., fun _ _ _ => ⟨rfl, rfl⟩⟩

end FIR

namespace LinearBlock
variable {b c : LinearBlock ι} {k : ℕ}

namespace Lift
variable (hl : Lift k bc D t u b c)
include hl

/-- Compressed trace formula at energy regularity, allowing the forcing
to be replaced by any other representative. -/
lemma trace_forced (m : Model 2 bc D t u h H)
    {g : ℝ → State ι} (hg : (Y ι).Intble 1 g (volume.restrict (Icc t u)))
    (hp : ∀ r ∈ Icc t u, PairIn bc D 1 (LF.load (c.resid H) r) (g r))
    (hr : r ∈ Icc t u) :
    cylTrace bc D h r = bc.cut D (c.run t u (cylTrace bc D h t) g r) := by
  rw [m.trace hr, hl.path_eq m.toTorField hr]
  exact (hl.dom_one.run_pair hl.dom_one (.refl _)
    (m.path_trace_pair hl.dom_one.left) (hl.int_resid m.toTorField) hg
    ((ae_restrict_mem measurableSet_Icc).mono hp) hr).cut

lemma payload_resid (m : Model 2 bc D t u h H) (hr : r ∈ Icc t u) :
    OnSlice bc D 1 0 (slice (c.resid H) r) :=
  payload_pair (hl.valid.cont_resid m.cd) (hl.per_resid m.toTorField)
    (hl.supp_resid m.toTorField m.support) hr

lemma trace_sol (hh : ClassicalSol b.resid 2 bc D t u h)
    (he : cylTrace bc D h t = bc.cut D x)
    (hr : r ∈ Icc t u) : cylTrace bc D h r = c.returnRaw bc D t u r x := by
  have hd := hl.problem.domain
  obtain ⟨H, m⟩ := hh.cylReg.model₂ hd hl.problem.lt
  rw [returnRaw, ← he]
  refine hl.trace_forced m (HScale.intble_zero ..) ?_ hr
  intro p hp
  rw [← payload, Pi.zero_apply, ← fields_zero]
  exact (hl.payload_resid m hp).pair hd .zero (fun _ _ => rfl) fun _ hz =>
    (m.resid hl (cyl_cons hp hz)).symm.trans (hh.solves _ (cyl_cons hp hz))

lemma mono_val (hc : c.DomValid s bc D t u) (x : (Y ι).Space s) :
    (b.mono s bc D t u x).val = c.returnRaw bc D t u u x.val := by
  rw [hc.mono_of_match hl.agree]
  exact hc.comp_val x

lemma trace_mono (hc : c.DomValid s bc D t u) (hh : ClassicalSol b.resid 2 bc D t u h)
    (x : (Y ι).Space s) (he : cylTrace bc D h t = bc.cut D x.val) :
    cylTrace bc D h u = (b.mono s bc D t u x).val := by
  rw [hl.mono_val hc]
  exact hl.trace_sol hh he hc.right

lemma trace_zero_unique (hh : ClassicalSol b.resid 2 bc D t u h)
    (he : cylTrace bc D h t = 0) : EqOn h 0 (cyl D t u) := by
  have hd := hl.problem.domain
  have lt := hl.problem.lt
  rw [← (hd.cut_bd bc ι 1).choose_spec.zero] at he
  intro z hz
  have e := hl.trace_sol hh he hz.1
  rw [(hl.dom_one.return_bd hz.1).choose_spec.zero, ← trace_zero hd lt hz.1] at e
  have q := ((hh.cylReg.eq_trace hd lt hz.1 .zero lt hz.1).mp e).1 hz.2
  simpa [slice] using q

end Lift

/-! ## Classical synthesis with forcing -/

namespace DomValid

lemma run_supp' (hb : b.DomValid s .supp D t u)
    {f : ℝ → State ι}
    (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
    (hx' : x.SuppIn D) (hf' : ∀ᵐ p ∂volume.restrict (Icc t u), (f p).SuppIn D)
    (hr : r ∈ Icc t u) :
    (b.run t u x f r).SuppIn D := by
  refine (hb.run_pair hb (.refl _) (.supp hb.domain hx hx') hf hf ?_ hr).suppIn hb.domain
  filter_upwards [hf.ae, hf'] with p hp hp' using PairIn.supp hb.domain hp hp'

end DomValid

/-- High regularity one-step forced Cauchy problem.
The echo e is the terminal datum from zero initial data. -/
def Solver (b : LinearBlock ι) (n : ℕ) (bc : Boundary) (D : Set (X 3)) (t u C : ℝ) : Prop :=
  ∀ {p B}, CylReg n bc D t u p → 0 ≤ B → JetsBd n p (cyl D t u) B →
    ∃ e : (Y ι).Space n, ((Y ι).reality n).conj e = e ∧ ‖e‖ ≤ C * B ∧
      ∀ x : (Y ι).Space n, ((Y ι).reality n).conj x = x →
        ∃ h, CylReg (n - 3 : ℕ) bc D t u h ∧
          JetsBd (n - 3 : ℕ) h (cyl D t u) (C * (‖x‖ + B)) ∧
          EqOn (b.resid h) p (cyl D t u) ∧
          cylTrace bc D h t = bc.cut D x.val ∧
          cylTrace bc D h u = (b.mono n bc D t u x + e).val

variable {n : ℕ} {C : ℝ}

namespace DomValid

variable {p : X 4 → ι → ℝ} (hb : b.DomValid s bc D t u)
include hb

lemma run_real (hx : (Y ι).Has s x) (hx' : (Y ι).bar x = x)
    (hp : (Y ι).Intble s (LF.load p) (volume.restrict (Icc t u)))
    (hr : r ∈ Icc t u) :
    (Y ι).bar (b.run t u x (LF.load p) r) = b.run t u x (LF.load p) r := by
  refine (hb.bar hx hp hr).trans ?_
  rw [hx', show (fun z => (Y ι).bar (LF.load p z)) = LF.load p from
    funext fun _ => bar_loadV _]

lemma supp_synth (hx : (Y ι).Has s x)
    (hp : (Y ι).Intble s (LF.load p) (volume.restrict (Icc t u)))
    (hc : ContinuousOn p (strip t u)) (hper : SPer (Icc t u) p)
    (hs : Supported bc D t u p) (hh : TorField 2 t u h)
    (he : EqOn (path h) (b.run t u (bc.cut D x) (LF.load p)) (Icc t u)) :
    Supported bc D t u h := by
  rintro rfl z hz ho
  have hd := hb.domain
  have w : (path h (z 0)).SuppIn D := by
    rw [he hz]
    refine hb.run_supp' (hd.cut_has _ hx) hp (Boundary.supp_supp hd.cover_ok hx.reg) ?_ hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have sl := payload_pair hc hper hs hp
    rw [← payload]
    exact (sl.toSlicePair.supp hd).mpr (sl.supp rfl)
  simpa [slice] using (((hh.slices hz).supp hd).mp w _ ho).1

lemma affine (hx : (Y ι).Has s x)
    {f : ℝ → State ι} (hf : (Y ι).Intble s f (volume.restrict (Icc t u))) :
    bc.cut D (b.run t u (bc.cut D x) f u) =
      b.returnRaw bc D t u u x + bc.cut D (b.run t u 0 f u) := by
  obtain ⟨_, op⟩ := hb.domain.cut_bd bc ι s
  have h := op.has hx
  have g := hb.add h (HScale.intble_zero ..) (HScale.has_zero ..) hf hb.right
  simp only [add_zero, zero_add, Pi.add_apply] at g
  rw [g, op.add ((hb.cont h (HScale.intble_zero ..)).has hb.right)
    ((hb.cont (HScale.has_zero ..) hf).has hb.right)]
  rfl

lemma initial
    {f : ℝ → State ι} (hx : (Y ι).Has s x) : b.run t u x f t = x :=
  (hb.fixed x f hb.left).trans (hb.eqn.run_initial hb.left hx (f + _))

end DomValid

private lemma linear_cost {E P Q M N : ℝ} (he : 0 ≤ E) (hm : 0 ≤ M) (hn : 0 ≤ N) (d : ℝ) :
    E * (P * M + Q * N) ≤ max d (E * max P Q) * (M + N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hm hn))
  rw [mul_assoc, mul_add (max P Q)]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Uncrop → solve on torus → crop, uniform in lifting data. -/
lemma SynthBd.solver (hd : CylDomain D) (htu : t < u) (bc : Boundary)
    (ι : Type) [Fintype ι] (hn : 6 ≤ n) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ {k} {b c : LinearBlock ι}, SynthBd k n bc D t u b c C →
      Solver b n bc D t u K := by
  obtain ⟨A, hA, extend⟩ := hd.model_bd (ι := ι) htu bc n
  obtain ⟨F, _, force⟩ := payload_mass ι htu n
  obtain ⟨P, op⟩ := hd.cut_bd bc ι n
  obtain ⟨M, hM, synth⟩ := SynthBd.synthesize ι htu hn hC
  let E := TorBounds.cost ι C
  have hE : 0 < E := TorBounds.cost_pos ι C
  let R := max A (E * max P (F * A))
  have ha : A ≤ R := le_max_left _ _
  have hR := hA.trans_le ha
  refine ⟨max (M * R) (P * (E * (F * A))), (mul_pos hM hR).trans_le (le_max_left _ _), ?_⟩
  intro k b c hs p B hp hB jb
  have hv := hs.dom
  -- Extend the source.
  obtain ⟨q, m, g⟩ := extend hp
  have jq := g B hB jb
  have hm := force m.per jq
  have hf := hm.intble
  -- Echo: terminal data (projected) from start zero.
  have echo := op.bd (hs.tor.run (HScale.bd_zero ..) hm hv.right)
  refine ⟨⟨_, echo.has⟩, ?_, echo.norm_le.trans ?_, ?_⟩
  · apply HScale.Space.ext
    change (Y ι).bar (bc.cut D (c.run t u 0 (LF.load q) u)) = bc.cut D _
    rw [(hd.isProj bc ι).real ((hv.cont (HScale.has_zero ..) hf).has hv.right).reg,
      hv.run_real (HScale.has_zero ..) (Y ι).bar_zero hf hv.right]
  · rw [zero_add, ← mul_assoc F, ← mul_assoc E, ← mul_assoc P]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  -- For the given initial data, evolve the torus state.
  intro x hx
  have hx' := op.bd x.2.bd
  let v := c.run t u (bc.cut D x.val) (LF.load q)
  have hvBd (r) (hr : r ∈ Icc t u) : (Y ι).Bd n (v r) (R * (‖x‖ + B)) := by
    refine (hs.tor.run hx' hm hr).mono ?_
    rw [← mul_assoc F]
    exact linear_cost hE.le (norm_nonneg x) hB A
  have hreal (r) (hr : r ∈ Icc t u) : (Y ι).bar (v r) = v r := by
    refine hv.run_real hx'.has ?_ hf hr
    rw [(hd.isProj bc ι).real x.2.reg,
      show (Y ι).bar x.val = x.val from congrArg HScale.Space.val hx]
  have room : A * B ≤ R * (‖x‖ + B) :=
    mul_le_mul ha (le_add_of_nonneg_left (norm_nonneg _)) hB hR.le
  -- Synthesize on torus.
  obtain ⟨H, per, pathV, jH, eqH⟩ := synth hs (hv.solves hx'.has hf)
    (hv.cont hx'.has hf) hreal hvBd m.per (jq.mono room)
  have fh : TorField (n - 3 : ℕ) t u H := ⟨htu, jH.smooth, per⟩
  have two : (2 : ℕ∞) ≤ (n - 3 : ℕ) := by exact_mod_cast show 2 ≤ n - 3 by omega
  -- Crop and check all conclusions.
  obtain ⟨h, mh⟩ := Model.crop fh (hv.supp_synth x.2 hf jq.smooth.continuousOn m.per
    m.support (fh.lower two) pathV) hd
  have mh' := mh.lower two
  refine ⟨h, mh.reg, (mh.jetsBd jH).mono ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (norm_nonneg _) hB)
  · exact (mh'.resid hs.toLift).trans ((eqH.mono fun _ hh => hh.1).trans m.agree.symm)
  · rw [mh'.trace hv.left, pathV hv.left, hv.initial hx'.has, (hd.isProj bc ι).fixed x.2.reg]
  · rw [mh'.trace hv.right, pathV hv.right, hv.affine x.2 hf]
    rw [← hs.toLift.mono_val hv]
    rfl

lemma CylValid.solver (hb : b.CylValid k bc D t u) (hk : 200 ≤ k)
    (hn : 6 ≤ n) (hn' : n + 10 ≤ k) :
    ∃ K > 0, Solver b n bc D t u K := by
  obtain ⟨_, hl⟩ := hb.lift hk
  obtain ⟨_, hs⟩ := hl.synth (by omega) hn'
  obtain ⟨_, hK, h⟩ := SynthBd.solver hb.domain hb.lt bc ι hn hs.tor.nn
  exact ⟨_, hK, h hs⟩

lemma Solver.hom (h : Solver b n bc D t u C) (x : (Y ι).Space n)
    (hx : ((Y ι).reality n).conj x = x) :
    ∃ v, ClassicalSol b.resid (n - 3 : ℕ) bc D t u v ∧
      JetsBd (n - 3 : ℕ) v (cyl D t u) (C * ‖x‖) ∧
      cylTrace bc D v t = bc.cut D x.val := by
  obtain ⟨_, _, _, s⟩ := h .zero le_rfl .zero
  obtain ⟨v, hv, g, e, init, _⟩ := s x hx
  rw [add_zero] at g
  exact ⟨v, ⟨hv.smooth, hv.supported, fun _ he => e he⟩, g, init⟩

/-! ## Changing levels -/

lemma Lift.incl (hl : Lift k bc D t u b c) {r : ℝ}
    (hs : c.DomValid s bc D t u) (hr : c.DomValid r bc D t u) (le : r ≤ s)
    (x : (Y ι).Space s) :
    (Y ι).incl le (b.mono s bc D t u x) = b.mono r bc D t u ((Y ι).incl le x) := by
  apply HScale.Space.ext
  rw [HScale.incl_val, hl.mono_val hs, hl.mono_val hr, HScale.incl_val]

end LinearBlock

lemma FIR.fast_approx (x : (Y ι).Space s) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (Y ι).Space s, ‖y - x‖ < ε ∧ (Y ι).Fast y.val ∧
      (((Y ι).reality s).conj x = x → (Y ι).bar y.val = y.val) := by
  obtain ⟨R, h⟩ := (x.2.tendsto_cut.eventually (gt_mem_nhds hε)).exists
  refine ⟨⟨_, x.2.cut R⟩, h, x.2.reg.fast_cut _, fun e => ?_⟩
  exact (x.2.bar_cut R).trans (congrArg _ (congrArg HScale.Space.val e))

lemma FIR.dense_incl (le : r ≤ s) : DenseRange ((Y ι).incl le) := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y, h, hy, _⟩ := fast_approx x hε
  exact ⟨y, ⟨⟨_, hy s⟩, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩

end

/-! ## Physical energy estimates on cylinders -/

open Set Filter MeasureTheory Torus

variable {ι : Type} [Fintype ι] {D : Set (X 3)} {bc : Boundary} {t u r : ℝ}

namespace FIR

abbrev wgt := Real.sqrt (cvol 3)
lemma wgt_pos : 0 < wgt := Real.sqrt_pos.mpr (cvol_pos _)

abbrev vol (D : Set (X 3)) := volume.restrict D

section
variable (hd : CylDomain D)
include hd

lemma domMeas : MeasurableSet D := hd.compact.measurableSet

lemma domCube : D ⊆ cube 3 := hd.cube.trans interior_subset

lemma ae_inner : ∀ᵐ x ∂μ 3, x ∈ D → x ∈ interior D := by
  have hz : μ 3 (frontier D) = 0 := by
    have h : volume.restrict (cube 3) (frontier D) = 0 :=
      le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hd.lip.measure_frontier _))
    rw [μ, Measure.smul_apply, h, smul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hxD
  exact by_contra fun h => hx ⟨subset_closure hxD, h⟩

lemma area (f : X 3 → ℂ) :
    norm2 (μ 3) (D.indicator f) = wgt * norm2 (vol D) f := by
  rw [μ, norm2_smul_measure, norm2_indicator (domMeas hd), Measure.restrict_restrict (domMeas hd),
    inter_eq_left.mpr (domCube hd), ENNReal.toReal_ofReal (cvol_pos _).le]

def fcDom (D : Set (X 3)) (f : X 3 → ℂ) : Torus.D 3 :=
  fc (D.indicator f)

variable {f : X 3 → ℂ} {z : Torus.D 3}

lemma bdDom (hf : Continuous f) : (tor 3).Bd 0 (fcDom D f) (wgt * norm2 (vol D) f) := by
  have m := (memLp_μ hf 2).indicator (domMeas hd)
  rw [← area hd, norm2, ← norm_fc m]
  exact (has_fc m).bd

lemma fcDom_eqIn (hf : Continuous f) : EqIn (fc f) (fcDom D f) D := by
  have m := integrable_μ hf
  refine (eqIn_fc_iff m (m.indicator (domMeas hd))).mpr ?_
  filter_upwards [ae_cube 3] with x hx hx'
  have g : x ∈ D := (orbit_inter_cube (domCube hd)).subset ⟨orbit_mono interior_subset hx', hx⟩
  rw [indicator_of_mem g]

lemma fcDom_eq (hf : Continuous f) (hs : ∀ x, x ∉ orbit D → f x = 0) :
    fc f = fcDom D f := by
  have m := integrable_μ hf
  refine (fc_eq_iff m (m.indicator (domMeas hd))).mpr ?_
  filter_upwards [ae_cube 3] with x hx
  by_cases g : x ∈ D
  · rw [indicator_of_mem g]
  rw [indicator_of_notMem g]
  exact hs x (fun h => g ((orbit_inter_cube (domCube hd)).subset ⟨h, hx⟩))

lemma localL2 (hf : Continuous f) (hz : (tor 3).Has 0 z) (e : EqIn (fc f) z D) :
    norm2 (vol D) f ≤ wgt⁻¹ * (tor 3).norm 0 z := by
  rw [le_inv_mul_iff₀ wgt_pos, ← area hd, ← norm_reprD hz]
  rw [← fc_reprD hz] at e
  refine norm2_mono_ae (memLp_reprD z) ?_
  filter_upwards [(eqIn_fc_iff (integrable_μ hf) (integrable_reprD z)).mp e, ae_inner hd]
    with x hx hx'
  by_cases g : x ∈ D
  · rw [indicator_of_mem g, hx (interior_subset_cell _ (hx' g))]
  · rw [indicator_of_notMem g, norm_zero]
    exact norm_nonneg _

end

variable {E : Type} [NormedAddCommGroup E]

lemma pi_l2 (hd : CylDomain D) {f : X 3 → ι → E} (hf : Continuous f)
    {C : ℝ} (h : ∀ i, norm2 (vol D) (fun x => f x i) ≤ C) :
    norm2 (vol D) f ≤ Fintype.card ι * C := by
  let q (i : ι) (x) := ‖f x i‖
  have c (i) : Continuous (q i) := by unfold q; fun_prop
  calc
    _ ≤ norm2 (vol D) (fun x => ∑ i, q i x) := by
      refine norm2_mono_real (memLp_compact hd.compact (by fun_prop)) ?_
      exact fun x => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
        fun i => Finset.single_le_sum (f := (q · x)) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := by
      refine (norm2_sum_le' (fun i _ => memLp_compact hd.compact (c i).continuousOn)).trans ?_
      simpa [q] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma real_l2 {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    norm2 μ (fun x => (f x : ℂ)) = norm2 μ f := by simp [norm2]

lemma bd_jet {x : State ι} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j i, (tor 3).Bd 0 (x.jet j i) C) :
    (Y ι).Bd 1 x (2 * Fintype.card ι * (2 * C)) := by
  refine Y.bd (fun i => ?_) (fun i => ?_)
  · have b := bd_of_dp_uniform (u := x.1 i) (h none i) (fun j => h (some j.succ) i)
    have eq : Real.sqrt (↑(3 : ℕ) + 1) = 2 := by
      rw [show (↑(3 : ℕ) + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rwa [zero_add, eq] at b
  · rw [sub_self]
    exact (h (some 0) i).mono (by linarith only [hC])

abbrev phys (h : X 4 → ι → ℝ) := jet h (pd 0 h)

variable {h H : X 4 → ι → ℝ}

lemma phys_cont {S : Set (X 4)} (hh : COn 2 h S) : ContinuousOn (phys h) S :=
  (jet2_cont hh).fst

lemma TorField.phys_jet (hh : TorField 2 t u h) (hr : r ∈ Icc t u) (j i) :
    (path h r).jet j i = fcr (fun x => slice (phys h) r x j i) :=
  state_jet (v := StableAttractors.pd 0 h) (hh.lower (by decide)).cd hr (hh.per r hr) j i

def costA (ι : Type) [Fintype ι] : ℝ :=
  Fintype.card (Option (Fin 4)) * (Fintype.card ι * wgt⁻¹)

def costB (ι : Type) [Fintype ι] : ℝ :=
  2 * Fintype.card ι * (2 * wgt)

lemma costA_nn : 0 ≤ costA ι := by have := wgt_pos; unfold costA; positivity

lemma TorField.local_phys (hd : CylDomain D) (hh : TorField 2 t u h) (hr : r ∈ Icc t u)
    {x : State ι} (hx : (Y ι).Has 1 x) (e : (path h r).EqIn x D) :
    norm2 (vol D) (slice (phys h) r) ≤ costA ι * (Y ι).norm 1 x := by
  have c := slice_cont (phys_cont hh.cd) hr
  rw [costA, mul_assoc, mul_assoc]
  refine pi_l2 hd c (fun j => pi_l2 hd (by fun_prop) (fun i => ?_))
  have ej := jet_eqIn e j i
  rw [hh.phys_jet hr] at ej
  rw [← real_l2]
  refine (localL2 hd (by fun_prop) (jet_has le_rfl hx j i) ej).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr wgt_pos.le))
  simpa only [sub_self] using (hx.bd.jet j i).norm_le

lemma TorField.bd_phys (hd : CylDomain D) (hh : TorField 2 t u h) (hr : r ∈ Icc t u)
    (hs : Supported .supp D t u h) :
    (Y ι).norm 1 (path h r) ≤ costB ι * norm2 (vol D) (slice (phys h) r) := by
  have c := slice_cont (phys_cont hh.cd) hr
  have w := wgt_pos
  rw [costB, mul_assoc (2*_), mul_assoc 2 wgt]
  refine (bd_jet (by positivity) (fun j i => ?_)).norm_le
  let f (x) : ℂ := slice (phys h) r x j i
  have cf : Continuous f := by unfold f; fun_prop
  have sf (x) (hx : x ∉ orbit D) : f x = 0 := by
    have z := hh.jet_zero hs hd rfl (slab_cons hr x) (by simpa)
    simpa only [Prod.fst_zero, Pi.zero_apply, Complex.ofReal_zero] using!
      congrArg (fun q => (q.1 j i : ℂ)) z
  rw [hh.phys_jet hr]
  change (tor 3).Bd 0 (fc f) _
  rw [fcDom_eq hd cf sf]
  refine (bdDom hd cf).mono (mul_le_mul_of_nonneg_left ?_ w.le)
  refine norm2_mono (memLp_compact hd.compact c.continuousOn) fun x => ?_
  unfold f
  rw [Complex.norm_real]
  exact (norm_le_pi_norm _ i).trans (norm_le_pi_norm _ j)

namespace Model
variable (hh : Model 2 bc D t u h H) (hr : r ∈ Icc t u)
include hh hr

lemma phys_eq : norm2 (vol D) (slice (phys h) r) = norm2 (vol D) (slice (phys H) r) :=
  norm2_congr_ae ((ae_restrict_mem (domMeas hh.domain)).mono fun _ hx =>
    congrArg Prod.fst (jet2_ext fun _ hw => hh.pds_eq (by exact_mod_cast hw) (cyl_cons hr hx)))

lemma phys_le : norm2 (vol D) (slice (phys h) r) ≤
    costA ι * (Y ι).norm 1 (cylTrace bc D h r) := by
  have p := hh.path_trace_pair hr
  rw [hh.phys_eq hr]
  exact hh.toTorField.local_phys hh.domain hr p.right (p.coeff hh.domain)

lemma trace_le (e : bc = .supp) :
    (Y ι).norm 1 (cylTrace bc D h r) ≤ costB ι * norm2 (vol D) (slice (phys h) r) := by
  subst bc
  rw [hh.phys_eq hr, ← (hh.path_trace_pair hr).eq]
  exact hh.toTorField.bd_phys hh.domain hr hh.support

end Model

/-- Projected forcing load controlled in terms of physical L² *on the domain*.
Use zero extension even in the outflow case; the load involves no spatial derivative. -/
lemma cut_payload (hd : CylDomain D) {C : ℝ}
    (op : (Y ι).Op 1 (Y ι) 1 (bc.cut D) C)
    (s : OnSlice bc D 1 0 (slice h r)) :
    (Y ι).norm 1 (bc.cut D (LF.load h r)) ≤
      C * (2 * Fintype.card ι * wgt) * norm2 (vol D) (slice h r) := by
  let f i x : ℂ := slice h r x i
  have c := s.snd
  have cf i : Continuous (f i) := by unfold f; fun_prop
  let z : State ι := (0, fun i => fcDom D (f i))
  have w := wgt_pos
  have bd : (Y ι).Bd 1 z (2 * Fintype.card ι * (wgt * norm2 (vol D) (slice h r))) := by
    refine Y.bd (fun _ => (HScale.bd_zero ..).mono (by positivity)) (fun i => ?_)
    rw [sub_self]
    refine (bdDom hd (cf i)).mono (mul_le_mul_of_nonneg_left ?_ w.le)
    refine norm2_mono (memLp_compact hd.compact c.continuousOn) fun x => ?_
    unfold f
    rw [Complex.norm_real]
    exact norm_le_pi_norm _ i
  have e : bc.cut D (LF.load h r) = bc.cut D z := by
    cases bc
    · have g := s.has.reg
      rw [payload] at g
      exact (Boundary.out_eq_iff hd.cover_ok g bd.has.reg).mpr
        ⟨fun _ => .refl _ _, fun i => fcDom_eqIn hd (cf i)⟩
    · refine congrArg _ (Prod.ext rfl (funext fun i => fcDom_eq hd (cf i) (fun x hx => ?_)))
      simp [(s.supp rfl x hx).2]
  rw [e, mul_assoc, mul_assoc (2*_)]
  exact (op.bd bd).norm_le

abbrev timeVol (t u : ℝ) := volume.restrict (Icc t u)
abbrev cylVol (D : Set (X 3)) (t u : ℝ) := volume.restrict (cyl D t u)

lemma measure_cyl (hd : CylDomain D) (t u : ℝ) :
    MeasurePreserving (fun v : ℝ × X 3 => X.cons v.1 v.2) ((timeVol t u).prod (vol D))
      (cylVol D t u) := by
  rw [timeVol, vol, Measure.prod_restrict,
    show Icc t u ×ˢ D = (fun v : ℝ × X 3 => X.cons v.1 v.2) ⁻¹' cyl D t u by ext; simp [cyl]]
  exact (volume_cons 3).restrict_preimage (hd.compact_cyl t u).measurableSet

lemma slice_l2 (hd : CylDomain D) {f : X 4 → E} (hf : ContinuousOn f (cyl D t u)) :
    norm2 (cylVol D t u) f = norm2 (timeVol t u) (fun r => norm2 (vol D) (slice f r)) ∧
    MemLp (fun r => norm2 (vol D) (slice f r)) 2 (timeVol t u) := by
  have m := measure_cyl hd t u
  have l := memLp_compact (μ := volume) (p := 2) (hd.compact_cyl t u) hf
  have p := l.comp_measurePreserving m
  refine ⟨(norm2_comp m l.aestronglyMeasurable).symm.trans (norm2_prod p), ?_⟩
  have i := (norm2_int_sq p).integral_prod_left
  have a : AEStronglyMeasurable (fun r => norm2 (vol D) (slice f r)) (timeVol t u) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable i.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq a).mpr ?_
  simp only [norm2_sq]
  exact i

abbrev gain (t u : ℝ) := Real.sqrt ((timeVol t u).real univ)

lemma cyl_l2_of_sup (hd : CylDomain D) {f : X 4 → E} (hf : ContinuousOn f (cyl D t u))
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ r ∈ Icc t u, norm2 (vol D) (slice f r) ≤ C) :
    norm2 (cylVol D t u) f ≤ gain t u * C := by
  rw [(slice_l2 hd hf).1]
  refine (norm2_mono_ae (memLp_const C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (norm2_nonneg _ _), Real.norm_of_nonneg hc] using h r hr
  · rw [norm2_const, Real.norm_of_nonneg hc]

lemma cyl_mass (hd : CylDomain D) {f : X 4 → E} (hf : ContinuousOn f (cyl D t u))
    {g : ℝ → State ι} (hg : (Y ι).Intble 1 g (timeVol t u)) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r ∈ Icc t u, (Y ι).norm 1 (g r) ≤ C * norm2 (vol D) (slice f r)) :
    (Y ι).Mass 1 g (timeVol t u) (gain t u * C * norm2 (cylVol D t u) f) := by
  obtain ⟨e, m⟩ := slice_l2 hd hf
  have cs := integral_norm_mul_le_norm2 (memLp_const C) m
  simp only [norm2_const, Real.norm_of_nonneg hc, Real.norm_of_nonneg (norm2_nonneg _ _)] at cs
  rw [e]
  refine ⟨hg, (integral_mono_ae hg.2 ((m.integrable (by simp)).const_mul C)
    ((ae_restrict_mem measurableSet_Icc).mono h)).trans cs⟩

end FIR
open FIR

namespace LinearBlock
variable {b c : LinearBlock ι} {k : ℕ} {h H : X 4 → ι → ℝ}

lemma Lift.payload_mass (hl : Lift k bc D t u b c) (m : Model 2 bc D t u h H)
    {C : ℝ} (op : (Y ι).Op 1 (Y ι) 1 (bc.cut D) C) :
    (Y ι).Mass 1 (fun r => bc.cut D (LF.load (c.resid H) r)) (timeVol t u)
      (gain t u * (C * (2 * Fintype.card ι * wgt)) * norm2 (cylVol D t u) (b.resid h)) := by
  have hd := m.domain
  have w := wgt_pos
  have co := op.nonneg
  refine cyl_mass hd (hl.problem.toValid.cont_resid m.reg.smooth)
    (op.intble (hl.int_resid m.toTorField)) (by positivity) (fun p hp => ?_)
  rw [norm2_congr_ae (μ := vol D) (f := slice (b.resid h) p) (g := slice (c.resid H) p)
    ((ae_restrict_mem (domMeas hd)).mono fun _ hx => m.resid hl (cyl_cons hp hx))]
  exact cut_payload hd op (hl.payload_resid m hp)

/-- Energy estimate on the cylinder: feed the compressed initial trace and
compressed residual load into the torus evolution, then compress again.
The physical L² jet is controlled by the resulting trace; no norms of
extensions appear on the RHS. -/
lemma energy_estimate (hd : CylDomain D) (htu : t < u) (bc : Boundary)
    (ι : Type) [Fintype ι] (E : ℝ) :
    ∃ K > 0, ∀ {k} {b c : LinearBlock ι}, Lift k bc D t u b c → c.TorBounds t u 1 E →
      ∀ {h}, CylReg 2 bc D t u h → ∀ r ∈ Icc t u,
        (Y ι).norm 1 (cylTrace bc D h r) + norm2 (cylVol D t u) (phys h) ≤
        K * ((Y ι).norm 1 (cylTrace bc D h t) + norm2 (cylVol D t u) (b.resid h)) := by
  obtain ⟨C, op⟩ := hd.cut_bd bc ι 1
  have co := op.nonneg
  have a := costA_nn (ι := ι)
  have gn : 0 ≤ gain t u := Real.sqrt_nonneg _
  have e := TorBounds.cost_pos ι E
  let R := gain t u * (C * (2 * Fintype.card ι * wgt))
  let S := max 1 (C * TorBounds.cost ι E * max 1 R)
  have s0 : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨S + gain t u * (costA ι * S), by positivity, ?_⟩
  intro k b c hl hb h hh r hr
  obtain ⟨H, m⟩ := hh.model₂ hd htu
  have hf := hl.payload_mass m op
  let x := cylTrace bc D h t
  let M := (Y ι).norm 1 x
  let N := norm2 (cylVol D t u) (b.resid h)
  have m0 : 0 ≤ M := (Y ι).norm_nonneg ..
  have n0 : 0 ≤ N := norm2_nonneg ..
  have hx : (Y ι).Has 1 x := hh.has hd htu hb.left
  have g (p) (hp : p ∈ Icc t u) : (Y ι).norm 1 (cylTrace bc D h p) ≤ S * (M + N) := by
    rw [hl.trace_forced m hf.intble ?_ hp]
    swap
    · intro q hq; rw [← payload]; exact (hl.payload_resid m hq).project hd
    refine (op.bd (hb.run hx.bd hf hp)).norm_le.trans ?_
    rw [← mul_assoc C]
    simpa only [one_mul] using linear_cost (P := 1) (Q := R) (mul_nonneg co e.le) m0 n0 1
  rw [add_mul]
  refine add_le_add (g r hr) ?_
  rw [mul_assoc, mul_assoc (costA ι)]
  exact cyl_l2_of_sup hd (phys_cont hh.smooth) (show 0 ≤ costA ι * (S * (M + N)) by positivity)
    (fun p hp => (m.phys_le hp).trans (mul_le_mul_of_nonneg_left (g p hp) a))

end LinearBlock

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
