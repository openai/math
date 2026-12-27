module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Instances
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Joint
public import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Covariance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Separation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Marginal

/-!
# One display of the primitive spectrum

A convenient wrapper for the primitive spectrum results as used in clock normalization.
Fix one probing pair, and in particular the phase `g` of one cell, so
one fixed family of prediction regions. We need just the operators on `X`
returned by these probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Timepiece Comb
open SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

namespace Tempo

variable {p : Nat.Primes}

section

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

def sign (g : Comb.Phase p) (Z : Probe) (b : Bool) : Set (Comb.Phase p) :=
  {q | q - g ∈ Z.region p b}

theorem open_sign (g : Comb.Phase p) (Z : Probe) (b) : IsOpen (sign g Z b) :=
  (Z.isOpen_region p b).preimage (continuous_id'.sub continuous_const)

theorem separates (g : Comb.Phase p) {q q' : Comb.Phase p} (h : q ≠ q') :
    ∃ Z, q ∈ sign g Z false ∧ q' ∈ sign g Z true :=
  Probe.exists_separating (sub_left_injective.ne h)

def Display (S : Spin len p X) (g : Comb.Phase p) (z : Probe → End X) : Prop :=
  ∀ Z, S.Reads (z Z) (sign g Z)

variable {S : Spin len p X} {g : Comb.Phase p} {z : Probe → End X}

def delay (S : Spin len p X) (a : Comb.Phase p) :=
  S.push (fun q => q - a) (measurable_id.sub_const a)

theorem Display.delay {a : Comb.Phase p} (h : Display S (g+a) z) :
    Display (delay S a) g z := by
  intro Z
  refine Spin.Reads.push _ _ ?_ (fun _ => (open_sign _ _ _).measurableSet)
  suffices (fun b => (fun q => q - a) ⁻¹' (sign g Z b)) = sign (g+a) Z from
    this.symm ▸ h Z
  ext b q
  change q - a - g ∈ Z.region p b ↔ q - (g + a) ∈ Z.region p b
  rw [add_comm, sub_add_eq_sub_sub]

variable [Length.Complete C]

theorem Display.intertwines (hz : Display S g z)
    {T : Spin len p Y} {w : Probe → End Y} (hw : Display T g w)
    (f : X ⟶ Y) (h : ∀ Z, (z Z).coeHom ≫ f = f ≫ (w Z).coeHom) :
    S.toEvents.Intertwines T.toEvents f :=
  determinacy p S T f fun _ _ ne => by
    obtain ⟨Z,hx,hy⟩ := separates g ne
    exact ⟨_, open_sign g Z, ⟨false,hx,hy⟩, _, _, hz Z, hw Z, h Z⟩

theorem Display.slide (hz : Display S g z)
    {T : Spin len p X} {w : Probe → End X} (hw : Display T g w)
    (f : End X) (h : ∀ Z, z Z * f = f * w Z) (U) :
    S.proj U * f = f * T.proj U :=
  (hw.intertwines hz f.coeHom (fun Z => (h Z).symm) U).symm

theorem Display.commute (hz : Display S g z)
    (f : End X) (h : ∀ Z, Commute f (z Z)) (U) :
    Commute f (S.proj U) :=
  (hz.slide hz f (fun Z => (h Z).symm.eq) U).symm

theorem Display.unique (hz : Display S g z) {T : Spin len p X} (hw : Display T g z) :
    S = T := by
  apply Spin.ext
  intro U
  simpa using hz.slide hw 1 (by simp) U

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The spectral coordinate `f` (with respect to a background event system).
Additionally the probes of this display respect all background projections. -/
structure Face (E : Events Ω (End X)) (f : Ω → Comb.Phase p)
    (S : Spin len p X) (g : Comb.Phase p) (z : Probe → End X) : Prop where
  display : Display S g z
  proj (U) : MeasurableSet U → S.proj U = E (f ⁻¹' U)
  commutes (Z) : E.CommutesWith (z Z)

/-- Locally on the time axis we can compare to a corresponding delayed display
of `S₀`, recovering the spectrum in this display. -/
theorem Display.expose (hz : Display S g z)
    {S₀ : Spin len p X}
    (E : Events (Ω × Comb.Phase p) (End X)) (hc : E.IsCountablyAdditive)
    (he : E.snd = S₀.toEvents)
    (a : Ω → Comb.Phase p) (ha : Measurable a)
    (h : ∀ᶠ t in E.fst.localFilter, ∃ b w,
      (∀ x ∈ t.s, a x = b) ∧ Display S₀ (g+b) w ∧
      (∀ Z, E.fst.CommutesWith (w Z)) ∧
      (∀ Z, z Z * E.fst t.s = E.fst t.s * w Z)) :
    Face E (fun x => x.2 - a x.1) S g z := by
  refine ⟨hz, ?_, ?_⟩
  · intro U hU
    apply hc.fst.eq_of_local
    filter_upwards [h] with t ht
    obtain ⟨b,w,hb,dw,_,eq⟩ := ht
    rw [hz.slide dw.delay _ eq, Tempo.delay, Spin.push_proj _ _ _ hU]
    change _ * S₀.toEvents _ = _
    have hm : MeasurableSet ((fun q => q - b) ⁻¹' U) := (measurable_id.sub_const b) hU
    have hm' : MeasurableSet ((fun x : Ω × Comb.Phase p => x.2 - a x.1) ⁻¹' U) :=
      (measurable_snd.sub (ha.comp measurable_fst)) hU
    rw [← he, E.snd_apply hm, E.fst_apply t.meas,
      ← E.inter (measurable_fst t.meas) (measurable_snd hm),
      ← E.inter hm' (measurable_fst t.meas), Set.inter_comm]
    congr 1
    ext x
    constructor
    · exact fun hx => ⟨show x.2 - a x.1 ∈ U by rw [hb x.1 hx.2]; exact hx.1, hx.2⟩
    · exact fun hx => ⟨show x.2 - b ∈ U by rw [← hb x.1 hx.2]; exact hx.1, hx.2⟩
  · intro Z U
    apply hc.fst.eq_of_local
    filter_upwards [h] with t ht
    obtain ⟨b,w,_,dw,cw,eq⟩ := ht
    have cs : E.snd.CommutesWith (w Z) := by
      rw [he]; exact fun _ => ((dw Z).1 _).symm
    rw [mul_assoc, mul_assoc, (E.commutes_fst ..).eq,
      ← mul_assoc (z Z), eq, mul_assoc, ← mul_assoc, (E.commutes_fst ..).eq, mul_assoc,
      (hc.commutesWith_prod (cw Z) cs U).eq]

variable {E : Events Ω (End X)}

/-- Invertibility on a joint piece with a fixed prediction. Written as carrying the piece onto
itself; equal finite length gives invertibility. We only need one of the two bits. -/
private theorem Face.invertible {f : Ω → Comb.Phase p} (h : Face E f S g z)
    (hf : Measurable f) (Z : Probe) {U} (hm : MeasurableSet U)
    (hs : U ≤ᶠ[E.ae] f ⁻¹' sign g Z true) :
    (E.obj U).push (z Z).coeHom = E.obj U := by
  apply push_eq_self_of_le_stableIm
  · exact ((Events.intertwines_iff_commutesWith _ _).mpr
      (h.commutes Z)).push_le U
  · have hmeas := (open_sign g Z true).measurableSet
    apply ((E.obj_le_iff_eventuallyLE hm (hf hmeas)).mpr hs).trans
    apply le_trans (congrArg (fun u : End X => imageSubobject u.coeHom) (h.proj _ hmeas).symm).le
    apply (show S.toEvents.obj _ ≤ _ from ((h.display Z).screens _ hmeas).1).trans
    have t := stableKer_le_stableIm_one_sub (1 - z Z)
    rw [sub_sub_cancel] at t
    exact t

/-- Uniform changes, with rank convergence of probes, carry the spectral coordinate to
the corresponding one in the limit. This includes both forcing point normalization by
spectral rephasing, and using point normalization to identify the intrinsic origin. -/
theorem Display.limit (hz : Display S g z)
    (hc : E.IsCountablyAdditive)
    (f : Ω → Comb.Phase p) (hf : Measurable f)
    (F : ℕ → Ω → Comb.Phase p) (hF : ∀ i, Measurable (F i))
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ x in E.ae, dist (F i x) (f x) < ε)
    (w : ℕ → Probe → End X)
    (hex : ∀ i, ∃ T : Spin len p X, Face E (F i) T g (w i))
    (hw : ∀ Z, Tendsto (fun i => w i Z) atTop (𝓝 (z Z))) :
    Face E f S g z := by
  choose T hT using hex
  refine ⟨hz, ?_, ?_⟩
  · suffices (E.push f hf).Intertwines S.toEvents (𝟙 X) by
      intro U hU
      have := this U
      rw [Category.comp_id, Category.id_comp, E.push_apply _ _ hU] at this
      exact this.symm
    apply Events.intertwines_of_local (hc.push _ _) S.isCountablyAdditive
    intro q r ne
    obtain ⟨Z, hr, hq⟩ := separates g ne.symm
    obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp (open_sign _ _ _) _ hq
    refine ⟨_, _, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd), open_sign _ _ _, hr, ?_⟩
    rw [Subobject.push_id]
    apply le_trans (congrArg (fun u : End X => imageSubobject u.coeHom)
      (E.push_apply _ _ Metric.isOpen_ball.measurableSet)).le
    apply le_trans _ ((hz Z).screens false (open_sign _ _ _).measurableSet).2
    let U := f ⁻¹' Metric.ball q (d / 2)
    have hi : ∀ᶠ i in atTop,
        (E.obj U).push (w i Z).coeHom = E.obj U := by
      filter_upwards [happrox _ (half_pos hd)] with i h
      apply (hT i).invertible (hF i) _
      · exact hf Metric.isOpen_ball.measurableSet
      filter_upwards [h] with x hx hx'
      exact hs (lt_of_le_of_lt (dist_triangle _ (f x) _)
        ((add_lt_add hx hx').trans_eq (add_halves _)))
    have cg : Continuous (fun z' : End X => (E.obj U).push z'.coeHom) :=
      RankMetric.continuous_push_pair.comp
        ((show Continuous (fun z' : End X => z'.coeHom) from continuous_id).prodMk
          continuous_const)
    exact le_stableIm (tendsto_nhds_unique (((cg.tendsto _).comp (hw Z)).congr' hi)
      tendsto_const_nhds).ge
  · intro Z U
    exact tendsto_nhds_unique ((tendsto_const_nhds.mul (hw Z)).congr'
      (Eventually.of_forall fun i => ((hT i).commutes Z U).eq))
      ((hw Z).mul tendsto_const_nhds)

/-!
## The time interval

Abstract covariance law of the recovered phase under rephasing by a
time variable. Deductions under this law for normalization.
-/

end

def arc (p : Nat.Primes) := Set.Ico (0 : ℝ) (Real.log (p : ℝ))

def start (d : Comb.Phase p) (t : ℝ) : Comb.Phase p := d + ↑t

def solve (d q : Comb.Phase p) : ℝ :=
  (AddCircle.equivIco _ 0 (q - d)).val

def elapsed (p) (x : ℝ × Comb.Phase p) : Comb.Phase p := x.2 - ↑x.1

theorem solve_start (d : Comb.Phase p) {t : ℝ} (ht : t ∈ arc p) :
    solve d (start d t) = t := by
  have : t ∈ Set.Ico 0 (0 + Real.log (p : ℝ)) := by simpa [arc] using ht
  rw [solve,start,add_sub_cancel_left,AddCircle.equivIco_coe_eq this]

theorem start_measurable (d : Comb.Phase p) : Measurable (start d) :=
  measurable_const.add (AddCircle.continuous_mk' _).measurable

theorem solve_measurable (d : Comb.Phase p) : Measurable (solve d) :=
  measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco _ 0).measurable.comp (measurable_id.sub_const _))

theorem elapsed_measurable : Measurable (elapsed p) :=
  measurable_snd.sub ((AddCircle.continuous_mk' _).measurable.comp measurable_fst)

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

/-- Shift law. Clock on the fundamental arc, starting spectrum,
and spectrum after rephasing. -/
def Shift (T : Events ℝ (End X)) (S D : Spin len p X) : Prop :=
  T (arc p) = 1 ∧ ∃ E : Events (ℝ × Comb.Phase p) (End X), E.IsCountablyAdditive ∧
    E.fst = T ∧ E.snd = S.toEvents ∧ E.push _ elapsed_measurable = D.toEvents

variable {T : Events ℝ (End X)} {S D : Spin len p X}

theorem Shift.normal_iff (h : Shift T S D) (d) :
    D.proj {d} = 1 ↔ S.toEvents = T.push _ (start_measurable d) := by
  obtain ⟨_, E, hc, h₁, h₂, e⟩ := h
  have hm := measurableSet_singleton d
  change D.toEvents _ = _ ↔ _
  rw [← h₁, ← h₂, Events.fst, Events.snd, Events.push_push,
    hc.push_eq_iff, ← e, Events.push_apply _ _ _ hm,
    ← E.mem_ae_iff (elapsed_measurable hm)]
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_iff_eq_add)

theorem Shift.resolve (h : Shift T S D) {d} (hd : D.proj {d} = 1) :
    S.toEvents.push _ (solve_measurable d) = T := by
  rw [(h.normal_iff _).mp hd, Events.push_push]
  exact (T.push_congr _ measurable_id (by
    filter_upwards [(T.mem_ae_iff measurableSet_Ico).mpr h.1] with t ht using solve_start _ ht)).trans
    T.push_id

variable [Length.Complete C]

open MeasureTheory

/-- Obtain the shift law using finite steps and probe readings.

Use one display (arbitrary cell phase `g`) on the rephased side.
On each clock piece in a step we read the probes from a correspondingly
turned display on the starting side.
-/
theorem shift_of_steps (hc : T.IsCountablyAdditive) (ht : T (arc p) = 1)
    {g : Comb.Phase p}
    (r : ℝ → Probe → End X)
    (hr : ∀ a : ℝ, Display S (g + ↑a) (r a))
    (cr : ∀ a Z, T.CommutesWith (r a Z))
    {z : Probe → End X} (hz : Display D g z)
    (w : ℕ → Probe → End X)
    (hw : ∀ Z, Tendsto (fun i => w i Z) atTop (𝓝 (z Z)))
    (hex : ∀ i, ∃ D' : Spin len p X, Display D' g (w i))
    (v : ℕ → SimpleFunc ℝ ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ arc p, dist (v i t) t < ε)
    (hstep : ∀ i a U, (∀ t ∈ U, v i t = a) →
      ∀ Z, w i Z * T U = T U * r a Z) :
    Shift T S D := by
  obtain ⟨E, hE, h₁, h₂⟩ := Events.exists_joint₂ hc S.isCountablyAdditive
    (fun U V => (hr 0).commute _ (fun Z => cr _ Z U) V)
  refine ⟨ht, E, hE, h₁, h₂, ?_⟩
  have ha : ∀ᶠ x in E.ae, x.1 ∈ arc p :=
    (E.mem_ae_iff (measurable_fst measurableSet_Ico)).mpr
      ((E.fst_apply measurableSet_Ico).symm.trans (by rw [h₁]; exact ht))
  suffices f : Face E (elapsed p) D g z from
    Events.ext fun U h => (E.push_apply _ _ h).trans (f.proj U h).symm
  let s i (t : ℝ) := (v i t : Comb.Phase p)
  have hs i : Measurable (s i) :=
    (AddCircle.continuous_mk' _).measurable.comp (v i).measurable
  refine hz.limit hE _ elapsed_measurable (fun i x => x.2 - s i x.1)
    (fun i => measurable_snd.sub ((hs i).comp measurable_fst)) ?_ w ?_ hw
  · intro ε hε
    filter_upwards [hv ε hε] with i hi
    filter_upwards [ha] with x hx
    refine lt_of_le_of_lt ?_ (hi x.1 hx)
    rw [elapsed, dist_sub_left, dist_eq_norm_sub, dist_eq_norm_sub]
    dsimp [s]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  · intro i
    obtain ⟨D', d⟩ := hex i
    refine ⟨_, d.expose E hE h₂ _ (hs i) ?_⟩
    rw [h₁]
    let := (v i).finite_range.fintype
    apply T.eventually_local (fun a : Set.range (v i) => (v i).measurableSet_fiber a.val)
    · exact Eventually.of_forall fun x => Set.mem_iUnion.mpr ⟨⟨_,x,rfl⟩, rfl⟩
    · intro a t h
      refine ⟨_, _, fun x hx => ?_, hr a.val, cr a.val, hstep i a.val _ (fun _ hx => h hx)⟩
      exact congrArg (fun x : ℝ => (x : Comb.Phase p)) (h hx)

end Tempo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
