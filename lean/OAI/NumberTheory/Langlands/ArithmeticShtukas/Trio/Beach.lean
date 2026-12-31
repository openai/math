module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Pivot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Border.ConeTrial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.MaskFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# A ribbon profile has spotted fiber
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve _root_.Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

open Border _root_.MeasureTheory

variable [HavePrior]

open TimeGroup in
private lemma period : HasPeriod (stab c.T.K c.χ) c.d.P := by
  have hp : (FinPlace.ratEquiv.symm c.d.p).p = c.d.p := FinPlace.ratEquiv.apply_symm_apply _
  have h := c.χ.hasPeriod_stab
  rw [c.label, Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat, hp] at h
  exact h

namespace Ribbon
variable {c} (r : c.Ribbon)

def beach : Set c.lvl.CompactPt :=
  {y | ∃ z ∈ r.b.cell, z • c.χ = y}

lemma beach_spot {a} (ha : 0 < a) :
    (r.b.layer a).fiber c.χ = Arc.spot r.beach (c.d.P*a) := by
  funext y
  unfold Arc.spot
  by_cases hy : y ∈ r.beach
  · rw [Set.indicator_of_mem hy]
    obtain ⟨z,hz,rfl⟩ := hy
    rw [← r.b.bar ha, Box.fiber_bar _ _ c.period, r.b.bar, r.b.inside ha.le hz]
    · change r.b.δ - 0 ≤ _
      rw [sub_zero]
      exact r.narrow.le
    · rintro ⟨t,g⟩ h (rfl : t = 1) k
      refine (r.stable g (c.d.mem_good ?_) k).symm
      rw [MotionEval.stab_eq]
      exact h
    · exact (r.b.mem.mp hz).1
  rw [Set.indicator_of_notMem hy]
  by_contra h
  obtain ⟨z,hz,rfl⟩ := Profile.fiber_support _ _ h
  exact hz (r.b.outside (fun e => hy ⟨z,e,rfl⟩) _)

lemma beach_one :
    (r.b.layer 1).fiber c.χ = Arc.spot r.beach c.d.P := by
  rw [r.beach_spot one_pos,mul_one]

lemma whole : r.Whole := by
  refine .of_forall fun y => ?_
  change (r.b.layer 1).fiber c.χ y = 0 ∨ (r.b.layer 1).fiber c.χ y = c.d.P
  rw [r.beach_one,Arc.spot]
  by_cases h : y ∈ r.beach
  · right; exact Set.indicator_of_mem h _
  · left; exact Set.indicator_of_notMem h _

lemma beach_meas : MeasurableSet r.beach := by
  convert (r.b.layer 1).fiber_measurable c.χ (measurableSet_singleton c.d.P) using 1
  rw [r.beach_one,Arc.spot]
  ext y
  change _ ↔ _ = c.d.P
  by_cases h : y ∈ r.beach
  · rw [Set.indicator_of_mem h]; exact iff_of_true h rfl
  · rw [Set.indicator_of_notMem h]; exact iff_of_false h c.d.P_pos.ne

end Ribbon

abbrev ocean := c.lvl.compactLaw (some c.d.p)
abbrev arc := c.tape.arc (some c.d.p)
abbrev arcLaws := c.tape.arcLaws (some c.d.p)

namespace Ribbon
variable {c} (r : c.Ribbon)

lemma shore : c.ocean.real r.beach * c.d.P = r.b.mass := by
  have h := c.χ.integral_fiber (r.b.layer 1)
  rw [c.label,r.beach_one,Arc.integral_spot _ r.beach_meas,r.b.layer_mass,
    max_eq_right zero_le_one,one_mul] at h
  exact h

lemma shore_pos : 0 < c.ocean.real r.beach :=
  pos_of_mul_pos_left (r.shore.symm ▸ r.b.mass_pos) c.d.P_pos.le

lemma fits {a : ℝ} (ha : 0 < a) :
    c.ocean.real r.beach * (c.d.P*a) = (r.panel a).size := by
  change _ = (r.b.layer a).mass
  rw [← mul_assoc,r.shore,r.b.layer_mass,max_eq_right ha.le,mul_comm]

lemma shows {a : ℝ} (ha : 0 < a) :
    c.arc.Shows c.ocean (r.panel a).size (Arc.spot r.beach (c.d.P*a)) (fun y => y.read) :=
  c.arcLaws.shows (Arc.spot_endDate r.beach_meas
    (ENNReal.toReal_pos_iff.mp r.shore_pos).2 (mul_pos c.d.P_pos ha).le (r.fits ha).le)

abbrev rim (a) (x : c.S.pred X) :=
  c.residue ((r.panel a).jet (r.panel a).size x)

lemma crest {a} (ha : 0 < a) (x : c.S.pred X) :
    r.rim a x = c.arc.wCut (r.panel a).size (Arc.spot r.beach (c.d.P*a)) x := by
  rw [← r.beach_spot ha]
  exact c.arcLaws.jet (f := (r.panel a).f) le_rfl c.label x

end Ribbon

variable {c} {I : Type} {U : UFrame I} {r : I → c.Ribbon}

abbrev Focus (U : UFrame I) (r : I → c.Ribbon) :=
  Border.Focus c.d.good U (fun i => (r i).b)

lemma warmBeach (h : Focus U r)
    {O : Set c.lvl.CompactPt} (ho : IsOpen O)
    (hh : ∀ g ∈ c.d.good, ((1,g) : c.T.Z) • c.χ ∈ O) :
    ∀ᶠ i in U.f, (r i).beach ⊆ O := by
  let f : c.T.Z × c.T.K → c.lvl.CompactPt :=
    fun p => (p.1 * (1,p.2)) • c.χ
  have hf : Continuous f := by fun_prop
  have hsub : ({1} : Set c.T.Z) ×ˢ (c.d.good : Set c.T.K) ⊆ f ⁻¹' O := by
    rintro ⟨_,g⟩ ⟨rfl,hg⟩
    change (1 * ((1,g) : c.T.Z)) • c.χ ∈ O
    rw [one_mul]
    exact hh g hg
  obtain ⟨A,B,ha,_,ha',hb',hprod⟩ := generalized_tube_lemma
    isCompact_singleton c.d.good_closed.isCompact (ho.preimage hf) hsub
  filter_upwards [h.near (ha.mem_nhds (ha' rfl))] with i hi
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu,g,hg,rfl⟩ := hi z hz
  exact hprod (show (u,g) ∈ A ×ˢ B from ⟨hu,hb' hg⟩)

lemma swell (h : Focus U r) {a : ℝ} (ha : 0 < a)
    (f : Mor X Y) (x : c.S.pred X) (u : ℝ)
    (hu : ∀ g ∈ c.d.good,
      rk ((c.read (c.d.P*a)).map f ((c.read (c.d.P*a)).sp (c.T.D.action.act (1,g) x))) = u*c.d.P) :
    Tendsto (fun i =>
      rk (c.S.map (f ▷ₐ c.wire ((r i).panel a).size) ((r i).rim a x)) / (r i).b.mass)
      U.f (𝓝 u) := by
  let t : PPTrial c.S.pred Empty Y := .map f (.cut x)
  let d := c.d.P*a
  let val := fun y : c.lvl.CompactPt => (y.read d).val t (fun x => x) (fun _ => 0)
  let b : ℝ × (∀ X, c.S.pred X → c.S.pred X) × (Empty → ℝ) :=
    (d,fun _ x => x,fun _ => 0)
  have hh := (Tower.Level.compactCalendar (L := c.lvl)).continuous_val t
  have hv' := hh.comp (continuous_id.prodMk (continuous_const (y := b)))
  have hv : Continuous val := hv'
  have eq (g) (hg : g ∈ c.d.good) : val (((1,g) : c.T.Z) • c.χ) = u*c.d.P := by
    have e := c.χ.wireTrialLen_translate (1,g) d t (fun x => x) (fun _ => 0)
    rw [show TimeGroup.scale (1,g) = 1 from Real.exp_zero,
      one_mul, one_mul, one_mul, ← c.χ.read_val] at e
    unfold val
    erw [Tower.Level.CompactPt.read_val, ← e,
      ← c.lvl.evalRead_same _ _ _ _ _ _]
    exact hu g hg

  have e := ray_tendsto (l := U.f) c.arc t (fun x => x) (fun _ => 0)
    (fun i => ((r i).panel a).size) (fun i => (r i).beach) d
    (.of_forall fun y => ((Tower.Level.compactCalendar (L := c.lvl)).tangent y).good _)
    (fun e => e.elim) (fun i => (r i).beach_meas) (fun i => (r i).shore_pos)
    (fun i => (r i).fits ha) (fun i => (r i).shows ha)
    (u*c.d.P) (fun ε hε => by
      filter_upwards [warmBeach h ((Metric.isOpen_ball (x := u*c.d.P) (ε := ε)).preimage hv)
        (fun g hg => by rw [Set.mem_preimage, eq g hg]; exact Metric.mem_ball_self hε)] with i hi
      intro y hy
      rw [← Real.dist_eq]
      exact (hi hy).le)
  have s := e.div_const c.d.P
  rw [mul_div_cancel_right₀ _ c.d.P_pos.ne'] at s
  refine s.congr (fun i => ?_)
  rw [c.arcLaws.mult,c.atlas.mult,mul_one,div_div,(r i).shore,(r i).crest ha]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
