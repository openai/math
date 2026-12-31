module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.OscSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelProfile
import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Patch.ParaWind
import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Turn

/-!
# Relabeling the planar end

On the escaping side of a two-sided port, relabel the angular and phase
coordinates so that the actual limiting rays are given directly by the
input. Use signed square-root of negative binding in place of speed.

We get a section (now including yaw) which is sectorially quasi-analytic
in these variables. The *change* to the smooth labeling is itself smooth;
at fixed actions, it acts on the center coordinates and adds shifts to phase
and yaw. This feature uses angular momentum conservation even through the
peeling and end relabeling.

This completes the parabolic port existence theorem (`para`), given the
oscillator and peeling theorems.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base

open Filter Triple Geographic Harbor Harbor.Relabel
open scoped ContDiff FastNormed Topology

abbrev Args := ℝ × ℝ × Center 2
abbrev Aux := ℝ × Center 2 × ℝ
abbrev axis (β : ℝ) : Aux := (0, 0, β)
abbrev pole (β : ℝ) : EndLabel := (0, axis β)

namespace Patch

/-! ### The endpoint peel data -/

def embed (s z : Center 2) : Osc.Z := (Center.incl s, Center.incl z)

/-- Extend to an endpoint label at phase zero. -/
def rest (q : Args) : EndLabel := (q.1, q.2.1, q.2.2, 0)

variable (A : Patch)

def u (t : ℝ) := A.unit A.m₀ A.h₀ (-(t^2))

/-- Signed speed. -/
def w (t : ℝ) := t * A.u t

def aux (x : Aux) : Peel.EndAux M Osc.Z :=
  ((A.m₀, -A.h₀), -x.2.2, embed (0, x.1) x.2.1)

def input (p : EndLabel) := (A.w p.1, A.aux p.2)

/-- Prescribed data at infinity. -/
def target (p : EndLabel) : Osc.X :=
  A.P.endPoint (A.w p.1) (A.w p.1) (A.aux p.2)

/-- Pull back to a peeled label. -/
def pull (p : EndLabel) : Osc.X := A.peel.fromEnd (A.target p)

lemma w_zero : A.w 0 = 0 := zero_mul _

lemma input_pole (β : ℝ) : A.input (pole β) = (0, A.P.endBase (-β)) :=
  Prod.ext A.w_zero rfl

lemma analytic_aux (x : Aux) : AnalyticAt ℝ A.aux x :=
  ContDiffAt.analyticAt (contDiffAt_const.prodMk (contDiffAt_snd.snd.neg.prodMk
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_const |>.prodMk
      (contDiffAt_snd.fst.prodMk contDiffAt_const))))

variable {A} {c r : ℝ}

namespace Sound

variable (hs : A.Sound c r)
include hs

lemma analytic_u : AnalyticAt ℝ A.u 0 := by
  have h : AnalyticAt ℝ (A.unit A.m₀ A.h₀) 0 :=
    (hs.fit (A.base_mem hs.radius 0)).analytic_unit
  exact h.fun_comp_of_eq (f := fun t => -(t^2)) ((analyticAt_id.pow 2).neg) (by simp)

lemma u_pos : 0 < A.u 0 := by
  simp only [u, sq, zero_mul, neg_zero]
  exact (hs.fit (A.base_mem hs.radius 0)).unit_pos

lemma analytic_input (β : ℝ) : AnalyticAt ℝ A.input (pole β) :=
  ((analyticAt_id.fun_mul hs.analytic_u).fun_comp_of_eq analyticAt_fst rfl).prod
    ((A.analytic_aux _).fun_comp analyticAt_snd)

lemma tendsto_target (β : ℝ) : Tendsto A.target (𝓝 (pole β)) A.P.near :=
  (A.P.tendsto_endPoint (-β)).comp (f := A.input)
    (A.input_pole β ▸ (hs.analytic_input β).continuousAt.tendsto)

lemma smooth_pull (β : ℝ) : ∀ᶠ p in 𝓝 (pole β), ContDiffAt ℝ ∞ A.pull p := by
  have h : AnalyticAt ℝ A.target (pole β) :=
    (A.P.analyticAt_endPoint (-β)).fun_comp_of_eq (hs.analytic_input β) (A.input_pole β)
  filter_upwards [h.eventually_analyticAt,
    (hs.tendsto_target β).eventually A.peel.fromEnd_spec.smooth]
    with p hp hq using hq.comp p hp.contDiffAt

end Sound

/-! ### Extracting a relabeling -/

lemma cd_rest (q : Args) : ContDiffAt ℝ ∞ rest q :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_const))

lemma tendsto_rest : Tendsto rest (𝓝 0) (𝓝 (pole 0)) :=
  (cd_rest _).continuousAt

lemma tendsto_args (β : ℝ) : Tendsto args (𝓝 (pole β)) (𝓝 0) :=
  (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).tendsto _

def relabel (A : Patch) : Relabel where
  center q := (A.pull (rest q)).z.2.1
  shift q := -(A.pull (rest q)).θ
  yaw q := (A.pull (rest q)).z.1.1.1

lemma mom_embed (s z : Center 2) : inner ℝ (Osc.mom (embed s z)) (north 3) = s.2 :=
  inner_attJ_north (.inr rfl) (s := Center.incl s) (fullOK_zero 3) _

namespace Sound

variable (hs : A.Sound c r)
include hs

lemma smooth : ∀ᶠ q in 𝓝 0,
    ContDiffAt ℝ ∞ A.relabel.center q ∧ ContDiffAt ℝ ∞ A.relabel.shift q ∧
      ContDiffAt ℝ ∞ A.relabel.yaw q := by
  filter_upwards [tendsto_rest.eventually (hs.smooth_pull 0)] with q hq
  have h := (hq.comp q (cd_rest q)).snd.fst
  exact ⟨h.snd.snd.fst, h.fst.fst.neg, h.snd.fst.fst.fst⟩

lemma tendsto_rest_target : Tendsto (fun q => A.target (rest q)) (𝓝 0) A.P.near :=
  (hs.tendsto_target 0).comp tendsto_rest

lemma zero : ∀ᶠ q in 𝓝 0, q.1 = 0 →
    A.relabel.center q = q.2.2 ∧ A.relabel.shift q = 0 ∧ A.relabel.yaw q = 0 := by
  filter_upwards [hs.tendsto_rest_target.eventually A.peel.fromEnd_spec.zero] with q hq ht
  have e : A.pull (rest q) = A.target (rest q) :=
    hq ((congrArg A.w ht).trans A.w_zero)
  simp only [relabel, e]
  exact ⟨rfl, neg_neg 0, rfl⟩

lemma meridian : ∀ᶠ q in 𝓝 0,
    A.relabel.center (q.1, -q.2) = -A.relabel.center q ∧
    A.relabel.shift (q.1, -q.2) = A.relabel.shift q ∧
    A.relabel.yaw (q.1, -q.2) = -A.relabel.yaw q := by
  filter_upwards [hs.tendsto_rest_target.eventually A.peel.fromEnd_spec.sym] with q hq
  have e : A.target (rest (q.1, -q.2)) = (A.target (rest q)).mapZ Osc.meridian :=
    Peel.Point.ext rfl rfl rfl rfl
      (Prod.ext (Prod.ext (Prod.ext neg_zero.symm rfl) rfl) rfl) rfl rfl
  simp only [relabel, pull, e, hq _ meridian_mem]
  exact ⟨rfl, rfl, rfl⟩

/-- The pulled angular label has no normal part, and the yaw momentum
has not changed. -/
lemma pull_z : ∀ᶠ q in 𝓝 0,
    (A.pull (rest q)).z = embed (A.relabel.yaw q, q.2.1) (A.relabel.center q) := by
  have g := A.peel.fromEnd_spec
  filter_upwards [hs.tendsto_rest_target.eventually (g.sym.and g.conserved)] with q ⟨hsym, hJ⟩
  have e : (A.target (rest q)).mapZ Osc.equator = A.target (rest q) :=
    Peel.Point.ext rfl rfl rfl rfl
      (Prod.ext (Prod.ext rfl neg_zero) (Prod.ext rfl neg_zero)) rfl rfl
  have he := hsym _ equator_mem
  rw [e] at he
  let z := (A.pull (rest q)).z
  have hz : Osc.equator z = z := congrArg Peel.Point.z he.symm
  have hembed : embed z.1.1 z.2.1 = z := of_fixed hz
  have hm : Osc.mom z = Osc.mom (embed (0, q.2.1) q.2.2) := mom_of_conserved hJ
  have hj := (mom_embed z.1.1 z.2.1).symm
  rw [hembed, hm, mom_embed] at hj
  change _ = q.2.1 at hj
  rw [← hj]
  exact hembed.symm

lemma pull_phase (β : ℝ) : ∀ᶠ p in 𝓝 (pole β),
    A.pull p = (A.pull (rest (args p))).add (-p.2.2.2) 0 := by
  filter_upwards [(tendsto_args β).eventually (hs.tendsto_rest_target.eventually
    A.peel.fromEnd_spec.equivariant)] with p hp
  have e : A.target p = (A.target (rest (args p))).add (-p.2.2.2) 0 := by
    refine Peel.Point.ext rfl rfl ?_ rfl rfl (add_zero _).symm rfl
    change _ = -0 + -p.2.2.2
    rw [neg_zero, zero_add]; rfl
  rw [pull, e]
  exact hp _ _

end Sound

/-! ### The finite section in these labels -/

variable (A)

def yaw (p : EndLabel) := A.relabel.yaw (args p)

def label (p : EndLabel) (θ : ℝ) : Label :=
  (A.m₀, A.h₀, Center.incl (θ, p.2.1), Center.incl (A.relabel.center (args p)),
    -(p.1^2), p.2.2.2 + A.relabel.shift (args p))

/-- Full label, including yaw. With yaw zero, the label is just
`liftLabel (A.m₀, A.h₀, A.relabel.label p)`. -/
def full (p : EndLabel) := A.label p (A.yaw p)

lemma full_yaw (p : EndLabel) :
    A.full p = (A.m₀, A.h₀, FullPort.yaw (A.yaw p) (A.label p 0).2.2) :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext
    (Prod.ext (Prod.ext (zero_add _).symm (add_zero _).symm) (add_zero _).symm)
    (add_zero _).symm))

variable {A}

namespace Sound

variable (hs : A.Sound c r)
include hs

lemma tendsto_yaw (β : ℝ) : Tendsto A.yaw (𝓝 (pole β)) (𝓝 0) := by
  rw [← (hs.zero.self_of_nhds rfl).2.2]
  exact hs.smooth.self_of_nhds.2.2.continuousAt.tendsto.comp (tendsto_args β)

lemma tendsto_label (β : ℝ) {θ : EndLabel → ℝ} (t : Tendsto θ (𝓝 (pole β)) (𝓝 0)) :
    Tendsto (fun p => A.label p (θ p)) (𝓝 (pole β)) (𝓝 (whole A.base β)) := by
  obtain ⟨hc, hd, _⟩ := hs.zero.self_of_nhds rfl
  obtain ⟨tc, td, _⟩ := hs.smooth.self_of_nhds
  have z := tc.continuousAt.tendsto.comp (tendsto_args β)
  have d := td.continuousAt.tendsto.comp (tendsto_args β)
  rw [hc] at z
  rw [hd] at d
  have j := (continuous_snd.tendsto (pole β)).fst_nhds
  have g := ((continuous_fst.tendsto (pole β)).pow 2).neg.prodMk_nhds
    ((continuous_snd.snd.snd.tendsto _).add d)
  rw [show -((pole β).1^2) = 0 by simp, add_zero] at g
  have a := (t.prodMk_nhds j).prodMk_nhds (tendsto_const_nhds (x := (0 : Center 2)))
  have b := z.prodMk_nhds (tendsto_const_nhds (x := (0 : Center 2)))
  exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (a.prodMk_nhds (b.prodMk_nhds g)))

lemma safe (β : ℝ) : ∀ᶠ p in 𝓝 (pole β),
    (A.raw c r).Safe 2 A.m₀ A.h₀ (A.relabel.label p) := by
  have e := (A.window r).isOpen.eventually_mem (A.base_mem hs.radius β)
  filter_upwards [(hs.tendsto_label β tendsto_const_nhds).eventually e]
    with p hp using ⟨plane_liftable _, hp⟩

lemma fit_full (β : ℝ) : ∀ᶠ p in 𝓝 (pole β), A.Fit c (A.full p) :=
  (hs.tendsto_label β (hs.tendsto_yaw β)).eventually
    (hs.eventually_fit (A.base_mem hs.radius β))

local notation "H" => hs.valid.harbor
local notation "F" => fromEnd H A.m₀ A.h₀ Side.future A.relabel

lemma up_end (β : ℝ) : ∀ᶠ p in 𝓝 (pole β),
    mapR (up 2) (F p) = A.out c (A.full p) := by
  have e := (hs.valid.at_mem _ (A.base_mem hs.radius β)).chart.yaw
  have t := hs.tendsto_label β tendsto_const_nhds
  filter_upwards [hs.safe β, ((hs.tendsto_yaw β).prodMk_nhds
    t.snd_nhds.snd_nhds).eventually e] with p hp hy
  have h := hs.valid.up_shore hp .future
  change mapR _ (mapR (azimuth 2 (A.yaw p)) _) = _
  have g : azimuth 3 (A.yaw p) ∘L up 2 = up 2 ∘L azimuth 2 (A.yaw p) :=
    ContinuousLinearMap.ext (azimuth_planeIncl _)
  rw [mapR_mapR, ← g, ← mapR_mapR, A.full_yaw]
  exact (congrArg (mapR (azimuth 3 _)) h).trans hy.symm

/-! ### Escape to the prescribed endpoint -/

/-- The pullback agrees with the full peeled label up to clock. -/
lemma match_seed (β : ℝ) : ∀ᶠ p in qaNhds (axis β),
    A.Fit c (A.full p) ∧ A.End (A.full p) (A.w p.1) ∧
      ∃ t, A.pull p = (A.seed (A.full p) (A.w p.1)).add 0 t := by
  have k := A.peel.fromEnd_spec
  have ha := (hs.tendsto_target β).eventually (k.action.and k.energy)
  have hz := (tendsto_args β).eventually hs.pull_z
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hs.fit_full β, hs.pull_phase β, ha, hz] with p hf he ⟨hL, hh⟩ hz hp
  have hw : A.End (A.full p) (A.w p.1) := hf.end_of_sq hp rfl
  refine ⟨hf, hw, (A.pull p).t, ?_⟩
  have h := k.params (A.target p)
  refine Peel.Point.ext (congrArg Prod.fst h) (congrArg Prod.snd h) ?_ ?_ ?_
    (zero_add _).symm hh
  · rw [he]
    change (A.pull (rest (args p))).θ + -p.2.2.2 =
      -(p.2.2.2 + -(A.pull (rest (args p))).θ) + 0
    rw [neg_add, neg_neg, add_zero, add_comm]
  · exact hL.trans ((A.P_action A.m₀ A.h₀ (A.w p.1)).trans (hf.end_action hw))
  · rw [he]
    exact hz

lemma escape_end (β : ℝ) : ∀ᶠ p in qaNhds (axis β), ∃ w,
    Escape A.s A.m₀ A.h₀ (F p) .future w (reduced 0 p.2.1 p.2.2.1) ∧
    binaryAction A.s A.m₀ A.h₀ w = binaryAction A.s A.m₀ A.h₀ 0 - p.1^2 := by
  have e := (hs.tendsto_target β).eventually A.peel.end_inverse.right
  filter_upwards [hs.match_seed β, e.filter_mono nhdsWithin_le_nhds,
    (hs.up_end β).filter_mono nhdsWithin_le_nhds] with p ⟨hf, hw, t, ht⟩ hp hup
  refine ⟨A.w p.1, ?_, (hf.end_action hw).trans (sub_eq_add_neg _ _).symm⟩
  apply Escape.of_map (up 2) (norm_up (.inl rfl))
  rw [hup]
  have he := (hf.escape hw).1
  change A.peel.toEnd (A.pull p) = _ at hp
  rw [ht, (hf.end_tip hw).clock] at hp
  have hz := congrArg Peel.Point.z hp
  change (A.peel.toEnd _).z = _ at hz
  have hr : Osc.rays (A.target p).z = mapRays (up 2) (reduced 0 p.2.1 p.2.2.1) :=
    full_incl (0, p.2.1) p.2.2.1
  rw [hz, hr] at he
  exact he

/-! ### Quasianalyticity -/

variable [QALaws]

lemma qa_input (β : ℝ) :
    QA 3 (fun p => A.peel.endChart c (A.input p)) (axis β) := by
  have ha : QA 3 (fun p : EndLabel => A.aux p.2) (axis β) :=
    .of_analyticAt (by decide) ((A.analytic_aux _).fun_comp analyticAt_snd)
  have hb := QA.comp (g := A.peel.endChart c) (hs.qa (-β)) ha
  have hu : QA (3*1) (fun p : EndLabel => A.u p.1) (axis β) :=
    .of_analyticAt (by decide) (hs.analytic_u.fun_comp_of_eq analyticAt_fst rfl)
  have h := hb.ramify (l := 1) Nat.one_pos hu hs.u_pos
  simp only [pow_one] at h
  exact h

lemma qa_state (β : ℝ) :
    QA 3 (fun p => (A.arc (A.full p) c).2.1) (axis β) := by
  apply (hs.qa_input β).congr
  filter_upwards [hs.match_seed β] with p ⟨hf, _, t, ht⟩
  change (A.peel.C ((A.pull p).atP c)).2.1 = _
  rw [ht]
  change (A.peel.C ((A.seed (A.full p) c).add 0 t)).2.1 = _
  rw [hf.cut.shift]
  exact Prod.ext (Prod.ext (add_zero _) rfl) rfl

lemma qa_out (β : ℝ) :
    QA 3 (fun p => A.out c (A.full p)) (axis β) := by
  have hf := (hs.fit_full β).self_of_nhds
  let x := A.full (pole β)
  let t := (A.arc x c).t
  let f (z : Peel.State Osc.Z) : Osc.X := ((A.m₀, c), z, t, -A.h₀)
  have e : f (A.arc x c).2.1 = A.arc x c :=
    Prod.ext (A.arc_params x c).symm (Prod.ext rfl (Prod.ext rfl hf.cut.energy.symm))
  have ha := hf.cut.laws.analytic.fun_comp_of_eq (f := f)
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) e
  apply ((hs.qa_state β).analytic_comp ha).congr
  filter_upwards [(hs.fit_full β).filter_mono nhdsWithin_le_nhds]
    with p hp using hp.cut.decode_eq t

lemma qa_end (β : ℝ) : QA 3 F (axis β) := by
  apply ((hs.qa_out β).analytic_comp ((mapR (down 2)).analyticAt _)).congr
  filter_upwards [(hs.up_end β).filter_mono nhdsWithin_le_nhds] with p hp
  have e : down 2 ∘L up 2 = 1 :=
    ContinuousLinearMap.ext vadj_planeIncl_planeIncl
  rw [← hp, mapR_mapR, e, mapR_one]

lemma fromEnd : FromEnd H A.m₀ A.h₀ .future A.relabel where
  center := hs.smooth.mono fun _ => And.left
  shift := hs.smooth.mono fun _ h => h.2.1
  yaw := hs.smooth.mono fun _ h => h.2.2
  zero := hs.zero
  refl := hs.meridian
  safe := hs.safe
  escape := hs.escape_end
  qa := hs.qa_end

end Sound

end Patch

/-! ### Time reversal of an endpoint labeling -/

namespace Past

open ContinuousLinearMap

def flip : Args →L[ℝ] Args := prodMap 1 (prodMap (-1) (Center.rev 2))

def aux : Aux →L[ℝ] Aux := prodMap (-1) (prodMap (Center.rev 2) (-1))

def next (p : EndLabel) := (p.1, aux p.2)

lemma invol (z : Center 2) : Center.rev 2 (Center.rev 2 z) = z :=
  Prod.ext rfl (neg_neg _)

lemma flip_zero : Tendsto flip (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using flip.continuous.tendsto 0

lemma aux_axis (β : ℝ) : aux (axis β) = axis (-β) :=
  Prod.ext neg_zero (Prod.ext ((Center.rev 2).map_zero) rfl)

lemma tendsto_next (β : ℝ) : Tendsto next (𝓝 (pole β)) (𝓝 (pole (-β))) := by
  rw [pole, pole, ← aux_axis]
  exact (continuous_fst.prodMk (aux.continuous.comp continuous_snd)).tendsto _

lemma tendsto_next_qa (β : ℝ) : Tendsto next (qaNhds (axis β)) (qaNhds (axis (-β))) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_next β).mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩

def past (r : Relabel) : Relabel where
  center q := Center.rev 2 (r.center (flip q))
  shift q := -r.shift (flip q)
  yaw q := r.yaw (flip q)

lemma label_rev (r : Relabel) (p : EndLabel) :
    (past r).label p = rv (r.label (next p)) := by
  refine Prod.ext (neg_neg _).symm (Prod.ext rfl (Prod.ext rfl ?_))
  change _ = -(-p.2.2.2 + _)
  rw [neg_add, neg_neg]
  rfl

variable {H : Harbor} {m : M} {h : ℝ} {r : Relabel}

lemma section_rev (hr : H.FromEnd m h .future r) (β : ℝ) :
    ∀ᶠ p in qaNhds (axis β),
      H.fromEnd m h .past (past r) p = revR 2 (H.fromEnd m h .future r (next p)) := by
  have e := (tendsto_next β).eventually (hr.safe (-β))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with p hp
  rw [Harbor.fromEnd, Harbor.fromEnd, label_rev, revR_mapR, ← H.shore_rev hp]
  rfl

lemma fromEnd [QALaws] (hr : H.FromEnd m h .future r) :
    H.FromEnd m h .past (past r) where
  center := by
    filter_upwards [flip_zero.eventually hr.center] with q hq
    exact (Center.rev 2).contDiff.contDiffAt.comp q (hq.comp q flip.contDiff.contDiffAt)
  shift := (flip_zero.eventually hr.shift).mono fun q hq =>
    (hq.comp q flip.contDiff.contDiffAt).neg
  yaw := (flip_zero.eventually hr.yaw).mono fun q hq => hq.comp q flip.contDiff.contDiffAt
  zero := by
    filter_upwards [flip_zero.eventually hr.zero] with q hq ht
    obtain ⟨hc, hd, hy⟩ := hq ht
    simp only [past, hc, hd]
    exact ⟨invol _, neg_zero, hy⟩
  refl := by
    filter_upwards [flip_zero.eventually hr.refl] with q ⟨hc, hd, hy⟩
    have e : flip (q.1, -q.2) = ((flip q).1, -(flip q).2) := rfl
    simp only [past, e, hc, map_neg, hd, hy, and_self]
  safe β := by
    filter_upwards [(tendsto_next β).eventually (hr.safe (-β))] with p hp
    rw [label_rev]
    exact H.safe_rev hp
  escape β := by
    filter_upwards [(tendsto_next_qa β).eventually (hr.escape (-β)), section_rev hr β]
      with p ⟨w, he, hw⟩ hp
    refine ⟨w, ?_, hw⟩
    have g := he.rev
    have e := reduced_rev (.inl rfl) 0 (-p.2.1) (Center.rev 2 p.2.2.1)
    rw [neg_neg, invol] at e
    rw [hp, e]
    exact g
  qa β := by
    have ha : QA 3 (fun p : EndLabel => aux p.2) (axis β) :=
      .of_analyticAt (by decide) ((aux.analyticAt _).fun_comp analyticAt_snd)
    have hg : QA 3 (H.fromEnd m h .future r) (aux (axis β)) := by
      rw [aux_axis]
      exact hr.qa _
    have q := (QA.comp (f := fun p : EndLabel => aux p.2) hg ha).analytic_comp
      ((revR 2).analyticAt _)
    exact q.congr ((section_rev hr β).mono fun _ hp => hp.symm)

end Past

/-! ### Conclusion -/

lemma Patch.realize [QALaws] (A : Patch) (hq : A.peel.Quasi) :
    ∃ H : Harbor, H.split = A.s ∧ H.ParaAt A.m₀ A.h₀ := by
  obtain ⟨_, _, hs⟩ := A.exists_sound hq
  refine ⟨_, rfl, hs.isPara, hs.valid.cartanic, hs.safe_axis 0, hs.probe, ?_⟩
  intro dir
  cases dir with
  | future => exact ⟨_, hs.fromEnd⟩
  | past => exact ⟨_, Past.fromEnd hs.fromEnd⟩

/-- Peeling and oscillator theorems ⇒ parabolic port theorem. -/
public theorem para [QALaws] (hp : Peel.Spec) (ho : Osc.Spec)
    (s : Split) {m : M} {h : ℝ} (hm : m.Pos) (hh : h < 0) :
    ∃ H : Harbor, H.split = s ∧ H.ParaAt m h := by
  obtain ⟨setup, ⟨osc⟩⟩ := ho s m (-h) hm (neg_pos.mpr hh)
  obtain ⟨peel, hq⟩ := hp setup.problem osc.R osc.regular
  exact Patch.realize ⟨s, m, h, hm, setup, osc, peel⟩ hq

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base
