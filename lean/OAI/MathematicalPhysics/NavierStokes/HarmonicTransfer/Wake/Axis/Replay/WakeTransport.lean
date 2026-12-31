module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.SweepConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Axis.PhaseSpaceField
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AlgebraAndCalculusOfFatProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Chain


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake.Axis.Replay
open InverseSweeps (Still Plain)
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

/-!
## Transport integral at a fixed phase

`slide f + i h f = G`, a wide source supported in a sector. Here
we construct the integral using the backward characteristic of the
phase lift, and prove the equation; next we'll check the wide rates.
-/

section
open Fat (Tube Sector Broad)
open BroadInversion.Ray (dMax dMax_pos norm_dMax)

variable {x : Site} {p : Pt}

/-! ### Calculus for varying the later endpoint -/

lemma rect {d} (hd : d ∈ delays) :
    chart ×ˢ uIcc (0 : 𝓡) d ⊆ domain := fun _ h => ⟨h.1, shorter hd h.2⟩

/-- Later endpoint formula: initial boundary, final boundary and
multiplicative variation. -/
lemma vary {K : Type} [RCLike K] [FiniteDimensional 𝓡 (Col K)]
    {G : Pt → Col K} {v : Site} (L : Col K →L[𝓡] Col K)
    (hG : RegularOn G domain) {d} (hx : x ∈ chart) (hd : d ∈ delays)
    (h : ∀ a ∈ uIcc 0 d, dirDerivWithin univ (v, 1) G (x, a) = L (G (x, a))) :
    dirDerivWithin univ v (fun x => intervalIntegral 0 d (fun a => G (x, a))) x =
      L (intervalIntegral 0 d (fun a => G (x, a))) - (G (x, d) - G (x, 0)) := by
  let g a := dirDerivWithin univ ed G (x, a)
  have hp : (x, d) ∈ domain := ⟨hx, hd⟩
  have ha a (ha : a ∈ uIcc 0 d) := hG.regAt (openDomain.mem_nhds (Roof.sub hp ha))
  have ni := (along hG hp).ni
  have e : intervalIntegral 0 d g = G (x, d) - G (x, 0) :=
    intervalIntegral_eq_sub ni (fun a H => (along_deriv (ha a H)).hasDerivWithinAt)
  have ng : NearlyInternalOn g (uIcc 0 d) :=
    (along (hG.cds_univ openDomain [ed]) hp).ni
  rw [← e, ← intervalIntegral_clm ni L, ← intervalIntegral_sub (ni.clm L) ng]
  refine ((hG.mono (rect hd)).cds_intervalIntegral_const_open openChart hx [v]).trans
    (intervalIntegral_congr (fun a H => ?_))
  refine ((ha a H).dirDerivWithin_left v).trans ?_
  rw [eq_sub_iff_add_eq, ← h a H]
  unfold g
  rw [← dirDerivWithin_add_dir]
  simp [ed]

lemma endpoint {G : Pt → 𝓡} {v : Site} (hG : RegularOn G domain)
    (hp : p ∈ domain) (h : ∀ a ∈ uIcc 0 p.2, dirDerivWithin univ (v, 1) G (p.1, a) = 0) :
    HasRegularDerivAlongAt p (v, 1) (prim G) (G (p.1, 0)) := by
  obtain ⟨x, d⟩ := p
  have hreg := (prim_reg hG).regAt (openDomain.mem_nhds hp)
  have hcd : dirDerivWithin univ (v, 0) (prim G) (x, d) =
      dirDerivWithin univ v (fun x => intervalIntegral 0 d (fun a => G (x, a))) x :=
    (via ((HasRegularDerivAlongAt.id.prod (HasRegularDerivAlongAt.const d)).after _ hreg)
      (Eventually.mono (openChart.mem_nhds hp.1)
        (fun _ hx => (prim_eq hG (p := (_, d)) ⟨hx, hp.2⟩).symm))).symm
  refine ⟨hreg, ?_⟩
  rw [show ((v, 1) : Pt) = (v, 0) + ed by simp [ed], dirDerivWithin_add_dir, hcd,
    (along_deriv hreg).unique (prim_deriv hG hp),
    vary 0 hG hp.1 hp.2 (by simpa)]
  simp

/-! ### The transport integral -/

/-- A lifted carrier, its frequency sector, and source. -/
structure Score where
  s : Stream
  S : Sector
  h : Site → 𝓡
  regH : RegularOn h chart
  jetH : ∀ x ∈ chart, S.tune (q x) → JetBound cap h x E
  spinH : ∀ x ∈ chart, ∀ e, Spin x e → h (turn x e) = h x
  G : Fat.Field
  wide : Broad S G
  past : PastZero G

namespace Score

variable (r : Score)

/-- Phase velocity per backward axial distance. -/
def bend (x) := -(r.s.wind.i x * r.h x)

def key (x) := cI * (r.bend x : 𝓒)

def source (x) := (r.s.wind.i x : 𝓒) * r.G (freeze x)

/-- Integrands and angle. -/
def inner (p : Pt) := r.bend (r.s.trip.foot p)
def angle := prim r.inner

def audio (p : Pt) := wave (r.angle p) * r.source (r.s.trip.foot p)

def response (x) := intervalIntegral 0 dMax (fun d => r.audio (x, d))

lemma regB : RegularOn r.bend chart :=
  (r.s.wind.regI.mul r.regH).neg

lemma regSource : RegularOn r.source chart :=
  r.s.wind.regI.ofReal.mul (r.G.reg.comp freeze_reg (fun _ => freeze_mem))

lemma regInner : RegularOn r.inner domain :=
  r.regB.comp r.s.good.regFoot (fun _ => r.s.foot_mem)

lemma regAudio : RegularOn r.audio domain :=
  (prim_reg r.regInner).wave.mul
    (r.regSource.comp r.s.good.regFoot (fun _ => r.s.foot_mem))

lemma reg : RegularOn r.response chart :=
  (r.regAudio.mono (rect long)).intervalIntegral_const_open openChart

lemma endpointAngle (hp : p ∈ domain) :
    HasRegularDerivAlongAt p (r.s.wind.V p.1, 1) r.angle (r.bend p.1) := by
  refine (endpoint r.regInner hp (fun d hd => ?_)).of_eq
    (by rw [inner, r.s.good.zero hp.1])
  have h := Roof.sub hp hd
  exact (((r.s.good.endpoint h).after r.bend
    (r.regB.regAt (openChart.mem_nhds (r.s.foot_mem h)))).of_eq (by simp [dirDerivWithin])).eqn

lemma endpointAudio (hp : p ∈ domain) :
    dirDerivWithin univ (r.s.wind.V p.1, 1) r.audio p = r.key p.1 * r.audio p := by
  refine (((r.endpointAngle hp).wave.mul ((r.s.good.endpoint hp).after _
    (r.regSource.regAt (openChart.mem_nhds (r.s.foot_mem hp))))).of_eq ?_).eqn
  rw [dirDerivWithin, map_zero, mul_zero, add_zero, mul_assoc (_ * _)]
  rfl

lemma source_note (hx : x ∈ chart) (hne : r.source x ≠ 0) :
    Tube r.S x.1 ∧ ¬ InverseSweeps.Plain (t x) :=
  have hn := right_ne_zero_of_mul hne
  ⟨r.wide.support (freeze x) (freeze_mem hx) hn,
    fun h => hn (r.past _ (freeze_mem hx) (freeze_plain h))⟩

lemma end_zero (hx : x ∈ chart) : r.audio (x, dMax) = 0 := by
  by_contra h
  exact (r.source_note (r.s.foot_mem (p := (x, dMax)) ⟨hx, long⟩) (right_ne_zero_of_mul h)).2
    (InverseSweeps.plain_start.mono (r.s.good.at_long hx).le)

lemma transport (hx : x ∈ chart) :
    dirDerivWithin univ (r.s.wind.V x) r.response x =
      r.key x * r.response x + r.source x := by
  refine (vary (ContinuousLinearMap.mul 𝓡 _ (r.key x)) r.regAudio hx long
    (fun _ hd => r.endpointAudio ⟨hx, shorter long hd⟩)).trans ?_
  rw [r.end_zero hx, audio, angle, prim_zero, wave_zero, one_mul, r.s.good.zero hx,
    zero_sub, sub_neg_eq_add]
  rfl

lemma solves (hx : x ∈ fatTile.dom) :
    HasRegularDerivAlongAt x (r.s.slide x) r.response
      (r.G x - cI * (r.h x : 𝓒) * r.response x) := by
  have hx' := tileMem hx
  refine ⟨r.reg.regAt (openChart.mem_nhds hx'), ?_⟩
  have hn : (r.s.wind.i x : 𝓒) ≠ 0 := by simp [Wind.i, r.s.wind.une hx']
  apply mul_left_cancel₀ hn
  rw [← Algebra.smul_def, ← dirDerivWithin_smul_dir, ← r.s.drift_eq hx', r.transport hx',
    key, bend, source, r.past.eq hx, map_neg, map_mul]
  ring

/-! ### Support and phase covariance -/

lemma support (hp : p ∈ domain) (hd : 0 ≤ p.2) (hne : r.audio p ≠ 0) :
    Tube r.S p.1.1 ∧ ¬ InverseSweeps.Plain (t p.1) := by
  obtain ⟨hl, hg⟩ := r.source_note (r.s.foot_mem hp) (right_ne_zero_of_mul hne)
  have ha := (Late.forward (a := z p.1) hd hp.2.1 hl.late).1
  refine ⟨⟨ha, r.S.shift hl.2 ?_⟩, fun h => hg ?_⟩
  · rw [norm_sub_rev]
    exact r.s.foot_close hp
  · exact (sub_le_self _ (mul_nonneg hd (le_trans (by norm_num) (r.s.good.pace hp)))).trans_lt h

lemma note (hx : x ∈ chart) (hne : r.response x ≠ 0) :
    Tube r.S x.1 ∧ ¬ InverseSweeps.Plain (t x) := by
  by_contra h
  apply hne
  refine intervalIntegral_eq_zero_of_uIcc (fun d hd => ?_)
  by_contra hne
  exact h (r.support (p := (x, d)) ⟨hx, shorter long hd⟩ ((uIcc_of_le dMax_pos.le ▸ hd).1) hne)

lemma spinAngle {e} (hp : p ∈ domain) (he : Spin p.1 e) :
    r.angle (turn p.1 e, p.2) = r.angle p := by
  rw [angle, prim_eq r.regInner hp,
    prim_eq r.regInner (show (turn p.1 e, p.2) ∈ domain from ⟨turn_mem hp.1 e, hp.2⟩)]
  apply intervalIntegral_congr
  intro d hd
  have hd := Roof.sub hp hd
  have hy := r.s.foot_mem hd
  have hr := r.s.spin hd he
  change r.inner (turn p.1 e, d) = r.inner (p.1, d)
  rw [inner, inner, r.s.turnFoot hd he, bend, bend, r.s.turnI hy hr, r.spinH _ hy _ hr]

lemma spin {e : 𝓡} {c : 𝓒} (hc : ∀ x ∈ fatTile.dom, c * r.G (turn x e) = r.G x)
    (hx : x ∈ chart) (he : Spin x e) :
    c * r.response (turn x e) = r.response x := by
  have ni := (along r.regAudio (p := (turn x e, dMax)) ⟨turn_mem hx _, long⟩).ni
  refine (intervalIntegral_const_mul ni c).symm.trans (intervalIntegral_congr (fun d hd => ?_))
  have hp : (x, d) ∈ domain := ⟨hx, shorter long hd⟩
  have hy := r.s.foot_mem hp
  change c * r.audio (turn x e, d) = _
  rw [audio, audio, mul_left_comm, r.spinAngle hp he, r.s.turnFoot hp he, source, source,
    mul_left_comm c, r.s.turnI hy (r.s.spin hp he), ← hc _ (freeze_mem hy)]
  rfl

end Score

end

/-!
## Width preservation by transport in the wake

The key gain: at late points an E-sized jet in the reference box
costs reciprocal axial span at positive orders in tangential
directions of the broad box, by shrinking. Thus both the
speed at the earlier point and the accumulated angle are affordable.
Then the PDE gives the axial derivatives.
-/

section
open Fat (Tube Broad)
open BroadInversion.Ray (dMax dMax_pos norm_dMax)

variable {x : Site} {p : Pt}

/-- Even scaled up. -/
lemma affordable {c : 𝓡} (hc : ‖c‖ = E * zSpan (z x))
    {v} (hv : v ∈ (broad x).side) : c • v ∈ cap := by
  rcases v with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, m⟩
  change ((((‖i‖ ≤ ‖Om‖⁻¹ ∧ ‖j‖ ≤ 0) ∧ ‖k‖ ≤ yBand.margin) ∧ ‖l‖ ≤ (zSpan (z x))⁻¹)
    ∧ ‖m‖ ≤ ‖fatK‖⁻¹) at hv
  rcases hv with ⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, hm⟩
  simp only [cap, box, ball, mem_prod, mem_ofPred_eq, Prod.smul_mk, norm_smul]
  have : ‖k‖ ≤ Real.exp (-1e26) := hk
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · trop [hi, hc, zSpan_le (z x)]
  · trop [hj]
  · trop [this, hc, zSpan_le (z x)]
  · trop [hl, hc, zSpan_pos (z x)]
  · trop [hm, hc, zSpan_le (z x)]

lemma cheaper (hx : Late (z x)) {f : Pt → 𝓡} {d : 𝓡} (hf : JetBound cones f (x, d) E) :
    CJetOffset (broad x).side (fun x => f (x, d)) x (zSpan (z x))⁻¹ := by
  have h : JetBound cap (fun x => f (x, d)) x E :=
    hf.left (fun _ h => ⟨h, zero_ball zero_le_one⟩)
  obtain ⟨c, hc⟩ := exists_norm_col_eq (mul_pos (by tfast : 0 < E) (zSpan_pos (z x)))
  have hn : c ≠ 0 := norm_pos_iff.mp (by trop [hc, zSpan_pos (z x)])
  exact (h.toOffset.shrink hn
    ((broad x).side_sub.trans (broad_cap hx)) (fun _ => affordable hc)).mono
    (by trop [hc, zSpan_pos (z x)])

namespace Score
variable (r : Score)

/-- Source has the broad jets. -/
lemma jetSource (hx : x ∈ chart) (he : Tube r.S x.1) :
    JetBound (broad x).full r.source x ‖r.G‖ :=
  ((((r.s.wind.jetI hx).mono_set (broad_cap (x := x) he.late)).ofReal).mul
    (r.past.jet hx (norm_nonneg _) (fun ht => jet_broad r.wide ht))).mono (one_mul _).le

lemma jetB (hx : x ∈ chart) (he : r.S.tune (q x)) :
    JetBound cap r.bend x E :=
  ((r.s.wind.jetI hx).mul (r.jetH x hx he)).neg.mono (one_mul _).le

lemma unitWave (hx : x ∈ chart) (he : Tube r.S x.1)
    {d} (hd : d ∈ delays) (hb : ‖d‖ ≤ zSpan (z x)) :
    JetBound (broad x).side (fun x => wave (r.angle (x, d))) x 1 := by
  have hp : (x, d) ∈ domain := ⟨hx, hd⟩
  have ha : JetBound cones (avg r.inner) (x, d) E :=
    avg_jet r.regInner hp zero_le_one zero_cap (fun _ hs =>
      have h := step_mem hp hs
      (r.jetB (r.s.foot_mem h) (r.S.shift he.2 (r.s.foot_close h))).comp
        (r.s.good.enters h))
  exact ((cheaper he.late ha).const_mul d).wave (by trop [hb, zSpan_pos (z x)])

lemma reach (hx : x ∈ chart) (hl : Late (z x))
    {d} (hd : d ∈ delays) (hb : ‖d‖ ≤ zSpan (z x))
    (hs : zSpan (z (r.s.trip.foot (x, d))) ≤ zSpan (z x)) :
    PositiveOrderJetBound (broad x).side (fun x => r.s.trip.foot (x, d)) x
      (broad (r.s.trip.foot (x, d))).full := by
  have hp : (x, d) ∈ domain := ⟨hx, hd⟩
  have X := PositiveOrderJetBound.refl x (broad x).zero_side
  have hq : CJetOffset (broad x).side q x (zSpan (z x))⁻¹ :=
    X.fst.snd.toOffset (inv_nonneg.mpr (zSpan_pos _).le)
  have ht : CJetOffset (broad x).side t x ‖Om‖⁻¹ :=
    X.fst.fst.fst.fst.toOffset (by tfast)
  have hz : CJetOffset (broad x).side z x 0 :=
    X.fst.fst.fst.snd.toOffset le_rfl
  have h := r.s.good.jet _ hp
  have hi := hq.inv hx.ne (by trop [hx.norm, one_le_zSpan (z x)])
  rw [hx.norm, inv_one, one_mul, mul_one] at hi
  have ht := ht.sub_same (((hi.add_same (cheaper hl h.fst)).const_mul d).mono
    (by trop [hb, zSpan_pos (z x)]))
  have hz := (hz.sub_const d).mono zero_le_one
  have hq := (hq.add_same (cheaper hl h.snd)).mono (inv_anti₀ (zSpan_pos _) hs)
  exact (((ht.toMap.prod hz.toMap).prod X.fst.fst.snd).prod hq.toMap).prod X.snd

lemma jetAudio (hx : x ∈ chart) (he : Tube r.S x.1)
    {d} (hd : d ∈ delays) (hp : 0 ≤ d) :
    JetBound (broad x).side (fun x => r.audio (x, d)) x ‖r.G‖ := by
  have hf : RegularOn (fun x => r.s.trip.foot (x, d)) chart :=
    r.s.good.regFoot.comp (.prod .id (.const d)) (fun _ h => ⟨h, hd⟩)
  by_cases hl : Tube r.S (r.s.trip.foot (x, d)).1
  · obtain ⟨_, hb, hs⟩ := Late.forward (a := z x) hp hd.1 hl.late
    exact ((r.unitWave hx he hd hb).mul
      ((r.jetSource (r.s.foot_mem ⟨hx, hd⟩) hl).comp
        (f := fun x => r.s.trip.foot (x, d)) (r.reach hx he.late hd hb hs))).mono (one_mul _).le
  · refine (JetBound.zero (norm_nonneg _)).congr ?_
    have c := (hf.regAt (openChart.mem_nhds hx)).continuousAt
    filter_upwards [openChart.mem_nhds hx,
      c.eventually (outside (r.s.trip.foot (x, d)) hl)] with x hx hl
    by_contra h
    exact hl (r.source_note (r.s.foot_mem ⟨hx, hd⟩) (right_ne_zero_of_mul h)).1

lemma jetSide (hx : x ∈ chart) (he : Tube r.S x.1) :
    JetBound (broad x).side r.response x (‖emissionTimescale‖ * ‖r.G‖) := by
  rw [← norm_dMax, ← sub_zero dMax]
  exact JetBound.ci (r.regAudio.mono (fun _ h => ⟨h.1, shorter long h.2⟩)) openChart hx
    (fun _ hd => r.jetAudio hx he (shorter long hd) ((uIcc_of_le dMax_pos.le ▸ hd).1))

lemma jet (hx : x ∈ chart) : JetBound (broad x).full r.response x (‖emissionTimescale‖ * ‖r.G‖) := by
  by_cases he : Tube r.S x.1
  swap
  · refine (JetBound.zero (by positivity)).congr ?_
    filter_upwards [openChart.mem_nhds hx, outside x he] with x hx he
    exact not_not.mp (fun h => he (r.note hx h).1)
  have hc := broad_cap (x := x) he.late
  have hk : JetBound (broad x).full r.key x E :=
    (((JetBound.const cI).mul (r.jetB hx he.2).ofReal).mono_set hc).mono (by simp)
  apply (broad x).recover r.s.wind ((r.s.wind.jetI hx).mono_set hc)
    (((r.s.wind.jetJ hx).mono_set hc).mono
      (show _ ≤ (zSpan (z x))⁻¹ / 1 by trop [zSpan_pos (z x)])) (r.jetSide hx he)
  intro n ih
  exact ((((broad x).of_jet hk).mul ih).add
    ((broad x).of_jet (r.jetSource hx he))).mono (show _ ≤ _ / 1 by trop)
    |>.congr (Eventually.mono (openChart.mem_nhds hx) fun _ => r.transport)

def output : Fat.Field := TrigonometricField.build fatTile r.response

lemma output_eq (hx : x ∈ fatTile.dom) : r.output x = r.response x :=
  TrigonometricField.build_apply ⟨r.reg.mono (fun _ => tileMem), _,
    fun x hx => (r.jet (tileMem hx)).mono_set (tile_cap x)⟩ hx

lemma output_near (hx : x ∈ fatTile.dom) :
    r.output =ᶠ[𝓝 x] r.response :=
  Eventually.mono (fatTile.isOpen.mem_nhds hx) fun _ => r.output_eq

lemma wide_output : Broad r.S r.output :=
  broad_of_jet (fun _ hx => (r.jet (tileMem hx)).congr (r.output_near hx))
    (fun _ hx h => (r.note (tileMem hx) (r.output_eq hx ▸ h)).1)

lemma past_output : PastZero r.output :=
  fun _ hx he => not_not.mp (fun h => (r.note (tileMem hx) (r.output_eq hx ▸ h)).2 he)

lemma solves_output (hx : x ∈ fatTile.dom) :
    HasRegularDerivAlongAt x (r.s.slide x) r.output
      (r.G x - cI * (r.h x : 𝓒) * r.output x) := by
  rw [r.output_eq hx]
  exact ⟨(r.output.jet hx).reg, via (r.solves hx) (r.output_near hx)⟩

lemma cov_output {e : 𝓡} {c : 𝓒}
    (hc : ∀ x ∈ fatTile.dom, c * r.G (turn x e) = r.G x)
    (hx : x ∈ fatTile.dom) (he : r.S.tune (q x) → Spin x e) :
    c * r.output (turn x e) = r.output x := by
  rw [r.output_eq hx, r.output_eq (show turn x e ∈ fatTile.dom from ⟨hx.1, trivial⟩)]
  by_cases h : r.S.tune (q x)
  · exact r.spin hc (tileMem hx) (he h)
  · rw [show r.response x = 0 from not_not.mp (fun hn => h (r.note (tileMem hx) hn).1.2),
      show r.response (turn x e) = 0 from not_not.mp (fun hn =>
        h (r.note (turn_mem (tileMem hx) e) hn).1.2), mul_zero]

end Score

end

/-!
## Sampling a score, and the fat atom solve
-/

section
open Fat (Sector Tube Broad)

def Emits (g : Pickup) (a : QSite → 𝓡) (F : Fat.Field) (f : PhysQ) : Prop :=
  ∀ p ∈ physQ.dom, f p = wave (a p) * F (g.site p)

variable {S : Sector} {g : Pickup} {a : QSite → 𝓡} {F : Fat.Field}
variable {f w : PhysQ} {p : QSite}

lemma Emits.flat (hf : Emits g a F f) (h : PastZero F) : Still f := by
  intro p hp hs
  rw [hf p hp, h _ (g.site_mem hp) hs, mul_zero]

lemma Emits.off (hf : Emits g a F f) (h : Broad S F) (hp : p ∈ physQ.dom)
    (he : ¬ Tube S (g.site p).1) : f =ᶠ[𝓝 p] 0 := by
  have hx := g.site_mem hp
  have hn : p.2 ≠ 0 := (tileMem hx).ne
  filter_upwards [physQ.isOpen.mem_nhds hp,
    (g.cd hn 0).reg.continuousAt.eventually (h.support.out hx he)] with p hp hz
  change F (g.site p) = 0 at hz
  rw [hf p hp, hz, mul_zero]
  rfl

variable {r : Motion}

structure Plays (k : Score) (g : Pickup) (a : QSite → 𝓡) (r : Motion) (p : QSite) : Prop where
  velocity : k.s.Match (g.site p) r p
  stationary : HasRegularDerivAlongAt p (k.s.vector (g.site p)) g.site (k.s.slide (g.site p))
  bend : HasRegularDerivAlongAt p (k.s.vector (g.site p)) a (k.h (g.site p))

/-- If carrier phase `a` varies at rate `h`, sampling the response
gives an exact physical solve. We need this match only on the sector. -/
lemma play (k : Score) (hf : Emits g a k.G f) (hw : Emits g a k.output w)
    (hr : ∀ p ∈ physQ.dom, Tube k.S (g.site p).1 → Plays k g a r p) :
    r.D w = f := by
  ext p hp
  by_cases he : Tube k.S (g.site p).1
  · obtain ⟨hv, hs, hb⟩ := hr p hp he
    rw [hf p hp, hv.D hp, via
      (hb.wave.mul ((k.solves_output (g.site_mem hp)).comp hs))
      (Eventually.mono (physQ.isOpen.mem_nhds hp) hw)]
    ring
  · have hpd v : TrigonometricField.pd v w p = 0 := by
      rw [TrigonometricField.pd_apply _ _ hp]
      exact via (HasRegularDerivAlongAt.const _) (hw.off k.wide_output hp he)
    rw [(hf.off k.wide hp he).self_of_nhds]
    simp [Motion.D, Motion.da, Motion.dq, TrigonometricField.dt, TrigonometricField.dz, hpd]

@[expose] public def pick (l : Line) : Pickup := ⟨l, 0, .inl (by simp)⟩

lemma via_pick {l : Line} {δ ε : ℚ} (he : Fat.Emits l δ ε F f) :
    Emits (pick l) (Fat.shift δ ε) F f := by
  intro p hp
  rw [he p hp, Pickup.site, Pickup.angle, show (pick l).e = 0 from rfl, add_zero]
  rfl

public lemma fat {s : Stream} (hs : s.Plays r) {l : Line} {δ ε : ℚ}
    (hf : Fat.Profile l δ F) (he : Fat.Emits l δ ε F f) (hg : PastZero F) :
    ∃ w, Fat w ∧ Still w ∧ r.D w = f := by
  have small : ‖(δ : 𝓡)‖ ≤ 1 := norm_ratCast_col_le δ
  let k : Score := {
    s
    S := Fat.activity l
    h := fun x => δ * s.v x
    regH := (RegularOn.const _).mul s.reg
    jetH := fun _ hx _ => ((JetBound.const _).mul (s.jet hx)).mono
      (mul_le_of_le_one_left (by tfast) small)
    spinH := fun _ hx _ e => congrArg _ (s.turnV hx e)
    G := F
    wide := hf.broad
    past := hg }
  have hp : Fat.Profile l δ k.output := {
    broad := k.wide_output
    periodic := fun x hx u d hd =>
      (one_mul _).symm.trans (k.cov_output (x := (x, u))
        (fun _ hy => (one_mul _).trans (hf.periodic _ hy.1 _ d hd)) ⟨hx, trivial⟩ (fun _ => .inl hd))
    cov := fun x hx u d hd => k.cov_output (x := (x, u)) (fun _ hy => hf.cov _ hy.1 _ d hd)
      ⟨hx, trivial⟩ (fun h => .inr ⟨l, d, .inl h, hd, rfl⟩) }
  have hm := hp.emit ε
  refine ⟨_, hp.fat ε, (via_pick hm).flat k.past_output,
    play k (via_pick he) (via_pick hm) ?_⟩
  intro p hp hy
  have ha : (pick l).At p := ⟨hp, Late.hot (x := _) hy.late, .inl hy.2⟩
  refine ⟨hs.matching ha, s.follows ha, (HasRegularDerivAlongAt.id.clm _).of_eq ?_⟩
  rw [Fat.shift_apply]
  change (δ : 𝓡) * _ + (ε : 𝓡) * 0 = _
  rw [mul_zero, add_zero]
  rfl

end

/-!
## Solving one wide voice on the quiet stream

First solve with the zero-mode axial and angular packets. Thus
the velocities on the phase lift give physical velocities even at
phase zero; we just use the tilt from a wide frequency.
-/

section
open Compact (Symbol chirp phase)

@[expose] public def Recent (f : TrigonometricField qSlab) : Prop :=
  ∀ x ∈ qSlab.dom, f x ≠ 0 → ¬ Plain (Frame.t x) ∧ Late (Frame.z x)

variable {f : TrigonometricField qSlab} {i : Label} {p : QSite}

/-- The beat doesn't use a resonance line; we slice at zero phase. -/
def cue (i : Label) := beat (Label.ω i) (Label.m i) i.2

lemma slice_site (p : QSite) : (pick 0).site p = (deckQ.base p, 0) := by
  simp [Pickup.site, Pickup.angle, pick, beat]

lemma convey {F : Fat.Field} (hf : Symbol .wide i f)
    (he : ∀ x ∈ qSlab.dom, F (x, 0) = (chirp i * f) x) :
    Emits (pick 0) (cue i) F (deckQ.voice i f) := by
  intro p hp
  rw [Deck.voice_apply _ _ _ hp, slice_site, he _ (deckQ.dom hp), hf.unchirp (deckQ.dom hp),
    ← mul_assoc, ← wave_add, cue, beat, add_assoc (Label.ω i * _)]
  rw [show phase i (Frame.t (deckQ.base p)) (Frame.z (deckQ.base p)) (deckQ.base p).2 =
    Label.ω i * (Frame.z p / p.2 - Frame.t p) from rfl, add_right_comm,
    add_neg_cancel, zero_add]

def tilt (i : Label) (x : Site) := Label.m i - Label.ω i * ℓ x

lemma jet_tilt {x} (hx : x ∈ chart)
    (hi : (Fat.resonance i).tune (q x)) : JetBound cap (tilt i) x 1 := by
  have m : ‖(Label.m i : 𝓡)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ..
  have h : JetBound cap (fun x => Label.ω i * ℓ x) x 1 := by
    obtain e | e := eq_or_ne (Label.ω i) 0
    · simpa [e] using ((JetBound.const (P := cap) (x := x) (0 : 𝓡)).mono (show ‖(0 : 𝓡)‖ ≤ 1 by simp))
    have g := ℓ_sharp (P := cap) hx (fun _ h => h.1.2)
      (R := 1 / ‖Label.ω i‖) (fun _ ha hq =>
        (le_div_iff₀ (norm_pos_iff.mpr e)).mpr
          (Compact.pitch_resonant i ha ((Fat.resonance i).shift hi hq)))
    exact ((JetBound.const _).mul g).mono (by trop [norm_pos_iff.mpr e])
  exact ((JetBound.const _).sub h).mono (max_le m le_rfl)

variable {r : Motion}

lemma follows_cue (s : Stream) (hp : p ∈ physQ.dom)
    (hi : (Fat.resonance i).tune p.2) :
    let x := (pick 0).site p
    HasRegularDerivAlongAt p (s.vector x) (cue i) (tilt i x * s.v x) := by
  intro x
  have hx : x ∈ chart := tileMem ((pick 0).site_mem hp)
  refine (beat_cd (p := p) hx.ne _ ..).of_eq ?_
  change Label.ω i * ((s.wind.u x * q x - z x * s.w x) / q x ^ 2 - 1) +
    (Label.m i : 𝓡) * s.v x + (i.2 : 𝓡) * 0 = _
  by_cases e : Width.wide.κ i = 0
  · simp [tilt, Compact.ω_zero e]
  · have c := Compact.resonance (deckQ.dom hp)
      (lt_of_le_of_lt hi (Width.zMax_lt_norm_κ e))
    rw [s.defect hx c, tilt]
    ring

/-- The match will hold on this slice for the quiet (zero-mode) stream. -/
@[expose] public def Hears (s : Stream) (r : Motion) : Prop :=
  ∀ p ∈ physQ.dom, Hot ((pick 0).site p) → s.Match ((pick 0).site p) r p

public lemma voice {s : Stream} (hs : Hears s r) (hf : Symbol .wide i f)
    (h : Recent f) :
    ∃ g, Symbol .wide i g ∧ Recent g ∧
      r.D (deckQ.voice i g) = deckQ.voice i f := by
  let k : Score := {
    s
    S := Fat.resonance i
    h := fun x => tilt i x * s.v x
    regH := ((RegularOn.const _).sub ((RegularOn.const _).mul ℓ_reg)).mul s.reg
    jetH := fun _ hx hi => ((jet_tilt hx hi).mul (s.jet hx)).mono (one_mul _).le
    spinH := fun _ hx _ he => congrArg _ (s.turnV hx he)
    G := Fat.turnLift i f
    wide := Fat.broad_turn hf (fun x hx he =>
      have hn := Fat.played_note hx he
      Fat.playing hf hx.1 hn (h _ hx.1 hn).2)
    past := fun x hx ht => not_not.mp (fun he => (h _ hx.1 (Fat.played_note hx he)).1 ht) }
  let g := star (chirp i) * TrigonometricField.slice 0 k.output
  have hw : Symbol .wide i g := k.wide_output.symbol (fun _ => id)
  refine ⟨g, hw, ?_, play k (convey hf ?_) (convey hw ?_) ?_⟩
  · intro x hx he
    have hn := right_ne_zero_of_mul he
    rw [TrigonometricField.slice_apply _ (show 0 ∈ φTile.dom from trivial) hx] at hn
    exact ⟨fun ht => hn (k.past_output _ ⟨hx, trivial⟩ ht),
      (k.wide_output.support _ ⟨hx, trivial⟩ hn).late⟩
  · intro x hx
    have ht : (x, 0) ∈ fatTile.dom := ⟨hx, trivial⟩
    change Fat.turnLift _ _ _ = _
    rw [Fat.turnLift_eq, Fat.turn_apply _ _ ht, mul_zero, wave_zero, one_mul]
  · intro x hx
    unfold g
    rw [Compact.chirp_cancel, TrigonometricField.slice_apply _ (show 0 ∈ φTile.dom from trivial) hx]
  · intro p hp hk
    refine ⟨hs p hp (Late.hot hk.late), ?_, follows_cue s hp hk.2⟩
    rw [show (pick 0).site = _ from funext slice_site]
    exact (HasRegularDerivAlongAt.id.clm deckQ.base).prod (.const 0)

end

end HarmonicTransfer.Wake.Axis.Replay
end

end OAI.MathematicalPhysics.NavierStokes
