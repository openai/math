module

public import OAI.NumberTheory.BSD.C13.Conserve.API
public import OAI.NumberTheory.BSD.C13.Conserve.LightXP
public import OAI.NumberTheory.BSD.C13.Mixed.Spec
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.C13.Light.Walk
import OAI.NumberTheory.BSD.C13.Conserve.Study
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.Reassociate
import OAI.NumberTheory.BSD.C06.LexCut.XP.Assoc
import OAI.NumberTheory.BSD.C13.Conserve.Meet
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.C13.CashRat
import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C07.Payload.Idem
import OAI.NumberTheory.BSD.C13.Light.Charge
import OAI.NumberTheory.BSD.C06.Poly.Interpolation

noncomputable section
open Filter Topology
open OAI.NumberTheory.RankCircuits.EC (Geo)
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C13.Conserve

open AG EP

/-!
## Energy shape on a marker tail

Feed leading-coefficient and energy estimates into the orientation
calculation, for the BSD rank proof. Here we work in any single
scope of markers; the estimates will be applied separately in each
enlargement by probes.
-/

section
open scoped CashRat ComplexOrder

variable {J : Scope} {S : BSD.Split J} {U x W B C : Width}

/-! ### Width facts -/

lemma marker_iff (hU : U.In S.m) :
    Marker S.m U x ↔ S.inTail U x ∧ x.In S.m := by
  constructor
  · intro h
    exact ⟨⟨h.good.mono S.m_sub,
      by rw [S.mm_of_m h.good.2, S.mm_of_m hU]; exact h.pd⟩, h.good.2⟩
  · rintro ⟨t, hx⟩
    exact ⟨⟨t.good.1, hx⟩, by rw [← S.mm_of_m hx, ← S.mm_of_m hU]; exact t.pd⟩

lemma Off.mm' (h : Off S.m S.u B) : S.mm B = 0 := h.mm
lemma Off.uu' (h : Off S.m S.u B) : S.uu B = 0 := h.uu

lemma Off.add_tail (h : Off S.m S.u B) (t : S.inTail U x) : S.inTail U (x + B) :=
  t.add_mm (S.union ▸ h.good) h.mm'.ge

lemma Off.scale (h : Off S.m S.u B) (t : ℚ) :
    S.scale t B = t • B := by
  rw [BSD.Split.scale_def, BSD.Split.mu_def, h.mm', h.uu', sub_zero, sub_zero,
    smul_zero, zero_add, add_zero]

variable {f : Width → ℝ}

private lemma scale_degree (h : S.HasLeading f)
    (hw : S.pos W) (hx : S.mm W = x) :
    ∃ a : ℝ, ∀ t : ℚ, f (S.scale t W) = f x + t*a + (t:ℝ)^2 * S.leading f W := by
  subst x
  obtain ⟨a, ha⟩ := h.scale_shift hw.mm hw (S.mm_mm W).symm
  exact ⟨a, fun t => by simpa using ha t⟩

private lemma scale_leading (h : S.HasLeading f)
    (hw : S.pos W) (t : ℚ) :
    S.leading f (S.scale t W) = (t:ℝ)^2 * S.leading f W := by
  obtain ⟨a, ha⟩ := scale_degree h hw rfl
  rw [BSD.Split.leading, S.scale_scale, neg_one_mul, ha t, ha (-t),
    S.mm_scale, Rat.cast_neg]
  ring

private lemma scale_fixed (hw : x.In S.m) (hC : GoodWidthIn S.u C) :
    S.scale (-1) (x + C) = x + C := by
  rw [map_add, S.scale_of_m hw, S.scale_of_u hC.2, neg_one_sq, one_smul]

private lemma lead_pure (f : Width → ℝ) (hx : x.In S.m) (hC : GoodWidthIn S.u C) :
    S.leading f (x + C) = f (x + C) - f x := by
  rw [BSD.Split.leading, scale_fixed hx hC, map_add, S.mm_of_m hx,
    S.mm_of_u hC.2, add_zero, add_self_div_two]

private lemma add_degree (h : S.HasLeading f)
    (hw : S.pos W) (hC : GoodWidthIn S.u C) (hx : S.mm W = x) :
    f (W + C) = f W + S.leading f (x + C) := by
  subst x
  have e : S.mm (S.mm W + C) = S.mm W := by
    rw [map_add, S.mm_mm, S.mm_of_u hC.2, add_zero]
  obtain ⟨a, ha⟩ := h.scale_shift hw (hw.mm.add_u hC) e
  have h₁ := ha 1
  have h₂ := ha (-1)
  rw [S.scale_one, e, add_sub_cancel_left] at h₁
  rw [scale_fixed (S.mm_supp W) hC, e, add_sub_cancel_left] at h₂
  cash only [h₁, h₂]

private lemma add_leading (h : S.HasLeading f)
    (hw : S.pos W) (hC : GoodWidthIn S.u C) (hx : S.mm W = x) :
    S.leading f (W + C) = S.leading f W + S.leading f (x + C) := by
  rw [BSD.Split.leading, BSD.Split.leading, map_add, S.scale_of_u hC.2,
    neg_one_sq, one_smul, add_degree h hw hC hx,
    add_degree h (hw.scale (-1)) hC ((S.mm_scale _ _).trans hx),
    map_add, S.mm_of_u hC.2, add_zero]
  ring

/-! ### Setup on a marker tail -/

variable {A : AC} {E : Geo} {F : BLex (widthChart E J) A}
  {L : Light S F} {T : Tiles} {I : Inlay T L} {X : F.RCut}

structure Landscape (U : Width) (I : Inlay T L) (X : F.RCut) : Prop where
  base : GoodWidthIn S.m U
  nn : 0 ≤ U
  good : ∀ W, S.pos W → F.Good W
  flat : ∀ W, S.inTail U W → X.Good W
  stable : I.Stable X.toCut

def lead (S : BSD.Split J) (X : F.RCut) (W : Width) :=
  S.leading (⊤ : F.RCut).degree W - S.leading X.degree W

/-- The leading-coefficient polynomial (ambient minus vanishing). -/
def packet (S : BSD.Split J) (X : F.RCut) : Poly := interpolate J (lead S X)

/-- Matching the polynomial inputs in an enlarged marker scope. -/
structure Fits (U : Width) (I : Inlay T L) (X : F.RCut)
    (p d : Poly) (R : (n : ℕ) → T.α n → Poly) : Prop extends Landscape U I X where
  p_eval {W : Width} : S.inTail U W → p W = lead S X W
  d_eval {W : Width} : S.inTail U W → d W = (⊤ : F.RCut).degree W
  R_eval (n : ℕ) (i : T.α n) {W : Width} : S.inTail U W → R n i W = I.maskRank X.toCut n i W

namespace Landscape
variable (h : Landscape U I X)
include h

theorem pos (t : S.inTail U W) : S.pos W := t.lower h.nn

theorem marker (hx : Marker S.m U x) : S.inTail U x := ((marker_iff h.base.2).mp hx).1

theorem goodGen (W) (t : S.pos W) : F.gen.Good W := (h.good W t).gen

variable [MixedAPI]

theorem leading (Y : F.RCut) : S.HasLeading Y.degree :=
  MixedAPI.hasLeading L h.goodGen Y

theorem flatLeading : S.HasFlatLeading U X.degree :=
  MixedAPI.hasFlatLeading L h.goodGen X (fun W _ => h.flat W)

theorem affine (t : S.inTail U x) (hq : SquareStep J W) :
    2 * lead S X (x + W) = lead S X x + lead S X (x + W + W) := by
  have hp : EStep J W := by
    cases hq with
    | axis hi =>
      simpa only [two_smul] using
        EStep.smul_outer (S.good_axis hi) (show (0 : ℚ) ≤ 2 from zero_le_two)
    | smul_outer hx pos => exact EStep.smul_outer (S.goodRow_of_color hx) pos.le
  have g := MixedAPI.hasFlatLeading L h.goodGen ⊤ (T := U)
    (fun V v _ => LexMod.Cut.top_good.mpr (h.goodGen V v))
  symm
  rw [add_comm, lead, lead, lead, sub_add_sub_comm, g.affine (h.pos t) t hp,
    h.flatLeading.affine (h.pos t) t hp, mul_sub]

end Landscape

/-! ### Mixed rays and Hessian bounds -/

namespace Fits

variable {p d : Poly} {R : (n : ℕ) → T.α n → Poly}
  (h : Fits U I X p d R)
include h

section
variable [MixedAPI]

private lemma add (t : S.inTail U W) (hx : S.mm W = x) (hC : GoodWidthIn S.u C) :
    p (W + C) = p W + p (x + C) := by
  subst x
  rw [h.p_eval (t.add_u hC), h.p_eval t, h.p_eval (t.mm.add_u hC), lead, lead, lead,
    add_leading (h.leading ⊤) (h.pos t) hC rfl,
    add_leading (h.leading X) (h.pos t) hC rfl, sub_add_sub_comm]

private lemma quad (t : S.inTail U W) (q : ℚ) :
    p (S.scale q W) = (q:ℝ)^2 * p W := by
  rw [h.p_eval (t.scale q), h.p_eval t, lead, lead,
    scale_leading (h.leading ⊤) (h.pos t) q,
    scale_leading (h.leading X) (h.pos t) q, mul_sub]

private lemma p_ray (hx : Marker S.m U x) (hB : Off S.m S.u B) :
    ((D B)^2 • p) x = 2 * p (x + B) := by
  refine (ray 0 0 _ (fun q => ?_)).2
  rw [mul_zero, add_zero, zero_add, ← h.quad (hB.add_tail (h.marker hx)) q,
    map_add, S.scale_of_m hx.good.2, hB.scale]

private lemma d_ray (hx : Marker S.m U x) (hB : Off S.m S.u B) :
    ((D B)^2 • d) x = 2 * S.leading (⊤ : F.RCut).degree (x + B) := by
  have t := hB.add_tail (h.marker hx)
  have e : S.mm (x + B) = x := by rw [map_add, S.mm_of_m hx.good.2, hB.mm', add_zero]
  obtain ⟨a, ha⟩ := scale_degree (h.leading ⊤) (h.pos t) e
  refine (ray ((⊤ : F.RCut).degree x) a _ (fun q => ?_)).2
  rw [← ha q, ← h.d_eval (t.scale q), map_add, S.scale_of_m hx.good.2, hB.scale]

lemma bounds : Bounds S.m S.u U p d := by
  intro x B hx hB
  have t := hB.add_tail (h.marker hx)
  have z : S.uu (x + B) = 0 := by rw [map_add, S.uu_of_m hx.good.2, hB.uu', zero_add]
  rw [h.d_ray hx hB, h.p_ray hx hB, h.p_eval t, lead]
  exact ⟨mul_le_mul_of_nonneg_left
    (by cash only [(h.leading X).nonpos (h.pos t) z]) zero_le_two,
    mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr
      (MixedAPI.leading_nested L h.goodGen le_top (h.pos t) z))⟩

end

/-! ### Energy convergence -/

variable [LexLength] [ChargeAPI]

private lemma pure_lim (hx : Marker S.m U x) (hC : GoodWidthIn S.u C) :
    Tendsto (fun n => ∑ i, R n i x * L.lamp.g (T.rep n i) C)
      atTop (𝓝 (p (x + C))) := by
  have t := h.marker hx
  rw [h.p_eval (t.add_u hC), lead, lead_pure _ hx.good.2 hC, lead_pure _ hx.good.2 hC]
  have blind := F.gen.blind_of_good S h.goodGen
  have lim (Y : F.RCut) := L.tendsto_moment_degree blind Y t.good (hC.mono S.u_sub)
  simp only [S.uu_of_u hC.2] at lim
  refine (I.tendsto_mask_qlen h.stable (lim X) (lim ⊤)).congr fun n =>
    Finset.sum_congr rfl (fun i _ => ?_)
  rw [h.R_eval n i t]
  exact mul_comm _ _

private lemma pure_D (hx : Marker S.m U x) (hC : GoodWidthIn S.u C) :
    (D C • p) x = p (x + C) := by
  refine (ray 0 _ 0 (fun q => ?_)).1
  rw [mul_zero, add_zero, zero_add]
  refine tendsto_nhds_unique (h.pure_lim hx (hC.qsmul S.allDiv_u q))
    (((h.pure_lim hx hC).const_mul _).congr fun n => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, smul_eq_mul, mul_left_comm]

theorem shape [MixedAPI] : Shape S.m S.u U L.lamp T.rep p d R where
  bounds := h.bounds
  energy _ _ hx hC := by
    rw [h.pure_D hx hC]
    exact h.pure_lim hx hC
  shift {x B C} hx hB hC := by
    have e : S.mm (x + B) = x := by rw [map_add, S.mm_of_m hx.good.2, hB.mm', add_zero]
    rw [h.pure_D hx hC, h.p_ray hx hB,
      mul_div_cancel_left₀ _ two_ne_zero, h.add (hB.add_tail (h.marker hx)) e hC]

end Fits

/-! ### Conservation given consistent extensions -/

variable [A.Tensor]
  {p d : Family} {R : (n : ℕ) → T.α n → Family}
  {P : Probes E A.N}

/-- Compatibility with the actual degree and Hermitian form observables. -/
structure Tested (U : Width) (I : Inlay T L) (X : F.RCut) (P : Probes E A.N)
    (p d : Family) (R : (n : ℕ) → T.α n → Family) : Prop
    extends Study S U L.lamp T.rep p d R where
  home : Fits U I X (p ∅) (d ∅) (fun n i => R n i ∅)
  dH : H J d = P.dH F
  rankH (n : ℕ) (i : T.α n) : H J (R n i) = I.maskPair P X.toCut n i

namespace Tested

variable {ι : Type} {D : Pairs S ι} {a c : ι → ℚ}

omit [A.Tensor] in
private lemma center_single [DecidableEq ι] (D : Pairs S ι) (a c : ι → ℚ) (j : ι) :
    D.center a c (Pi.single j 1) = D.center a c 0 +
      turns (D.y j) (D.z j) D.lam (D.mu j) (a j) (c j) +
      moves D.lam (D.mu j) (a j) (c j) := by
  rw [Pi.single, D.center_update_sub a c rfl, neg_one_smul, neg_add,
    one_pow, one_smul, turns, smul_neg, smul_neg, moves]

variable (h : Tested U I X P p d R)
include h

private lemma diff (t : S.inTail U x) (n : ℕ) (i : T.α n)
    {y : Axis} (hy : y ∈ S.m) :
    (u y.row • R n i ∅) x =
      I.maskRank X.toCut n i (x + y.sq) - I.maskRank X.toCut n i x := by
  have t' := t.add_step (EStep.outer (S.good_axis (S.m_sub hy)))
  rw [u_eq y.sqRow, sub_smul, one_smul, Poly.sub_apply, shift_apply',
    h.home.R_eval n i t, h.home.R_eval n i t']

theorem conserved [MixedAPI] [TestAPI]
    (adm : I.Admissible P D a c X)
    (anch : L.Anchored P D (D.center a c 0))
    (pos : S.Positive (D.coef a c))
    (tail : S.inTail U (D.center a c 0))
    (mass : D.Conserved a c (fun W => (F.eval W).mass))
    (bound : ∃ M, ∀ t, (F.eval (D.center a c t)).call 0 ≤ M) :
    D.Conserved a c X.degree := by
  classical
  refine Pairs.conserved_of_leading L h.home.good pos bound (fun j => ?_)
  rw [← (Pairs.conserved_top mass).leading (Pi.single j 1), eq_comm, ← sub_eq_zero,
    ← lead, ← h.home.p_eval (D.inTail_center (D.center_zero a c ▸ tail) _),
    center_single, anch.lam_eq]
  have m : Marker S.m U (D.center a c 0) := (marker_iff h.home.base.2).mpr
    ⟨tail, by rw [D.center_zero]; exact S.diag_supp _⟩
  refine h.cancel m (D.y_mem j) (D.z_mem j) (anch.mem j) ?_ _ _ ?_ ?_
  · rw [h.dH]
    exact anch.calib j
  · intro n i
    rw [h.home.R_eval n i tail, h.diff tail n i (D.y_mem j), h.diff tail n i (D.z_mem j)]
    exact adm.rank j n i
  · simp only [h.rankH]
    exact adm.residual j

end Tested

end

/-!
## Extension of the marker-tail calculation to new markers

Tensor the cut with genuinely neutral probes and compare leading
coefficients, for the BSD rank proof.
-/

section
open ShaFiniteness ShaFiniteness.Stage

variable {A : AC} {E : Geo} {J K J' : Scope} {S : BSD.Split J} {S' : BSD.Split J'}
  {F : BLex (widthChart E J) A} {G : BLex (widthChart E K) A}
  {F' : BLex (widthChart E J') A}
  {L : Light S F} {T : Tiles} {I : Inlay T L} {X : F.RCut} {U W : Width}

/-- Preimage of the vanishing cut through a tile. -/
abbrev strand (I : Inlay T L) (X : F.RCut) (n : ℕ) (i : T.α n) : F.gen.Cut :=
  (I.mask n i).comap X.toCut

/-- Local Euler polynomial for the rank weight. -/
def score (I : Inlay T L) (X : F.RCut) (n : ℕ) (i : T.α n) : Poly :=
  F.gen.volEuler - (strand I X n i).sub.volEuler

namespace Landscape

variable (h : Landscape U I X)
include h

lemma valid : GoodWidthIn J U := h.base.mono S.m_sub

lemma eventually : ∀ᶠ W in tail J, S.inTail U W := by
  obtain ⟨_, t⟩ := (S.above_proj h.valid).exists
  exact eventually_tail.mpr ⟨_, t.good, fun _ v le => t.mono v le⟩

lemma imprint [MixedAPI] (t : S.inTail U W) : packet S X W = lead S X W :=
  interpolate_apply_of_sqAffine (h.eventually.mono fun _ t _ => h.affine t) t.good
    (fun _ hd _ hi => h.affine (t.add hd.valid hd.nonneg) (.axis hi))

lemma strand_good (n : ℕ) (i : T.α n) (t : S.inTail U W) :
    (strand I X n i).sub.Good W :=
  LexMod.Hom.Idem.good_comap ((I.diag n).idem i) (h.goodGen _ (h.pos t))
    (h.flat _ t) (h.stable n i)

lemma strand_hasGood (n : ℕ) (i : T.α n) :
    (strand I X n i).sub.HasGood :=
  let ⟨_, t⟩ := h.eventually.exists
  (h.strand_good n i t).hasGood

lemma score_eval [EulerAPI] (n : ℕ) (i : T.α n) (t : S.inTail U W) :
    score I X n i W = I.maskRank X.toCut n i W := by
  rw [score, Poly.sub_apply, F.gen.volEuler_eval (h.goodGen _ (h.pos t)),
    LexMod.volEuler_eval _ (h.strand_good n i t)]
  rw [Inlay.maskRank, HeckeWeil.AR.qlen, Obj.len_top]
  exact congrArg (_ - ·) ((strand I X n i).eval W).vol_sub

lemma degree_eval [EulerAPI] (t : S.inTail U W) :
    F.degreeEuler W = (⊤ : F.RCut).degree W := by
  rw [BLex.RCut.degree_top, F.degreeEuler_eval (h.good _ (h.pos t))]

end Landscape

/-- The hypotheses needed to use a bunch of markers as extra probes. -/
structure Sleeve (G : BLex (widthChart E K) A) : Prop where
  neutral (W : Width) : (G.eval W).Neutral
  good : G.GoodPD

variable [A.Tensor] {x : BLex.IsBox₂ F G F'}

lemma Landscape.spread [LightXP] [A.Tilted]
    (h : Landscape U I X)
    (m : Sleeve G)
    (ext : S.Extends S' K) (ok : x.RCutOK) :
    ∃ (L' : Light S' F') (I' : Inlay T L'), L'.lamp = L.lamp ∧
      Landscape U I' (ok.cyl X) ∧
      ∀ n i, strand I' (ok.cyl X) n i = x.gen.cyl (strand I X n i) := by
  obtain ⟨L', lamp, _, lift⟩ := L.markerExtension x ext (fun _ _ => m.neutral _)
  obtain ⟨I', mark⟩ := lift I
  have tie (n i) : strand I' (ok.cyl X) n i = x.gen.cyl (strand I X n i) :=
    ok.gen.comap_cyl ok.gen (mark n i) (fun _ _ _ h => h) X.toCut
  exact ⟨L', I', lamp,
    { base := h.base.mono ext.sub.m
      nn := h.nn
      good := x.good_pos_ext ext h.good m.good
      flat := (ok.gen.cylXP X.toCut).good_inTail_ext ext h.valid h.flat m.good.gen
      stable := fun n i => le_trans (ok.gen.cyl_mono (h.stable n i)) (tie n i).ge },
    tie⟩

namespace Sleeve

variable [stage.GradeAPI] (m : Sleeve G) (ext : S.Extends S' K) (ok : x.RCutOK)
include m ext

private lemma leading_split {V : Width} (hw : GoodWidthIn J W) (hv : GoodWidthIn K V)
    (X : F.RCut) :
    S'.leading (ok.cyl X).degree (W + V) = S.leading X.degree W * (G.eval V).rank := by
  rw [BSD.Split.leading, BSD.Split.leading, ext.scale hw.2 hv.2, ext.mm hw.2 hv.2,
    ok.degree_cyl ext.toFParts₂ hw hv, ok.degree_cyl ext.toFParts₂ (hw.scale S _) hv,
    ok.degree_cyl ext.toFParts₂ (hw.mm' S) hv, (m.neutral V).mass_zero]
  ring

lemma lead_split {V : Width} (hw : GoodWidthIn J W) (hv : GoodWidthIn K V)
    (X : F.RCut) :
    lead S' (ok.cyl X) (W + V) = lead S X W * (G.eval V).rank := by
  rw [lead, lead, ← ok.cyl_top, m.leading_split ext ok hw hv, m.leading_split ext ok hw hv,
    sub_mul]

lemma split [EulerAPI] {p p' : Poly}
    (h : ∀ᶠ W in tail J, p W = lead S X W)
    (h' : ∀ᶠ W in tail J', p' W = lead S' (ok.cyl X) W) :
    EP.Split J K p' p G.rankEuler := by
  apply split_of_tail
  have hu : J ∪ K = J' := ext.union
  have plus := eventually_tail_add (s := J) (t := K)
    (p := fun W => p' W = lead S' (ok.cyl X) W) (by rwa [hu])
  filter_upwards [plus, eventually_goodWidthIn J, h] with W hh hw eq
  filter_upwards [hh, eventually_goodWidthIn K, eventually_pd K] with V hh hv pd
  rw [eq, hh, m.lead_split ext ok hw hv, G.rankEuler_eval (m.good V hv pd)]

end Sleeve

end

/-!
## The energy shape over a family of probes

The leading coefficient packet extends to a genuine consistent family.
For each bunch along the extended marker tail, we realize simultaneously
the degree and all mask weights by their genuine extended Euler polynomials.
This allows the oriented cancellation calculation to conclude conservation,
for the BSD rank proof.
-/

section

variable {A : AC} {E : Geo} {J : Scope} {S : BSD.Split J}
  {F : BLex (widthChart E J) A}
  {L : Light S F} {T : Tiles} {I : Inlay T L} {X : F.RCut} {U : Width}
  [A.Tensor] [A.Ntensor]
  {P : Probes E A.N} {k : A.KLin Kalg}

def weights (I : Inlay T L) (X : F.RCut) (P : Probes E A.N)
    (k : A.KLin Kalg) (n : ℕ) (i : T.α n) : Family :=
  P.gen.xp k.G F.gen - P.gen.xp k.G (strand I X n i).sub

/-- Context incl. Euler-testing laws. -/
structure Trial (U : Width) (I : Inlay T L) (X : F.RCut)
    (P : Probes E A.N) (k : A.KLin Kalg) : Prop extends Landscape U I X where
  linear : F.IsLinear k
  degree : P.DegreeRules k
  gen : P.gen.Rules k.G

namespace Trial
variable (h : Trial U I X P k)
include h

lemma regular : F.Regular k :=
  ⟨h.linear, (h.good _ S.pos_proj_m).hasGood⟩

lemma regGen : F.gen.Regular k.G := ⟨h.linear.gen, h.regular.hasGood.gen⟩

lemma regStrand (n : ℕ) (i : T.α n) : (strand I X n i).sub.Regular k.G :=
  ⟨(strand I X n i).isLinear h.linear.gen, h.strand_hasGood n i⟩

lemma rank_xp (n : ℕ) (i : T.α n) :
    XP (P.gen.tau k.G) J (weights I X P k n i) :=
  (h.gen.xp_ok h.regGen).sub_family (h.gen.xp_ok (h.regStrand n i))

lemma rank_H (n : ℕ) (i : T.α n) :
    H J (weights I X P k n i) = I.maskPair P X.toCut n i := by
  funext W
  unfold weights
  change HL J W (_ - _) = _ - _
  rw [map_sub, HL_apply, HL_apply, ← h.gen.H_eq h.regGen, ← h.gen.H_eq (h.regStrand n i)]

variable [MixedAPI]

lemma home [EulerAPI] :
    Fits U I X (packet S X) (P.dxp k F ∅) (fun n i => weights I X P k n i ∅) where
  toLandscape := h.toLandscape
  p_eval := h.imprint
  d_eval t := by rw [h.degree.dxp_empty h.regular, h.degree_eval t]
  R_eval n i W t := by
    rw [weights, Pi.sub_apply, h.gen.xp_empty h.regGen, h.gen.xp_empty (h.regStrand n i)]
    exact h.score_eval n i t

lemma eventual_base : ∀ᶠ W in tail J, packet S X W = lead S X W :=
  h.eventually.mono fun _ => h.imprint

end Trial

/-- Representation by an external product and its cylinder. -/
structure Expansion (S : BSD.Split J) (X : F.RCut) {K : Scope}
    (G : BLex (widthChart E K) A) (p : Poly) : Prop where
  supp : p.On (J ∪ K)
  rep :
    ∃ (S' : BSD.Split (J ∪ K)) (_ : S.Extends S' K)
      (F' : BLex (widthChart E (J ∪ K)) A) (x : BLex.IsBox₂ F G F') (ok : x.RCutOK),
      ∀ᶠ W in tail (J ∪ K), p W = lead S' (ok.cyl X) W

omit [A.Ntensor] in
/-- Compatibility of expansions upon splitting a probe bunch.
The key point is that a cylinder for the large bunch is still
a cylinder on the intermediate scope, for an appropriate product. -/
lemma Expansion.split [EulerAPI] [stage.GradeAPI] [LexCutXP] [LexMod.XPStageAPI]
    [LexCogenAPI] [stage.SetupAPI] [EncodeAPI] [MarkAPI] [LexMod.XPUpgradeAPI]
    {a b c : Scope} {G : BLex (widthChart E a) A} {H : BLex (widthChart E b) A}
    {N : BLex (widthChart E c) A}
    {p q : Poly} (h : Expansion S X G p) (h' : Expansion S X N q)
    (part : FParts₂ a b c) (z : BLex.IsBox₂ G H N)
    (m : Sleeve H) :
    EP.Split (J ∪ a) b q p H.rankEuler := by
  obtain ⟨S', e, _, x, ok, hp⟩ := h.rep
  obtain ⟨S'', e', _, x', ok', hq⟩ := h'.rep
  have left : FParts₂ (J ∪ a) b (J ∪ c) :=
    ⟨Finset.disjoint_union_left.mpr ⟨e'.disj.mono_right part.right, part.disj⟩,
      by rw [Finset.union_assoc, part.union]⟩
  have assoc : LexMod.BoxAssoc J a b (J ∪ a) c (J ∪ c) :=
    ⟨e.toFParts₂, part, left, e'.toFParts₂⟩
  let y := assoc.assocLeftB x z x'
  have comp := assoc.assocLeftB_coherent x z x'
  have ok₂ := y.rcutOK_of_box left
  have eq : ok₂.cyl (ok.cyl X) = ok'.cyl X := BLex.RCut.toCut_injective (comp.gen.cyl _)
  have ex : S'.Extends S'' b := ⟨left, e'.u_eq.trans e.u_eq.symm⟩
  exact m.split ex ok₂ hp (eq.symm ▸ hq)

/-- Representation with shape at a probe bunch. -/
def View (U : Width) (I : Inlay T L) (X : F.RCut)
    (P : Probes E A.N) (k : A.KLin Kalg) (b : Finset Test) (p : Poly) : Prop :=
  Expansion S X (P.manyB k b) p ∧
  Shape (S.m ∪ axes b) S.u U L.lamp T.rep p (P.dxp k F b) (fun n i => weights I X P k n i b)

namespace Trial

variable (h : Trial U I X P k) {a b : Finset Test}
include h

lemma sleeve [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI]
    (hb : Bunch b) : Sleeve (P.manyB k b) where
  neutral W := BLex.ofNeutral_neutral _ _
  good := by
    intro W hw pd
    have back := (GoodWidthIn.proj (axes_allDiv b)).neg.pd_perturb pd
    have pos : ∀ᶠ q : ℚ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
    obtain ⟨q, hq, hpd⟩ := (pos.and (back.filter_mono nhdsWithin_le_nhds)).exists
    refine (h.degree.good_many_proj hb hq).over.of_pd hw ?_
    rw [Rat.cast_smul_eq_qsmul, sub_eq_add_neg, ← smul_neg]
    exact hpd

variable [LexMod.XPStageAPI] [LexCogenAPI]

lemma gen_eq (hb : OK {.E} J b)
    {M : LexMod (widthChart E J) A.G} {N : LexMod (widthChart E (J ∪ axes b)) A.G}
    (x : LexMod.IsBox₂ M (P.manyB k b).gen N) :
    P.gen.xp k.G M b = N.volEuler := by
  obtain ⟨e⟩ := h.degree.many_gen hb.bunch
  let y := x.congr (.refl _) e.symm (.refl _)
  have can : LexMod.CanBox₂ _ _ _ := ⟨_, ⟨y⟩⟩
  exact (can.isBox.compare y ((FParts₂.of_disjoint hb.disj).boxDense _)).volEuler_eq

lemma weights_eq (hb : OK {.E} J b)
    {S' : BSD.Split (J ∪ axes b)}
    {F' : BLex (widthChart E (J ∪ axes b)) A}
    {x : BLex.IsBox₂ F (P.manyB k b) F'} (ok : x.RCutOK)
    {L' : Light S' F'} {I' : Inlay T L'}
    (tie : ∀ n i, strand I' (ok.cyl X) n i = x.gen.cyl (strand I X n i))
    (n : ℕ) (i : T.α n) :
    weights I X P k n i b = score I' (ok.cyl X) n i := by
  rw [weights, Pi.sub_apply, score, tie,
    h.gen_eq hb x.gen,
    h.gen_eq hb (ok.gen.cylXP _)]

variable [EulerAPI] [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI]

lemma build_view [MixedAPI] [LexLength] [ChargeAPI]
    [LightXP] [A.Tilted] (hb : OK {.E} J b)
    {F' : BLex (widthChart E (J ∪ axes b)) A}
    {x : BLex.IsBox₂ F (P.manyB k b) F'} (ok : x.RCutOK)
    (deg : P.dxp k F b = F'.degreeEuler) :
    ∃ p, View U I X P k b p := by
  have ad := axes_allDiv b
  have unif : Uniform (axes b) .E := ⟨fun _ hi => hb.colors hi (ad hi), ad⟩
  let S' := S.extend _ unif
  have ext : S.Extends S' (axes b) := S.extends_extend unif hb.disj
  obtain ⟨L', I', lamp, spread, tie⟩ := h.spread (h.sleeve hb.bunch) ext ok
  have fits : Fits U I' (ok.cyl X) (packet S' (ok.cyl X)) (P.dxp k F b)
      (fun n i => weights I X P k n i b) :=
    { spread with
      p_eval := spread.imprint
      d_eval := fun t => by rw [deg, spread.degree_eval t]
      R_eval := fun n i _ t => by rw [h.weights_eq hb ok tie, spread.score_eval n i t] }
  have shape := fits.shape
  rw [ext.m_eq, ext.u_eq, lamp] at shape
  exact ⟨_, ⟨interpolate_on _ _,
    _, ext, F', x, ok, spread.eventually.mono fun _ => fits.p_eval⟩, shape⟩

omit [LexMod.XPStageAPI] [LexCogenAPI] in
lemma empty [MixedAPI] {p : Poly} (v : View U I X P k ∅ p) {W : Width}
    (hw : W.In J) : p W = packet S X W := by
  obtain ⟨_, ext, _, _, ok, hp⟩ := v.1.rep
  have m := h.sleeve Bunch.empty
  rw [(m.split ext ok h.eventual_base hp).left hw, ← h.degree.tau_rank Bunch.empty,
    (h.degree.dxp_ok h.regular).qt.empty, Poly.one_apply, mul_one]

variable [LexCutXP]

lemma exists_view [MixedAPI] [LexLength] [ChargeAPI]
    [LexMod.XPAPI] [LightXP] [A.Tilted] (b : Finset Test) :
    ∃ p, OK {.E} J b → View U I X P k b p := by
  by_cases hb : OK {.E} J b
  · have parts := FParts₂.of_disjoint hb.disj
    let x := (parts.canBBox k h.linear (h.degree.regular_many hb.bunch).linear).isBox
    obtain ⟨p, v⟩ := h.build_view hb (x.rcutOK_of_box parts) rfl
    exact ⟨p, fun _ => v⟩
  · exact ⟨0, fun b => False.elim (hb b)⟩

variable [stage.SetupAPI] [EncodeAPI] [MarkAPI] [LexMod.XPUpgradeAPI]

lemma split {p q : Poly} (v : View U I X P k a p) (w : View U I X P k (a ∪ b) q)
    (bunch : Bunch (a ∪ b)) (dj : Disjoint a b) :
    EP.Split (J ∪ axes a) (axes b) q p (P.tau k.N b) := by
  obtain ⟨z⟩ := h.degree.many_union bunch dj
  rw [h.degree.tau_rank bunch.right]
  exact v.1.split w.1 ⟨bunch.disj_axes dj, (axes_union a b).symm⟩ z
    (h.sleeve bunch.right)

lemma tested [MixedAPI] [LexLength] [ChargeAPI]
    [LexMod.XPAPI] [LightXP] [A.Tilted] :
    ∃ p : Family, Tested U I X P p (P.dxp k F) (weights I X P k) := by
  choose p v using h.exists_view
  have colors : Colors {.E} J := fun _ hi _ => S.uniform.1 hi
  have xp := h.degree.dxp_ok h.regular
  exact ⟨p, {
    scope := L.scope_eq
    packet := ⟨_, {
      qt := xp.qt
      colors := colors
      sub := Finset.Subset.rfl
      «on» := fun _ hb => (v _ hb).1.supp
      split := fun _ _ hab => h.split (v _ hab.left) (v _ hab) hab.bunch
    }⟩
    deg := ⟨_, xp.fewer (Set.subset_univ _) colors⟩
    rank := fun n i => ⟨_, (h.rank_xp n i).fewer (Set.subset_univ _) colors⟩
    shape := fun _ hb => (v _ hb).2
    home := { h.home with
      p_eval := fun t => (h.empty (v _ .empty) t.good.2).trans (h.home.p_eval t) }
    dH := (h.degree.dH_eq h.regular).symm
    rankH := h.rank_H
  }⟩

end Trial

end

public theorem conserveAPI
    [MixedAPI] [TestAPI] [EulerAPI] [LightXP] [LexCutXP]
    [LexMod.XPStageAPI] [stage.GradeAPI] [Probes.API] [Probes.DegreeAPI]
    [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI] [LexMod.XPAPI]
    [LexLength] [ChargeAPI]
    [stage.SetupAPI] [EncodeAPI] [MarkAPI] [LexMod.XPUpgradeAPI] : ConserveAPI where
  conserved := by
    intro E J A tensor tilt ntensor S F k L T I P _ _ _ _ X B adm hp lin good
      anch pos base nn tail flat mass bound
    have trial : Trial B I X P k :=
      ⟨⟨base, nn, good, flat, adm.stable⟩, lin, hp.degree, hp.degree.good_gen.api⟩
    obtain ⟨_, tested⟩ := trial.tested
    exact tested.conserved adm anch pos tail mass bound

end OAI.NumberTheory.BSD.C13.Conserve
