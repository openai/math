module

public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Red.API
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C07.Melt.Rank.API
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Pair.Rooting.Shade
public import OAI.NumberTheory.BSD.C07.Rays.API
public import OAI.NumberTheory.BSD.C07.Trial.EulerBridge

import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C07.Melt.Combustion
import OAI.NumberTheory.BSD.C07.Melt.Rank.Act
import OAI.NumberTheory.BSD.C07.Melt.Rank.Reach
import OAI.NumberTheory.BSD.C07.Pair.Mass
import OAI.NumberTheory.BSD.C07.Pair.SplitAction
import OAI.NumberTheory.BSD.C07.Payload.BoardRates
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.Test.GenAPI
import OAI.NumberTheory.BSD.Central.Point.Flat

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
open Trial

/-!
## Pair length

The simultaneous cone study cut displays on diagonal widths.
Measure its generic length, including the scale from spectators.
-/
section

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]

namespace Leg

variable (L L' : Leg κ)

abbrev slots := vec L.i L'.i
abbrev shifts := vec L.τ L'.τ
abbrev slopes := vec L.d.ell L'.d.ell

end Leg

omit [RFClosed] in
lemma bound {B : Box} {d : Dial} {e : ℝ} (h : d.Good B e)
    {a c : ℚ} (ha : d.aq / 2 ≤ a) (hc : d.cq / 2 ≤ c) :
    e ≤ harm (B.band.lower * a) c :=
  h.half_harm.trans (harm_mono
    (mul_pos B.band.lower_pos (Rat.cast_pos.mpr (half_pos d.aq_pos)))
    (Rat.cast_pos.mpr (half_pos d.cq_pos))
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr ha) B.band.lower_pos.le)
    (Rat.cast_le.mpr hc))

namespace Scene

variable (s : Scene S E κ) (L L' : Leg κ)

abbrev deck {η : Type} [Finite η] (a : κ → ℚ) (c : η → ℚ) :=
  s.T.pkt.board s.B s.w (.diag a) c

abbrev cone (e : ℝ) : s.GenericCut L :=
  (s.board L).diag (.axis L.i) () L.τ L.d.ell e

abbrev diags (e e' : ℝ) (a : κ → ℚ) (c : Bool → ℚ) :=
  (s.deck a c).diags (fun i => .axis (L.slots L' i)) id (L.shifts L') (L.slopes L') (vec e e')

/-- Scale from passive vertical widths. -/
def credit (v : ℝ) := v * Twin.margin L.i L'.i s.a

structure DuoOK (v K e e' : ℝ) : Prop extends s.Pairing L L' v K where
  safe : L.d.Good s.B e
  safe' : L'.d.Good s.B e'

variable {s L L'} {v K e e' : ℝ}

namespace DuoOK

variable (h : s.DuoOK L L' v K e e')
include h

lemma indices : Function.Injective (L.slots L') := vec_injective h.ne

lemma slope (b : Bool) : s.B.band.upper ≤ L.slopes L' b := by
  cases b
  · exact h.safe.slope
  · exact h.safe'.slope

structure Ready (a : κ → ℚ) (c : Bool → ℚ) : Prop where
  fit : h.couple.Fit a c
  cap (b : Bool) : vec e e' b ≤ harm (s.B.band.lower * a (L.slots L' b)) (c b)

lemma base_ready : h.Ready s.a (L.c₂ false L') where
  fit := h.base
  cap := by
    rintro (_ | _)
    · exact bound h.safe (by rw [h.left]; exact half_le_self L.d.aq_pos.le)
        (half_le_self L.d.cq_pos.le)
    · exact bound h.safe' (by rw [h.right]; exact half_le_self L'.d.aq_pos.le)
        (half_le_self L'.d.cq_pos.le)

lemma ready {x y c d : ℚ}
    (hx : L.d.aq / 2 ≤ x) (hy : L'.d.aq / 2 ≤ y)
    (hc : L.d.cq / 2 ≤ c) (hd : L'.d.cq / 2 ≤ d) :
    ∃ a : κ → ℚ, h.Ready a (vec c d) ∧ a L.i = x ∧ a L'.i = y ∧
      h.couple.wt a (vec c d) = L.r.diag x c + L'.r.diag y d := by
  obtain ⟨a,fit,rfl,rfl,eq⟩ := h.widths ((half_pos L.d.aq_pos).trans_le hx)
    ((half_pos L'.d.aq_pos).trans_le hy)
    ((half_pos L.d.cq_pos).trans_le hc)
    ((half_pos L'.d.cq_pos).trans_le hd)
  refine ⟨a, ⟨fit, ?_⟩, rfl, rfl, eq⟩
  rintro (_ | _)
  · exact bound h.safe hx hc
  · exact bound h.safe' hy hd

lemma half_ready :
    ∃ a c, h.Ready a c ∧
      h.couple.wt a c = L.r.halfB L.d + L'.r.halfB L'.d := by
  obtain ⟨a,fit,-,-,eq⟩ := h.ready le_rfl le_rfl le_rfl le_rfl
  exact ⟨_,_,fit,eq⟩

variable {h} {a : κ → ℚ} {c : Bool → ℚ}

lemma Ready.coeff (hR : h.Ready a c) :
    v * widthProd a = s.credit L L' v * a L.i * a L'.i := by
  let := Fintype.ofFinite κ
  rw [widthProd_eq, h.twin.prod_margin h.ne s.a hR.fit.vert.2, credit,
    mul_assoc, mul_assoc, mul_assoc]

omit h [RFClosed] in
lemma prod_tf (f : Bool → ℝ) :
    (∏ b, f b) = f false * f true := by rw [Fintype.prod_bool, mul_comm]

lemma Ready.length [BoardAPI] (hR : h.Ready a c) :
    len (s.diags L L' e e' a c) =
      (s.credit L L' v * a L.i * a L'.i * c false * c true) *
        ∫ z, diagFrac (a L.i) (c false) L.d.ell e z *
          diagFrac (a L'.i) (c true) L'.d.ell e' z ∂s.B.vol := by
  have hm := (h.valid.pkt.rate_diags s.B s.w hR.fit.vert.1 hR.fit.horiz h.indices
    Function.injective_id (L.shifts L') h.slope hR.cap).length
  rw [diags, deck, hm, ← mul_assoc v, ← mul_assoc v, hR.coeff, widthProd_eq c]
  simp only [prod_tf, ← mul_assoc]
  rfl

variable (h)

lemma y_rank :
    s.Y.rank = s.credit L L' v * L.d.a * L'.d.a * s.B.m := by
  change (s.T.pkt.slot (.diag s.a) s.B s.w).rank = _
  rw [h.valid.pkt.toBase.rank, PktMode.delta_full, (Herm.pd_diag_iff.mpr h.pos).delta,
    cast_det_diag, h.base_ready.coeff, h.left, h.right]
  rfl

lemma scale
    (hf : (s.R L).fuel.rank = 64 * L.d.c)
    (hf' : (s.R L').fuel.rank = 64 * L'.d.c) :
    HeckeWeil.AR.total (s.total L ⊗ᵦ (s.R L').fuel).DCut / s.B.m =
      s.credit L L' v * L.d.a * L'.d.a * L.d.c * L'.d.c * 64 * 64 := by
  rw [DCut.total_dcut]
  change ((s.Y ⊗ᵦ _) ⊗ᵦ _).rank / _ = _
  apply (div_eq_iff s.B.m_pos.ne').mpr
  rw [AC.Bundle.rank_tens, AC.Bundle.rank_tens, h.y_rank, hf, hf']
  ac_rfl

/-- The pair study cut. -/
abbrev study : h.couple.F.gen.Cut :=
  h.couple.diags (L.slots L') id (L.shifts L') (L.slopes L') (vec e e')

variable [CoupledCutsAPI]

variable {h}

lemma Ready.display (hr : h.Ready a c) :
    h.couple.Display a c h.study (s.diags L L' e e' a c) :=
  (h.ok.cuts hr.fit).diags h.indices Function.injective_id _ h.slope hr.cap

variable (h)

lemma half_good :
    h.couple.F.gen.Good (L.r.halfB L.d + L'.r.halfB L'.d) ∧
    h.study.Good (L.r.halfB L.d + L'.r.halfB L'.d) := by
  obtain ⟨a,c,hr,eq⟩ := h.half_ready
  rw [← eq]
  exact ⟨BLex.Good.gen hr.display.ambient, hr.display.good⟩

lemma diag [BoardAPI] (x y x' y' : ℚ)
    (hx : L.d.aq ≤ x) (hy : L.d.cq ≤ y)
    (hx' : L'.d.aq ≤ x') (hy' : L'.d.cq ≤ y') :
    let W := L.r.diag x y + L'.r.diag x' y'
    h.couple.F.gen.Good W ∧ h.study.Good W ∧
      len (toDual (h.study.eval W)) =
        (s.credit L L' v * x * x' * y * y') *
          ∫ z, diagFrac x y L.d.ell e z * diagFrac x' y' L'.d.ell e' z ∂s.B.vol := by
  obtain ⟨a,hr,rfl,rfl,eq⟩ := h.ready
    ((half_le_self L.d.aq_pos.le).trans hx)
    ((half_le_self L'.d.aq_pos.le).trans hx')
    ((half_le_self L.d.cq_pos.le).trans hy)
    ((half_le_self L'.d.cq_pos.le).trans hy')
  rw [← eq]
  exact ⟨BLex.Good.gen hr.display.ambient, hr.display.good,
    hr.display.dlen.trans hr.length⟩

omit [CoupledCutsAPI] in
lemma mix [RaysAPI] (t : ℤˣ) :
    (EP.u (((t : ℤ) : ℂ) • L.r.y.row + L'.r.y.row) *
     EP.u (((t : ℤ) : ℂ) • L.r.z.row + L'.r.z.row)) • h.study.dualEuler = 0 := by
  let y : Bool → h.set₂.Y := vec ⟨_, h.active.y⟩ ⟨_, h.active'.y⟩
  have eq : h.couple.view.e ∘ y = L.slots L' := by
    funext b
    cases b
    · exact h.active.v
    · exact h.active'.v
  have inj : Function.Injective y :=
    Function.Injective.of_comp (show Function.Injective (h.couple.view.e ∘ y) from eq ▸ h.indices)
  rw [study, ← eq]
  exact RaysAPI.vanish h.ok h.valid.pkt (h.valid.full rfl) y id inj Function.injective_id
    (L.shifts L') (L.slopes L') (vec e e') h.slope t

end DuoOK
end Scene
end

/-!
## Pivoting between active legs

The splitting of horizontal spectators gives the pins of the
pair reading criterion. We use the display of the study cut at
the base to see both leg containment conditions.
-/
section

namespace Scene

def lr : Unit ⊕ Unit ≃ Bool where
  toFun := Sum.elim (fun _ => false) (fun _ => true)
  invFun := vec (.inl ()) (.inr ())
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

abbrev rl := (Equiv.sumComm ..).trans lr

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
variable (s : Scene S E κ) (L L' : Leg κ)

abbrev deck₀ (b : Bool) := s.deck s.a (L.c₂ b L')
abbrev deck₁ (b : Bool) := s.deck (s.hot L) (L.c₂' b L')

def turn₀ (b) : (s.deck₀ L L' b).obj ≅ᵦ s.baseObj L ⊗ᵦ L'.d.water S :=
  match b with
  | false => (s.deck₀ L L' false).split lr
  | true => (s.deck₀ L L' true).split rl

def turn₁ (b) : (s.deck₁ L L' b).obj ≅ᵦ s.highObj L ⊗ᵦ L'.d.water S :=
  match b with
  | false => (s.deck₁ L L' false).split lr
  | true => (s.deck₁ L L' true).split rl

lemma turn₀_cone (b) (e : ℝ) :
    (s.turn₀ L L' b).fiber.hom.dmap (s.cone L e ⊗ᵈ ⊤) =
      (s.deck₀ L L' b).diag (.axis L.i) b L.τ L.d.ell e := by
  cases b
  · exact (s.deck₀ L L' false).dmap_split_diag lr (.axis L.i) () L.τ L.d.ell e
  · exact (s.deck₀ L L' true).dmap_split_diag rl (.axis L.i) () L.τ L.d.ell e

lemma turn_swap :
    (s.turn₀ L L' false).fiber.trans (rightComm ..) =
      (s.turn₀ L' L true).fiber :=
  congrArg AC.Bundle.Iso.fiber ((s.deck₀ L L' false).split_swap lr)

variable [Horiz.PlainAPI] [Horiz.UnaryAPI] [Horiz.OKAPI] [MarkAPI]

lemma turn_op (b) (t : Slip) :
    (s.turn₁ L L' b).hom ∘ᵦ
      s.yMap L t.y ⊗ₕᵦ horizOp S.coord E L.r.z b (L.c₂ b L') (L.c₂' b L') t.z =
    s.baseMap L t ⊗ₕᵦ (L'.d.water S).id ∘ᵦ (s.turn₀ L L' b).hom := by
  rw [baseMap, ← horizUnit]
  cases b
  · exact (s.deck₀ L L' false).split_op lr (s.deck₁ L L' false) E
      (s.yMap L t.y) L.r.div_z () t.z (fun _ => rfl)
  · exact (s.deck₀ L L' true).split_op rl (s.deck₁ L L' true) E
      (s.yMap L t.y) L.r.div_z () t.z (fun _ => rfl)

variable {s L L'} {v K e e' : ℝ}
variable [CoupledActAPI] [AmbientAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]

lemma Active.pivot {f : SetUp κ Bool} {b : Bool}
    (h : s.Active L f b (L.c₂ b L') (L.c₂' b L'))
    {X : (s.C f).F.gen.Cut} {U : (s.deck₀ L L' b).obj.DCut}
    (hd : (s.C f).Display s.a (L.c₂ b L') X U)
    (hu : U ≤ (s.deck₀ L L' b).diag (.axis L.i) b L.τ L.d.ell e) :
    s.Pivot L L' (s.cone L e) X
      ((h.valid.split h.base).fiber.trans (s.turn₀ L L' b).fiber) := by
  refine ⟨?_, _, h.valid.good_wt, h.wt,
    (h.valid.split h.high).fiber.trans (s.turn₁ L L' b).fiber, ?_⟩
  · have map : (h.valid.split h.base).fiber.hom.map (X.eval _) = ofDual U := hd.map
    have he := congrArg ofDual (s.turn₀_cone L L' b e)
    change (s.turn₀ L L' b).fiber.hom.comap (ofDual _) = _ at he
    rw [DCut.ofDual_tens, ofDual_top, Cut.cross_bot] at he
    have hle := (s.turn₀ L L' b).fiber.hom.map_mono (le_trans he.le hu)
    rw [Hom.map_comap_of_surjective (s.turn₀ L L' b).fiber.surjective] at hle
    rw [Iso.trans_hom, Hom.comp_map, map]
    exact hle
  · intro t ht
    exact (Sq.mk (congrArg AC.Bundle.Hom.fiber (h.acts ht))).vert
      ⟨congrArg AC.Bundle.Hom.fiber (s.turn_op L L' b t)⟩

variable [CoupledCutsAPI]

theorem DuoOK.pinned (h : s.DuoOK L L' v K e e') :
    s.Pinned L L' (s.cone L e) (s.cone L' e') h.study := by
  have hd := h.base_ready.display
  refine ⟨_, h.ok.good_wt, h.start, _, _, ?_,
    h.active.pivot hd ?_, h.active'.pivot hd ?_⟩
  · rw [Iso.trans_assoc, turn_swap]
  · exact iInf_le _ false
  · exact iInf_le _ true

end Scene
end

/-! ## Pair reading -/
section
open AG LexMod

variable [RFClosed] [stage.GradeAPI] [EncodeAPI] [MarkAPI]
variable [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI]
variable [XPAPI] [XPStageAPI] [LexCutXP] [EP.EulerAPI] [Probes.API]
variable [AmbientAPI] [EulerBridge]
variable [BoardAPI] [CoupledCutsAPI] [RaysAPI] [CoupledActAPI]
variable [Horiz.PlainAPI] [Horiz.UnaryAPI] [Horiz.OKAPI]
variable {S : ArithSys} {E : Geo}

namespace Scene.DuoOK

variable {κ : Type} [Finite κ]
variable {s : Scene S E κ} {L L' : Leg κ} {v K e e' : ℝ}
variable (h : s.DuoOK L L' v K e e')
include h

theorem lower (hp : s.probes.Good S.k.N) :
    ∃ m, PairEq L.d e L'.d e'
      (HeckeWeil.AR.total (s.total L ⊗ᵦ (s.R L').fuel).DCut / s.B.m) s.B m ∧
      ∀ k k', m k k' ≤ len (double (s.cone L e) k (s.cone L' e') k') := by
  have hl := h.ok.linear.gen
  obtain ⟨hf,hx⟩ := h.half_good
  rw [h.scale (make_valid hp _ _).rank_fuel (make_valid hp _ _).rank_fuel]
  exact ⟨_,
    EulerBridge.pair _ _ _ _ _ _ _ _ rfl h.twin.disj hp.gen
      ⟨hl, hf.hasGood⟩ ⟨h.study.isLinear hl, hx.hasGood⟩ h.diag h.mix,
    h.pinned.read (reach ..) hp.gen h.twin rfl hl hf hx⟩

end Scene.DuoOK

theorem paired {P : Probes E S.A.N}
    (hp : P.Good S.k.N) {i j : Option Index} (ne : i ≠ j) (d d' : Dial) :
    (recipe S E P i d).Paired (recipe S E P j d') where
  lower := by
    intro κ _ T v K u u' a B e e' h ha hne hi hj he he' τ τ' w
    let s : Scene S E κ := ⟨P,T,a,B,w⟩
    let L : Leg κ := ⟨u,rig i,d,τ⟩
    let L' : Leg κ := ⟨u',rig j,d',τ'⟩
    have ok : s.DuoOK L L' v K e e' :=
      ⟨⟨h,ha,hne,hi,hj,⟨rig_disjoint ne⟩⟩,he,he'⟩
    exact ok.lower hp
end

/-!
## Single-leg reading with reduction

Pass the trial through an external product with the probe.
Use bundle-goodness on split widths and the reduced cylinder on the
pencil cut being measured. This gives a focus and lets us read
diagonal lengths on the cylinder to apply the single Euler formula.
-/
section
open AG MeasureTheory
open LexMod (XPAPI XPStageAPI)

variable {E : Geo}
namespace Sensor
variable [stage.GradeAPI] [LexRedAPI] [XPAPI] [XPStageAPI]

/-! Probe one step further: compare reduced eval of the product
to reduced eval of the first factor tensored by the specialization
of the probe. We only need this at good split widths. -/

variable {A : AC} [A.Tensor] {I J K : Scope}
variable {F : BLex (widthChart E I) A} {R : BLex (widthChart E J) A}
  {G : BLex (widthChart E K) A}
variable (b : BLex.IsBox₂ F R G) (P : A.Point) (p : FParts₂ I J K)
variable {X : (F.red P).Cut} {Y : (G.red P).Cut}
variable {U V U' V' : Width}

def Cylinder (X : (F.red P).Cut) (Y : (G.red P).Cut) : Prop :=
  ∀ {U V} (hu : F.Good U) (hv : R.Good V),
    (X.Good U → Y.Good (U+V)) ∧
    (b.pointSplit P p U V hu.valid hv.valid).hom.map ((G.compareEval P (U+V)).comap (Y.eval (U+V))) =
      (F.compareEval P U).comap (X.eval U) ⊗ₛ ⊤

def lens (hu : F.Good U) (hv : R.Good V) :
    (G.red P).eval (U + V) ≅ₒ (F.red P).eval U ⊗ₒ P.obj (R.eval V) :=
  ((G.compareIso P (b.over.good p hu hv)).symm.trans
    (b.pointSplit P p U V hu.valid hv.valid)).trans ((F.compareIso P hu).tens (.refl _))

variable (hu : F.Good U) (hv : R.Good V)

lemma natural [EncodeAPI] (hu' : F.Good U') (hv' : R.Good V')
    {t u : MarkVal} (ht : t ∈ marks E (U'-U)) (hs : u ∈ marks E (V'-V)) :
    Sq (lens b P p hu hv).hom (lens b P p hu' hv').hom ((G.red P).act _ _ (t * u))
      ((F.red P).act _ _ t ⊗ₕ P.map (R.act _ _ u)) := by
  have k := Sq.mk (G.compareTo_act P (b.over.good p hu hv) (b.over.good p hu' hv') _ _
    (b.split_naturality p _ _ hu.valid hv.valid _ _ hu'.valid hv'.valid _ _ ht hs))
  have k' : Sq (F.compareIso P hu).hom (F.compareIso P hu').hom
      (P.map (F.act _ _ t)) ((F.red P).act _ _ t) :=
    ⟨F.compare_map ..⟩
  unfold lens BLex.XP₂.pointSplit
  rw [← Iso.trans_assoc, ← Iso.trans_assoc]
  exact (k.vert ⟨P.tensIso_nat ..⟩).vert (k'.tens (.vid _))

variable {b P p}

lemma Cylinder.read (h : Cylinder b P p X Y) :
    (lens b P p hu hv).hom.map (Y.eval (U+V)) = X.eval U ⊗ₛ ⊤ := by
  rw [lens, Iso.trans_hom, Hom.comp_map, Iso.trans_hom, Hom.comp_map,
    ← Iso.hom_comap_eq, BLex.compareIso_hom, (h hu hv).2]
  rw [Iso.tens_hom, Hom.map_tens, Iso.refl_hom, Hom.id_map, BLex.compareIso_hom,
    Hom.map_comap_of_surjective (F.compareEval_bijective P hu).2]

include hu hv in
lemma Cylinder.length (h : Cylinder b P p X Y) :
    len (toDual (Y.eval (U+V))) = len (toDual (X.eval U)) * (R.eval V).rank := by
  have m := P.maskVol_obj (R.eval V)
  rw [DCut.len_def, DCut.len_def, ofDual_toDual, ofDual_toDual,
    (lens b P p hu hv).vol_eq, m.vol_tens',
    ← Hom.len_map_of_injective (lens b P p hu hv).injective, h.read,
    ← tensRight_cut, m.right.len_cut, mul_comm _ (len _), P.vol_obj, sub_mul]

end Sensor

namespace Scene

variable [RFClosed] {S : ArithSys} {κ : Type} [Finite κ]
variable {s : Scene S E κ} {L : Leg κ} {P : S.A.Point}
variable {D : s.BoardCut L P}
variable {F : BLex (widthChart E L.r.base) S.A} {X : (F.red P).Cut}
variable {q : Fin 4}

abbrev probe (s : Scene S E κ) (L : Leg κ) (q : Fin 4) :=
  s.probes.oneB (L.r.test q)

variable (hp : s.probes.Good S.k.N)
include hp

lemma probe_good {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (s.probe L q).Good (L.r.tip x y) :=
  (hp.good_diag (L.r.test q) (add_pos hx hy)).push _

lemma probe_rank [Probes.API] {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    ((s.probe L q).eval (L.r.tip x y)).rank = (x : ℝ) + y :=
  hp.api.vol_diag (L.r.test q) (add_pos hx hy)

variable [XPAPI] [XPStageAPI]

lemma can_box [LexCogenAPI] [Probes.API] (lin : F.IsLinear S.k) :
    BLex.CanBox₂ L.r.scope F (s.probe L q) :=
  L.parts.canBBox S.k lin (.of_gen (hp.gen.linear _))

variable [stage.GradeAPI] [LexRedAPI] [EncodeAPI] [MarkAPI]

open Sensor

section Probe

variable {G : BLex (widthChart E L.r.scope) S.A}
  {b : BLex.IsBox₂ F (s.probe L q) G} {Y : (G.red P).Cut}
  (hc : Cylinder b P L.parts X Y)
include hc

lemma focus_probe (h : s.Anchored L D X)
    (hf : F.Good L.diag) (hf' : F.Good (L.r.highB L.d)) (σ : Bool) :
    s.Focus L (q, σ) D Y := by
  have pos : 0 < 1 + 2 * δ := by have := δ_pos; positivity
  have u : (s.probe L q).Good L.r.shaft := by
    rw [Rig.shaft, ← Rat.cast_one]
    exact probe_good hp one_pos one_pos
  have v : (s.probe L q).Good L.r.highP := probe_good hp pos pos
  exact h.focus (lens b P L.parts hf u) (lens b P L.parts hf' v) (hc.read hf u)
    (fun _ ht _ hs => natural b P L.parts hf u hf' v ht hs)

variable [stage.PDDAPI] [LexSiteAPI] [EP.EulerAPI]

lemma read_probe (h : s.Anchored L D X)
    (hf : ∀ {a c : ℚ}, 0 < a → 0 < c → F.Good (L.r.diag a c))
    (hx : X.Good (L.r.halfB L.d)) (σ : Bool) :
    len (s.observe L P D (q, σ)) =
      ((G.red P).volEuler - Y.sub.volEuler) (L.read σ) := by
  have f := hf (half_pos L.d.aq_pos) (half_pos L.d.cq_pos)
  have pos := half_pos (show 0 < (1:ℚ) from one_pos)
  have u : (s.probe L q).Good L.r.halfP := probe_good hp pos pos
  obtain ⟨g,y,m⟩ := measure_one (flow ..) rfl
    (focus_probe hp hc h (hf L.d.aq_pos L.d.cq_pos)
      (hf L.d.hotAQ_pos L.d.hotCQ_pos) σ)
    (G.good_red P (b.over.good L.parts f u))
    ((hc f u).1 hx)
  exact m.trans (dual_euler g y)

end Probe

variable [stage.PDDAPI] [LexSiteAPI] [EP.EulerAPI]
variable [LexCogenAPI] [Probes.API] [EulerBridge] [RedCylAPI]

theorem Anchored.sum (h : s.Anchored L D X)
    (lin : F.IsLinear S.k)
    (hf : ∀ {a c : ℚ}, 0 < a → 0 < c → F.Good (L.r.diag a c))
    (hx : X.Good (L.r.halfB L.d))
    (g : Option ℝ) (μ : Measure (ℝ × ℝ))
    (hint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Integrable f μ)
    (hdiag : ∀ (a c : ℚ), L.d.aq ≤ a → L.d.cq ≤ c →
      X.Good (L.r.diag a c) ∧
      len (toDual (X.eval (L.r.diag a c))) =
        ((a : ℝ) / L.d.a * c) * ∫ z, L.d.frac g a c z ∂μ)
    (q : Fin 4) :
    ∑ σ, len (s.observe L P D (q, σ)) =
      2 * (64 * L.d.c) * ∫ z, L.d.pulse g z ∂μ := by
  let G := F.box L.r.scope (s.probe L q)
  let b : BLex.IsBox₂ F (s.probe L q) G := (can_box hp lin).isBox
  obtain ⟨Y, hc⟩ : ∃ Y, Cylinder b P L.parts X Y := b.exists_redCyl P X L.parts
  refine Eq.trans ?_ (EulerBridge.single Y L.r L.d g μ hint ?_)
  · exact Finset.sum_congr rfl (fun σ _ => read_probe hp hc h hf hx σ)
  · intro a c x y ha hb hx hy
    obtain ⟨u, eq⟩ := hdiag a c ha hb
    have f := hf (L.d.aq_pos.trans_le ha) (L.d.cq_pos.trans_le hb)
    have v : (s.probe L q).Good (L.r.tip x y) := probe_good hp hx hy
    refine ⟨G.good_red P (b.over.good L.parts f v), (hc f v).1 u,
      (hc.length f v).trans ?_⟩
    rw [eq, probe_rank hp hx hy, mul_right_comm]

variable [SlotAPI] [AmbientAPI] [CoupledActAPI] [ShadeAPI]

/-- For the ladder-success event against a root, reading its legal shade,
compute the unsigned sum over signs at a Point. -/
theorem Solo.sum
    (h : s.Solo L s.a) (hP : P.Good (S.goodEnv E).place)
    {g : Option ℝ} (hg : L.d.Legal s.B g)
    {r : RootFamily s.T.pkt P s.B s.w}
    (hr : s.T.marks.Rooting P s.B s.w L.i s.a r)
    (q : Fin 4) :
    ∑ σ, len (P.dbox _ _ (r s.a) ⊤ ⊓ s.hit L P g (q, σ)) =
      2 * (64 * L.d.c) * ∫ z, L.d.pulse g z ∂(rootMass r s.a) := by
  obtain ⟨X,hX⟩ :=
    h.valid.shade hP h.base.vert ⟨_,h.v⟩ hr L.τ L.d.ell g
  have safe {b : κ → ℚ} {c : Unit → ℚ}
      (hb : L.d.aq / 2 ≤ b L.i) (hc : L.d.cq / 2 ≤ c ())
      (t) (ht : g = some t) :
      s.B.band.upper ≤ L.d.ell ∧ t ≤ (s.coupled L s.a).cap b c L.i () :=
    ⟨(hg t ht).slope, bound (hg t ht) hb hc⟩
  have la := half_le_self L.d.aq_pos.le
  have lc := half_le_self L.d.cq_pos.le
  have anch : s.Anchored L (s.mask L P (r s.a) g) X := by
    have eval := (hX h.base (safe (by rw [h.va]; exact la) lc)).2.1
    have eq : X.eval _ =
        (h.valid.splitAt P h.base).hom.comap (ofDual (s.mask L P (r s.a) g)) := eval
    apply h.anchoredAt
    rw [eq, Hom.map_comap_of_surjective (h.valid.splitAt P h.base).surjective]
  have specs (a c : ℚ) (ha : L.d.aq / 2 ≤ a) (hc : L.d.cq / 2 ≤ c) :
      X.Good (L.r.diag a c) ∧
      len (toDual (X.eval (L.r.diag a c))) =
        ((a : ℝ) / L.d.a * c) * ∫ z, L.d.frac g a c z ∂(rootMass r s.a) := by
    obtain ⟨b,fit,rfl,eq⟩ := h.widths
      ((half_pos L.d.aq_pos).trans_le ha) ((half_pos L.d.cq_pos).trans_le hc)
    obtain ⟨good,-,len⟩ := hX fit (safe ha hc)
    rw [h.va] at len
    rw [← eq]
    exact ⟨good,len⟩
  have hm := ((s.T.pkt.pre _).boxLaw_dspec hP s.B s.w).mass
    (hr.band (.refl (h.base.vert.1 L.i)))
  have := hm.finite
  exact (Finset.sum_congr rfl (fun σ _ => congrArg len
    (s.observe_mask L P (r s.a) g (q, σ)).symm)).trans
    (anch.sum hp h.valid.linear h.good_diag (specs _ _ le_rfl le_rfl).1 _ _
      (integrable_cont_box hm.ae)
      (fun a c ha hc => specs _ _ (la.trans ha) (lc.trans hc)) q)

omit hp in
theorem ranked {Q : Probes E S.A.N}
    (hq : Q.Good S.k.N) (i : Option Index) (d : Dial) :
    (recipe S E Q i d).Ranked where
  sum := by
    intro ι _ T m c K u a B w P g W h ha hi hP hg hw τ q
    obtain ⟨r,rfl,hr⟩ := hw
    let s : Scene S E ι := ⟨Q,T,a,B,w⟩
    let L : Leg ι := ⟨u,rig i,d,τ⟩
    have hs : s.Solo L s.a := solo h ha hi (fun _ _ => rfl)
    exact Solo.sum hq hs hP hg hr q

end Scene
end

open AG LexMod
variable [RFClosed] [stage.GradeAPI] [EncodeAPI] [MarkAPI]
variable [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI]
variable [XPAPI] [XPStageAPI] [LexCutXP] [EP.EulerAPI] [Probes.API]
variable [AmbientAPI] [CoupledActAPI] [EulerBridge]
variable [BoardAPI] [CoupledCutsAPI] [RaysAPI]
variable [Horiz.PlainAPI] [Horiz.UnaryAPI] [Horiz.OKAPI]
variable [LexRedAPI] [RedCylAPI] [SlotAPI] [ShadeAPI]

public theorem rank : RankAPI where
  valid := recipe_valid
  ranked := Scene.ranked
  paired := paired

end OAI.NumberTheory.BSD.C07.Rank
