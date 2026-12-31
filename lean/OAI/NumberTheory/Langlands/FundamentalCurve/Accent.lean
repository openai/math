module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Carol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Backdrop

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.UnaryLocalizes
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict

/-! Stamp. Support comparison with the middle stage. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Sites Standard Shape Shadow Forms TopologicalSpace PrimeSpectrum

variable {k : Type} [Field k] {W : Type} {P : Pool W} {G : Ground} {A : Arena G}

namespace Scores

variable {d : Model k P} {s : Scores A d.R}

/-- The reading for an accent on a compact set of places: a unit in the model
with depth at least 1 there, inverse depth at least -2 everywhere, inverse
depth nonnegative off that set. No assertion of apriori strictness. -/
def Accent (s : Scores A d.R) (K : Compacts G.Pt) (x : d.R) : Prop :=
  ∃ g : d.Rˣ, x = g ∧ s.LocalDepth K K 1 2 g

theorem Accent.unit {K x} (h : s.Accent K x) : IsUnit x := by
  obtain ⟨_,rfl,_⟩ := h
  exact Units.isUnit _

theorem Accent.depth {K x} (h : s.Accent K x) {p} (hp : p ∈ K) :
    0 < s.depth (A.inc p) x := by
  obtain ⟨_,rfl,h⟩ := h
  exact lt_of_lt_of_le (by norm_num) (h.1 p hp)

theorem Accent.motion [s.Play d] {K x} (h : s.Accent K x) (r : s.rat x) (m) :
    s.Accent K (d.move m x) := by
  obtain ⟨g,rfl,u⟩ := h
  refine ⟨Units.map (d.move m).toMonoidHom g,rfl,?_⟩
  have e (p) := (s.pres_move m).depth p r
  have b (p) := (s.pres_move m).depth p ((s.unit g).rat r)
  exact ⟨fun p hp => (u.1 p hp).trans_eq (e _).symm,
    fun p => (u.2.1 p).trans_eq (b _).symm, fun p hp => (u.2.2 p hp).trans_eq (b _).symm⟩

end Scores

namespace Shadow.Stage

variable {M : Type} {m : M → Model k P} {i : M} {B : Stage m}
  {s : Scores A (m i).R} [s.Play (m i)] [G.Top] [A.Top]

open scoped NNReal in
theorem Localizes.accent (l : B.Localizes i s)
    {x} {K : Compacts G.Pt} (ho : IsOpen (K : Set G.Pt))
    (h : s.Accent K (B.read i x)) :
    ((B.umarks i s).patch K).on B.origin = basicOpen x := by
  rw [Scores.Accent] at h
  obtain ⟨g,e,w⟩ := h
  have same (r : ℝ≥0) :
      ((B.umarks i s).patch K).on B.origin =
        affD (B.unaryIdeal i s (.const K K.isCompact r)) := by
    rw [← l.umarks_on, ← Display.Eqn.patch_on, l.umarks_fracs.patch]
    rfl
  have gate : B.Gate i s 0 (.const K K.isCompact 2) x := by
    refine ⟨fun p => ?_,g,e,fun p => ?_,fun p n => w.2.2 p
      (by rintro ⟨_,_,rfl⟩; exact n ⟨_,rfl⟩)⟩
    · simpa using (l.strict x).ok (A.inc p)
    · by_cases hp : p ∈ (K : Set G.Pt)
      · simpa only [Pattern.const_apply,Set.indicator_of_mem hp,NNReal.coe_ofNat] using w.2.1 _
      · rw [Pattern.const_apply,Set.indicator_of_notMem hp,EReal.coe_zero,neg_zero]
        exact w.2.2 _ (by rintro ⟨_,k,a⟩; exact hp (A.inc_injective a ▸ k))
  apply le_antisymm
  · rw [same 2, ← affD_span_singleton]
    exact affD_mono fun _ hy => Ideal.mem_span_singleton.mpr (l.dvd_of_mem gate hy)
  · rw [same 0,Pattern.const_zero]
    refine basicOpen_le_affD (pass_mem ?_)
    rw [e]
    exact fun p hp => ⟨1,one_pos,(ho.eventually_mem hp).mono w.1⟩

end Shadow.Stage

namespace Standard.Canvas
variable {C : Canvas k} {i j : Shape}

theorem part_test_map (f : C.Arrow i j) {U : (C.rows j).Patch}
    {x} (e : U.on (C.stage j).origin = basicOpen x) (p) :
    (U.restrict (C.sheet.map f)).on (C.stage i).origin = basicOpen ((C.sub f).map p x) := by
  have h := U.map ((C.trans f).sub p)
  erw [e,Record.TransportOne.base_sub, preimage_basicOpen] at h
  exact h.symm

theorem part_ext {U V : (C.rows i).Patch}
    (h : U.on (C.stage i).origin = V.on (C.stage i).origin) : U = V :=
  Display.Patch.ext fun x =>
    (U.map (Record.Chart.toChart x)).symm.trans (h.symm ▸ V.map (Record.Chart.toChart x))

theorem plain_read {f : C.Arrow i j} (hf : C.label f = 1) (p x) :
    C.read i ((C.sub f).map p x) = C.d.move ((C.sub f).wireMove p) (C.read j x) := by
  rw [C.read_map,hf,C.D.sc.tr_one (C.rat _ _)]

def Sounding (s : Scores A C.d.R) (K : Compacts G.Pt) (U : (C.rows i).Patch) : Prop :=
  ∃ x, U.on (C.stage i).origin = basicOpen x ∧ s.Accent K (C.read i x)

theorem Sounding.follow {s : Scores A C.d.R} {K} {U : (C.rows j).Patch}
    (h : Sounding s K U)
    {G' : Ground} {A' : Arena G'} {s' : Scores A' C.d.R} {K'}
    (play : s'.Play C.d) {f : C.Arrow i j} (hf : C.label f = 1)
    (transfer : ∀ x, s.Accent K (C.read j x) →
      s'.rat (C.read j x) ∧ s'.Accent K' (C.read j x)) :
    Sounding s' K' (U.restrict (C.sheet.map f)) := by
  obtain ⟨x,e,a⟩ := h
  obtain ⟨r,a⟩ := transfer x a
  refine ⟨_, part_test_map _ e (C.trans f).plan, ?_⟩
  erw [plain_read hf]
  exact a.motion r _

end Standard.Canvas

namespace Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Level
variable (L : T.Level) [L.CompactLaws]

def key (v : Oct) : Compacts L.ground.Pt :=
  ⟨_, CompactPt.isCompact_label (L := L) v⟩

theorem key_open (v) : IsOpen (L.key v : Set L.ground.Pt) :=
  CompactPt.isOpen_label (L := L) v

def partKey (R : L.ground.Region) (v : Oct) : Compacts R.ground.Pt :=
  ⟨Subtype.val ⁻¹' (L.key v : Set L.ground.Pt),
    R.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (L.key v).isCompact⟩

theorem partKey_open (R : L.ground.Region) (v) :
    IsOpen (L.partKey R v : Set R.ground.Pt) :=
  (L.key_open v).preimage continuous_subtype_val


theorem part_accent {R : L.ground.Region} {v x} (a : L.score.Accent (L.key v) x) :
    (L.score.restrict R).Accent (L.partKey R v) x := by
  obtain ⟨g,rfl,a⟩ := a
  refine ⟨_,rfl,fun p k => a.1 _ k, fun _ => a.2.1 _,fun p k => a.2.2 _ ?_⟩
  rintro ⟨q,h,e⟩
  rw [L.arena.inc_injective e] at h
  exact k ⟨_,h,rfl⟩

end Level

variable (T) [∀ L : T.Level, L.CompactLaws]
  [∀ L : T.Level, L.CoreScores] [T.ApertureRules]

private theorem mimic (S) (x : (T.high.innerRegion S).ground.Pt) (v) :
    ∃ y : T.low.finitePlaces.ground.Pt,
      (x ∈ T.high.partKey (T.high.innerRegion S) v ↔ y ∈ T.low.partKey T.low.finitePlaces v) ∧
      ∀ z, T.low.score.rat z → T.high.score.rat z → ∀ b : ℝ,
        (↑b : EReal) ≤ T.low.score.depth (T.low.arena.inc y.val) z →
        (↑b : EReal) ≤ T.high.score.depth (T.high.arena.inc x.val) z := by
  obtain ⟨p,_,lab⟩ := x.property
  obtain ⟨e,k⟩ := T.high.over_iff.mp ⟨_,lab,rfl⟩
  have ly : (T.low.compactPt _ e).label = some p := T.low.label_compactPt _ e

  refine ⟨⟨_,p,ly⟩,⟨fun h => (ly.trans lab.symm).trans h, fun h => (lab.trans ly.symm).trans h⟩,
    fun z r t b => ?_⟩
  have h := (T.low.center_pole e r (-b)).symm.trans (T.high.center_pole e t (-b))
  rw [EReal.coe_neg,neg_neg,k] at h
  exact h.mp

abbrev lowScore := T.low.score.restrict T.low.finitePlaces
abbrev midScore (S) := T.high.score.restrict (T.high.innerRegion S)
abbrev lowKey := T.low.partKey T.low.finitePlaces
abbrev midKey (S) := T.high.partKey (T.high.innerRegion S)

theorem mid_accent {S v z} (r : T.low.score.rat z) (t : T.high.score.rat z)
    (a : T.lowScore.Accent (T.lowKey v) z) :
    (T.midScore S).Accent (T.midKey S v) z := by
  obtain ⟨g,rfl,a⟩ := a
  have := Level.CoreScores.play (L := T.low)
  have := Level.CoreScores.play (L := T.high)
  have i := (T.low.score.unit g).rat r
  have j := (T.high.score.unit g).rat t
  refine ⟨_,rfl,fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨y,k,m⟩ := mimic T S x v
    exact m _ r t _ (a.1 y (k.mp hx))
  · obtain ⟨y,k,m⟩ := mimic T S x v
    specialize m _ i j (-2)
    rw [EReal.coe_neg] at m
    exact m (a.2.1 y)
  · obtain ⟨y,k,m⟩ := mimic T S x v
    specialize m _ i j 0
    rw [EReal.coe_zero] at m
    refine m (a.2.2 y ?_)
    rintro ⟨_,hy,rfl⟩
    exact hx ⟨x,k.mpr hy,rfl⟩


variable [T.Sized] [T.Fabric] [T.high.Table]
open Canvas

abbrev prelude : T.canvas.Prelude :=
  fun v => ((T.canvas.stage left).umarks (T.canvas.tone left) T.high.score).patch (T.high.key v)

abbrev midPatch (S) (v : Oct) : (T.canvas.rows (.mid S)).Patch :=
  ((T.mid.stage S.val).umarks 1 (T.midScore S)).patch (T.midKey S v)

abbrev lowPatch (v : Oct) : (T.canvas.rows (.right Cof.all)).Patch :=
  (T.right.complete.umarks (.gen 0) T.lowScore).patch (T.lowKey v)

/-- Identification of beacons with patches by deletion/loci. -/
def ProperKey : Prop :=
  ∀ v, T.canvas.highNote v = T.lowPatch v



section Left
variable [T.high.score.Gates B.model]

theorem sound_left (v) :
    Sounding T.high.score (T.high.key v) (T.prelude v) := by
  have u := T.high.operators.single_stage
  have : Scores.Play T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
  have : Scores.Gates T.high.game.model T.high.score :=
    inferInstanceAs (Scores.Gates B.model T.high.score)
  obtain ⟨_,_,x,_,a⟩ := u.fresh_local_gate (T.high.key v).isCompact (T.high.key_open v)
    (Set.Subset.refl _) one_pos one_lt_two ∅ (by simpa using T.high.game.pool.pos)
  exact ⟨x,u.localizes.accent (T.high.key_open v) a,a⟩

variable [T.high.ExtraScores]

omit [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] in
theorem inner_localizes (S : Cof) :
    (T.mid.stage S.val).Localizes 1 (T.midScore S) := by
  have := Level.CoreScores.play (L := T.high)
  exact (T.inner_unary S).localizes

private theorem center_patch {S v} {U : (T.canvas.rows (.mid S)).Patch}
    (h : Sounding (T.midScore S) (T.midKey S v) U) : U = T.midPatch S v := by
  obtain ⟨x,e,a⟩ := h
  have := Level.CoreScores.play (L := T.high)
  have g := (T.inner_localizes S).accent
    (T.high.partKey_open _ v) (x := x) a
  exact part_ext (e.trans g.symm)


omit [T.high.ExtraScores] in
theorem prelude_stays (f : T.canvas.Arrow left left) (v) :
    (T.prelude v).restrict (T.canvas.sheet.map f) = T.prelude v := by
  have : Scores.Play T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
  have : Scores.Gates T.high.game.model T.high.score :=
    inferInstanceAs (Scores.Gates B.model T.high.score)
  let z : T.high.ground.Z := (f.base.tag, f.tag)
  let a := Pattern.baseOn (T.high.key v)
  have e : a.turn z = a := by
    refine Pattern.ext' (Set.ext fun x => ?_) (fun _ => ?_)
    · change ((show T.high.Z from z) • (show T.high.CompactPt from x)).label = _ ↔ _
      rw [Level.CompactPt.label_smul]
      rfl
    · rw [Pattern.turn_apply]
      exact mul_zero _
  have r := T.high.operators.singleRules.single_turn a z
  rw [e] at r
  exact congrArg Display.Eqn.patch r

theorem left_inner (S v) :
    (T.prelude v).restrict (T.canvas.sheet.map (T.canvas.leftNote S)) = T.midPatch S v := by
  have := Level.CoreScores.play (L := T.high)
  exact center_patch T ((T.sound_left v).follow
    (inferInstanceAs (Scores.Play B.model (T.midScore S))) rfl fun x a =>
      ⟨T.canvas.rat _ _, T.high.part_accent a⟩)

end Left

variable [T.low.ExtraScores] [T.low.score.Gates B.model]

omit [T.high.Table] in
theorem low_localizes :
    T.right.complete.Localizes (.gen 0) T.lowScore :=
  @StageData.Good.localizes _ _ _ _ _ _ _ _ T.right _ T.low.finite_total _ _
    (inferInstanceAs T.low.score.Regular)
    (inferInstanceAs (Scores.Gates B.model T.lowScore)) Fabric.good

theorem sound_low (v) :
    Sounding T.lowScore (T.lowKey v) (T.lowPatch v) := by
  have := Level.CoreScores.play (L := T.low)
  have : Scores.Gates B.model (T.right.sc.restrict T.low.finitePlaces) :=
    inferInstanceAs (Scores.Gates B.model T.lowScore)
  have o := T.low.partKey_open T.low.finitePlaces v
  obtain ⟨_,_,x,_,a⟩ := (Fabric.good (T := T)).fresh_local (S := Set.univ)
    T.low.finite_total (T.lowKey v).isCompact o (Set.Subset.refl _) one_pos one_lt_two ∅
    (by simpa using B.pool.pos)
  exact ⟨x,@Stage.Localizes.accent _ _ _ _ _ _ _ _ _ _ _
    (inferInstanceAs (Scores.Play B.model T.lowScore)) _ _ T.low_localizes x _ o a,a⟩


theorem sound_right (S v) (h : T.ProperKey) :
    Sounding T.lowScore (T.lowKey v) (part T.prelude (.right S) v) := by
  change Sounding _ _ ((T.canvas.highNote v).restrict _)
  rw [h]
  have := Level.CoreScores.play (L := T.low)
  exact (T.sound_low v).follow (inferInstanceAs (Scores.Play B.model T.lowScore))
    rfl fun x a => ⟨(T.right.ok _ x).rat,a⟩

variable [T.high.ExtraScores]

theorem right_beat (S v) :
    Sounding (T.midScore S) (T.midKey S v)
      ((T.lowPatch v).restrict (T.canvas.sheet.map (T.canvas.midFull S))) := by
  have := Level.CoreScores.play (L := T.high)
  exact (T.sound_low v).follow (inferInstanceAs (Scores.Play B.model (T.midScore S)))
    rfl fun x a => ⟨T.canvas.rat _ _, T.mid_accent (T.right.ok _ x).rat (T.canvas.rat _ _) a⟩

theorem sound_mid (S v) (h : T.ProperKey) :
    Sounding (T.midScore S) (T.midKey S v) (part T.prelude (.mid S) v) := by
  change Sounding _ _ ((T.canvas.highNote v).restrict _)
  rw [h]
  exact T.right_beat S v

variable [T.high.score.Gates B.model]

theorem right_inner (S v) :
    (T.lowPatch v).restrict (T.canvas.sheet.map (T.canvas.midFull S)) = T.midPatch S v :=
  center_patch T (T.right_beat S v)

theorem mid_inner (S v) (h : T.ProperKey) :
    part T.prelude (.mid S) v = T.midPatch S v :=
  center_patch T (T.sound_mid S v h)


theorem matched (d : Deletion T.canvas.span) (h : T.ProperKey) : Matched T.prelude where
  delete := d
  stable := T.prelude_stays
  compare S v := (T.left_inner S v).trans (T.mid_inner S v h).symm

theorem principals (h : T.ProperKey) : Principals T.prelude := by
  intro i
  apply Markings.principal_of (X := (T.canvas.stage i).origin)
    (fun _ => ⟨Record.Chart.toChart _⟩)
  suffices ∀ v, ∃ x, (part T.prelude i v).on (T.canvas.stage i).origin = basicOpen x
    from fun n => this _
  intro v
  cases i with
  | left =>
    obtain ⟨_,e,_⟩ := T.sound_left v
    exact ⟨_,e⟩
  | mid S =>
    obtain ⟨_,e,_⟩ := T.sound_mid S v h
    exact ⟨_,e⟩
  | right S =>
    obtain ⟨_,e,_⟩ := T.sound_right S v h
    exact ⟨_,e⟩

end Tower

open _root_.CategoryTheory

private theorem field_witness {D : Sites.Display k} [IsPrest D]
    (I : D.Eqn) (x) (h : I.on x ≠ ⊤) :
    ∃ y, IsField y.base.unop ∧ I.patch.on y = ⊥ := by
  obtain ⟨M,i,m⟩ := Ideal.exists_le_maximal _ h
  let f := (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)).op
  obtain ⟨y,w,-,e⟩ := IsPrest.hasLift x f
  let := Ideal.Quotient.field M
  refine ⟨⟨_,y⟩, Field.toIsField (_ ⧸ M), ?_⟩
  rw [Display.Eqn.patch_on, ← I.map w,e, (Ideal.map_eq_bot_iff_le_ker _).mpr _,affD_bot]
  exact fun _ k => Ideal.Quotient.eq_zero_iff_mem.mpr (m k)

namespace Tower
variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

abbrev leftIn (S) := T.canvas.sheet.map (T.canvas.leftNote S)
abbrev rightIn (S) := T.canvas.sheet.map (T.canvas.rightNote S)
abbrev preludePoint (x : T.high.ground.Pt) : (T.canvas.rows .left).Patch :=
  (T.high.game.single T.high.score).patch {x}

structure Supports : Prop where
  loci (S p) :
    (T.prelude (some p)).restrict (T.leftIn S) =
      ((beacon T.canvas.span p).restrict
        (T.canvas.span.map (forgetPrimes S))).restrict (T.rightIn S)
  omitted (S v) : (¬ ∃ p ∈ S.val, v = some p) →
    (T.prelude v).restrict (T.leftIn S) = ⊤
  point (S) (x : (T.high.innerRegion S).set) : ∃ y, IsField y.base.unop ∧
    ((T.preludePoint x.val).restrict (T.leftIn S)).on y = ⊥

open Canvas Pattern

variable [T.high.ExtraScores] [T.high.score.Gates B.model]

omit [T.high.ExtraScores] [Scores.Gates B.model T.high.score] in
private theorem point_small (S) (x : (T.high.innerRegion S).ground.Pt) (r) :
    Ideal.map ((T.canvas.sub (T.canvas.leftNote S)).map r)
        ((T.canvas.stage .left).unaryIdeal (T.canvas.tone .left) T.high.score
          (.baseOn {x.val})) ≤
      (T.canvas.stage (.mid S)).unaryIdeal (T.canvas.tone (.mid S)) (T.midScore S)
        (.baseOn {x}) := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  intro y hy
  apply Stage.pass_mem
  intro p hp
  obtain ⟨b,hb,e⟩ := hy p.val (congrArg Subtype.val (show p = x from hp))
  refine ⟨b,hb,(continuous_subtype_val.continuousAt.eventually e).mono fun q h => ?_⟩
  change (↑b : EReal) ≤ T.high.score.depth (T.high.arena.inc q.val)
    (T.canvas.read (.mid S) _)
  rw [plain_read (f := T.canvas.leftNote S) rfl]
  have play := Level.CoreScores.play (L := T.high)
  exact h.trans_eq ((T.high.score.pres_move _).depth _ (T.canvas.rat .left _)).symm

omit [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] in
private theorem point_cell (S) (x : (T.high.innerRegion S).ground.Pt) :
    1 ∉ (T.mid.stage S.val).unaryIdeal 1 (T.midScore S) (.baseOn {x}) := by
  have play := Level.CoreScores.play (L := T.high)
  intro h
  have b := ((T.inner_localizes S).mem_unaryIdeal.mp h).lt (p := x) rfl
  rw [_root_.map_one, (T.midScore S).depth_one] at b
  simp [baseOn] at b

private theorem point_field (S) (x : (T.high.innerRegion S).ground.Pt) :
    ∃ y, IsField y.base.unop ∧ ((T.preludePoint x.val).restrict (T.leftIn S)).on y = ⊥ := by
  let I : (T.canvas.rows .left).Eqn := (T.high.game.single T.high.score).m {x.val}
  have play : Scores.Play T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
  have : Scores.Gates T.high.game.model T.high.score :=
    inferInstanceAs (Scores.Gates B.model T.high.score)
  have e : I.on (T.canvas.stage .left).origin = _ :=
    T.high.operators.single_on (.baseOn {x.val})
  refine field_witness (I.restrict (T.leftIn S)) (T.canvas.stage (.mid S)).origin fun h => ?_
  let t := T.canvas.trans (T.canvas.leftNote S)
  erw [Display.Eqn.restrict_on, ← I.map (t.sub t.plan), Record.TransportOne.base_sub, e] at h
  exact point_cell T S x (point_small T S x t.plan ((Ideal.eq_top_iff_one _).mp h))

theorem supports_of (h : Matched T.prelude) : T.Supports where
  loci S p :=
    (h.compare S _).trans (h.cvc (T.canvas.rightNote S) (some p)).symm
  omitted S v k := (h.compare S _).trans (h.lost (by
    rintro ⟨p,rfl⟩
    exact k ⟨p.val,p.property,rfl⟩))
  point := point_field T

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
