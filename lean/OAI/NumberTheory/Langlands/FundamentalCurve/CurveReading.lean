module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.Functorial
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Probe
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Hypo
public import OAI.NumberTheory.Langlands.FundamentalCurve.BinarySigns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Orders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.Base.Coherent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Marks

variable {k : Type} [CommRing k] {D : Display k} {G : Ground}

theorem Marks.Law.profile_union {M : Marks G.Z D} (h : M.Law) (T a) :
    Soft.Strand.Union
      (fun i : {b // Pattern.Envelope a b ∧ b.IsProfile}ᵒᵈ => h.strand T i.ofDual.val)
      (h.strand T a) where
  le i := h.strand_anti T i.ofDual.property.1.le
  union p := by
    let := haveCylRules
    obtain ⟨_,e,p⟩ := h.bigger p
    obtain ⟨_,k,f,l⟩ := e.profile_between
    exact ⟨OrderDual.toDual ⟨_,f,k⟩,h.strand_anti T l.le _ p⟩
  dir i j := by
    let := haveCylRules
    obtain ⟨_,e,p,q⟩ := i.ofDual.property.1.inter j.ofDual.property.1
    obtain ⟨_,k,f,l⟩ := e.profile_between
    exact ⟨OrderDual.toDual ⟨_,f,k⟩,l.le.trans p.le,l.le.trans q.le⟩
  mono _ _ e := h.strand_anti T e

end OAI.NumberTheory.Langlands.FundamentalCurve


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws] [L.CoreScores]

theorem word_depth (w : B.pool.Word) (f : Mor w.baseObj w.baseObj)
    (p : L.score.rat (L.frame.put w f)) (v) (e : (B.compact v).Eval) :
    L.game.depth (L.compactPt v e) (L.frame.put w f) =
      e.depth (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) (B.R.ng.map f) := by
  have hf := (L.frame_good.pres w).rat_iff.mp p
  apply ((L.frame_good.pres w).depth _ hf).trans
  suffices ∀ x : L.CompactPt, x.label = v → L.tangent e = x.point →
      L.wires.score.depth x.pt f = e.depth (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) (B.R.ng.map f) from
    this _ (L.label_compactPt ..) (L.point_compactPt ..).symm
  intro x h
  subst v
  exact L.depth_eval hf x e

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.SquareChart
open TopologicalSpace Sites Ground Context Filter

variable {k : Type} [Field k] {G : Ground} [G.Places] [G.CalibrationRules]
variable {g : Game G k} [g.GraphRules] {A : Arena G} {s : Scores A g.R} [s.Play g.model]
variable {D : Display k} {J : Marks G.Z D} {p : Setoid (Fin 2)}
variable (C : g.SquareChart p J) (K : Compacts G.Z)
variable (h : g.OperatorRules s)
variable {γ : Ultrafilter G.Far} (esc : γ.toFilter ≤ Far.escape G) (e : g.Horizon γ)
local notation "R₂" => g.Chart (two G.Z p)
local notation "ι" => algebraMap R₂ (C.Sect K)

include h esc

-- Effective reading as fraction over any gate
omit [G.CalibrationRules] in
theorem fraction {F U} {d : R₂} (gt : g.Gate F U d)
    (x) : ∀ᶠ f : G.Far in γ,
      IsUnit (g.look x f d) ∧ ∀ z : C.Sect K, ∀ (n : ℕ) (b : R₂),
        z * ι (d ^ n) = ι b →
        C.reading K z x f * (g.look x f d)^n = g.look x f b := by
  filter_upwards [C.reads K h esc x,
    (Far.eventually_out (s:={x}) isCompact_singleton U.isCompact).filter_mono esc]
    with f r hf
  obtain ⟨w,l,t,_⟩ := h.pole gt.denom (x/f.jump) 1
    (by rw [div_one]; exact Pattern.of_notMem (hf x rfl))
  refine ⟨⟨⟨_,_,l,t⟩, rfl⟩,fun z n b q => ?_⟩
  rw [← map_pow]
  exact ((r z).2 _).mpr rfl _ _ q


include e

theorem cost {F U} {d : R₂} (gt : g.Gate F U d)
    {z : C.Sect K} {n : ℕ} {b} (hz : z * ι (d ^ n) = ι b) (x) :
    ((-(n : ℝ) * U x : ℝ) : EReal) ≤ C.depth K γ z x := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, map_one, mul_one] at hz
    rw [Nat.cast_zero, neg_zero, zero_mul,hz]
    exact (C.meromorphic K h esc e).integr b x
  | succ n ih =>
    rw [pow_succ', map_mul, ← mul_assoc] at hz
    rw [Nat.cast_succ, neg_add, add_mul, neg_one_mul, ← sub_eq_add_neg]
    exact C.upper K h esc gt.outer.cutoff.continuous gt.denom (ih hz)

theorem not_bot (z : C.Sect K) (x) :
    ⊥ < C.depth K γ z x := by
  obtain ⟨c⟩ := GraphRules.exists_chain (g:=g) p (.baseOn K)
  have mem : c.gen 0 ∈ (J.m K).on C.test := by
    rw [Marks.m,C.ideals]
    exact c.mem _
  obtain ⟨n,b,hz⟩ := Marks.meromorphic_den mem (c.gate 0).regular z
  exact (EReal.bot_lt_coe _).trans_le (C.cost K h esc e (c.gate 0) hz x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.SquareChart


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Context TopologicalSpace Filter Ground ArithmeticIntersections

variable [EnoughCurve] {B : Base} [B.Valid] [nt : B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [sc : SecondCountableTopology T.K]
local notation "L" => (full (T:=T))
variable [cl : (full (T:=T)).CompactLaws] (d : (full (T:=T)).FarChoices) (r : ReturnGerm B.P)

theorem game_signed (res sep) (K : Compacts (L).ground.Z) :
    let C := (@CurveFacts.curveRules B nt T sc L cl inferInstance).planeSquare res sep
    let δ := C.depth K (d.ultra r)
    ((L).game.plane res sep).Tests ((L).game.board res sep (free _ 2)) K δ ∧
    ∀ z x, ⊥ < δ z x := by
  have e : (d.ultra r).toFilter ≤ Far.escape (L).ground :=
    map_le_iff_le_comap.mp (d.escapes r)
  have op : (L).game.OperatorRules (L).score := (L).operators
  have hor := @FarRules.game_horizon B nt T sc L cl inferInstance d r
  exact ⟨(@CurveFacts.curveRules B nt T sc L cl inferInstance).plane_tests op e hor ..,
    Game.SquareChart.not_bot _ K op e hor⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Shadow
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

theorem shared_word {c} (a b : L.game.Chart c) :
    ∃ w : B.pool.Word, ∀ p,
      ∃ f g : Mor w.baseObj w.baseObj,
        L.frame.put w f = L.game.read p a ∧
        L.frame.put w g = L.game.read p b := by
  obtain ⟨i,ha⟩ := Stage.Chart.cover a
  obtain ⟨j,hb⟩ := Stage.Chart.cover b
  classical
  obtain ⟨w,e⟩ := B.pool.exists_word (i ∪ j)
  refine ⟨w,fun p => ?_⟩
  let S := L.game.stage c
  have rep (x : L.game.Chart c) (k) (hx : x ∈ S.word k) (h : k ⊆ i ∪ j) :
      ∃ f, L.frame.put w f = L.game.read p x :=
    L.frame_good.exists_put w (((S.mem_word _ _).mp (S.word_mono (show k ⊆ w.rows by rwa [e]) hx)).supp p)
  obtain ⟨f,u⟩ := rep a i ha Finset.subset_union_left
  obtain ⟨g,v⟩ := rep b j hb Finset.subset_union_right
  exact ⟨_,_,u,v⟩


theorem unit_on_word (w : B.pool.Word) (f : Mor w.baseObj w.baseObj)
    (h : IsUnit (L.frame.put w f)) : IsUnit f := by
  let t := L.frame_good.toSound
  let e := t.putHom w
  change IsUnit (e f) at h
  obtain ⟨g,u⟩ := t.exists_put w (L.score.inv_mem (x := h.unit) (t.mem w f))
  change e g = _ at u
  have i : Function.Injective e := t.inj w
  refine ⟨⟨_,g,i ?_,i ?_⟩,rfl⟩
  · rw [map_mul,u,map_one]
    exact h.unit.mul_inv
  · rw [map_mul,u,map_one]
    exact h.unit.inv_mul

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem Ground.soft_iff_profile {A : Type*} [Zero A] (G : Ground)
    (ν : G.Pt → A → EReal) (a : Pattern G.Z) (f : G.Z → G.Z → A) :
    G.Soft ν a f ↔ ∃ b, a.Envelope b ∧ b.IsProfile ∧ G.Tests ν b f := by
  let := haveCylRules
  constructor
  · rintro ⟨b,e,h⟩
    obtain ⟨_,p,u,v⟩ := e.profile_between
    exact ⟨_,u,p,h.mono v.le.2⟩
  · rintro ⟨_,e,-,h⟩
    exact ⟨_,e,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve


namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem curve_auxiliary [HaveCurve] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) :
    ∃ _ : B.R.NeutralTensor, L.CompactLaws := by
  exact ⟨inferInstance,inferInstance⟩

namespace Sites.Display

open _root_.CategoryTheory

variable {k : Type} [Field k] {D : Display k}

theorem Global.idempotent (g : D.Global)
    (a : (X : D.Test) → X.base.unop)
    (w : ∀ {X Y} (f : X ⟶ Y), coeff (baseMap f) (a Y) = a X)
    (h : ∀ X, IsIdempotentElem (a X)) :
    (∀ X, a X = 0) ∨ (∀ X, a X = 1) := by
  obtain ⟨t,z,u⟩ := g a w
  have i : IsIdempotentElem t := u (t * t) (fun X => by rw [map_mul, ← z, (h X).eq])
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp i with rfl | rfl
  · exact Or.inl (fun X => by rw [z, map_zero])
  · exact Or.inr (fun X => by rw [z,map_one])

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

open Context _root_.CategoryTheory

variable {k Z : Type} [CommRing k] [Group Z]
  (F : Frame k Z) [IsSite F.site] [F.TubeLaw]

theorem relation_iff (X : F.site.Test) (i j : Label (F.idx X)) (z : Z) :
    F.Rel X i (z • j) ↔
      F.objectPt true X i.toOne =
        asec (F.objectAction true z).hom X (F.objectPt true X j.toOne) := by
  change _ ↔ _ = asec (F.objectSub _ (shift _ _)).hom _ _
  rw [objectSub_pt,objectPt_eq]
  exact ⟨fun h _ => h,fun h => h 0⟩

omit [IsSite F.site] [F.TubeLaw] in
theorem powers_statement (sep) (n : ℕ)
    (b : Function.Bijective (F.objectSub sep (c:=free Z n) (d:=free Z 1))) :
    Function.Bijective (fun a : Fin n × Z =>
      F.objectSub sep (coord (free Z n) a.1).toOne ≫ F.objectAction sep a.2) := by
  let t (a : Fin n × Z) := (coord (free Z n) a.1).toOne ≫ shift _ a.2
  have l (a : Fin n × Z) (i) : (t a).label i = ⟨a.1,a.2⟩ :=
    Label.ext rfl (mul_one _)
  let u (s : free Z n ⟶ free Z 1) : Fin n × Z := ((s.label 0).leg,(s.label 0).z)
  have ul : Function.LeftInverse u t := by
    intro a
    unfold u
    rw [l]
  have ur : Function.RightInverse u t := by
    intro s
    refine Context.hom_ext fun i => ?_
    have e : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [l,e]
  convert b.comp (show Function.Bijective t from ⟨ul.injective,ur.surjective⟩) using 1
  exact funext fun a => (F.objectSub_comp ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}
local notation "C₁" => free G.Z 1

theorem CurveRules.keeps_eval [ContinuousConstSMul G.Z G.Pt]
    (c : g.CurveRules s) (res) :
    (∀ C, IsSiteMap ((g.curve res).eval C)) ∧
    (g.single s).Keeps (g.line res s false) ((g.curve res).eval _) ∧
    (g.double ⊥).Keeps (g.plane res false) ((g.curve res).eval _) :=
  ⟨fun _ => by infer_instance,
    c.single.keeps (c.laws res false).unary (fun _ => rfl),
    (c.double _).keeps (c.laws res false).binary (fun _ => rfl)⟩

variable [s.Play g.model] [s.Gates g.model] [A.Top] [G.Top]
open Shadow TopologicalSpace

theorem OperatorRules.bounds (h : g.OperatorRules s)
    {K : Compacts G.Pt} (o : IsOpen (K : Set G.Pt)) {z r}
    (read : (g.stage C₁).Reads 1 s K z r) :
    (∃ t : ℝ, ∀ p, (t : EReal) ≤ s.depth p r) ∧
    ((∀ x ∈ K, 0 ≤ s.depth (A.inc x) r) ↔ ∃ y, z = algebraMap (g.Chart C₁) _ y) := by
  have l := h.single_localizes
  obtain ⟨F,U,env,uk,d,gate⟩ := l.gate_avoid (.baseOn K) o Set.Subset.rfl
  let B := g.stage C₁
  let v := B.read 1
  have m : d ∈ ((B.umarks 1 s).m K).on B.origin := by
    rw [Marks.m,l.umarks_on]
    exact Stage.pass_mem (gate.pass env)
  have rd := l.gate_regular gate
  obtain ⟨n,b,eq⟩ := Marks.meromorphic_den m rd z
  rw [mul_comm] at eq
  obtain ⟨u,vdu,inner,outer⟩ := gate.2
  have rat : s.rat ↑(u⁻¹) := (s.unit u).rat (vdu ▸ l.rat d)
  have vpow : v (d ^ n) = ↑(u ^ n) := by rw [map_pow]; exact congrArg (· ^ n) vdu
  have repr : r = (↑(u⁻¹) : g.R) ^ n * v b := by
    have e : v (d ^ n) * r = v b := read _ _ eq
    rw [vpow] at e
    rw [← e, ← Units.val_pow_eq_pow_val, inv_pow]
    exact (Units.inv_mul_cancel_left _ r).symm
  have bd (p) (t : EReal) (ht : t ≤ s.depth p ↑(u⁻¹)) :
      n • t ≤ s.depth p r := by
    rw [repr, ← add_zero (n • _)]
    exact (add_le_add ((nsmul_le_nsmul_right ht n).trans (s.depth_pow p rat n))
      ((l.strict b).ok p)).trans (s.mul.depth p (s.rat_pow rat n) (l.rat b))

  obtain ⟨t,tn,bdd⟩ := U.bdd
  refine ⟨⟨n • (-t),fun p => ?_⟩,?_,?_⟩
  · rw [EReal.coe_nsmul,EReal.coe_neg]
    apply bd
    by_cases hp : p ∈ Set.range A.inc
    · obtain ⟨x,rfl⟩ := hp
      exact (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe (bdd x))).trans (inner x)
    exact (show -(t:EReal) ≤ 0 by rw [← EReal.coe_neg,← EReal.coe_zero]; exact EReal.coe_le_coe (neg_nonpos.mpr tn)).trans (outer p hp)
  · intro k
    have w : s.Strict r := by
      refine ⟨repr.symm ▸ s.mul.rat (s.rat_pow rat n) (l.rat b),fun p => ?_⟩
      by_cases hp : p ∈ Set.range A.inc
      · obtain ⟨x,rfl⟩ := hp
        by_cases hx : x ∈ K
        · exact k x hx
        simpa [Pattern.of_notMem (show x ∉ U.carrier from fun e => hx (uk e))] using
          bd _ _ (inner x)
      simpa using bd _ _ (outer p hp)
    obtain ⟨y,rfl⟩ := h.single_stage.dvd (x:=b) vpow (by
      rw [← inv_pow,Units.val_pow_eq_pow_val]
      exact repr ▸ w)
    rw [map_mul] at eq
    exact ⟨y,(Reg.regular_algebraMap (rd.pow n)).left eq⟩
  · rintro ⟨y,rfl⟩ x _
    have e : v 1 * r = v y := read 1 y (by rw [map_one,one_mul])
    rw [map_one, one_mul] at e
    rw [e]
    exact (l.strict y).ok _

end OAI.NumberTheory.Langlands.FundamentalCurve.Game


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Context TopologicalSpace
variable [HaveCurve] [HaveUnaryGates] {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K] (L : T.Level)

theorem unary_bounds [L.CompactLaws]
    {K : Compacts L.ground.Pt} (o : IsOpen (K : Set L.ground.Pt)) {z r}
    (p : (L.game.stage (free _ 1)).Reads 1 L.score K z r) :
    (∃ t : ℝ, ∀ x, (t : EReal) ≤ L.score.depth x r) ∧
    ((∀ x ∈ K, 0 ≤ L.score.depth (L.arena.inc x) r) ↔
      ∃ y, z = algebraMap (L.game.Chart (free _ 1)) _ y) := by
  have h : L.game.OperatorRules L.score := L.operators
  exact h.bounds o p
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
variable {k : Type} [CommRing k] {D : Display k} (U : D.Patch) {T : D.Test}

theorem Patch.localization {d} (p : U.on T = PrimeSpectrum.basicOpen d) :
    IsLocalization.Away d (U.sections T) := by
  change IsLocalization.Away d (Reg _)
  rw [p]
  infer_instance

theorem Patch.localization_clear {d} (p : U.on T = PrimeSpectrum.basicOpen d)
    (x : U.sections T) :
    ∃ n : ℕ, ∃ y, x * algebraMap T.base.unop _ (d ^ n) = algebraMap T.base.unop _ y := by
  have := U.localization p
  simp only [map_pow]
  exact IsLocalization.Away.surj d x

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

