module

public import OAI.NumberTheory.BSD.C04.B.Complete.Tail
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.Assembly.Gap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.Central.Arith.Build
import OAI.NumberTheory.BSD.C04.Assembly.Cell
import OAI.NumberTheory.BSD.C04.Assembly.Output
import OAI.NumberTheory.BSD.C04.Wall.CoverLex
import OAI.NumberTheory.BSD.C04.Assembly.TapeMeasure
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.Strong.LiftForm
import OAI.NumberTheory.BSD.C04.Assembly.Average
import OAI.NumberTheory.BSD.C03.Transport.Place
import OAI.NumberTheory.BSD.C04.D.Finish.Cost
import OAI.NumberTheory.BSD.C04.D.Transport
import OAI.NumberTheory.BSD.C04.D.Finish.OverlapLink
import OAI.NumberTheory.BSD.Cat.Neutral.Transport

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Assembly

open RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR OrderDual Function Filter
open scoped HeckeWeil.AR.DualLen

variable {P : Params} {S : ArithSys} {ι : Type} [Finite ι]

theorem Cell.Valid.cover
    {c : Cell P S ι} {test : ExcessLaw} {x : State ι}
    (h : c.Valid test x)
    {i j : TIndex ι P.pr} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : i ⊔ j = i + j)
    (hr : (x - i.deg).rank + (x - j.deg).rank =
      x.rank + (x - (i + j).deg).rank) :
    c.cut (.inc i) ⊔ c.cut (.inc j) = ⊤ := by
  by_cases hx : x.Ok
  · change c.gen (.inc i) ⊓ c.gen (.inc j) = ⊥
    apply len_eq_zero.mp
    have L := h.laws hx
    rw [← add_left_inj (len (c.gen (.inc i) ⊔ c.gen (.inc j))), zero_add,
        len_val, ← L.inc_sup hi hj, hs,
        L.inc_len hi, L.inc_len hj, L.inc_len (add_nonneg hi hj),
        sub_add_sub_comm, hr, add_sub_add_left_eq_sub]
  exact h.cut_eq hx _ _

theorem single_sup {R κ : Type} [AddCommMonoid R] [SemilatticeSup R]
    {p q : κ} (hne : p ≠ q) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Finsupp.single p a ⊔ Finsupp.single q b = Finsupp.single p a + Finsupp.single q b := by
  classical
  ext x
  rw [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with hp hq
  · exact (hne (hp.trans hq.symm)).elim
  · rw [add_zero, sup_eq_left.mpr ha]
  · rw [zero_add, sup_eq_right.mpr hb]
  · rw [zero_add, sup_idem]

private theorem split_of_cover {A : AC} {B D E : A.Bundle}
    (hB : B.Neutral) (hD : D.Neutral) (hE : E.Neutral)
    (hr : B.rank + D.rank = E.rank)
    (f : B ⟶ᵦ E) (g : D ⟶ᵦ E)
    (hs : f.fiber.range ⊔ g.fiber.range = ⊤) :
    Bijective (f.obj.desc g.obj) := by
  let m := f ∘ᵦ B.fst D + g ∘ᵦ B.snd D
  have surj : Surjective m.fiber := by
    intro y
    have : y ∈ f.fiber.range ⊔ g.fiber.range := by rw [hs]; trivial
    obtain ⟨z, hz, t, ht, rfl⟩ := Cut.mem_sup.mp this
    obtain ⟨z, rfl⟩ := Hom.mem_range.mp hz
    obtain ⟨t, rfl⟩ := Hom.mem_range.mp ht
    exact ⟨(z,t), rfl⟩
  refine m.bijective_iff.mpr ⟨m.isStrict_semistable (hB.prod hD) hE, Hom.rk_eq_src.mp ?_, surj⟩
  rw [Hom.rk_of_surjective surj]
  exact ((B.rank_prod D).trans hr).symm

def primeEdge {pr : Set Nat.Primes} (A : Herm ι ℚ) (p : pr) {a b : ℝ} (h : a ≤ b) :
    Edge pr (A,a) (A,b) :=
  ⟨.prime p (b-a), (TIndex.prime_nonneg ..).mpr (sub_nonneg.mpr h), by
    simp [Prod.mk_sub_mk]⟩

namespace Sheet

variable (D : Sheet P S ι) (A : Herm ι ℚ)

abbrev rad (p : P.pr) {a b : ℝ} (h : a ≤ b) :=
  D.run (primeEdge A p h)

@[implicit_reducible]
def tape : RadDiag S.A P.pr :=
  RadDiag.mk (fun w => (D.cell (A,w)).B) (D.rad A)

abbrev K (B : Box) (w : ℝ) : ((D.tape A).obj w).Cut :=
  (D.cell (A,w)).cut (.box B)

namespace Perfect

variable {D} (h : D.Perfect)
include h

lemma rank (w : ℝ) :
    ((D.tape A).obj w).rank = A.delta * max w 0 :=
  (h.valid _).rank

lemma rank_one :
    ((D.tape A).obj 1).rank = (A.delta : ℝ) := by
  rw [h.rank, max_eq_left zero_le_one, mul_one]

lemma tape_ok : (D.tape A).IsTape where
  rad_id p a := by
    have : primeEdge A p (le_refl a) = .id _ :=
      Edge.ext (by simp [primeEdge])
    exact (congrArg D.run this).trans (h.refl _)
  rad_comp p {a b c} hab hbc :=
    (h.trans _ _).trans (congrArg D.run (Edge.ext (by
      simp only [Edge.trans_inc, primeEdge]
      rw [← map_add, add_comm, sub_add_sub_cancel])))
  rad_comm p q {a b c d} hab hbd hac hcd he := by
    change (D.run _ ∘ᵦ D.run _) = D.run _ ∘ᵦ D.run _
    rw [h.trans, h.trans]
    exact congrArg D.run (Edge.ext (by
      simp only [Edge.trans_inc, primeEdge]
      rw [he, sub_eq_sub_iff_sub_eq_sub.mp he.symm, add_comm]))
  neutral _ := (h.valid _).neutral
  rank _ := by rw [h.rank_one, h.rank]
  split {p q} hne {a b w} ha hb he := by
    subst w
    apply split_of_cover (h.valid _).neutral (h.valid _).neutral (h.valid _).neutral
    · rw [(h.valid _).rank, (h.valid _).rank, (h.valid _).rank]
      simp [State.rank, ha, hb, add_nonneg ha hb, mul_add]
    · change (D.run _).fiber.range ⊔ (D.run _).fiber.range = ⊤
      rw [h.range, h.range]
      refine (h.valid _).cover (Edge.nn _) (Edge.nn _) ?_ ?_
      · simp only [primeEdge, add_sub_cancel_right, add_sub_cancel_left]
        exact Prod.ext (by simp) (single_sup hne hb ha)
      · rw [Edge.eqn, Edge.eqn]
        simp [map_add, primeEdge, Prod.mk_add_mk, Prod.mk_sub_mk, add_comm b,
          State.rank, ha, hb, add_nonneg ha hb, mul_add]

lemma K_mono {B C : Box} (hle : C ≤ B) {w} (hw : B.m ≤ w) :
    D.K A B w ≤ D.K A C w := by
  by_cases hx : State.Ok (A,w)
  · exact ((h.valid _).laws hx).box_mono hle hw
  · exact ((h.valid _).cut_eq hx _ _).le

private lemma K_price (B : Box) {w} (hw : B.m ≤ w) :
    ((D.tape A).obj w).rank - len (D.K A B w) =
      ((D.tape A).obj 1).rank * B.m ∧
    -((D.tape A).obj w).price (D.K A B w) ≤
      ((D.tape A).obj 1).rank * B.budget P.C w := by
  rw [h.rank_one]
  by_cases hA : A.PD
  · have v := h.valid (A,w)
    have L := v.laws ⟨hA, B.m_pos.trans_le hw⟩
    refine ⟨L.len_box B hw, ?_⟩
    have bound := L.age_ht B hw
    rw [L.len_box B hw, State.boxRank, AC.Bundle.cost, ite_eq_left (v.dgood _),
      AC.Bundle.fee, v.neutral.1, zero_mul, zero_sub, WithTop.coe_le_coe] at bound
    rw [Box.budget, ← B.m_mul_avg, mul_assoc B.m, ← mul_assoc]
    exact bound
  · have bot : D.K A B w = ⊥ :=
      (h.valid (A,w)).cut_eq (fun h => hA h.1) _ _
    rw [bot, AC.Bundle.price_bot, h.rank, len_bot, Herm.delta_of_not hA]
    simp

/-- Sector inclusion specialized from a tape test (or trivial at zero states). -/
private lemma spec_le (w : ℝ) (p : P.pr) (x y : (D.cell (A,w)).B.DCut)
    {t : ℝ} (ht : 0 < t)
    (hi : State.Ok (A,w) →
      S.tapeOverlap (D.cell (A,w)).B (.rat p) t x y = t * len x) :
    (S.place p).spec t _ (ofDual y) ≤ (S.place p).spec t _ (ofDual x) := by
  suffices (S.place p).dspec t _ x ≤ (S.place p).dspec t _ y from
    ((S.place p).wrapR t _).le_iff_le.mp this
  apply inf_eq_left.mp
  by_cases hx : State.Ok (A,w)
  · apply eq_of_len_eq inf_le_left
    rw [(S.place p).len_dspec, max_eq_left ht.le,
      ← S.sector_rat, ← S.tapeOverlap_eq_len, hi hx]
  have : x = y := (h.valid _).cut_eq hx (ofDual x) (ofDual y)
  rw [this, inf_idem]

private lemma cross (p : P.pr) {B C : Box} {t} (ht : 0 < t)
    (hc : CrossSpec p t B C) :
    ∀ᶠ w in atTop,
      (S.place p).spec t _ (D.K A B w) ≤ (S.place p).spec t _ (D.K A C w) := by
  obtain ⟨i, hc⟩ := hc
  by_cases hi : i = 0
  · have le : C ≤ B := ⟨le_of_eq (by simpa [hi] using hc.band), hc.lt.le⟩
    filter_upwards [eventually_ge_atTop B.m] with w hw
    exact ((S.place p).wrapR t _).le_iff_le.mp
      ((S.place p).dspec_mono t _ (show toDual _ ≤ toDual _ from h.K_mono A le hw))

  filter_upwards [eventually_ge_atTop (B.h * logp p)] with w hw
  apply h.spec_le A w p _ _ ht
  intro hx
  have eq : B.band = C.band.shift (-(i:ℝ) * logp p) := by
    rw [hc.band, Band.shift_shift, neg_mul, add_neg_cancel, Band.shift_zero]
  exact ((h.valid _).laws hx).age_cross (.rat p) p.property i hi _ _ eq
    C.pos hc.lt hw t ht (by rw [min_comm, mul_assoc, mul_comm]; exact hc.le)

lemma tail : IsTail (S.goodEnv P.E) P.C (D.tape A) (D.K A) where
  tape := h.tape_ok A
  good B w _ := (h.valid _).dgood _
  rank B w hw := (h.K_price A B hw).1
  mono := h.K_mono A
  rad B p a b ha hab := h.projects (primeEdge A p hab)
    (.box B) trivial ⟨B.pos, ha⟩ ⟨B.pos, ha.trans hab⟩
  price B w hw := (h.K_price A B hw).2
  period p s hs fits a ha w hw t ht := by
    let c := D.cell (A,w)
    let x (i : s) := c.gen (.age i a)
    suffices H : iSupIndep fun i => (S.place p).dspec t _ (x i) from
      iSupIndep.supIndep (H.comp Subtype.val_injective)
    apply (iSupIndep_image_iff ((S.place p).dspec_mono t _)
      (le_max_right t 0) ((S.place p).len_dspec t _)).mpr
    intro i
    by_cases hx : State.Ok (A,w)
    · rw [disjoint_iff, ← len_eq_zero, ← S.sector_rat, ← S.tapeOverlap_eq_len]
      exact (((h.valid _).laws hx).period (.rat p) p.property ha hw s hs fits).2 t ht i
    have : x i = ⊥ := (h.valid _).cut_eq hx (ofDual (x i)) ⊤
    rw [this, AC.Place.dspec_bot]
    exact disjoint_bot_left
  cross p _ _ _ ht hc := h.cross A p ht hc
  lower p B a b ha hab hd := by
    have ht : 0 < B.depthLo p (b - a) :=
      mul_pos (sub_pos.mpr hd) B.band.lower_pos
    change (S.place p).spec _ _ (D.run _).fiber.range ≤ _
    rw [h.range]
    exact h.spec_le A b p _ _ ht (fun hx =>
      ((h.valid _).laws hx).prime_incl (.rat p) p.property B hd
        (sub_lt_self b ha) _ ht (mul_comm ..).le)

end Perfect

/-- Completing each tape. Keep definitional identifications. -/
structure Completed where
  h : D.Perfect
  C (A : Herm ι ℚ) : Completion (D.tape A)
  full (A : Herm ι ℚ) : (C A).diag.Full (S.goodEnv P.E)
  bound (A : Herm ι ℚ) : (C A).diag.DegreeBound P.C
  ker (A : Herm ι ℚ) (B : Box) (w : ℝ) (hw : B.m ≤ w) :
    ((C A).diag.eval B w).fiber.ker = D.K A B w

variable {D A} {R : Herm ι ℚ}

lemma Perfect.complete [CompletionAPI] [S.A.ChainComplete] (h : D.Perfect) :
    Nonempty D.Completed := by
  choose C full bound ker using fun A => CompletionAPI.complete (h.tail A)
  exact ⟨h, C, full, bound, ker⟩

def edge {pr : Set Nat.Primes}
    (p : WallPos ι ℚ) (eq : A + WallPos.weight p = R) (w : ℝ) :
    Edge pr (A,w) (R,w) :=
  ⟨(p.val,0), ⟨p.property, le_rfl⟩, Prod.ext ((sub_eq_iff_eq_add).mpr eq.symm)
    (by simp [TIndex.deg_snd])⟩

namespace Completed

variable [RFClosed] (c : D.Completed)

abbrev X (A : Herm ι ℚ) := (c.C A).diag.rfObj (c.full A)

def Extends (p : WallPos ι ℚ) (eq : A + WallPos.weight p = R)
    (f : c.X A ⟶ₒ c.X R) : Prop :=
  ∀ w, f.rf.tape w = D.run (edge p eq w)

variable [SlotAPI]

lemma lift (p : WallPos ι ℚ) (eq : A + WallPos.weight p = R) :
    ∃ f, c.Extends p eq f := by
  let e w := edge (pr := P.pr) p eq w
  let f : D.tape A ⟶ᴰ D.tape R := .ofRad (fun w => D.run (e w)) (by
    intro q a b hab
    change D.run _ ∘ᵦ D.run _ = D.run _ ∘ᵦ D.run _
    rw [c.h.trans, c.h.trans]
    exact congrArg D.run (Edge.ext (add_comm ..)))
  obtain ⟨g, hg⟩ := (c.full A).extend_tape (c.full R).toPre f (by
    intro B
    filter_upwards [eventually_ge_atTop B.m] with w hw
    rw [c.ker _ _ _ hw, c.ker _ _ _ hw]
    exact c.h.projects (e w) (.box B) trivial ⟨B.pos, hw⟩ ⟨B.pos, hw⟩)
  refine ⟨ofRFHom _ _ g, fun w => ?_⟩
  rw [rf_ofRFHom]
  exact congrArg (fun t => t.app w) hg

def op (p : WallPos ι ℚ) : GOp c.X c.X :=
  .create (WallPos.weight p) fun _ _ h => (c.lift p h).choose

lemma run (p : WallPos ι ℚ) (eq : A + WallPos.weight p = R) (w) :
    ((c.op p).run A R).rf.tape w = D.run (edge p eq w) := by
  rw [op, GOp.run_create _ _ eq]
  exact (c.lift p eq).choose_spec w

lemma deg (p) : (c.op p).deg = WallPos.weight p := rfl

local instance {A : AC} [A.Tensor] [A.RFExact] {pr} (V : PlaceEnv A pr) :
    (rfG V (.tape 1)).Faithful :=
  rfG_faithful _ _ (lt_max_of_lt_left zero_lt_one)

omit [SlotAPI] in
lemma ext {f g : c.X A ⟶ₒ c.X R} (e : f.rf.tape 1 = g.rf.tape 1) : f = g :=
  (rfG _ (.tape 1)).injective_map (congrArg AC.Bundle.Hom.fiber e)

def act : WallAct WallPos.weight c.X where
  op := c.op
  deg := c.deg
  zero := by
    refine GOp.ext_on (by simp [c.deg]) ?_
    intro A R h
    rw [c.deg] at h
    obtain rfl : A = R := by simpa using h
    apply c.ext
    rw [c.run 0 h, GOp.run_one, rf_id]
    exact c.h.refl _
  add p q := by
    refine GOp.ext_on (by simp [c.deg, add_comm]) ?_
    intro A R h
    rw [c.deg] at h
    have e : A + WallPos.weight q + WallPos.weight p = R := by
      rw [add_assoc, add_comm (WallPos.weight q), ← map_add]
      exact h
    apply c.ext
    rw [c.run _ h, GOp.run_mul_right _ _ rfl, Hom.rf_comp]
    change _ = ((c.op p).run _ _).rf.tape 1 ∘ᵦ ((c.op q).run _ _).rf.tape 1
    rw [c.deg, c.run p e, c.run q rfl]
    refine Eq.trans ?_ (c.h.trans _ _).symm
    exact congrArg D.run (Edge.ext (Prod.ext (add_comm ..) (zero_add _).symm))

lemma wall (a : Wall ι) (s : Thick ℚ)
    (eq : R = A + s.val • a.sq ℚ) (w : ℝ) :
    (((c.act.single a s).run A R).rf.tape w).fiber.range =
      (D.cell (R,w)).cut (.wall a s.val) := by
  have e : A + WallPos.weight (WallPos.single a s) = R := by simpa using eq.symm
  change (((c.op _).run _ _).rf.tape w).fiber.range = _
  rw [c.run _ e]
  exact c.h.range _

lemma wall_cut (a : Wall ι) (s : Thick ℚ) (R : Herm ι ℚ) :
    (rfG _ (.tape 1)).cut ((c.act.single a s).range R) =
      (D.cell (R,1)).cut (.wall a s.val) := by
  rw [GOp.range, AddFun.cut_range, WallAct.deg_single, WallPos.weight_single]
  exact c.wall a s (sub_add_cancel ..).symm 1

omit [RFClosed] [SlotAPI] in
lemma delta_grid (v : ι → ℚ) (s t : Thick ℚ)
    (pd : (A - (s.val + t.val) • Herm.outer v).PD) :
    (A - s.val • Herm.outer v).delta + (A - t.val • Herm.outer v).delta =
      A.delta + (A - (s.val + t.val) • Herm.outer v).delta := by
  have h := pd.delta_grid t.property s.property v
  rw [add_smul, ← sub_sub, sub_add_cancel, sub_add_cancel, sub_right_comm,
    sub_add_cancel, sub_right_comm, sub_sub, ← add_smul] at h
  exact h.trans (add_comm ..)

lemma cover : c.act.Cover := by
  intro a b alt A s t pd
  apply (rfG _ (.tape 1)).injective_cut
  rw [AddFun.cut_top, AddFun.cut_sup, c.wall_cut, c.wall_cut]
  refine (c.h.valid _).cover (i := .wall a s.val) (j := .wall b t.val)
    ((TIndex.wall_nonneg ..).mpr s.property)
    ((TIndex.wall_nonneg ..).mpr t.property) ?_ ?_
  · exact Prod.ext (single_sup alt.2 s.property t.property) (by simp)
  · simp only [map_add, TIndex.deg_wall, Prod.mk_add_mk, Prod.mk_sub_mk, State.rank,
      add_zero, sub_zero, max_eq_left zero_le_one, mul_one, ← Rat.cast_add]
    rw [← alt.sq ℚ, ← add_smul]
    rw [← a.sq_col ℚ, Col.sq_eq] at pd ⊢
    exact congrArg (fun x : ℚ => (x : ℝ)) (delta_grid _ s t pd)

lemma triangle : c.act.Triangle := by
  intro A y z ne hy hz j s t hs hs' ht ht'
  have aux (a b d : Wall ι) (tri : TapeTriangle A a b d) :
      (c.act.single d (s+t)).range A ≤
        (c.act.single a s).range A ⊔ (c.act.single b t).range A := by
    apply (rfG _ (.tape 1)).cut_le_cut.mp
    rw [AddFun.cut_sup, c.wall_cut, c.wall_cut, c.wall_cut]
    have h := c.h.valid (A,1)
    by_cases hx : State.Ok (A,1)
    · exact (h.laws hx).triangle tri hs (lt_trans (by norm_num) ht)
        ((add_le_add hs'.le ht'.le).trans (by norm_num))
    exact (h.cut_eq hx _ _).le
  simp only [Thick.cast_self]
  exact ⟨aux _ _ _ ⟨y, z, j, ne, hy, hz, rfl, Or.inl ⟨rfl,rfl⟩⟩,
    aux _ _ _ ⟨y, z, j, ne, hy, hz, rfl, Or.inr ⟨rfl,rfl⟩⟩⟩

lemma projects (p : WallPos ι ℚ) (A R : Herm ι ℚ) (w : ℝ) :
    (D.cell (A,w)).Projects (D.cell (R,w)) (A,w) (R,w)
      (((c.op p).run A R).rf.tape w) := by
  by_cases e : A + WallPos.weight p = R
  · rw [c.run _ e]
    exact c.h.projects _
  rw [(c.op p).off e, Hom.rf_zero]
  intro z _ _ _
  change (0 : (D.cell (A,w)).B.fiber ⟶ₒ _).map _ ≤ _
  simp

def assembled : Assembled S P.E P.C P.T ι where
  W := {
    obj := c.X
    D := c.act
    cover := c.cover
    vol A := by
      rw [one_mul, eq_ratCast (algebraMap ℚ ℝ)]
      exact c.h.rank_one A
  }
  triangle := c.triangle
  budget := c.bound
  gen A w := (D.cell (A,w)).gen
  gen_good A w := (c.h.valid (A,w)).dgood
  laws A hA w hw := (c.h.valid (A,w)).laws ⟨hA,hw⟩
  cheap A hA w hw := (c.h.valid (A,w)).cheap ⟨hA,hw⟩
  eval A B w hw := congrArg toDual (c.ker A B w hw).symm
  wall a s _ _ h w := congrArg toDual (c.wall a s h w).symm
  project_rad p A _ _ le := c.h.projects (primeEdge A p le)
  project_wall a s := c.projects (.single a s)

end Completed

theorem Perfect.get_assembled [CompletionAPI] [RFClosed] [SlotAPI] [S.A.ChainComplete]
    (h : D.Perfect) :
    Nonempty (Assembled S P.E P.C P.T ι) :=
  h.complete.map (fun c => c.assembled)

end Sheet
end OAI.NumberTheory.BSD.C04.Assembly

end

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Filter
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C04.Assembly

open AC

variable {I : Type} {u : Ultrafilter I} {S : I → ArithSys} {S' : ArithSys}
  (F : ArithSys.Transport u S S')

variable {P : Params} {ι : Type}

namespace Cell

private structure ULink (c : ∀ i, Cell P (S i) ι) (d : Cell P S' ι) where
  base : F.F.Link (fun i => (c i).B) d.B
  rel (z) : base.fiber.relDCut (fun i => (c i).gen z) (d.gen z)

namespace ULink

variable {F} {c : ∀ i, Cell P (S i) ι} {d : Cell P S' ι}
  (l : ULink F c d)

private theorem rel_eval (t : TapeTerm (TapeSym ι P.pr)) :
    l.base.fiber.relDCut (fun i => t.eval (c i).gen) (t.eval d.gen) := by
  induction t with
  | gen z => exact l.rel z
  | bot => exact l.base.fiber.rel_dbot
  | sup t u ht hu => exact ht.sup hu
  | inf t u ht hu => exact ht.inf hu

variable [Finite ι] {x : State ι}
  (hc : ∀ᶠ i in (u : Filter I), (c i).Valid .averaged x)

include l hc

private theorem rank : d.B.rank = x.rank :=
  tendsto_nhds_unique_of_eventuallyEq l.base.tendsto_rank tendsto_const_nhds
    (hc.mono fun _ hi => hi.rank)

private theorem laws (hx : x.Ok) :
    TapeLaws P.E P.C x d.B.cost (S'.tapeOverlap _) d.gen := by
  apply TapeLaws.transfer (u : Filter I) (hc.mono fun _ hi => hi.laws hx)
  · exact DCut.len_top.trans (l.rank hc)
  · exact fun t v => F.F.limit.deq (l.rel_eval t) (l.rel_eval v)
  · intro t r
    exact tendsto_nhds_unique_of_eventuallyEq
      (l.base.tendsto_dual_len (l.rel_eval t)) tendsto_const_nhds
  · intro z r
    exact l.base.cost_le_of_le_coe (l.rel z)
      ((l.base.tendsto_dual_len (l.rel z)).mul_const r)
  · intro s _ t _ z v r
    exact tendsto_nhds_unique_of_eventuallyEq
      ((F.spot s.v).tendsto_dualOverlap l.base t (l.rel z) (l.rel_eval v))
      ((l.base.tendsto_dual_len (l.rel z)).const_mul r)

/-- Moving thresholds give the same cut as the limiting threshold. -/
private theorem rel_cut (hx : x.Ok) {α : Type} [Fintype α]
    (z : AgeTrial P.E α) (v : α → Col ι) (ha : z.Applies P.T x v)
    (t : I → ℝ) (s : ℝ) (ht : ∀ᶠ i in (u : Filter I), 0 ≤ t i)
    (hs : 0 ≤ s) (hts : Tendsto t u (𝓝 s)) :
    l.base.fiber.relDCut (fun i => z.cut (c i).gen v (t i)) (z.cut d.gen v s) := by
  have fixed := l.rel_eval (z.cutTerm v s)
  simp only [z.cutTerm_eval] at fixed
  apply (F.F.limit.deq_iff (l.base.fiber.rel_dcut _) fixed).mpr
  simp only [Pi.one_apply, one_mul]
  have hb : Tendsto (fun i => x.boxRank z.B * (|t i - s| / z.B.h)) u (𝓝 0) := by
    simpa using (((hts.sub_const s).abs.div_const z.B.h).const_mul (x.boxRank z.B))
  refine squeeze_zero' (.of_forall fun _ => d1_nonneg _ _) ?_ hb
  filter_upwards [hc,ht] with i hi he
  rw [← dist_eq_d1]
  exact z.dist_cut_le (hi.laws hx) ha he hs

private theorem cheap (hx : x.Ok) :
    TapeCheap .selected P.E P.C P.T x d.B.cost d.gen := by
  intro α _ z v ha
  let r := z.bound P.C x.2
  let b := z.δ * x.boxRank z.B
  have hsel (i) (hi : (c i).Valid .averaged x) :
      ∃ t ∈ Set.Icc 0 z.ε, (c i).B.cost (z.cut (c i).gen v t) ≤
        ↑(len (z.cut (c i).gen v t) * r + b) :=
    TapeCheap.to_selected (hi.cheap hx) z v ha
  choose! t ht ht' using hsel
  have hcpt := hc.mono ht
  obtain ⟨s,hs,hlim⟩ :=
    isCompact_Icc.ultrafilter_le_nhds (u.map t) (le_principal_iff.mpr hcpt)
  have hy := l.rel_cut hc hx z v ha t s (hcpt.mono fun _ h => h.1) hs.1 hlim
  exact ⟨s, hs, l.base.cost_le_of_le_coe hy
    (((l.base.tendsto_dual_len hy).mul_const r).add_const b) (hc.mono ht')⟩

private theorem valid : d.Valid .selected x where
  neutral := l.base.neutral (hc.mono fun _ hi => hi.neutral)
  rank := l.rank hc
  laws := l.laws hc
  cheap := l.cheap hc

end ULink

private theorem exists_ulink [Finite ι] (c : ∀ i, Cell P (S i) ι)
    {x : State ι} (hc : ∀ᶠ i in (u : Filter I), (c i).Valid .averaged x) :
    ∃ d, Nonempty (ULink F c d) := by
  have h := UI.of_neutral (W := fun i => (c i).B) (hc.mono fun _ hi => hi.neutral)
    (tendsto_const_nhds.congr' (hc.mono fun _ hi => hi.rank.symm))
  let l := F.F.root h
  exact ⟨⟨_, fun z => l.fiber.dcut (fun i => (c i).gen z)⟩, ⟨⟨l, fun _ => rfl⟩⟩⟩

end Cell

private theorem tendsto_error {n : I → ℕ} (hn : Tendsto n u atTop)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {b : ℝ}
    (h : ∀ᶠ i in (u : Filter I), ((n i : ℝ)+1) * f i ≤ b) :
    Tendsto f u (𝓝 0) := by
  have hn' : Tendsto (fun i => (n i : ℝ)+1) u atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero' (.of_forall hf) ?_ (tendsto_const_nhds.div_atTop hn' (a := b))
  filter_upwards [h] with i hi using (le_div_iff₀' (by positivity)).mpr hi

variable [Finite ι]

include F in
private theorem limit_aux (D : ∀ i, Sheet P (S i) ι)
    {R : I → Request ι P.pr} {n : I → ℕ}
    (hd : ∀ᶠ i in (u : Filter I), (D i).Meets (R i) (n i))
    (hR : ∀ x a, ∀ᶠ i in (u : Filter I), (x, a) ∈ R i)
    (hn : Tendsto n u atTop) :
    ∃ L : Sheet P S' ι, L.Perfect := by
  have hv (x) : ∀ᶠ i in (u : Filter I), ((D i).cell x).Valid .averaged x :=
    (hd.and (hR x 0)).mono fun _ h => h.1.valid x h.2
  choose cell hc using fun x => Cell.exists_ulink F _ (hv x)
  let l (x) := Classical.choice (hc x)
  let L : Sheet P S' ι := {
    cell := cell
    run := fun {x y} e => (l x).base.map (l y).base (fun i => (D i).run e) }
  have gen (x z) :
      (l x).base.fiber.relCut (fun i => ((D i).cell x).cut z) ((L.cell x).cut z) :=
    ((l x).rel z).undual
  have run {x y} (e : Edge P.pr x y) :
      (l x).base.fiber.relHom (l y).base.fiber
        (fun i => ((D i).run e).fiber) (L.run e).fiber :=
    ((l x).base.rel_map _ _).fiber
  refine ⟨L, ?_⟩
  constructor
  · exact fun x => (l x).valid (hv x)
  · intro x
    exact Bundle.Hom.ext_fiber (F.F.limit.hom_eq (run _) (l x).base.fiber.rel_id
      (hd.mono fun _ hi => congrArg Bundle.Hom.fiber (hi.refl x)))
  · intro x y z e d
    have t := F.F.limit.tendsto_len (((run d).comp (run e)).sub (run (e.trans d))).range
    simp only [Pi.one_apply, one_mul] at t
    exact Bundle.Hom.ext_fiber (sub_eq_zero.mp (Hom.rk_eq_zero.mp
      (tendsto_nhds_unique t (tendsto_error hn (fun _ => len_nonneg _)
        ((hd.and (hR z d.inc)).mono fun _ h => h.1.comp _ _ h.2)))))
  · intro x y e
    apply (F.F.limit.eq_iff (run e).range (gen y _)).mpr
    simp only [Pi.one_apply, one_mul]
    exact tendsto_error hn (fun _ => d1_nonneg _ _)
      ((hd.and (hR y e.inc)).mono fun _ h => h.1.range _ h.2)
  · intro x y e z hz hx hy
    exact F.F.limit.le ((run e).map (gen x z)) (gen y z)
      ((hd.and (hR y e.inc)).mono fun _ h => h.1.projects e h.2 z hz hx hy)

private theorem assemble_sheet
    (S : GRW → ArithSys) (S' : ArithSys)
    (F : ArithSys.Transport filterU (fun t => S (triple t)) S')
    (input : ∀ b : GRW, Nonempty (IndexTape P (S b) (Fin b.g) b.base))
    (g : ℕ) :
    ∃ L : Sheet P S' (Fin g), L.Perfect := by
  have : Nonempty P.pr :=
    (Filter.nonempty_of_mem (goodPrimes_cofinite P.E)).to_subtype
  have aux (t : Step)
      (hp : Nonempty (Plan (Fin g) P.pr (triple t) (ask g P.pr t) (accuracy t))) :
      ∃ D : Sheet P (S (triple t)) (Fin g),
        D.Meets (ask g P.pr t) (accuracy t) := by
    obtain ⟨p⟩ := hp
    obtain ⟨T⟩ := input (triple t)
    obtain ⟨T₀⟩ := T.restrict p.e p.nn p.eqn
    exact T₀.average p.schedule
  choose! D hD using aux
  exact limit_aux F D ((eventual_plan g).mono hD) eventual_ask tendsto_accuracy

public theorem assembly [RFClosed] [SlotAPI] [CompletionAPI] [LimitCompleteAPI]
    [ArithSys.Build] [ArithSys.Pull] [TestsWith.Transfer] :
    AssemblyGap where
  build S uniform := by
    obtain ⟨S', F, lim⟩ := ArithSys.exists_limit filterU (fun t => S (triple t))
    obtain ⟨t, ht⟩ := uniform
    have tests : S'.Tests :=
      ⟨t, TestsWith.transport F.F (fun i => ht (triple i))⟩
    let : S'.A.ChainComplete := (LimitCompleteAPI.get F.F).2
    let : S'.trim.A.ChainComplete := S'.trimExt.F.reflectChainComplete
    refine ⟨S'.trim, inferInstance, inferInstance, tests.trim, ?_⟩
    intro E C hc T input g
    let P : Params := ⟨E,C,hc,T⟩
    obtain ⟨D, hD⟩ := assemble_sheet (P := P) S S' F (fun b => by
      obtain ⟨_, ⟨R⟩, ⟨d⟩⟩ := input b
      exact indexTape P R d) g
    obtain ⟨L,hL⟩ := hD.lift S'.trimExt
    exact hL.get_assembled

end OAI.NumberTheory.BSD.C04.Assembly

end
