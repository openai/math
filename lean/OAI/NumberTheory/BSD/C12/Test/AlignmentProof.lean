module
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C12.Test.Alignment
public import OAI.NumberTheory.BSD.C12.Test.DegreeSubst
public import OAI.NumberTheory.BSD.C12.Test.Ops
public import OAI.NumberTheory.BSD.C12.Test.Cocoon
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C12.Gram.Split
import OAI.NumberTheory.BSD.C12.Test.Pos
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.C12.Test.Ray
import OAI.NumberTheory.BSD.C12.Test.FullOps
import OAI.NumberTheory.BSD.C06.Poly.DegreeMore

noncomputable section

namespace OAI.NumberTheory.BSD.C12.Surface

open RankCircuits.EC
open scoped Quaternion

structure Dot (E : Geo) {A : AC} [A.Tensor] (k : A.KLin Kalg) where
  i : Axis
  d : i.div = true
  L : BLex (widthChart E {i}) A
  line : L.IsLine k

variable {E : Geo} {A : AC} [A.Tensor] {k : A.KLin Kalg}
  {s t u : Scope}

def Dot.score (x : Dot E k) : ℝ := x.L.score x.i.sq

lemma part {i j : Axis} (h : i ≠ j) : FParts₂ {i} {j} ({i} ∪ {j}) :=
  .of_disjoint (by simpa)

lemma Dot.mem (x : Dot E k) : x.i ∈ ({x.i} : Scope) :=
  Finset.mem_singleton_self _

lemma Dot.div (x : Dot E k) : AllDiv {x.i} := by
  intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact x.d

lemma allDiv (p : FParts₂ s t u) (hs : AllDiv s) (ht : AllDiv t) : AllDiv u := by
  intro i hi
  rcases (p.mem i).mp hi with h|h
  · exact hs h
  · exact ht h

lemma disj {i j l : Axis} (p : FParts₂ {i} {j} s) (hi : i ≠ l) (hj : j ≠ l) :
    Disjoint s {l} := by
  rw [← p.union, Finset.disjoint_union_left]
  exact ⟨(part hi).disj,(part hj).disj⟩

lemma rowAffine {i : Axis} {v : MarkRow} (hv : GoodRowIn s i.color v) :
    ∃ c : WidthAffine {i} s, c.T = 0 ∧ c.A.rf i = v :=
  ⟨.ofAffine (hv.1.rowAt rfl) (.rowAt (Finset.mem_singleton_self _) hv.2) .zero,
   rfl, FMat.rf_rowAt ..⟩

lemma addAffine {i j l : Axis} (ci : i.color = l.color) (cj : j.color = l.color)
    (di : i.div = true) (dj : j.div = true) (p : FParts₂ {i} {j} s) :
    ∃ c : WidthAffine {l} s, c.T = 0 ∧ c.A.rf l = i.row + j.row :=
  rowAffine (GoodRowIn.add
    (.axis (p.left (Finset.mem_singleton_self _)) ci di)
    (.axis (p.right (Finset.mem_singleton_self _)) cj dj))

private lemma affineBlock {i j : Axis} {c : WidthAffine {i} s} (e : c.T = 0)
    (p : FParts₂ {i} {j} t) (q : FParts₂ s {j} u) :
    ∃ b : WidthAffine t u, WidthAffine.IsAdd c (.id {j}) b ∧ b.T = 0 ∧
      b.A.rf i = c.A.rf i ∧ b.A.rf j = j.row := by
  have hi := Finset.mem_singleton_self i
  have hj := Finset.mem_singleton_self j
  let r := WidthAffine.id {j}
  have b := c.isAdd_blockAdd r p q
  refine ⟨_, b, ?_, ?_, ?_⟩
  · rw [b.T, e, zero_add]; rfl
  · rw [b.A]
    ext1
    rw [FMat.rf_apply, FMat.add_apply, r.shape.1 (Finset.disjoint_left.mp p.disj hi), add_zero]
    rfl
  · have h : r.A.rf j = j.row := by
      unfold r
      rw [← j.row_vecMul, WidthAffine.id_A, FMat.vecMul_proj (Axis.support_row_subset hj)]
    rw [b.A, ← h]
    ext1
    rw [FMat.rf_apply, FMat.add_apply, c.shape.1 (Finset.disjoint_right.mp p.disj hj), zero_add]
    rfl

open BLex Probes

local notation "M" => (fun s => BLex (widthChart E s) A)

variable [A.Ntensor]
  [AG.stage.GradeAPI] [DegreeAPI] [OpsAPI]
  {P : Probes E A.N} (hp : P.Good k.N)

local notation "O" => OpsAPI.ops E k

include hp

theorem pair_box {i j : Axis} {F : M {i}} {G : M {j}} (l : F.IsLine k) (r : G.IsLine k)
    {H : M s} (p : FParts₂ {i} {j} s) (b : IsBox₂ F G H) :
    P.pair F G = (P.dH H 0).entry i j := by
  obtain rfl := p.union
  rw [Probes.pair, hp.degree.dH_iso ((O).cmp p ((O).isBoxL p l r) b).some ((O).line_box p l r).regular]

theorem pair_re {i j : Axis} {F : M {i}} {G : M {j}} (l : F.IsLine k) (r : G.IsLine k)
    (h : i ≠ j) (di : i.div = true) (dj : j.div = true) (c : i.color = j.color) :
    (P.pair F G).re = (F.box ({i} ∪ {j}) G).pair i.row j.row :=
  hp.degree.dH_entry_re ((O).line_box (part h) l r)
    ((part h).left (Finset.mem_singleton_self _))
    ((part h).right (Finset.mem_singleton_self _)) di dj c

variable {x y z : Dot E k}

theorem herm (h : x.i ≠ y.i) : star (P.pair x.L y.L) = P.pair y.L x.L := by
  have b := (O).isBoxL (part h) x.line y.line
  rw [pair_box hp y.line x.line (part h).swap ((O).swap b).some]
  exact (P.dH _ 0).herm ..

section

variable [DegreeSubstAPI]

omit [OpsAPI] in
theorem entry_change {F : M s} (l : F.IsLine k) {c : WidthAffine t s} (e : c.T = 0)
    {i j} (hi : i ∈ t) (hj : j ∈ t) (di : i.div = true) (dj : j.div = true) :
    (P.dH (F.change c) 0).entry i j =
      P.dH F 0 (MarkRow.toQ (c.A.rf i)) (MarkRow.toQ (c.A.rf j)) := by
  rw [hp.dH_change l.linear (l.exact.changeGood c .zero) .zero hi hj di dj, c.wt_zero, e]

theorem score_change {F : M s} (l : F.IsLine k) {i : Axis} (di : i.div = true)
    {c : WidthAffine {i} s} (e : c.T = 0) :
    (F.change c).score i.sq = (P.dH F 0).diag (MarkRow.toQ (c.A.rf i)) := by
  rw [← hp.degree.dH_score ((O).line_change l e) (Finset.mem_singleton_self _) di]
  exact congrArg (·.re) (entry_change hp l e
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) di di)

theorem pair_change {F : M s} (l : F.IsLine k) {i : Axis} (di : i.div = true)
    {c : WidthAffine {i} s} (e : c.T = 0)
    (z : Dot E k) (hne : i ≠ z.i) (q : FParts₂ s {z.i} u)
    {H : M u} (a : IsBox₂ F z.L H) :
    P.pair (F.change c) z.L = P.dH H 0 (MarkRow.toQ (c.A.rf i)) z.i.qrow := by
  have p := part hne
  obtain ⟨b, hb, eb, hi, hj⟩ := affineBlock e p q
  rw [pair_box hp ((O).line_change l e) z.line p ((O).change_left a hb).some,
      entry_change hp ((O).line a q l z.line) eb (p.left (Finset.mem_singleton_self _))
        (p.right z.mem) di z.d, hi, hj, Axis.toQ_row]

theorem clone (x : Dot E k) (s : Scope) :
    ∃ y : Dot E k, y.i ∉ s ∧ y.i.color = x.i.color ∧ y.score = x.score ∧
      ∀ z : Dot E k, x.i ≠ z.i → y.i ≠ z.i → P.pair y.L z.L = P.pair x.L z.L := by
  obtain ⟨i, hi, ci, di⟩ := exists_fresh_axis x.i.color true s
  obtain ⟨c, e, hc⟩ := rowAffine (GoodRowIn.axis x.mem ci.symm x.d)
  refine ⟨⟨i, di, _, (O).line_change x.line e⟩, hi, ci, ?_, ?_⟩
  · change (x.L.change c).score i.sq = _
    rw [score_change hp x.line di e, hc, Axis.toQ_row, hp.degree.dH_score x.line x.mem x.d]
    rfl
  · intro z dx dy
    change P.pair (x.L.change c) z.L = _
    rw [pair_change hp x.line di e z dy (part dx) ((O).isBoxL (part dx) x.line z.line),
        hc, Axis.toQ_row]
    rfl

end

variable [ScoreAPI]

omit [AG.stage.GradeAPI] [OpsAPI] in
theorem left {F : M s} {G : M t} {H : M u}
    (a : IsBox₂ F G H) (p : FParts₂ s t u) (l : F.IsLine k) (r : G.IsLine k)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.dH H 0).entry i j = (P.dH F 0).entry i j := by
  have h := hp.degree.dH_box_left a p l.regular r.regular .zero .zero hi hj
  rwa [add_zero, r.rankEuler, one_smul, r.degreeEuler, _root_.map_zero, zero_smul, add_zero] at h

omit [AG.stage.GradeAPI] [OpsAPI] in
theorem diag_left {H : M s}
    (p : FParts₂ {x.i} {y.i} s) (a : IsBox₂ x.L y.L H) :
    (P.dH H 0).diag x.i.qrow = x.score :=
  (congrArg (·.re) (left hp a p x.line y.line x.mem x.mem)).trans
    (hp.degree.dH_score x.line x.mem x.d)

theorem diag_right {H : M s}
    (p : FParts₂ {x.i} {y.i} s) (a : IsBox₂ x.L y.L H) :
    (P.dH H 0).diag y.i.qrow = y.score :=
  diag_left hp p.swap ((O).swap a).some

section

variable {H : BLex (widthChart E s) A} {K : BLex (widthChart E u) A}
  (p : FParts₂ {x.i} {y.i} s) (q : FParts₂ s {z.i} u)
  (a : IsBox₂ x.L y.L H) (b : IsBox₂ H z.L K)
include p q a b

theorem triple_right :
    P.dH K 0 y.i.qrow z.i.qrow = P.pair y.L z.L := by
  -- reassociate: z · (y · x) → (z · y) · x
  obtain ⟨r, t⟩ := p.assoc q
  let c := (O).isBoxL r y.line z.line
  obtain ⟨e⟩ := (O).assoc r.swap p.swap q.swap
    ((O).swap c).some ((O).swap a).some ((O).swap b).some
  exact left hp e t.swap ((O).line_box r y.line z.line) x.line (r.left y.mem) (r.right z.mem)

theorem triple_left :
    P.dH K 0 x.i.qrow z.i.qrow = P.pair x.L z.L :=
  triple_right hp p.swap q ((O).swap a).some b

theorem triple_rad (c : ℝ)
    (h : x.score + c^2 * y.score - 2*c*(P.pair x.L y.L).re = 0) :
    P.pair x.L z.L = c • P.pair y.L z.L := by
  have hx := p.left x.mem
  have hy := p.right y.mem
  have l := (O).line a p x.line y.line
  have lk := (O).line b q l z.line
  have pos := hp.degree.dH_pos lk.linear lk.exact lk.neutral
    (allDiv q (allDiv p x.div y.div) z.div)
  rw [← triple_left hp p q a b, ← triple_right hp p q a b, ← QPair.smul_left']
  apply pos.eq_of_diag_sub
  have dx : (P.dH K 0).diag x.i.qrow = x.score :=
    (congrArg (·.re) (left hp b q l z.line hx hx)).trans (diag_left hp p a)
  have dy : (P.dH K 0).diag y.i.qrow = y.score :=
    (congrArg (·.re) (left hp b q l z.line hy hy)).trans (diag_right hp p a)
  have dxy : P.dH K 0 x.i.qrow y.i.qrow = P.pair x.L y.L :=
    (left hp b q l z.line hx hy).trans (pair_box hp x.line y.line p a).symm
  rw [QPair.diag_sub, QPair.diag_smul', dx, dy, QPair.smul_right', dxy,
    Quaternion.re_smul, smul_eq_mul, ← mul_assoc, h]

end

variable [DegreeSubstAPI]

@[implicit_reducible]
def sh : Shadow where
  Pt := Dot E k
  ax := Dot.i
  score := Dot.score
  pair x y := P.pair x.L y.L
  herm := herm hp
  clone := clone hp
  rad x y z c h hx hy :=
    let p := part h
    let q := FParts₂.of_disjoint (disj p hx hy)
    triple_rad hp p q ((O).isBoxL p x.line y.line)
      ((O).isBoxL q ((O).line_box p x.line y.line) z.line) c

theorem plus (hx : (sh hp).Clean x) (hy : (sh hp).Clean y) (h : x.i ≠ y.i)
    (p : FParts₂ {x.i} {y.i} s) {H : M s} (a : IsBox₂ x.L y.L H)
    (z : Dot E k) {c : WidthAffine {z.i} s}
    (e : c.T = 0) (hc : c.A.rf z.i = x.i.row + y.i.row)
    (eqn : z.L = H.change c) :
    (sh hp).Clean z ∧ (sh hp).row z = (sh hp).row x + (sh hp).row y := by
  have l := (O).line a p x.line y.line
  have dxy : P.dH H 0 x.i.qrow y.i.qrow = P.pair x.L y.L :=
    (pair_box hp x.line y.line p a).symm
  have row : MarkRow.toQ (c.A.rf z.i) = x.i.qrow + y.i.qrow := by
    rw [hc, MarkRow.toQ_add, Axis.toQ_row, Axis.toQ_row]
  refine (sh hp).add_fresh h ?_ ?_ hx hy
  · change z.L.score z.i.sq = x.score + y.score + 2 * (P.pair x.L y.L).re
    rw [eqn, score_change hp l z.d e, row, QPair.diag_add,
        diag_left hp p a, diag_right hp p a, dxy]
  · intro (w : Dot E k) wx wy wz
    change P.pair z.L w.L = P.pair x.L w.L + P.pair y.L w.L
    have q := FParts₂.of_disjoint (disj p wx.symm wy.symm)
    let b := (O).isBoxL q l w.line
    rw [eqn, pair_change hp l z.d e w wz.symm q b, row, QPair.add_left,
      triple_left hp p q a b, triple_right hp p q a b]

/-- For semistability criterion: clean line has a partner
realizing a real zero-norm difference. -/
theorem partner (hx : (sh hp).Clean x) :
    ∃ y : Dot E k, x.i ≠ y.i ∧ y.i.color = x.i.color ∧
      (x.L.box ({x.i} ∪ {y.i}) y.L).score (FMat.outer (x.i.row - y.i.row)) = 0 := by
  obtain ⟨(y : Dot E k), hy, twin⟩ := (sh hp).twin x {x.i}
  have h : x.i ≠ y.i := fun e => hy (Finset.mem_singleton.mpr e.symm)
  have cy : y.i.color = x.i.color := twin.color
  refine ⟨y, h, cy, ?_⟩
  have sy : y.score = x.score := twin.score
  have re : (P.pair x.L y.L).re = x.score := by
    change ((sh hp).pair x y).re = _
    rw [← (sh hp).row_pair h, twin.row_right]
    exact hx
  have p := part h
  let a := (O).isBoxL p x.line y.line
  let H := x.L.box ({x.i} ∪ {y.i}) y.L
  have l : H.IsLine k := (O).line_box p x.line y.line
  have hr := RealRowIn.sub
    (.axis (p.left x.mem) rfl x.d)
    (.axis (p.right y.mem) cy y.d)
  rw [← H.pair_self, ← hp.degree.dH_re_eq_pair l hr hr, MarkRow.toQ_sub,
    Axis.toQ_row, Axis.toQ_row]
  have dxy : P.dH H 0 x.i.qrow y.i.qrow = P.pair x.L y.L := rfl
  rw [← QPair.diag, QPair.diag_sub, diag_left hp p a, diag_right hp p a, dxy, re, sy,
    two_mul, sub_self]

end OAI.NumberTheory.BSD.C12.Surface

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12.Beam

open Deck Screen EP Probes Surface

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
  {E : Geo}

/-- Full families of unary lines. -/
structure Flash (s : D.Screen I) (E : Geo) (f : Facet) (i : Axis) where
  d : i.div = true
  full : s.Full (widthChart E {i}) f
  line (z) : (full.eval z).IsLine s.k

namespace Flash

variable {i : Axis} (X : Flash s E f i)

def dot (z : f.Zs I G) : Dot E s.k :=
  ⟨i, X.d, _, X.line z⟩

theorem regular (z) : (X.full.eval z).Regular s.k := (X.line z).regular

end Flash

section Rotation

variable {u : Scope} [DiagramAPI] [EulerAPI]

/-- Only acyclic locus at rotation one is needed. -/
theorem turn_mass (c : s.Cocoon (widthChart E u) f)
    (h : (c.eval 1).HasGood) (z) :
    (c.eval z).degreeEuler = (z.lim s.u).freq • (c.eval 1).degreeEuler := by
  apply BLex.degreeEuler_eq ((c.eval 1).degreeEuler_on.smul _)
  filter_upwards [h.eventually_good] with W hW
  rw [Poly.smul_apply, (c.eval 1).degreeEuler_eval hW]
  exact c.mass z (.ofTag W) hW.isAcyclic

variable [CocoonAPI] [AG.stage.GradeAPI] [OpsAPI] [DegreeAPI]
  {P : Probes E s.B.N} (hp : P.Good s.k.N) (flag : s.Flagged P)
include hp flag

theorem turn_read (L : s.Full (widthChart E u) f) (h : ∀ z, (L.eval z).Regular s.k)
    (t : Test) (d : Disjoint u t.scope) (z) :
    P.dread (L.eval z) t = (z.lim s.u).freq • P.dread (L.eval 1) t := by
  have o := OpsAPI.ops E s.k
  have p := FParts₂.of_disjoint d
  have r := hp.degree.regular_one t
  obtain ⟨c,b⟩ := L.flag_box (flag f t).some p h r
  have e (w) : P.dread (L.eval w) t = (c.eval w).degreeEuler :=
    (o.cmp p (o.isBox p (h w) r) (b w).some).some.degreeEuler_eq
  rw [e, e]
  exact turn_mass c (o.regular (b 1).some p (h 1) r).hasGood z

theorem turn_dH (L : s.Full (widthChart E u) f) (h : ∀ z, (L.eval z).Regular s.k)
    (z W) :
    P.dH (L.eval z) W = (z.lim s.u).freq • P.dH (L.eval 1) W :=
  (hp.degree.reads (h z) W).uniq (((hp.degree.reads (h 1) W).smul _).congr fun t d =>
    (turn_read hp flag L h t d z).symm)

theorem turn_pair {i j}
    (X : Flash s E f i) (Y : Flash s E f j) (hne : i ≠ j) (z) :
    P.pair (X.full.eval z) (Y.full.eval z) =
      (z.lim s.u).freq • P.pair (X.full.eval 1) (Y.full.eval 1) := by
  have p := part hne
  obtain ⟨L, b⟩ := X.full.full_box Y.full p X.regular Y.regular
  have h (w) := (OpsAPI.ops E s.k).regular (b w).some p (X.regular w) (Y.regular w)
  rw [pair_box hp (X.line z) (Y.line z) p (b z).some,
      pair_box hp (X.line 1) (Y.line 1) p (b 1).some, turn_dH hp flag L h]
  exact QPair.smul_apply ..

end Rotation

open scoped Quaternion

lemma qb_seq (u : Ultrafilter I) (h : G.Standard) (r : Fin 4) :
    ∃ z : ZSeq I G, (z.lim u).mark = qb r ∧ (z.lim u).freq = 1 := by
  refine ⟨ZSeq.const (.mk 0 ⟨_, h.qb_mem r⟩), ?_⟩
  rw [ZSeq.lim_const]
  simp [Z.mark, coe_qbU]

variable [AG.stage.GradeAPI] [OpsAPI] [DegreeAPI] [DegreeSubstAPI] [BLex.ScoreAPI]
  {P : Probes E s.B.N} (hp : P.Good s.k.N)

theorem add [DiagramAPI] [CocoonAPI]
    {i j} {k : Axis} (X : Flash s E f i) (Y : Flash s E f j)
    (ci : i.color = k.color) (cj : j.color = k.color) (dk : k.div = true) (h : i ≠ j)
    (hx : ∀ z, (sh hp).Clean (X.dot z)) (hy : ∀ z, (sh hp).Clean (Y.dot z)) :
    ∃ Z : Flash s E f k, ∀ z, (sh hp).Clean (Z.dot z) ∧
      (sh hp).row (Z.dot z) = (sh hp).row (X.dot z) + (sh hp).row (Y.dot z) := by
  have o := OpsAPI.ops E s.k
  have p := part h
  obtain ⟨L, b⟩ := X.full.full_box Y.full p X.regular Y.regular
  obtain ⟨c, e, hc⟩ := addAffine ci cj X.d Y.d p
  have l (z) : ((L.change c).eval z).IsLine s.k := by
    rw [L.change_eval]
    exact o.line_change (o.line (b z).some p (X.line z) (Y.line z)) e
  exact ⟨⟨dk, L.change c, l⟩,
    fun z => plus hp (hx z) (hy z) h p (b z).some _ e hc (L.change_eval c z)⟩

def Semi : Prop :=
  ∀ x : Dot E s.k, (sh hp).Clean x →
    ∀ W, GoodWidthIn {x.i} W → ∃ t, (x.L.eval W).Semistable t

variable [ChangeAPI] (flag : s.Flagged P) (semi : Semi hp)

include flag semi in
theorem link {i} {j : Axis} (X : Flash s E f i) (q : ℍ) (hq : ‖q‖ = 1)
    (ci : i.color = .M) (cj : j.color = .E) (dj : j.div = true)
    (hx : ∀ z, (sh hp).Clean (X.dot z)) :
    ∃ Y : Flash s E f j, ∀ z, (sh hp).Clean (Y.dot z) ∧
      (sh hp).row (Y.dot z) = q • (sh hp).row (X.dot z) := by
  obtain ⟨L, S, l, score, pair⟩ := ChangeAPI.link hp flag ci X.d X.full X.line
    (fun z => semi _ (hx z)) (.mk q hq) j cj dj
  have eq : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq,
      one_mul, Quaternion.coe_one]
  refine ⟨⟨dj, L, l⟩, fun z => (sh hp).link_fresh eq (score z) S ?_ (hx z)⟩
  intro (w : Dot E s.k) _ _ hw
  exact pair z w.i hw w.d _ w.line

variable [DiagramAPI] [CocoonAPI] [EulerAPI] (h : G.Standard)

@[implicit_reducible]
def ray : Ray (sh hp) G s.u where
  Fam := Flash s E
  run := Flash.dot
  ax _ _ := rfl
  plus X Y ci cj dk hne _ _ := add hp X Y ci cj dk hne
  link := link hp flag semi
  turn X Y hne r := by
    obtain ⟨z, hz, e⟩ := qb_seq s.u h r
    exact ⟨z, hz, (turn_pair hp flag X Y hne z).trans (by rw [e, one_smul]; rfl)⟩

variable {a : ℕ}
open C11

theorem seed {v : Fin (4*a) → Multi a}
    (ha : 0 < a) (hv : LinearIndependent ℝ v) (prim : s.Prim E v) :
    Nonempty ((ray hp flag semi h).Seed a) := by
  have span : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv, Fintype.card_fin, Multi.finrank])
  refine ⟨⟨ha, v, span,
    (fun p => ⟨p.hi, prim.gen p, prim.line p⟩), prim.score, ?_⟩⟩
  intro p q hne z w
  exact (pair_re hp (prim.line p z) (prim.line q w) hne p.hi q.hi
    (p.ci.trans q.ci.symm)).trans (prim.pair p q hne z w)

theorem aligned {v : Fin (4*a) → Multi a}
    (hv : LinearIndependent ℝ v) (prim : s.Prim E v) :
    Nonempty ((ray hp flag semi h).Aligned a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨⟨fun _ _ _ _ k => k.elim0, fun _ _ _ _ k => k.elim0, fun _ _ _ _ k => k.elim0⟩⟩
  obtain ⟨A⟩ := seed hp flag semi h ha hv prim
  exact A.aligned

include h semi flag in
theorem align {v : Fin (4*a) → Multi a}
    (hv : LinearIndependent ℝ v) (prim : s.Prim E v) :
    Nonempty (s.Align a P) := by
  obtain ⟨A⟩ := aligned hp flag semi h hv prim
  let X (i c d f k m) : Flash s E f i := A.gen i c d f k m
  refine ⟨{
    H i c d k m := (X i c d .hor k m).full
    V i c d k := (X i c d .ver k 0).full
    h_line := fun _ _ _ _ _ => Flash.line ..
    v_line := fun _ _ _ _ _ => Flash.line ..
    h_score := ?_
    v_score := ?_
    v_semi := fun i c d k z => semi _ (A.clean i c d .ver k 0 z)
    hh_pair := ?_
    vh_pair := ?_
  }⟩
  · intro i c d k m
    rw [BLex.pair_self_axis]
    simpa only [Facet.Zs.lim_one, Z.freq_one] using! A.score i c d .hor k m 1
  · intro i c d k z
    rw [BLex.pair_self_axis]
    exact A.score i c d .ver k 0 z
  · intro i c d k m j c' d' k' m' hne
    simpa only [Facet.Zs.lim_one, Z.mark_one, mul_one] using!
      A.pair i c d .hor k m 1 j c' d' .hor k' m' 1 hne
  · intro i c d k z j c' d' k' m' hne
    rw [← pair_re hp ((X i c d .ver k 0).line z)
      ((X j c' d' .hor k' m').line 1) hne d d' (c.trans c'.symm)]
    simpa only [Facet.Zs.lim_one, Z.mark_one, mul_one, qb_zero, one_mul,
      apply_ite (fun q : ℍ => q.re), Quaternion.re_zero, Quaternion.inner_def] using!
      congrArg (fun q : ℍ => q.re)
        (A.pair i c d .ver k 0 z j c' d' .hor k' m' 1 hne)

end OAI.NumberTheory.BSD.C12.Beam

namespace OAI.NumberTheory.BSD.C12

open Probes Surface

variable [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.C12.OpsAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.DegreeAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.DegreeSubstAPI] [_root_.OAI.NumberTheory.BSD.BLex.ScoreAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPAPI] [_root_.OAI.NumberTheory.BSD.LexMod.XPStageAPI]

private theorem semi_thm {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
    {E : Geo} {P : Probes E s.B.N} (hp : P.Good s.k.N) :
    Beam.Semi hp := by
  intro x hx W hw
  obtain ⟨y,h,c,e⟩ := partner hp hx
  have p := part h
  refine ⟨_, ((OpsAPI.ops E s.k).isBoxL p x.line y.line).semi_of_partner
    p x.line y.line x.div ?_ hw⟩
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact ⟨_, .axis y.mem c y.d, e⟩

variable [ChangeAPI] [DiagramAPI] [Deck.Screen.CocoonAPI] [EP.EulerAPI]

public theorem alignmentAPI : AlignmentAPI where
  goal h hv prim := fun _ hp flag => Beam.align hp flag (semi_thm hp) h hv prim

end OAI.NumberTheory.BSD.C12
