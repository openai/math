module

public import OAI.NumberTheory.BSD.C12.Test.Ops
public import OAI.NumberTheory.BSD.C06.LexCut.Short
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Poly.Scaling
import OAI.NumberTheory.BSD.C06.Poly.EulerChange
import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict

/-!
# Polynomial computation for changing the curve

The singleton expansion of an exact line (degree, all axes divided;
or volume) specializes on a test ray of total trace zero plus the
link direction to a simple function of the original polynomial. We
just use nonnegativity to cancel the symmetrization in the linking
formula. Likewise, if a line on the joint scope has the right
singleton expansions (link-direction derivatives of the original
two-test expansions), its Gram form at zero is determined.

Consequently a difference sequence and a box product suffice to
transfer the Gram form even in the presence of spectator axes.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C12.Change

open EP
variable {s : Scope} {t : Test} {x : MarkRow} {W : Width}

private theorem singleton_ok (d : Disjoint s t.scope) : OK Set.univ s {t} :=
  ok_singleton.mpr ⟨d, fun _ _ _ => Set.mem_univ _⟩

variable [LinkAPI]

/-- On old + trace-zero diagonal, the test expansion vanishes
and linking just reads the old polynomial. -/
private theorem eval_ray {τ p : Family} (h : XP τ s p) (ht : OK Set.univ s {t})
    (hn : (p {t}).Nonneg 0)
    (hx : RealRowIn s t.a.color x) (hw : W.In s) (c r : ℝ) :
    p {t} (W + t.diag (-c) c + r • FMat.outer (x - t.a.row)) = r * p ∅ W := by
  have symm : sym s t p ∅ = p {t} := h.sym_eq ht .empty .zero hn
  rw [← symm, Poly.add_smul_outer _ (Test.real_link hx).1.sqRow, h.sym_eval ht hw]
  change _ + r * link s t x p ∅ _ = _
  rw [h.link_eval ht hx hw, neg_add_cancel, mul_zero, zero_mul, zero_add, add_zero]

variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor] {P : Probes E A.N}
variable {k : A.KLin Kalg} (hp : P.DegreeRules k)
variable {F : BLex (widthChart E s) A}

include hp

theorem degree_ray (hs : AllDiv s) (hF : F.IsLine k)
    (d : Disjoint s t.scope) (hx : RealRowIn s t.a.color x) (hw : W.In s) (c r : ℝ) :
    (F.box (s ∪ t.scope) (P.oneB t)).degreeEuler
        (W + t.diag (-c) c + r • FMat.outer (x - t.a.row)) =
      r * F.degreeEuler W := by
  have h := eval_ray (hp.dxp_ok hF.regular) (singleton_ok d)
    (hp.dxp_nonneg hF.linear hF.exact hF.neutral hs (singleton_ok d)) hx hw c r
  rw [hp.dxp_singleton hF.regular d, hp.dxp_empty hF.regular] at h
  exact h

theorem rank_ray [Probes.API] (hF : F.IsLine k)
    (d : Disjoint s t.scope) (hx : RealRowIn s t.a.color x) (hw : W.In s) (c r : ℝ) :
    (F.box (s ∪ t.scope) (P.oneB t)).rankEuler
        (W + t.diag (-c) c + r • FMat.outer (x - t.a.row)) =
      r * F.rankEuler W := by
  have hg := hp.good_gen.api
  have hf : F.gen.Regular k.G := ⟨hF.linear.gen, hF.regular.hasGood.gen⟩
  have h := eval_ray (hg.xp_ok hf) (singleton_ok d)
    (hg.xp_nonneg hf.linear (hF.exact.gen.good .zero) (singleton_ok d)) hx hw c r
  rw [hg.xp_singleton hf d, hg.xp_empty hf, hp.rank_read hF.regular d] at h
  exact h

/-- If the polynomials on extension by a fresh probe agree with
the linking derivative, the Gram form is linked. -/
theorem dH_link [TestAPI]
    (hs : AllDiv s) (hF : F.IsLine k)
    {J : BLex (widthChart E (s ∪ t.scope)) A} (hJ : J.Regular k)
    (d : Disjoint s t.scope) (hx : RealRowIn s t.a.color x)
    (eq : ∀ v : Test, Disjoint (s ∪ t.scope) v.scope →
      P.dread J v = u (x - t.a.row) • P.dxp k F {t,v}) :
    P.dH J 0 = (P.dH F 0).comp (t.linkMap x.toQ) := by
  have ht := singleton_ok d
  have h := hp.dxp_ok hF.regular
  have expand (v : Test) (hv : OK Set.univ (s ∪ t.scope) {v}) :
      P.dxp k J {v} = link s t x (P.dxp k F) {v} := by
    obtain ⟨g,e⟩ := ok_block_union.mp hv
    have hn := hp.dxp_nonneg hF.linear hF.exact hF.neutral hs (g.insert ht e)
    rw [hp.dxp_singleton hJ hv.disj_test, eq v hv.disj_test]
    exact congrArg _ (h.sym_eq ht hv .zero hn).symm
  rw [hp.dH_eq hJ, hp.dH_eq hF.regular, (hp.dxp_ok hJ).H_congr (h.link_xp ht hx) expand,
    h.H_link_old ht hx .zero]

end OAI.NumberTheory.BSD.C12.Change


namespace OAI.NumberTheory.BSD.C12.Change

open AG EP

/-! ## Slicing -/

variable {E : Geo} {A : AC}
local notation "L" => (fun s => BLex (widthChart E s) A)

variable [stage.GradeAPI] [EulerAPI]

/-- Difference along W by an exact sequence. -/
@[expose]
def Slice {s : Scope} {W : Width} (hw : GoodWidthIn s W) (T J : L s) : Prop :=
  ∃ (f : T.Hom (T.shift hw)) (g : (T.shift hw).Hom J), LexMod.Short f.over g.over

theorem Slice.degree {s : Scope} {x : MarkRow} {hw : GoodWidthIn s (FMat.outer x)}
    {T J : L s}
    (sl : Slice hw T J) (hT : T.HasGood) (hJ : J.HasGood) (hx : SqRow x) :
    J.degreeEuler = u x • T.degreeEuler := by
  obtain ⟨f,g,h⟩ := sl
  apply add_left_cancel (a := T.degreeEuler)
  have e : (T.shift hw).degreeEuler = shift (FMat.outer x) • T.degreeEuler :=
    hT.over.euler_shift .degree hw
  rw [← BLex.degreeEuler_short (f := f) (g := g) hT hJ
      (hT.eventually_good.mono fun W hW => h.app (.ofTag W) hW.isAcyclic),
    e, shift_outer hx, add_smul, one_smul]

variable [A.Tensor] [A.Ntensor]

/-- Probe, box and slice calculus needed here. -/
structure Rules (P : Probes E A.N) (k : A.KLin Kalg) : Prop where
  hp : P.DegreeRules k
  o : Ops E k
  slice_box {s s' d : Scope} {W : Width} {hw : GoodWidthIn s W}
      {T J : L s} {G : L s'}
      (sl : Slice hw T J) (hT : T.Regular k) (hJ : J.Regular k)
      (p : FParts₂ s s' d) (hG : G.Regular k) :
    Slice (hw.mono p.left) (T.box d G) (J.box d G)
  shrink {s r : Scope} {F : L s} (hF : F.IsLine k)
      (a : r ⊆ s) {i j} (hi : i ∈ r) (hj : j ∈ r) :
    (P.dH (F.shrink a) 0).entry i j = (P.dH F 0).entry i j

namespace Rules

variable [LinkAPI] [TestAPI] {P : Probes E A.N} {k : A.KLin Kalg}
variable (R : Rules P k) {s d : Scope} {t : Test}
variable {F : BLex (widthChart E s) A} {T J : BLex (widthChart E d) A}
variable {x : MarkRow} {hw : GoodWidthIn d (FMat.outer (x - t.a.row))}

include R

theorem linked (hs : AllDiv s) (hF : F.IsLine k)
    (p : FParts₂ s t.scope d) (hx : RealRowIn s t.a.color x)
    (box : BLex.IsBox₂ F (P.oneB t) T)
    (sl : Slice hw T J) (hJ : J.Regular k) :
    P.dH J 0 = (P.dH F 0).comp (t.linkMap x.toQ) := by
  rcases p.union with rfl
  apply dH_link R.hp hs hF hJ p.disj hx
  intro v e
  have q := FParts₂.of_disjoint e
  have hT := R.o.regular box p hF.regular (R.hp.regular_one t)
  have hv := R.hp.regular_one v
  let box' := R.o.isBox q hT hv
  rw [R.o.dxp_pair R.hp hF.regular box box' p q]
  exact (R.slice_box sl hT hJ q hv).degree (R.o.regular_box q hT hv).hasGood
    (R.o.regular_box q hJ hv).hasGood (Test.real_link hx).1.sqRow

/-- The same identification holds in presence of an additional factor
(or many axes); regroup to put the test last. -/
theorem linked_box (hs : AllDiv s) (hF : F.IsLine k)
    (p : FParts₂ s t.scope d) (hx : RealRowIn s t.a.color x)
    (box : BLex.IsBox₂ F (P.oneB t) T)
    (sl : Slice hw T J) (hJ : J.Regular k)
    {r w} {G : L r} (q : FParts₂ d r w) (hr : AllDiv r) (hG : G.IsLine k) :
    P.dH (J.box w G) 0 =
      (P.dH (F.box (s ∪ r) G) 0).comp (t.linkMap x.toQ) := by
  -- Need IsBox₂ (F⊠G) Test (T⊠G). Swap witnesses (F,G) and (T,G),
  -- then reassociate the list G,F,Test (to put the test last).
  have u := FParts₂.of_disjoint (q.disj.mono_left p.left)
  have v : FParts₂ (s ∪ r) t.scope w :=
    ⟨Finset.disjoint_union_left.mpr ⟨p.disj, q.disj.symm.mono_right p.right⟩, by
      rw [Finset.union_right_comm, p.union, q.union]⟩
  have hT := R.o.regular box p hF.regular (R.hp.regular_one t)
  let x₁ := R.o.isBox u hF.regular hG.regular
  let x₂ := R.o.isBox q hT hG.regular
  obtain ⟨y₁⟩ := R.o.swap x₁
  obtain ⟨y₂⟩ := R.o.swap x₂
  obtain ⟨z⟩ := R.o.assoc u.swap p q.swap y₁ box y₂
  have hu : AllDiv (s ∪ r) :=
    fun _ h => (Finset.mem_union.mp h).elim (fun h => hs h) (fun h => hr h)
  exact R.linked hu (R.o.line_box u hF hG) v (hx.mono u.left) z
    (R.slice_box sl hT hJ q hG.regular) (R.o.regular_box q hJ hG.regular)

open scoped Quaternion

/-- Readout for the restriction to the second test axis. -/
theorem result {i : Axis} {F : L {i}} {hw : GoodWidthIn d (FMat.outer (i.row - t.a.row))}
    (c : i.color = t.a.color) (di : i.div = true)
    (hF : F.IsLine k) (p : FParts₂ {i} t.scope d)
    (box : BLex.IsBox₂ F (P.oneB t) T)
    (sl : Slice hw T J) (hJ : J.IsLine k)
    (a : ({t.b} : Scope) ⊆ d) :
    (J.shrink a).IsLine k ∧
    (J.shrink a).score t.b.sq = F.score i.sq ∧
    ∀ (y : Axis), y ∉ d → y.div = true → ∀ G : L {y}, G.IsLine k →
      P.pair (J.shrink a) G = (t.q : ℍ) * P.pair F G := by
  have bi := Finset.mem_singleton_self t.b
  have ii := Finset.mem_singleton_self i
  have hs : AllDiv {i} := fun _ h => Finset.mem_singleton.mp h ▸ di
  have hx := RealRowIn.axis ii c di
  have line := R.o.line_shrink hJ a
  refine ⟨line, ?_, ?_⟩
  · rw [← R.hp.dH_score line bi t.div_b, ← R.hp.dH_score hF ii di]
    change ((P.dH _ 0).entry t.b t.b).re = _
    rw [R.shrink hJ a bi bi, R.linked hs hF p hx box sl hJ.regular, QPair.entry, QPair.comp_apply,
      t.linkMap_b, i.toQ_row]
    change (P.dH F 0).diag ((t.q : ℍ) • i.qrow) = _
    rw [QPair.diag_smul, UQuat.norm_coe, one_pow, one_mul]
  · intro y fresh dy G hG
    have hr : AllDiv {y} := fun _ h => Finset.mem_singleton.mp h ▸ dy
    have q := FParts₂.of_disjoint (Finset.disjoint_singleton_right.mpr fresh)
    have q' := FParts₂.of_disjoint (q.disj.mono_left a)
    have sub : {t.b} ∪ {y} ⊆ d ∪ {y} := Finset.union_subset_union a (by exact fun _ h => h)
    let big := R.o.isBox q hJ.regular hG.regular
    obtain ⟨small⟩ := R.o.shrink_left big q q' a sub
    let std := R.o.isBox q' line.regular hG.regular
    obtain ⟨e⟩ := R.o.cmp q' std small
    rw [Probes.pair, Probes.pair,
      R.hp.dH_iso e (R.o.regular_box q' line.regular hG.regular),
      R.shrink (R.o.line_box q hJ hG) sub (q'.left bi) (q'.right (Finset.mem_singleton_self _)),
      R.linked_box hs hF p hx box sl hJ.regular q hr hG, QPair.entry, QPair.comp_apply,
      t.linkMap_b, i.toQ_row, t.linkMap_of_notMem _ (fun hy => fresh (p.right hy)),
      QPair.smul_left]
    rfl

end Rules
end OAI.NumberTheory.BSD.C12.Change
