module

public import OAI.NumberTheory.BSD.C06.Forge.API
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.AG.Marks.API

import OAI.NumberTheory.BSD.C06.Forge.Assembly
import OAI.NumberTheory.BSD.C06.Rename.More
import OAI.NumberTheory.BSD.C06.Lex.Tensor
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.C06.XP.TensorTwo
import OAI.NumberTheory.BSD.C06.XP.Reassociate
import OAI.NumberTheory.BSD.C06.XP.Change
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.PLim.Box
import OAI.NumberTheory.BSD.C06.PLim.Euler
import OAI.NumberTheory.BSD.C06.Poly.EulerChange
import OAI.NumberTheory.BSD.C06.Poly.EulerMore
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Poly.Extend
import OAI.NumberTheory.BSD.AG.Widths.Square

/-!
# Actors: a Play from actual modules

Actor = good module (good at every PD width), linear over the coefficient field,
on a divided scope. We show these form a Play at each rank stage.
We also study affine changes and volume rescaling.

Here we also carry out the assembly into quaternionic probes.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.ShaFiniteness Stage
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Forge

open LexMod EP

structure Actor (E : Geo) (S : RankStage) (s : Scope) where
  F : LexMod (widthChart E s) S.C
  linear : F.IsLinear S.k.toScalars
  good : F.GoodPD
  div : AllDiv s

namespace Actor

variable {E : Geo} {S : RankStage} {s t u v : Scope} {f : Axis → Axis}
variable (x : Actor E S s) (y : Actor E S t)

def Rel (x' : Actor E S s) : Prop := Nonempty (x.F.Iso x'.F)
def len (W : Width) : ℝ := (x.F.eval W).vol

theorem rising [LexLength] {W : Width} (hw : GoodWidthIn s W)
    {c : Color} {z : MarkRow} (hz : GoodRowIn s c z) :
    Boundary.Rising (fun r => x.len (W + (r:ℝ) • FMat.outer z)) := by
  simp only [Rat.cast_smul_eq_qsmul]
  have v (q : ℚ) : GoodWidthIn s (W + q • FMat.outer z) :=
    hw.add (hz.outer.qsmul x.div q)
  constructor
  · intro r s h
    apply x.F.vol_mono (v r) (v s)
    apply add_le_add le_rfl
    rw [← sub_nonneg, ← sub_smul]
    rcases h.eq_or_lt with rfl | hlt
    · simp
    exact (SquareStep.smul_outer hz (sub_pos.mpr hlt)).nonneg
  · intro r q hq
    have h := x.F.vol_convex (v (r-q)) (.smul_outer hz hq)
    rw [add_assoc W, ← add_smul, sub_add_cancel, add_assoc W, ← add_smul, two_mul,
      add_comm ((x.F.eval (W + (r-q) • FMat.outer z)).vol)] at h
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact h

def scale (A : S.C.Obj) : Actor E S s where
  F := x.F.tensLeft A
  linear := x.linear.tensLeft A
  good W v p := ⟨v, fun h => ((x.good W v p).acyclic_add h).tensLeft A⟩
  div := x.div

theorem poly_scale [EulerAPI] (A : S.C.Obj) :
    (x.scale A).F.volEuler = A.vol • x.F.volEuler :=
  volEuler_eq_smul x.good.hasGood
    (.of_forall fun W => TensorVol.vol_tens A (x.F.eval W))

section
variable [AG.stage.GradeAPI]

def rename (h : RenameEq s t f) : Actor E S t where
  F := x.F.rename h
  linear := x.linear.rename h
  good := x.good.rename h
  div := h.allDiv x.div

theorem rename_scale (A : S.C.Obj) (h : RenameEq s t f) :
    (x.scale A).rename h = (x.rename h).scale A := rfl

end

variable [XPStageAPI] [XPAPI]

def box (d : FParts₂ s t u) : IsBox₂ x.F y.F (x.F.box u y.F) :=
  (d.canBox S.k x.linear y.linear (fun _ => Obj.flat _) (fun _ => Obj.flat _)).isBox

theorem box_linear (d : FParts₂ s t u) : (x.F.box u y.F).IsLinear S.k.toScalars :=
  (x.box y d).isLinear_left (d.boxOK E) x.linear

variable [AG.stage.GradeAPI] [AG.stage.PDDAPI] [LexSiteAPI]

def join (d : FParts₂ s t u) : Actor E S u where
  F := x.F.box u y.F
  linear := x.box_linear y d
  good := (x.box y d).goodPD d x.good y.good
  div := d.union ▸ fun _ h => (Finset.mem_union.mp h).elim (fun i => x.div i) (fun i => y.div i)

abbrev xp (d : FParts₂ s t u) : IsBox₂ x.F y.F (x.join y d).F :=
  x.box y d

variable [LexCogenAPI]

theorem poly_join_eq (d : FParts₂ s t u)
    {F : LexMod (widthChart E s) S.C} {G : LexMod (widthChart E t) S.C}
    {H : LexMod (widthChart E u) S.C}
    (a : x.F.Iso F) (b : y.F.Iso G) (z : IsBox₂ F G H) :
    (x.join y d).F.volEuler = H.volEuler :=
  ((x.xp y d).mapIso z (d.boxDense E) a b).volEuler_eq

variable [EulerAPI]

theorem poly_scale_join (d : FParts₂ s t u) (A : S.C.Obj) :
    ((x.scale A).join y d).F.volEuler = A.vol • (x.join y d).F.volEuler :=
  ((x.scale A).poly_join_eq y d (.refl _) (.refl _) ((x.xp y d).tensLeft₁ A)).trans
    ((x.join y d).poly_scale A)

theorem poly_join_scale (d : FParts₂ s t u) (A : S.C.Obj) :
    (x.join (y.scale A) d).F.volEuler = A.vol • (x.join y d).F.volEuler :=
  (x.poly_join_eq (y.scale A) d (.refl _) (.refl _) ((x.xp y d).tensLeft₂ A)).trans
    ((x.join y d).poly_scale A)

variable [AG.EncodeAPI] [AG.stage.SetupAPI]

section
variable [MarkAPI]

def play (E : Geo) (S : RankStage) : Play (Actor E S) where
  rel := Rel
  join d x y := x.join y d
  rename h x := x.rename h
  poly x := x.F.volEuler
  allDiv := Actor.div
  equivalence _ := ⟨fun _ => ⟨.refl _⟩, fun ⟨a⟩ => ⟨a.symm⟩,
    fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩
  join_rel {_ _ _} d {x x' y y'} := fun ⟨a⟩ ⟨b⟩ =>
    ⟨(x.xp y d).mapIso (x'.xp y' d) (d.boxDense E) a b⟩
  rename_rel h := fun ⟨a⟩ => ⟨a.rename h⟩
  comm d x y :=
    ⟨(x.xp y d).compare (y.xp x d.swap).swap (d.boxDense E)⟩
  assoc d e r g x y z :=
    ⟨BoxAssoc.assocIso ⟨d,r,e,g⟩ (x.xp y d) (y.xp z r)
      ((x.join y d).xp z e) (x.xp (y.join z r) g)⟩
  rename_id x := ⟨x.F.renameIdIso⟩
  rename_congr h k e x := by
    change Nonempty ((x.F.rename h).Iso (x.F.rename k))
    rw [x.F.rename_congr h k e]
    exact ⟨.refl _⟩
  rename_comp h k x := ⟨x.F.renameTransIso h k⟩
  rename_join d e h k l x y := by
    let z := (x.xp y d).change (l.isAdd d h k)
    exact ⟨z.compare ((x.rename h).xp (y.rename k) e) (e.boxDense E)⟩
  poly_on x := x.F.volEuler_on
  nonneg x := x.good.volEuler_nonneg x.div
  poly_rel := fun ⟨a⟩ => a.volEuler_eq
  poly_join d x y := by
    refine split_of_tail ?_
    filter_upwards [x.good.hasGood.eventually_good] with U a
    filter_upwards [y.good.hasGood.eventually_good] with V b
    rw [x.F.volEuler_eval a, y.F.volEuler_eval b,
      (x.join y d).F.volEuler_eval ((x.xp y d).good d a b)]
    exact ((x.xp y d).split d U V a.valid b.valid).vol_eq.trans (TensorVol.vol_tens ..)
  poly_rename h x _ _ := x.good.hasGood.volEuler_rename_pull h _

def lengths [LexLength] (E : Geo) (S : RankStage) : Play.Lengths (play E S) where
  len := len
  rel := fun ⟨a⟩ => funext fun W => (a.eval W).vol_eq
  nn x W := (x.F.eval W).vol_nonneg
  pd x _ h p := (x.F.volEuler_eval (x.good _ h p)).symm
  join d x y _ _ h k :=
    ((x.xp y d).split d _ _ h k).vol_eq.trans (TensorVol.vol_tens ..)
  rename h x _ hw := (x.F.renameEval h hw.2).vol_eq
  rising x := x.rising

open Edge

/-- Normalize approximate pairs. -/
theorem normalize {ε r : ℝ} {c : Color} (p : ApproxPair E S ε r c) :
    ∃ x : Actor E S (base c).scope, Scores c ε r 1 x.F.volEuler ((play E S).twinPoly x) := by
  let x : Actor E S (base c).scope := ⟨p.F, p.linear, p.good, (base c).allDiv⟩
  obtain ⟨A, h⟩ := S.realize p.s⁻¹ (inv_pos.mpr p.scores.pos)
  refine ⟨x.scale A, ?_⟩
  change Scores _ _ _ _ _
    (((x.scale A).join ((x.scale A).rename (stdEq c)) (parts c)).F.volEuler)
  rw [poly_scale, rename_scale, poly_scale_join, poly_join_scale,
    x.poly_join_eq _ _ (.refl _) p.iso p.xp, smul_smul, ← pow_two, h]
  exact p.scores.normalize

end

open Scene Filter Topology

/-- Flexible recipes realized in approximation. The output actor sequence
also controls joins with any fixed actor. -/
theorem approx {M : Width} {d} (dt : AllDiv t) (m : RealSubst M)
    (sh : M.On t s) (k : CanUse s d) :
    ∃ y : ℕ → Actor E S t,
      Tendsto (fun n => (y n).F.volEuler) atTop (𝓝 (pre M (d • x.F.volEuler))) ∧
      ∀ {r u v} (z : Actor E S r) (old : FParts₂ s r u) (new : FParts₂ t r v),
        Tendsto (fun n => ((y n).join z new).F.volEuler)
          atTop (𝓝 (pre (M + projW r) (d • (x.join z old).F.volEuler))) := by
  obtain ⟨p⟩ := Recipe.exists_recipe dt x.div m sh k
  choose A h using fun n => S.realize (p.σ n) (p.pos n)
  have good n : x.F.ChangeGood (p.c n) 0 :=
    x.good.changeGood _ .zero (p.good n .zero le_rfl)
  let y (n : ℕ) : Actor E S t :=
    ⟨x.F.change (p.c n), x.linear.pre ((p.c n).isLinear_pre E),
      goodPD_of_zero _ (good n).change_good, dt⟩
  refine ⟨fun n => (y n).scale (A n), ?_, ?_⟩
  · refine (p.limit m x.F.volEuler_on).congr fun n => ?_
    rw [poly_scale, h, ← (good n).volEuler]
  intro r u v z old new
  refine (p.limit_block new old m sh.1 (x.join z old).F.volEuler_on).congr fun n => ?_
  let w := (x.xp z old).change (p.block_add new old n)
  have g : (x.join z old).F.ChangeGood (p.block new old n) (projW r) :=
    (x.join z old).good.changeGood _ ((GoodWidthIn.proj z.div).mono new.right)
      (p.block_pd new old n z.div)
  rw [poly_scale_join, h, ← g.volEuler,
    (y n).poly_join_eq z new (.refl _) z.F.changeIdIso.symm w]

end Actor
end OAI.NumberTheory.BSD.C06.Forge

namespace OAI.NumberTheory.BSD.C06.Forge
open LexMod EP

/-! ## Boundary criterion -/

private theorem diagTwo {i j : Axis} (ne : i ≠ j)
    {W : Width} (h : DiagonalWidthIn {i,j} W) :
    ∃ a b : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ W = (a:ℝ) • i.sq + (b:ℝ) • j.sq := by
  have d : WidthElim.Diagonal W := fun _ _ => h.off
  have rat (i) := nonneg_mem_QI (h.valid.1.rat i i)
    ((FMat.nonneg_iff.mp h.nonneg).diag_nonneg i)
  obtain ⟨a,ha,e⟩ := rat i
  obtain ⟨b,hb,g⟩ := rat j
  refine ⟨a,b,ha,hb,(d.eq_diag h.2).trans ?_⟩
  rw [diag_eq_sum_sq, Finset.sum_pair ne, e, g]
  simp only [Rat.cast_smul_eq_qsmul]

private theorem diagAffine (p : Poly) (s : Scope) (W : Width) :
    DiagAffine s W p := by
  intro V _ i _
  rw [show 2 • i.sq = (2:ℝ) • FMat.outer i.row by rw [two_smul,two_smul],
    add_assoc (W+V), ← add_smul, p.affine i.sqRow, p.affine i.sqRow]
  ring

variable {E : Geo} {S T : RankStage}

private theorem good_diag [LexLength] {t : Test} (x : Actor E S t.scope)
    (h : Single t x.F.volEuler)
    (f : ∀ r s : ℚ, 0 < r+s → x.len (t.diag r s) = (r:ℝ) + s)
    {r s : ℚ} (w : 0 < r+s) : x.F.Good (t.diag r s) := by
  apply x.F.good_of_diagAffine (t.good_diag r s)
  refine (diagAffine x.F.volEuler ..).congr fun W g => ?_
  obtain ⟨a,b,ha,hb,e⟩ := diagTwo t.ne g
  change W = t.diag a b at e
  have v : 0 < (r+a)+(s+b) := by
    rw [add_add_add_comm]
    exact add_pos_of_pos_of_nonneg w (add_nonneg ha hb)
  rw [e, ← t.diag_add, ← Rat.cast_add, ← Rat.cast_add, h.diag]
  exact (f _ _ v).symm

/-! ## Limits -/

open Filter Topology Transport
open Actor

variable {s t u : Scope}
variable {l : Ultrafilter ℕ} (p : RankStage.Lim ℕ l S T)

def Gets (X : ℕ → Actor E S s) (x : Actor E T s) : Prop :=
  Nonempty (p.P.LLink (fun n => (X n).F) x.F)

variable {X X' : ℕ → Actor E S s} {x x' : Actor E T s} {p}

theorem Gets.compare (h : Gets p X x) (k : Gets p X' x')
    (e : ∀ n, (X n).Rel (X' n)) : x.Rel x' :=
  let ⟨g⟩ := h
  let ⟨f⟩ := k
  ⟨g.mapIso f (fun n => (e n).some)⟩

theorem Gets.unique (h : Gets p X x) (k : Gets p X x') : x.Rel x' :=
  h.compare k (fun _ => ⟨.refl _⟩)

variable [AG.stage.GradeAPI]

theorem Gets.rename (h : Gets p X x) {f : Axis → Axis} (g : RenameEq s t f) :
    Gets p (fun n => (X n).rename g) (x.rename g) :=
  let ⟨a⟩ := h
  ⟨a.rename g⟩

theorem Gets.join [LexCogenAPI] [XPStageAPI] [XPAPI] [AG.stage.PDDAPI] [LexSiteAPI]
    {Y : ℕ → Actor E S t} {y : Actor E T t}
    (h : Gets p X x) (k : Gets p Y y) (d : FParts₂ s t u) :
    Gets p (fun n => (X n).join (Y n) d) (x.join y d) :=
  let ⟨a⟩ := h
  let ⟨b⟩ := k
  ⟨a.box₂ b d (fun n => (X n).xp (Y n) d) (x.xp y d)⟩

variable [EulerAPI]

theorem Gets.tendsto [AG.stage.PDDAPI] [LexSiteAPI] (h : Gets p X x) :
    Tendsto (fun n => (X n).F.volEuler) l (𝓝 x.F.volEuler) :=
  let ⟨a⟩ := h
  a.tendsto_volEuler_one p.limit
    (.of_forall fun n => (X n).good _ (.proj (X n).div) .proj)

variable [AG.stage.SetupAPI] (p)

theorem can_get (X : ℕ → Actor E S s)
    (b : ∀ W, DiagonalWidthIn s W →
      ∃ r, ∀ᶠ n in (l : Filter ℕ), (X n).F.volEuler W ≤ r) :
    ∃ x, Gets p X x := by
  have a : p.P.LAdm (fun n => (X n).F) := by
    refine .of_diagonal fun W h g => p.adm ?_
    obtain ⟨r,hr⟩ := b W h
    exact ⟨r, hr.mono fun n => ((X n).F.volEuler_eval ((X n).good W h.valid g)) ▸ id⟩

  obtain ⟨F,⟨h⟩⟩ := p.P.has_llink a
  exact ⟨⟨F, h.isLinear p.linear (fun n => (X n).linear),
    h.goodPD (fun n => (X n).good), (X 0).div⟩, ⟨h⟩⟩

theorem can_get_of_tendsto {Q : Poly}
    (h : Tendsto (fun n => (X n).F.volEuler) l (𝓝 Q)) : ∃ x, Gets p X x := by
  refine can_get p X fun W _ => ?_
  obtain ⟨r,hr⟩ := exists_gt (Q W)
  exact ⟨r, (Poly.tendsto_iff.mp h W).eventually (ge_mem_nhds hr)⟩

variable [AG.stage.PDDAPI] [LexSiteAPI] [AG.EncodeAPI]
    [LexCogenAPI] [XPStageAPI] [XPAPI] [MarkAPI]

include p in
theorem flexible (h : (l : Filter ℕ) ≤ atTop) :
    ∃ m : Play.Map (play E S) (play E T), m.Flexible := by
  have const (s) (x : Actor E S s) : ∃ y, Gets p (fun _ => x) y :=
    can_get_of_tendsto p tendsto_const_nhds
  choose f hf using const
  let m : Play.Map (play E S) (play E T) := {
    obj := f _
    rel g := (hf ..).compare (hf ..) (fun _ => g)
    poly x := tendsto_nhds_unique (hf _ x).tendsto tendsto_const_nhds
    join d x y := (hf _ (x.join y d)).unique ((hf _ x).join (hf _ y) d)
    rename g x := (hf _ (x.rename g)).unique ((hf _ x).rename g)
  }
  refine ⟨m, ?_⟩
  intro s t x M d ds hm sh use
  obtain ⟨Y, g, k⟩ := x.approx ds hm sh use
  obtain ⟨y, w⟩ := can_get_of_tendsto p (g.mono_left h)
  exact ⟨y, tendsto_nhds_unique w.tendsto (g.mono_left h),
    fun z old new => tendsto_nhds_unique (w.join (hf _ z) new).tendsto
      ((k z old new).mono_left h)⟩

open Edge

include p in
theorem seeds (h : (l : Filter ℕ) ≤ atTop) (input : Input E S) :
    (play E T).Seeds := by
  obtain ⟨r,hr,a⟩ := input
  refine ⟨r,hr,fun c => ?_⟩
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have lim : Tendsto ε l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h
  choose X hX using fun n => normalize (a (ε n) (one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)) c).some
  obtain ⟨x,w⟩ := can_get p X (by
    intro W d
    obtain ⟨_,_,_,_,rfl⟩ := diagTwo (base c).ne d
    exact ⟨_, .of_forall fun n => ((hX n).diag ..).le⟩)
  exact ⟨x, Scores.limit (.of_forall hX) lim w.tendsto
    (w.join (w.rename (stdEq c)) (parts c)).tendsto⟩

variable [LexLength]

theorem synth {R : RankStage → Prop} (closed : RankStage.UltraClosed R)
    (h : R S) (input : Input E S) :
    ∃ T, R T ∧ ∃ q : Probes E T.C, q.Good T.k := by
  obtain ⟨S₁,h₁,_,a,⟨g⟩⟩ := closed S h
  have start := seeds g a input

  have step (U) (h : R U) :
      ∃ V, R V ∧ ∃ m : Play.Map (play E U) (play E V), m.Flexible :=
    let ⟨V,v,_,b,⟨f⟩⟩ := closed U h
    ⟨V,v,flexible f b⟩
  obtain ⟨S₂,h₂,_,f₁⟩ := step S₁ h₁
  obtain ⟨S₃,h₃,_,f₂⟩ := step S₂ h₂
  obtain ⟨V,v,_,f₃⟩ := step S₃ h₃
  obtain ⟨c⟩ := Play.assemble start f₁ f₂ f₃ (lengths E V)
  exact ⟨V,v,⟨fun t => (c.obj t).F⟩,{
    linear t := (c.obj t).linear
    good_diag t := good_diag (c.obj t) (c.single t) (fun _ _ => c.through t)
    single := c.single
    cycle₂ := c.cycle₂
    cycle₃ := c.cycle₃
  }⟩

end OAI.NumberTheory.BSD.C06.Forge

namespace OAI.NumberTheory.BSD.C06.Forge

open EP LexMod

public theorem api [AG.stage.GradeAPI] [EulerAPI] [AG.stage.SetupAPI] [AG.stage.PDDAPI]
    [LexSiteAPI] [AG.EncodeAPI] [LexCogenAPI] [XPStageAPI] [XPAPI] [MarkAPI] [LexLength] :
    API where
  synth closed _ h input := synth closed h input

end OAI.NumberTheory.BSD.C06.Forge
