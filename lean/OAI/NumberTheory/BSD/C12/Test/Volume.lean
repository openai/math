module
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.Scalars
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C12.Test.API
import OAI.NumberTheory.BSD.C06.Poly.EulerMore
import OAI.NumberTheory.BSD.C06.Poly.EulerSplit
import OAI.NumberTheory.BSD.C06.XP.Basic
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.Parts
import OAI.NumberTheory.BSD.C06.XP.Reassociate
import OAI.NumberTheory.BSD.C06.XP.RelDefs
import OAI.NumberTheory.BSD.C12.Test.Recipe
import OAI.NumberTheory.BSD.C12.Test.Regular

/-!
# Many probes and volume XP

Proof of `Probes.API`.

* Construct the n-ary box witness for many probes, including arity zero
  with linearity for uniqueness there. Check it
  agrees up to iso with binary boxing on disjoint bunches.
* Thus on volumes we get QT by split multiplicativity.
  Extending another module gives XP, using reassociation of boxes.
  Positivity via a common small positive diagonal on the probes.
* Hence quaternionic readings by the polynomial theory.
  Box formula for entries on one side: compute readings, i.e. adding
  one probe at a time, and reassociate.
* For transport, compare boxes under functors; by uniqueness it
  suffices to do this on the specific witnesses.
-/

-- avoid slow module instance synthesis on Kalg
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes.Volume
open LexMod EP

variable {E : Geo} {C : Stage} [C.Tensor]
local notation "M" => (fun s => LexMod (widthChart E s) C)
variable {k : C.KLin Kalg}
  {s t u v w z : Scope} {F : LexMod (widthChart E s) C} {G : LexMod (widthChart E t) C} {H : LexMod (widthChart E u) C}
  {P : Probes E C} {T U : Finset Test}

/-- Isomorphic, allowing different scope expressions. -/
def Same (F : M s) (G : M t) : Prop :=
  ∃ e : t = s, Nonempty (F.Iso (e ▸ G))

omit [C.Tensor] in
theorem Same.volEuler (h : Same F G) : F.volEuler = G.volEuler := by
  obtain ⟨rfl,⟨i⟩⟩ := h
  exact i.volEuler_eq

omit [C.Tensor] in
theorem Same.refl (F : M s) : Same F F := ⟨rfl,⟨.refl _⟩⟩

theorem Same.box {F' : M v} {G' : M w}
    (l : Same F' F) (r : Same G' G) (x : IsBox₂ F G H) :
    Nonempty (IsBox₂ F' G' H) := by
  obtain ⟨rfl,⟨i⟩⟩ := l
  obtain ⟨rfl,⟨j⟩⟩ := r
  exact ⟨x.congr i.symm j.symm (.refl _)⟩

variable [C.TensorFlat]

section
variable [XPAPI] [XPStageAPI] (hp : P.Good k)
include hp

theorem canMany (h : Bunch T) :
    CanBox k (axes T) (fun t : T => P.one t.1) :=
  h.parts.canBox k (fun _ => hp.linear _) (fun _ _ => Obj.flat _)

public def isBox (hp : P.Good k) (h : Bunch T) :
    IsBox (fun t : T => P.one t.1) (P.many k T) :=
  (canMany hp h).isBox

variable [AG.stage.GradeAPI]

theorem good_many_proj (h : Bunch T) {r : ℚ} (hr : 0 < r) :
    (P.many k T).Good ((r:ℝ) • projW (axes T)) := by
  rw [← h.parts.sum_proj, Finset.smul_sum]
  refine (isBox hp h).good h.parts ?_
  exact fun t => t_diag_proj t _ ▸ hp.good_diag t (add_pos hr hr)

theorem regular_many (h : Bunch T) : (P.many k T).Regular k :=
  ⟨(canMany hp h).isLinear, (good_many_proj hp h one_pos).hasGood⟩

end

section

variable (l : FParts₂ s t v) (r : FParts₂ t u w) (d : FParts₂ s w z)

include l r d in
theorem shape : BoxAssoc s t u v w z := by
  refine ⟨l, r, ?_, d⟩
  rw [← l.swap.union]
  exact (r.swap.assoc d.swap).2.swap

section
variable [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]
  {L : LexMod (widthChart E v) C}
  {R : LexMod (widthChart E w) C} {K : LexMod (widthChart E z) C}

omit [C.TensorFlat] in
public theorem assocFlat
    (l : FParts₂ s t v) (r : FParts₂ t u w) (d : FParts₂ s w z)
    (x : IsBox₂ F G L) (y : IsBox₂ G H R) (a : IsBox₂ F R K)
    (f : ∀ U, (L.obj U).Flat) (g : ∀ U, (H.obj U).Flat) :
    Nonempty (IsBox₂ L H K) :=
  ⟨(shape l r d).assocLeft x y a f g⟩

theorem assoc
    (l : FParts₂ s t v) (r : FParts₂ t u w)
    (d : FParts₂ s w z)
    (x : IsBox₂ F G L) (y : IsBox₂ G H R) (a : IsBox₂ F R K) :
    Nonempty (IsBox₂ L H K) :=
  assocFlat l r d x y a (fun _ => Obj.flat _) (fun _ => Obj.flat _)

end

omit [C.TensorFlat] in
theorem splitVol [C.TensorVol] [XPAPI] [XPStageAPI] [AG.stage.GradeAPI] [EulerAPI]
    (x : IsBox₂ F G H) (p : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k) :
    Split s t H.volEuler F.volEuler G.volEuler :=
  x.volEuler p hF.hasGood hG.hasGood (x.regular p hF hG).hasGood

end

variable [LexCogenAPI] [XPStageAPI]

omit [C.TensorFlat] in
public theorem cmp {H' : M u} (p : FParts₂ s t u) (x : IsBox₂ F G H) (y : IsBox₂ F G H') :
    Nonempty (H.Iso H') :=
  ⟨x.compare y (p.boxDense E)⟩

omit [C.TensorFlat] in
theorem same_unique {ι : Type} [Unique ι] {v : ι → Scope}
    {F : ∀ i, M (v i)} (p : FParts v t)
    (x : IsBox F G) :
    Same (F default) G := by
  obtain rfl := p.eq (.of_subsingleton _ default)
  exact ⟨rfl, ⟨(LexMod.XP.one F (fun i => boxProj E _ (v i)) AG.stage.resize_self).compare x
    (p.boxDense E).denseFor⟩⟩

omit [C.TensorFlat] in
theorem sameCmp {K : M v} (pu : FParts₂ s t u) (pv : FParts₂ s t v)
    (x : IsBox₂ F G H) (y : IsBox₂ F G K) : Same H K := by
  obtain rfl : u = v := pu.union.symm.trans pv.union
  exact ⟨rfl, cmp pu x y⟩

variable [XPAPI] (hp : P.Good k)
include hp

theorem single (t : Test) : Same (P.one t) (P.many k {t}) :=
  same_unique (Bunch.parts (.singleton t)) (isBox hp (.singleton _))

theorem many_singleton (t) :
    Nonempty ((P.one t).Iso (axes_singleton t ▸ P.many k {t})) := by
  obtain ⟨_,h⟩ := single hp t
  exact h

variable [AG.stage.GradeAPI]

theorem union (h : Bunch (T ∪ U)) (d : Disjoint T U) :
    Nonempty (IsBox₂ (P.many k T) (P.many k U) (P.many k (T ∪ U))) := by
  have p := h.parts₂ d
  have ht := regular_many hp h.left
  have hu := regular_many hp h.right
  let x := ht.isBox hu p
  let e := Equiv.Finset.union T U d
  let r := axes (T ∪ U)
  let v : T ⊕ U → Scope := fun i => (e i).val.scope
  let q := fun i => boxProj E r (v i)
  have l (i : T) : q (.inl i) = (boxProj E (axes T) i.val.scope).comp (boxProj E r (axes T)) :=
    (AG.stage.resize_comp_resize (Finset.inter_subset_right.trans (h.left.parts.sub i))).symm
  have r' (i : U) : q (.inr i) = (boxProj E (axes U) i.val.scope).comp (boxProj E r (axes U)) :=
    (AG.stage.resize_comp_resize (Finset.inter_subset_right.trans (h.right.parts.sub i))).symm
  let f : ∀ i, M (v i) := fun i => P.one (e i).val
  let y := x.combine q f (isBox hp h.left) (isBox hp h.right) l r'
  let z : IsBox f (P.many k (T ∪ U)) := (isBox hp h).reindex e
  have ok : FParts v r := h.parts.reindex e
  let i := y.compare z ((ok.boxOK E).denseFor (ht.box hu p).linear (regular_many hp h).linear)
  exact ⟨x.congr (.refl _) (.refl _) i⟩

theorem many_two {x y : Test} (d : Disjoint x.scope y.scope) :
    Nonempty (IsBox₂ (P.one x) (P.one y) (P.many k {x,y})) := by
  rw [← Finset.singleton_union]
  have d' : Disjoint (axes {x}) (axes {y}) := by simpa
  exact (single hp x).box (single hp y)
    (union hp (.union (.singleton _) (.singleton _) d') (disjoint_of_axes d')).some

theorem same_two {x y : Test} (d : Disjoint x.scope y.scope) :
    Same (P.two x y) (P.many k {x,y}) :=
  sameCmp (.of_disjoint d) ⟨d, by simp⟩ (hp.isBox_two d) (many_two hp d).some

theorem same_three {x y z : Test} (d : Disjoint x.scope y.scope)
    (d' : Disjoint (x.scope ∪ y.scope) z.scope) :
    Same (P.three x y z) (P.many k {x,y,z}) := by
  apply sameCmp (.of_disjoint d') ⟨d', by simp [Finset.union_assoc]⟩ (hp.isBox_three d d')
  rw [show ({x,y,z} : Finset Test) = {x,y} ∪ {z} by simp]
  have d'' : Disjoint (axes {x,y}) (axes {z}) := by simpa using d'
  have h : Bunch ({x,y} ∪ {z}) :=
    .union (.insert (.singleton _) (by simpa)) (.singleton _) d''
  exact ((same_two hp d).box (single hp z)
    (union hp h (disjoint_of_axes d'')).some).some

variable [EulerAPI] [C.TensorVol]

theorem qt : QT (P.tau k) := by
  have hs {U V} (h : Bunch (U ∪ V)) (d : Disjoint U V) :
      Split (axes U) (axes V) (P.tau k (U ∪ V)) (P.tau k U) (P.tau k V) :=
    splitVol (union hp h d).some (h.parts₂ d)
      (regular_many hp h.left) (regular_many hp h.right)
  have hi (t) : Single t (P.tau k {t}) := by
    rw [tau, ← (single hp t).volEuler]
    exact hp.single t
  refine
    { «on» := fun T _ => (P.many k T).volEuler_on
      split := @hs
      single := hi
      empty := tau_empty_of_split (P.many k ∅).volEuler_on @hs hi
      cycle₂ := fun t u d => ?_
      cycle₃ := fun t u v d d₁ d₂ => ?_ }
  · rw [tau, ← (same_two hp d).volEuler]
    exact hp.cycle₂ t u d
  · have d' := Finset.disjoint_union_left.mpr ⟨d₁,d₂⟩
    rw [tau, ← (same_three hp d d').volEuler]
    exact hp.cycle₃ t u v d d'

variable [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]

omit [C.TensorVol] [EulerAPI] in
theorem xp_pair (hF : F.Regular k) {x y : Test}
    (e : IsBox₂ F (P.one x) G) (e' : IsBox₂ G (P.one y) H)
    (p : FParts₂ s x.scope t) (p' : FParts₂ t y.scope u) :
    P.xp k F {x,y} = H.volEuler := by
  have r : FParts₂ x.scope y.scope (axes {x,y}) := by
    rw [axes_insert, axes_singleton]
    exact (p.assoc p').1
  have q : FParts₂ s (axes {x,y}) u := by
    rw [axes_insert, axes_singleton]
    exact (p.assoc p').2
  have m := regular_many hp (.insert (.singleton y) (by rw [axes_singleton]; exact r.disj))
  obtain rfl := q.union
  obtain ⟨b⟩ := assoc p r q e (many_two hp r.disj).some (hF.isBox m q)
  exact (cmp p' b e').some.volEuler_eq

theorem recipe (hF : F.Regular k) :
    Recipe (P.tau k) s (P.xp k F) F.volEuler (P.read F) := by
  have hon T : (P.xp k F T).On (s ∪ axes T) :=
    (F.box _ (P.many k T)).volEuler_on
  refine
    { xp := {
        qt := qt hp
        colors := .univ _
        sub := Finset.Subset.refl _
        «on» := fun T _ => hon T
        split := ?_ }
      empty := ?_
      singleton := ?_ }
  · intro T U h d
    have l := (h.mono Finset.subset_union_left).parts₂
    have r := h.bunch.parts₂ d
    have m := regular_many hp h.bunch.left
    obtain ⟨b⟩ := assoc l r h.parts₂
      (hF.isBox m l) (union hp h.bunch d).some
      (hF.isBox (regular_many hp h.bunch) h.parts₂)
    exact splitVol b (h.parts₂_assoc d) (hF.box m l) (regular_many hp h.bunch.right)
  · have m := regular_many hp Bunch.empty
    have p : FParts₂ s (axes ∅) (s ∪ axes ∅) := .of_disjoint (by simp)
    exact poly_eq_of_split_empty (qt hp) F.volEuler_on (hon ∅)
      (splitVol (hF.isBox m p) p hF m)
  · intro t d
    obtain ⟨b⟩ := (Same.refl F).box (single hp t)
      (hF.isBox (regular_many hp (.singleton t)) (.of_disjoint (by rwa [axes_singleton])))
    exact (sameCmp ⟨d,by simp⟩ (.of_disjoint d) b
      (hF.isBox (hp.regular t) (.of_disjoint d))).volEuler

omit [LexCogenAPI] [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI] [C.TensorVol] in
theorem xp_nonneg (lin : F.IsLinear k.toScalars) {W} (h : F.Good W)
    (hT : OK Set.univ s T) : (P.xp k F T).Nonneg W := by
  apply poly_nonneg_of_all_rat (projW (axes T))
  have hF : F.Regular k := ⟨lin, h.hasGood⟩
  intro r hr
  exact volEuler_nonneg _ <|
    (hF.isBox (regular_many hp hT.bunch) hT.parts₂).good hT.parts₂ h (good_many_proj hp hT.bunch hr)

variable [TestAPI]

theorem reads (hF : F.Regular k) (W) :
    ReadsOn s s (P.read F) W (P.H F W) :=
  (recipe hp hF).reads' W

theorem H_box_left (x : IsBox₂ F G H) (p : FParts₂ s t u)
    (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.H H (W+V)).entry i j = G.volEuler V • (P.H F W).entry i j := by
  have hH := x.regular p hF hG
  have r := ((reads hp hF W).mono p.left).smul (G.volEuler V)
  symm
  rw [QPair.entry, ← QPair.smul_apply]
  refine r.spectator hW p.left (hV.mono p.right) (reads hp hH _) ?_ hi hj
  intro a d U hU
  have l := FParts₂.of_disjoint (d.mono_left p.left)
  have ha := hp.regular a
  have r := FParts₂.of_disjoint d
  obtain ⟨b⟩ := assoc l.swap p r.swap (hF.isBox ha l).swap x
    (hH.isBox ha r).swap
  rw [Pi.smul_apply, Poly.smul_apply, mul_comm]
  exact (splitVol b (parts₂_spectator p d) (hF.box ha l) hG hU hV).symm

theorem H_box_right (x : IsBox₂ F G H) (p : FParts₂ s t u)
    (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ t) (hj : j ∈ t) :
    (P.H H (W+V)).entry i j = F.volEuler W • (P.H G V).entry i j := by
  rw [add_comm]
  exact H_box_left hp x.swap p.swap hG hF hV hW hi hj

end OAI.NumberTheory.BSD.Probes.Volume

namespace OAI.NumberTheory.BSD.Probes.Volume

open LexMod EP Filter

variable {E : Geo} {C D : Stage} {s t u : Scope}

variable [XPStageAPI] [LexCogenAPI] [C.Tensor] [D.Tensor]

public theorem linkBox {f g : AddFun C D} [f.LExact] [g.LExact]
    {F : LexMod (widthChart E s) C} {G : LexMod (widthChart E t) C} {H : LexMod (widthChart E u) C}
    {F' : LexMod (widthChart E s) D} {G' : LexMod (widthChart E t) D} {H' : LexMod (widthChart E u) D}
    (pair : AddFun.Pairing f f g) (p : FParts₂ s t u)
    (x : IsBox₂ F G H) (y : IsBox₂ F' G' H')
    (l : LexMod.Link f F F') (r : LexMod.Link g G G') :
    Nonempty (LexMod.Link f H H') :=
  cmp p (x.pushPairAlong pair l r (H.rootLink f)) y

variable [AG.stage.GradeAPI] [C.TensorFlat] [XPAPI] [D.TensorFlat]
  {k : C.KLin Kalg} {l : D.KLin Kalg}
  {P : Probes E C} {Q : Probes E D}
  (hp : P.Good k)
include hp

theorem good_of_link {f : AddFun C D} [f.Exact] [f.Monoidal]
    (e : P.Link f Q) (lin : f.Linear k.toScalars l.toScalars)
    (vol : ∀ X, (f.obj X).vol = X.vol) :
    Q.Good l := by
  have reg (x) := (e x).regular_of (hp.regular x) lin
  have two {x y : Test} (d : Disjoint x.scope y.scope) :
      Nonempty (LexMod.Link f (P.two x y) (Q.two x y)) :=
    linkBox f.pairing (.of_disjoint d) (hp.isBox_two d)
      ((reg x).isBox (reg y) (.of_disjoint d)) (e x) (e y)
  refine
    { linear := fun x => (reg x).linear
      good_diag := fun x _ _ h => (e x).good_of (hp.good_diag x h)
      single := fun x => (e x).volEuler_push_eq vol ▸ hp.single x
      cycle₂ := fun x y d => (two d).some.volEuler_push_eq vol ▸ hp.cycle₂ x y d
      cycle₃ := fun x y z d d' => ?_ }
  obtain ⟨l₂⟩ := two d
  have reg₂ := l₂.regular_of (hp.regular_two d) lin
  obtain ⟨l₃⟩ : Nonempty (LexMod.Link f (P.three x y z) (Q.three x y z)) :=
    linkBox f.pairing (.of_disjoint d') (hp.isBox_three d d')
      (reg₂.isBox (reg z) (.of_disjoint d')) l₂ (e z)
  rw [l₃.volEuler_push_eq vol]
  exact hp.cycle₃ x y z d d'

variable [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI] [C.TensorVol] [D.TensorVol] [EulerAPI] [TestAPI]
  {F F' : LexMod (widthChart E s) C}

theorem H_pairing {f g : AddFun C D} [f.LExact] [g.LExact]
    (hQ : Q.Good l) {G : LexMod (widthChart E s) D}
    (hF : F.Regular k) (hG : G.Regular l)
    (pair : AddFun.Pairing f f g)
    (lP : P.Link g Q) (lF : LexMod.Link f F G)
    {c : ℝ} (vol : ∀ X, (f.obj X).vol = c * X.vol) (W) :
    Q.H G W = c • P.H F W := by
  refine (reads hQ hG W).uniq (((reads hp hF W).smul c).congr ?_)
  intro x d
  have p := FParts₂.of_disjoint d
  obtain ⟨l⟩ := linkBox pair p (hF.isBox (hp.regular x) p) (hG.isBox (hQ.regular x) p) lF (lP x)
  exact (l.volEuler_push_eq_smul (hF.box (hp.regular x) p).hasGood vol).symm

theorem H_iso (e : F.Iso F') (hF : F.Regular k) : P.H F = P.H F' := by
  funext W
  symm
  rw [← one_smul ℝ (P.H F W)]
  exact H_pairing hp hp hF (e.regular hF) (AddFun.id C).pairing (fun _ => .id _) e
    (fun X => (one_mul _).symm) W

theorem H_left (hF : F.Regular k) (X : C.Obj) (W) :
    P.H (F.tensLeft X) W = X.vol • P.H F W :=
  H_pairing hp hp hF (hF.tensLeft X) (.tensLeft X) (fun _ => .id _) (F.rootLink _)
    (TensorVol.vol_tens X) W

theorem H_right (hF : F.Regular k) (X : C.Obj) (W) :
    P.H (F.tensRight X) W = X.vol • P.H F W := by
  rw [← H_iso hp (F.tensBraid X) (hF.tensLeft X), H_left hp hF]

theorem rules [LinkAPI] : P.Rules k where
  good := hp
  vol_diag t _ _ h := ((P.one t).volEuler_eval (hp.good_diag t h)).symm.trans ((hp.single t).diag ..)
  regular_many := regular_many hp
  good_many_proj := good_many_proj hp
  many_union := union hp
  many_singleton := many_singleton hp
  many_two := many_two hp
  qt := qt hp
  xp_ok hF := (recipe hp hF).xp
  xp_empty hF := (recipe hp hF).empty
  xp_singleton hF _ d := (recipe hp hF).singleton d
  xp_pair hF _ _ _ _ e e' := xp_pair hp hF e e'
  xp_nonneg lin _ hF _ hT := xp_nonneg hp lin hF hT
  reads := reads hp
  H_re hF _ _ _ _ _ hx hy := (recipe hp hF).re hx hy _
  H_pos lin _ hF := (recipe hp ⟨lin,hF.hasGood⟩).pos hF.valid.2 (fun _ h => xp_nonneg hp lin hF h)
  H_box_left := H_box_left hp
  H_box_right := H_box_right hp
  good_of_link := good_of_link hp
  H_pairing hQ _ _ _ hF hG := H_pairing hp hQ hF hG
  H_iso := H_iso hp
  H_tensLeft hF X W _ := H_left hp hF X W
  H_tensRight hF X W _ := H_right hp hF X W

end OAI.NumberTheory.BSD.Probes.Volume

namespace OAI.NumberTheory.BSD.Probes.Volume
open LexMod EP

public theorem api [LexCogenAPI] [AG.stage.GradeAPI] [XPAPI] [XPStageAPI]
    [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]
    [EulerAPI] [TestAPI] [LinkAPI] :
    API where
  rules hp := rules hp

end OAI.NumberTheory.BSD.Probes.Volume
