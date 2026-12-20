module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Grids and sheets

An address is a rational vector indexed by axes. A grid has
a base address and a scope of divided axes; it consists of addresses
varying upwards on that scope. These will parameterize diagonal
**increments** of widths.

A sheet is a raw unary-action family indexed by all addresses.
Validity (unary action laws with pencil exactness; commutation)
is asked on grids. All conditions are local and even expressed via
grid-independent predicates (`Line`, `Square`) on addresses.
Also: morphisms on a grid; validity descends to retracts.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

abbrev Addr := Axis → ℚ

structure Grid (_E : Geo) where
  o : Addr
  J : Scope
  div : AllDiv J

namespace Grid

variable {E : Geo} (g : Grid E)

structure Live (a : Addr) : Prop where
  le : g.o ≤ a
  off {i : Axis} : i ∉ g.J → a i = g.o i

structure Step (i : Axis) (a b : Addr) : Prop where
  mem : i ∈ g.J
  src : g.Live a
  tgt : g.Live b
  axis : AxisStep i a b

structure Move (i : Axis) (a b : Addr) (s : MarkVal) : Prop extends g.Step i a b where
  mark : s ∈ marks E (i.w (b i - a i))

def up (d : g.J → ℚ) : Addr :=
  fun i => g.o i + if h : i ∈ g.J then d ⟨i,h⟩ else 0

def delta (a : Addr) (i : g.J) : ℚ := a i - g.o i

def w (a : Addr) : Width := diagW (g.delta a)

theorem live_o : g.Live g.o :=
  ⟨le_rfl, fun _ => rfl⟩

theorem good (a : Addr) : GoodWidthIn g.J (g.w a) :=
  .diagW g.div

@[simp] theorem w_o : g.w g.o = 0 := by
  rw [w, show g.delta g.o = 0 from funext fun _ => sub_self _, diagW_zero]

theorem up_apply (d : g.J → ℚ) (i : g.J) :
    g.up d i = g.o i + d i := by simp [up]

theorem up_diff (d e : g.J → ℚ) (i : g.J) :
    g.up d i - g.up e i = d i - e i := by rw [up_apply, up_apply, add_sub_add_left_eq_sub]

@[simp] theorem delta_up (d : g.J → ℚ) :
    g.delta (g.up d) = d := by funext i; simp [delta, up_apply]

@[simp] theorem w_up (d : g.J → ℚ) :
    g.w (g.up d) = diagW d := by rw [w, delta_up]

theorem delta_diff (a b : Addr) (i : g.J) :
    g.delta a i - g.delta b i = a i - b i :=
  sub_sub_sub_cancel_right ..

theorem live_up {d : g.J → ℚ} (hd : 0 ≤ d) : g.Live (g.up d) := by
  refine ⟨fun i => ?_, fun hi => by simp [up, hi]⟩
  apply le_add_of_nonneg_right
  split
  · exact hd _
  · exact le_rfl

theorem step_up {d e : g.J → ℚ} {i : g.J} (hd : 0 ≤ d) (he : 0 ≤ e) (h : AxisStep i d e) :
    g.Step i (g.up d) (g.up e) := by
  refine ⟨i.2, g.live_up hd, g.live_up he, fun j hj => ?_⟩
  unfold up
  split
  · rw [h _ (fun h => hj (congrArg Subtype.val h))]
  · rfl

theorem move_up {d e : g.J → ℚ} {i : g.J} (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : AxisStep i d e) {s : MarkVal} (hs : s ∈ marks E (i.val.w (e i - d i))) :
    g.Move i (g.up d) (g.up e) s :=
  ⟨g.step_up hd he h, by rwa [up_diff]⟩

variable {g} {g' g'' : Grid E} {a b c : Addr} {i : Axis} {s : MarkVal}

theorem Live.delta (h : g.Live a) : 0 ≤ g.delta a :=
  fun _ => sub_nonneg.mpr (h.le _)

theorem Live.up_delta (h : g.Live a) : g.up (g.delta a) = a := by
  funext j
  by_cases hj : j ∈ g.J
  · simp [up, Grid.delta, hj]
  · simp [up, hj, h.off hj]

theorem Live.diag (h : g.Live a) : DiagonalWidth (g.w a) :=
  .diagW g.div h.delta

theorem Live.step (h : g.Live a) (hi : i ∈ g.J) : g.Step i a a :=
  ⟨hi, h, h, .refl⟩

theorem Step.symm (h : g.Step i a b) : g.Step i b a :=
  ⟨h.mem, h.tgt, h.src, h.axis.symm⟩

theorem Step.trans (h : g.Step i a b) (k : g.Step i b c) : g.Step i a c :=
  ⟨h.mem, h.src, k.tgt, h.axis.trans k.axis⟩

theorem Step.delta (h : g.Step i a b) :
    AxisStep (⟨i,h.mem⟩ : g.J) (g.delta a) (g.delta b) := by
  intro j hj
  unfold Grid.delta
  rw [h.axis j (fun h => hj (Subtype.ext h))]

theorem Step.diff (h : g.Step i a b) :
    g.w b - g.w a = i.w (b i - a i) := by
  rw [w, w, h.delta.diagW_sub, delta_diff]

theorem Move.mark_w (h : g.Move i a b s) :
    s ∈ marks E (g.w b - g.w a) := by rw [h.diff]; exact h.mark

/-- Subgrid (possibly based higher up). -/
structure Sub (g g' : Grid E) : Prop where
  subset : g.J ⊆ g'.J
  base : g'.Live g.o

theorem Live.mono (h : g.Live a) (sub : Sub g g') : g'.Live a :=
  ⟨sub.base.le.trans h.le, fun hi =>
    (h.off (fun hi' => hi (sub.subset hi'))).trans (sub.base.off hi)⟩

theorem Sub.refl : Sub g g := ⟨le_rfl, g.live_o⟩

theorem Sub.trans (h : Sub g g') (k : Sub g' g'') : Sub g g'' :=
  ⟨h.subset.trans k.subset, h.base.mono k⟩

theorem Step.mono (h : g.Step i a b) (sub : Sub g g') : g'.Step i a b :=
  ⟨sub.subset h.mem, h.src.mono sub, h.tgt.mono sub, h.axis⟩

theorem Move.mono (h : g.Move i a b s) (sub : Sub g g') : g'.Move i a b s :=
  ⟨h.toStep.mono sub, h.mark⟩

structure Face (g g' : Grid E) : Prop where
  subset : g.J ⊆ g'.J
  eq : g.o = g'.o

theorem Face.sub (h : Face g g') : Sub g g' :=
  ⟨h.subset, h.eq.symm ▸ g'.live_o⟩

theorem Face.w (h : Face g g') (ha : g.Live a) : g'.w a = g.w a := by
  ext1 i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ g.J
    · rw [Grid.w, Grid.w, diagW_self' _ hi, diagW_self' _ (h.subset hi)]
      simp [delta, h.eq]
    · rw [(g.good a).2.1 hi]
      by_cases hi' : i ∈ g'.J
      · rw [Grid.w, diagW_self' _ hi']
        simp [delta, ha.off hi, h.eq]
      · exact (g'.good a).2.1 hi'
  · rw [Grid.w, Grid.w, diagW_off _ hij, diagW_off _ hij]

variable [MarkAPI]

theorem Live.move (h : g.Live a) (hi : i ∈ g.J) : g.Move i a a 1 :=
  ⟨h.step hi, by rw [sub_self, Axis.w_zero]; exact one_mem_sections ..⟩

theorem Step.moveZ (h : g.Step i a b) (h' : b i = a i + 2) :
    g.Move i a b (markZ E i ^ 2) := by
  refine ⟨h, ?_⟩
  rw [h', add_sub_cancel_left, Axis.w_two, sq, two_smul]
  exact mul_mem_sections (markZ_mem ..) (markZ_mem ..)

theorem Step.moveX (h : g.Step i a b) (h' : b i = a i + 2) :
    g.Move i a b (markX E i) :=
  ⟨h, by rw [h', add_sub_cancel_left, Axis.w_two]; exact markX_mem ..⟩

theorem Move.mul {t : MarkVal} (ht : g.Move i b c t) (hs : g.Move i a b s) :
    g.Move i a c (t * s) := by
  refine ⟨hs.toStep.trans ht.toStep, ?_⟩
  rw [← sub_add_sub_cancel (c i) (b i) (a i), Axis.w_add]
  exact mul_mem_sections ht.mark hs.mark

end Grid

open ShaFiniteness Stage Obj Function

structure Sheet (C : Stage) where
  obj (a : Addr) : C.Obj
  op (i : Axis) (a b : Addr) (s : MarkVal) : obj a ⟶ₒ obj b

namespace Sheet

variable {C : Stage}

section
variable {E : Geo}

structure MapOn (g : Grid E) (X Y : Sheet C) where
  hom {a : Addr} : g.Live a → (X.obj a ⟶ₒ Y.obj a)
  sq {i : Axis} {a b : Addr} {s : MarkVal} (h : g.Move i a b s) :
    Sq (hom h.src) (hom h.tgt) (X.op i a b s) (Y.op i a b s)

structure IsoOn (g : Grid E) (X Y : Sheet C) where
  iso {a : Addr} : g.Live a → (X.obj a ≅ₒ Y.obj a)
  sq {i : Axis} {a b : Addr} {s : MarkVal} (h : g.Move i a b s) :
    Sq (iso h.src).hom (iso h.tgt).hom (X.op i a b s) (Y.op i a b s)

variable {g g' : Grid E} {X Y Z : Sheet C}

def MapOn.id (X : Sheet C) : MapOn g X X where
  hom _ := (X.obj _).id
  sq _ := .vid _

def MapOn.comp (f : MapOn g Y Z) (k : MapOn g X Y) : MapOn g X Z where
  hom ha := f.hom ha ∘ₒ k.hom ha
  sq m := (k.sq m).vert (f.sq m)

def MapOn.restrict (f : MapOn g X Y) (sub : g'.Sub g) : MapOn g' X Y where
  hom ha := f.hom (ha.mono sub)
  sq m := f.sq (m.mono sub)

def MapOn.Mono (f : MapOn g X Y) : Prop :=
  ∀ ⦃a : Addr⦄ (ha : g.Live a), Injective (f.hom ha)

def IsoOn.map (f : IsoOn g X Y) : MapOn g X Y where
  hom ha := (f.iso ha).hom
  sq m := f.sq m

theorem IsoOn.mono (f : IsoOn g X Y) : f.map.Mono :=
  fun _ ha => (f.iso ha).injective

def IsoOn.refl (X : Sheet C) : IsoOn g X X where
  iso _ := .refl _
  sq _ := .vid _

def IsoOn.symm (f : IsoOn g X Y) : IsoOn g Y X where
  iso ha := (f.iso ha).symm
  sq m := (f.sq m).vinv

def IsoOn.trans (f : IsoOn g X Y) (k : IsoOn g Y Z) : IsoOn g X Z where
  iso ha := (f.iso ha).trans (k.iso ha)
  sq m := (f.sq m).vert (k.sq m)

def IsoOn.restrict (f : IsoOn g X Y) (sub : g'.Sub g) : IsoOn g' X Y where
  iso ha := f.iso (ha.mono sub)
  sq m := f.sq (m.mono sub)

end

def column (X : Sheet C) (E : Geo) (i : Axis) (a b : Addr) :
    X.obj a ⟶ₒ X.obj b ×ₒ X.obj b :=
  (X.op i a b (markZ E i ^ 2)).prod (X.op i a b (markX E i))

def row (X : Sheet C) (E : Geo) (i : Axis) (a b : Addr) :
    X.obj a ×ₒ X.obj a ⟶ₒ X.obj b :=
  (- X.op i a b (markX E i)).desc (X.op i a b (markZ E i ^ 2))

structure Line (X : Sheet C) (E : Geo) (k : C.Scalars Kalg)
    (i : Axis) (a b c : Addr) : Prop where
  one : X.op i a a 1 = (X.obj a).id
  add {s t : MarkVal}
    (hs : s ∈ marks E (i.w (b i - a i))) (ht : t ∈ marks E (i.w (b i - a i))) :
    X.op i a b (s+t) = X.op i a b s + X.op i a b t
  smul (r : Kalg) {s : MarkVal} (hs : s ∈ marks E (i.w (b i - a i))) :
    X.op i a b (r • s) = k.act r (X.op i a b s)
  mul {s t : MarkVal}
    (ht : t ∈ marks E (i.w (c i - b i))) (hs : s ∈ marks E (i.w (b i - a i))) :
    X.op i a c (t*s) = X.op i b c t ∘ₒ X.op i a b s
  basic (hb : b i = a i + 2) (hc : c i = b i + 2) :
    (X.column E i a b).Short (X.row E i b c)

structure Square (X : Sheet C) (E : Geo) (i j : Axis) (a b c d : Addr) : Prop where
  comm {s t : MarkVal}
    (hs : s ∈ marks E (i.w (b i - a i))) (ht : t ∈ marks E (j.w (c j - a j))) :
    X.op i c d s ∘ₒ X.op j a c t = X.op j b d t ∘ₒ X.op i a b s

variable {E : Geo}

structure Commutes (X : Sheet C) (g : Grid E) : Prop where
  sq {i j : Axis} {a b c d : Addr} (hne : i ≠ j)
    (hab : g.Step i a b) (hac : g.Step j a c)
    (hbd : g.Step j b d) (hcd : g.Step i c d) :
    X.Square E i j a b c d

structure Valid (X : Sheet C) (g : Grid E) (k : C.Scalars Kalg) : Prop
    extends Commutes X g where
  line {i : Axis} {a b c : Addr} (hab : g.Step i a b) (hbc : g.Step i b c) :
    X.Line E k i a b c

variable {g g' : Grid E} {X Y : Sheet C} {k : C.Scalars Kalg}

theorem Valid.mono (h : X.Valid g k) (sub : g'.Sub g) : X.Valid g' k where
  line hab hbc := h.line (hab.mono sub) (hbc.mono sub)
  sq hne hab hac hbd hcd :=
    h.sq hne (hab.mono sub) (hac.mono sub) (hbd.mono sub) (hcd.mono sub)

theorem Commutes.reflect (h : Y.Commutes g) (f : MapOn g X Y) (mono : f.Mono) :
    X.Commutes g := by
  constructor
  intro i j a b c d hne hab hac hbd hcd
  constructor
  intro s t hs ht
  have hs' : s ∈ marks E (i.w (d i - c i)) := by
    rwa [← hbd.axis i hne, ← hac.axis i hne]
  have ht' : t ∈ marks E (j.w (d j - b j)) := by
    rwa [← hcd.axis j hne.symm, ← hab.axis j hne.symm]
  apply (Hom.cancel_left (mono hcd.tgt)).mp
  rw [((f.sq ⟨hac, ht⟩).horiz (f.sq ⟨hcd, hs'⟩)).w,
    ((f.sq ⟨hab, hs⟩).horiz (f.sq ⟨hbd, ht'⟩)).w,
    (h.sq hne hab hac hbd hcd).comm hs ht]

private theorem short_retract {A B D A' B' D' : C.Obj}
    {s : A ⟶ₒ B} {t : B ⟶ₒ D} {s' : A' ⟶ₒ B'} {t' : B' ⟶ₒ D'}
    {a : A ⟶ₒ A'} {b : B ⟶ₒ B'} {d : D ⟶ₒ D'}
    {a' : A' ⟶ₒ A} {b' : B' ⟶ₒ B} {d' : D' ⟶ₒ D}
    (h : s'.Short t') (hs : Sq a b s s') (ht : Sq b d t t')
    (hs' : Sq a' b' s' s) (ht' : Sq b' d' t' t)
    (ha : LeftInverse a' a) (hb : LeftInverse b' b) (hd : LeftInverse d' d) :
    s.Short t := by
  refine ⟨hs.flip.injective_of_right h.injective ha.injective, ?_,
    ht'.flip.surjective_of_left h.surjective hd.surjective⟩
  apply le_antisymm
  · intro x hx
    have hx' : b x ∈ t'.ker := h.exact ▸ hs.flip.map_range_le (b.map_mem hx)
    apply Hom.mem_ker.mpr
    exact hd.injective (by rw [map_zero, ht.w_apply]; exact hx')
  · intro x hx
    have hx' : b x ∈ s'.range := (show _ = _ from h.exact).symm ▸ ht.flip.map_ker_le (b.map_mem hx)
    exact hb x ▸ hs'.flip.map_range_le (b'.map_mem hx')

variable [MarkAPI]

theorem MapOn.column_sq (f : MapOn g X Y) {i : Axis} {a b : Addr}
    (h : g.Step i a b) (h' : b i = a i + 2) :
    Sq (f.hom h.src) ((f.hom h.tgt).prodMap (f.hom h.tgt))
      (X.column E i a b) (Y.column E i a b) :=
  .of_apply fun x => Prod.ext
    ((f.sq (h.moveZ h')).w_apply x)
    ((f.sq (h.moveX h')).w_apply x)

theorem MapOn.row_sq (f : MapOn g X Y) {i : Axis} {a b : Addr}
    (h : g.Step i a b) (h' : b i = a i + 2) :
    Sq ((f.hom h.src).prodMap (f.hom h.src)) (f.hom h.tgt)
      (X.row E i a b) (Y.row E i a b) := by
  apply Sq.of_apply
  intro x
  rw [row, Hom.desc_apply, map_add, Hom.neg_apply, map_neg,
    (f.sq (h.moveZ h')).w_apply, (f.sq (h.moveX h')).w_apply]
  rfl

theorem Valid.retract (h : Y.Valid g k) (f : MapOn g X Y) (r : MapOn g Y X)
    (e : ∀ {a : Addr} (ha : g.Live a), LeftInverse (r.hom ha) (f.hom ha)) :
    X.Valid g k := by
  have mono : f.Mono := fun _ ha => (e ha).injective
  refine ⟨h.toCommutes.reflect f mono, ?_⟩
  intro i a b c hab hbc
  have l := h.line hab hbc
  constructor
  · apply (Hom.cancel_left (mono hab.src)).mp
    rw [(f.sq (hab.src.move hab.mem)).w, l.one]
    rfl
  · intro s t hs ht
    apply (Hom.cancel_left (mono hab.tgt)).mp
    rw [(f.sq ⟨hab, Submodule.add_mem _ hs ht⟩).w,
        ((f.sq ⟨hab, hs⟩).hadd (f.sq ⟨hab, ht⟩)).w, l.add hs ht]
  · intro p s hs
    apply (Hom.cancel_left (mono hab.tgt)).mp
    rw [(f.sq ⟨hab, Submodule.smul_mem _ p hs⟩).w, l.smul p hs]
    unfold Scalars.act
    rw [Hom.assoc, ← (f.sq ⟨hab, hs⟩).w, ← Hom.assoc, ← k.comm, Hom.assoc]
  · intro s t ht hs
    have m : g.Move i a b s := ⟨hab, hs⟩
    have n : g.Move i b c t := ⟨hbc, ht⟩
    apply (Hom.cancel_left (mono hbc.tgt)).mp
    rw [(f.sq (n.mul m)).w, ((f.sq m).horiz (f.sq n)).w, l.mul ht hs]
  · intro hb hc
    exact short_retract (l.basic hb hc)
      (f.column_sq hab hb) (f.row_sq hbc hc) (r.column_sq hab hb) (r.row_sq hbc hc)
      (e _) (fun x => Prod.ext (e _ x.1) (e _ x.2)) (e _)

theorem Valid.iso (h : X.Valid g k) (f : IsoOn g X Y) :
    Y.Valid g k :=
  h.retract f.symm.map f.map fun {_} ha => (f.iso ha).apply_symm_apply

end Sheet
end OAI.NumberTheory.BSD.C07.Local
