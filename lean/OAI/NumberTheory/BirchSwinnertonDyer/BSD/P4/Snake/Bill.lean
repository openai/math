module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Savings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanSES


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {I I' J J' : Finset ι} {i j k : ι} {F : List (Edge ι)}

namespace PGrid

variable (G : PGrid S C I J) {K : Finset ι}

lemma res_id :
    G.res (Finset.Subset.refl I) = NegSys.Hom.id (X := G.base) :=
  NegSys.Hom.ext fun _ hi => (G.row hi).res_id

lemma res_comp (s : I' ⊆ I) (u : K ⊆ I') :
    NegSys.Hom.comp (G.res s) ((G.sub s).res u) = G.res (u.trans s) :=
  NegSys.Hom.ext fun _ hi => (G.row hi).res_comp s u

end PGrid

namespace Eval

variable {G : PGrid S C I J} {V : Bundle S C} {g : S.Tri J}
variable {E : Eval G (NegSys.const V g)} {R R' : ι → Cut T}

/-- Amounts on the outer list. Regular; later guards earlier;
savings at the cap wires. -/
structure Bill (E : Eval G (NegSys.const V g)) (R : ι → Cut T) : Prop where
  regular {i : ι} : i ∈ J → ∀ ⦃F : _⦄, Forest F → QSlot.Reg (V.slot F) (R i)
  cell {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (hx : x ∈ I) {F : _} (h : Forest F) :
    QSlot.Reg (((G.row hj).v hx).slot F) (R i)
  guard {i j : ι} : i ∈ J → j ∈ J → i < j →
    QSlot.Killed (QSlot (V.slot [(i,j)]) [R i]) (R j)
  saved {i x : ι} (hi : i ∈ J) (hx : x ∈ I) :
    ((E.cap hi).t hx).Savings (R i)

namespace Bill

variable (w : Bill E R)

abbrev scalar (V : Bundle S C) (R : ι → Cut T) (i : ι) :=
  V.twist (-(R i : T))

include w in
lemma exists_roof (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    ∃ t : On [(i,j)] (scalar V R j) (scalar V R i),
      t.post (V.collect (R i)) = (V.collect (R j)).more .nil :=
  (On.savings_collect (w.guard hi hj lt)).collect
    (w.regular hi (by simp))

def move (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :=
  (w.exists_roof hi hj lt).choose

@[reassoc]
lemma move_ar (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (w.move hi hj lt).ar F e ≫ (V.collect (R i)).ar F .nil =
      (V.collect (R j)).ar F .nil :=
  congrArg (fun t => On.ar t F e) (w.exists_roof hi hj lt).choose_spec

/-- Roof system with extra pins. -/
abbrev roof : NegSys S C J where
  v {i} _ := scalar V R i
  t := w.move
  guard := g
  tri {i j k} hi hj hk ij jk _ _ f r := by
    have e := Scene.Covers.guard (g hi hj hk ij jk) .head .tail
    apply On.tri (r.cons f) .tail e .head
    have h := w.regular hi (F := [(i,k),(j,k)]) (by simp [ij.ne.symm])
    apply Bundle.cancel_collect h
    rw [Category.assoc, move_ar, move_ar, move_ar]

variable {x : ι}

include w in
lemma exists_cover (hi : i ∈ J) (hx : x ∈ I) :
    ∃ t : On [(x,i)] ((G.row hi).v hx) (scalar V R i),
      t.post (V.collect (R i)) = (E.cap hi).t hx :=
  (w.saved hi hx).collect (w.regular hi (by simp))

def cover (hi : i ∈ J) (hx : x ∈ I) :=
  (w.exists_cover hi hx).choose

@[reassoc]
lemma cover_ar (hi : i ∈ J) (hx : x ∈ I) (e : S.Covers F [(x,i)]) :
    (w.cover hi hx).ar F e ≫ (V.collect (R i)).ar F .nil =
      ((E.cap hi).t hx).ar F e :=
  congrArg (fun t => On.ar t F e) (w.exists_cover hi hx).choose_spec

abbrev cap (s : I' ⊆ I) (hi : i ∈ J) :
    ((G.sub s).row hi).Cap i (scalar V R i) where
  t hx := w.cover hi (s hx)
  guard hx hy := (E.cap hi).guard (s hx) (s hy)
  tri {x y} hx hy lt _ _ f r := by
    have e := Scene.Covers.guard ((E.cap hi).guard (s hx) (s hy) lt) .head .tail
    apply On.tri (r.cons f) e .tail .head
    have h : Forest [(x,i),(y,i)] := by simp [lt.ne.symm]
    apply Bundle.cancel_collect (w.regular hi h)
    rw [Category.assoc, cover_ar, cover_ar]
    exact (E.cap hi).tri (s hx) (s hy) lt _ _ _ _

/-- Intermediate stage with both an inner prefix and extra pins. -/
abbrev span (s : I' ⊆ I) : Eval (G.sub s) w.roof where
  cap := w.cap s
  guard hi hj lt hx := E.guard hi hj lt (s hx)
  mix {i j x} hi hj lt hx _ e f _ := by
    have r := Scene.Covers.guard (E.guard hi hj lt (s hx)) .head .tail
    apply On.square (f.cons e) .tail .head r .tail
    have h : Forest [(x,i),(i,j)] := by
      have : i ≠ x := fun eq => Finset.disjoint_left.mp G.disj (s hx) (eq ▸ hi)
      simp [this]
    apply Bundle.cancel_collect (w.regular hi h)
    dsimp only [cap,roof]
    rw [Category.assoc, Category.assoc, cover_ar, move_ar, cover_ar]
    exact (E.mix hi hj lt (s hx) _ .tail .head r).trans (Category.comp_id _)

/-- Comparison to original system on full grid. -/
abbrev basic : Link [] (w.span (Finset.Subset.refl _)) E :=
  Eval.stage (s := Finset.Subset.refl _) (w.span (Finset.Subset.refl _)) E
    { v := fun {i} _ => V.collect (R i)
      sq := fun hi hj lt _ _ e =>
        (Category.comp_id _).trans (w.move_ar hi hj lt e).symm }
    (fun _ _ hi hx _ e => w.cover_ar hi hx e)

lemma fits : w.roof.Fits (fun {i} _ => V.collect (R i)) :=
  fun _ _ hi hj lt _ _ e => w.move_ar hi hj lt e

/-- Forward leg. -/
abbrev fwd (s : I' ⊆ I) : On [] (w.span s).pair.tuple V :=
  (w.span s).emit _ w.fits

@[reassoc]
lemma basic_fwd :
    (w.basic.pair.map .nil).hom ≫ E.fwd.hom =
      (w.fwd (Finset.Subset.refl _)).hom := by
  have h := w.basic.emit (u := .id) (a := fun {i} _ => V.collect (R i))
    (h := w.fits) (b := fun _ _ => .id)
    (k := fun _ _ _ _ _ _ _ _ => Category.id_comp _)
    (fun _ _ => rfl) (.refl (F := []))
  exact h.trans (Category.comp_id _)

variable (w' : Bill E R') (le : R' ≤ R)

def raiseV (V : Bundle S C) (le : R' ≤ R) (i : ι) :
    On [] (scalar V R i) (scalar V R' i) :=
  .ofHom (twLE (𝟙 V.obj) (neg_le_neg_iff.mpr (le i)))

omit [LinearOrder ι] in
variable (V) in
@[reassoc]
lemma clear (i) (F) :
    (raiseV V le i).ar F .nil ≫ (V.collect (R' i)).ar F .nil =
    (V.collect (R i)).ar F .nil := by
  apply On.tri .nil .refl .refl .refl
  change (raiseV V le i).hom ≫ (V.collect (R' i)).hom = (V.collect (R i)).hom
  rw [raiseV, On.ofHom_hom, Bundle.collect_hom, Bundle.collect_hom]
  exact (twLE_in _ _).trans (Category.comp_id _)

abbrev rise : NegSys.Hom [] w.roof w'.roof where
  v {i} _ := raiseV V le i
  sq {i j} hi hj lt _ _ e := by
    apply On.square e .nil .refl .refl .nil
    have h := w'.regular hi (F := [(i,j)]) (by simp)
    apply Bundle.cancel_collect h
    dsimp only [roof]
    rw [Category.assoc, Category.assoc, move_ar, clear, clear, move_ar]

lemma rise_v (hi : i ∈ J) :
    ((w.rise w' le).v hi).hom =
      twLE (𝟙 V.obj) (neg_le_neg_iff.mpr (le i)) :=
  On.ofHom_hom (X := scalar V R i)
    (Y := scalar V R' i) _

variable {I'' : Finset ι} (s : I' ⊆ I) (u : I'' ⊆ I')

/-- Stage transition for increasing pins and extending inner prefixes. -/
abbrev link (s : I' ⊆ I) (u : I'' ⊆ I') :
    Link [] (w.span s) (w'.span (u.trans s)) :=
  Eval.stage (s := u) (w.span s) (w'.span (u.trans s))
    (w.rise w' le) fun {i x} hi hx _ e => by
      apply On.tri e .refl .nil .refl
      have h : Forest [(x,i)] := by simp
      apply Bundle.cancel_collect (w'.regular hi h)
      dsimp only [span,cap,rise]
      rw [Category.assoc, clear, cover_ar, cover_ar]

@[reassoc]
lemma fwd_link :
    ((w.link w' le s u).pair.map .nil).hom ≫ (w'.fwd (u.trans s)).hom =
      (w.fwd s).hom := by
  refine ((w.link w' le s u).emit (h := w.fits) (k := w'.fits)
    .id (fun i _ => ?_) (.refl (F := []))).trans (Category.comp_id _)
  exact (clear V le i []).trans (Category.comp_id _).symm

@[reassoc]
lemma basic_back :
    (w.basic.pair.map .nil).hom ≫ E.back.hom =
      (w.span (Finset.Subset.refl _)).back.hom := by
  have b : w.basic.base = NegSys.Hom.id (X := G.base) := G.res_id
  apply (w.basic.back (.refl (F := []))).trans
  rw [b, NegSys.Hom.map_id, On.id_ar]
  exact Category.comp_id _

variable {R'' : ι → Cut T} (w'' : Bill E R'') (le' : R'' ≤ R')

lemma rise_comp :
    NegSys.Hom.comp (w.rise w' le) (w'.rise w'' le') = w.rise w'' (le'.trans le) := by
  apply NegSys.Hom.ext
  intro i hi
  apply On.hom_ext
  rw [NegSys.Hom.comp_v, On.comp_hom, rise_v, rise_v, rise_v]
  ext t
  simp only [NatTrans.comp_app, twLE_app, NatTrans.id_app, Category.id_comp]
  erw [← V.obj.map_comp]
  rfl

variable {K : Finset ι} (v : K ⊆ I'')

lemma pair_comp :
    NegSys.Hom.comp
      (w.link w' le s u).pair (w'.link w'' le' (u.trans s) v).pair =
    (w.link w'' (le'.trans le) s (v.trans u)).pair :=
  Link.pair_comp _ _ _ ((G.sub s).res_comp u v) (w.rise_comp w' le w'' le')

lemma scalar_comp :
    NegSys.Hom.comp
      (w.link w' le s u).scalar (w'.link w'' le' (u.trans s) v).scalar =
    (w.link w'' (le'.trans le) s (v.trans u)).scalar :=
  Link.scalar_comp _ _ _ ((G.sub s).res_comp u v) (w.rise_comp w' le w'' le')

end Bill
end Eval

namespace NGrid

variable (G : NGrid S C I J) {K : Finset ι}

lemma res_id :
    G.res (Finset.Subset.refl I) = PosSys.Hom.id (X := G.base) :=
  PosSys.Hom.ext fun _ hi => (G.row hi).res_id

lemma res_comp (s : I' ⊆ I) (u : K ⊆ I') :
    PosSys.Hom.comp ((G.sub s).res u) (G.res s) = G.res (u.trans s) :=
  PosSys.Hom.ext fun _ hi => (G.row hi).res_comp s u

end NGrid

namespace Coeval

variable {G : NGrid S C I J} {V : Bundle S C} {g : S.Tri J}
variable {E : Coeval G (PosSys.const V g)} {R R' : ι → Cut T}

/-- Amounts on the outer list. Regular; later guards earlier;
savings at the cap wires. -/
structure Bill (E : Coeval G (PosSys.const V g)) (R : ι → Cut T) : Prop where
  regular {i : ι} : i ∈ J → ∀ ⦃F : _⦄, Forest F → QSlot.Reg (V.slot F) (R i)
  cell {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (hx : x ∈ I) {F : _} (h : Forest F) :
    QSlot.Reg (((G.row hj).v hx).slot F) (R i)
  guard {i j : ι} : i ∈ J → j ∈ J → i < j →
    QSlot.Killed (QSlot (V.slot [(i,j)]) [R i]) (R j)
  saved {i x : ι} (hi : i ∈ J) (hx : x ∈ I) :
    ((E.cap hi).t hx).Savings (R i)

namespace Bill

variable (w : Bill E R)

abbrev scalar (V : Bundle S C) (R : ι → Cut T) (i : ι) :=
  V.twist ((R i : T))

include w in
lemma exists_roof (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    ∃ t : On [(i,j)] (scalar V R i) (scalar V R j),
      t.pre (V.invest (R i)) = (V.invest (R j)).more .nil :=
  (On.savings_invest (w.guard hi hj lt)).invest
    (Bundle.twist_slot_reg (w.regular hi (by simp)))

def move (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :=
  (w.exists_roof hi hj lt).choose

@[reassoc]
lemma move_ar (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (V.invest (R i)).ar F .nil ≫ (w.move hi hj lt).ar F e =
      (V.invest (R j)).ar F .nil :=
  congrArg (fun t => On.ar t F e) (w.exists_roof hi hj lt).choose_spec

/-- Roof system with extra pins. -/
abbrev roof : PosSys S C J where
  v {i} _ := scalar V R i
  t := w.move
  guard := g
  tri {i j k} hi hj hk ij jk _ _ f r := by
    have e := Scene.Covers.guard (g hi hj hk ij jk) .head .tail
    apply On.tri (r.cons f) e .tail .head
    have h := w.regular hi (F := [(i,k),(j,k)]) (by simp [ij.ne.symm])
    apply Bundle.cancel_invest (Bundle.twist_slot_reg h)
    rw [move_ar_assoc, move_ar, move_ar]

variable {x : ι}

include w in
lemma exists_cover (hi : i ∈ J) (hx : x ∈ I) :
    ∃ t : On [(x,i)] (scalar V R i) ((G.row hi).v hx),
      t.pre (V.invest (R i)) = (E.cap hi).t hx :=
  (w.saved hi hx).invest (w.cell hi hi hx (by simp))

def cover (hi : i ∈ J) (hx : x ∈ I) :=
  (w.exists_cover hi hx).choose

@[reassoc]
lemma cover_ar (hi : i ∈ J) (hx : x ∈ I) (e : S.Covers F [(x,i)]) :
    (V.invest (R i)).ar F .nil ≫ (w.cover hi hx).ar F e =
      ((E.cap hi).t hx).ar F e :=
  congrArg (fun t => On.ar t F e) (w.exists_cover hi hx).choose_spec

abbrev cap (s : I' ⊆ I) (hi : i ∈ J) :
    ((G.sub s).row hi).Cap i (scalar V R i) where
  t hx := w.cover hi (s hx)
  guard hx hy := (E.cap hi).guard (s hx) (s hy)
  tri {x y} hx hy lt _ _ f r := by
    have e := Scene.Covers.guard ((E.cap hi).guard (s hx) (s hy) lt) .head .tail
    apply On.tri (r.cons f) .tail e .head
    have h : Forest [(x,i),(y,i)] := by simp [lt.ne.symm]
    apply Bundle.cancel_invest (w.cell hi hi (s hx) h)
    rw [cover_ar_assoc, cover_ar]
    exact (E.cap hi).tri (s hx) (s hy) lt _ _ _ _

/-- Intermediate stage with both an inner prefix and extra pins. -/
abbrev span (s : I' ⊆ I) : Coeval (G.sub s) w.roof where
  cap := w.cap s
  guard hi hj lt hx := E.guard hi hj lt (s hx)
  mix {i j x} hi hj lt hx _ e f _ := by
    have r := Scene.Covers.guard (E.guard hi hj lt (s hx)) .head .tail
    apply On.square (f.cons e) .head .tail .tail r
    have h : Forest [(x,i),(i,j)] := by
      have : i ≠ x := fun eq => Finset.disjoint_left.mp G.disj (s hx) (eq ▸ hi)
      simp [this]
    apply Bundle.cancel_invest (w.cell hi hj (s hx) h)
    dsimp only [cap,roof]
    rw [cover_ar_assoc, move_ar_assoc, cover_ar]
    exact (E.mix hi hj lt (s hx) _ .tail .head r).trans (Category.id_comp _)

/-- Comparison to original system on full grid. -/
abbrev basic : Link [] E (w.span (Finset.Subset.refl _)) :=
  Coeval.stage (s := Finset.Subset.refl _) E (w.span (Finset.Subset.refl _))
    { v := fun {i} _ => V.invest (R i)
      sq := fun hi hj lt _ _ e =>
        (w.move_ar hi hj lt e).trans (Category.id_comp _).symm }
    (fun _ _ hi hx _ e => w.cover_ar hi hx e)

lemma fits : w.roof.Fits (fun {i} _ => V.invest (R i)) :=
  fun _ _ hi hj lt _ _ e => w.move_ar hi hj lt e

/-- Forward leg. -/
abbrev fwd (s : I' ⊆ I) : On [] V (w.span s).pair.tuple :=
  (w.span s).emit _ w.fits

@[reassoc]
lemma basic_fwd :
    E.fwd.hom ≫ (w.basic.pair.map .nil).hom =
      (w.fwd (Finset.Subset.refl _)).hom := by
  have h := w.basic.emit (u := .id) (a := fun {i} _ => V.invest (R i))
    (h := w.fits) (b := fun _ _ => .id)
    (k := fun _ _ _ _ _ _ _ _ => Category.id_comp _)
    (fun _ _ => rfl) (.refl (F := []))
  exact h.trans (Category.id_comp _)

variable (w' : Bill E R') (le : R' ≤ R)

def raiseV (V : Bundle S C) (le : R' ≤ R) (i : ι) :
    On [] (scalar V R' i) (scalar V R i) :=
  .ofHom (twLE (𝟙 V.obj) (le i))

omit [LinearOrder ι] in
variable (V) in
@[reassoc]
lemma clear (i) (F) :
    (V.invest (R' i)).ar F .nil ≫ (raiseV V le i).ar F .nil =
    (V.invest (R i)).ar F .nil := by
  apply On.tri .nil .refl .refl .refl
  change (V.invest (R' i)).hom ≫ (raiseV V le i).hom = (V.invest (R i)).hom
  rw [raiseV, On.ofHom_hom, Bundle.invest_hom, Bundle.invest_hom]
  exact (twLE_out _ _).trans (Category.id_comp _)

abbrev rise : PosSys.Hom [] w'.roof w.roof where
  v {i} _ := raiseV V le i
  sq {i j} hi hj lt _ _ e := by
    apply On.square e .nil .refl .refl .nil
    have h := w'.regular hi (F := [(i,j)]) (by simp)
    apply Bundle.cancel_invest (Bundle.twist_slot_reg h)
    dsimp only [roof]
    rw [clear_assoc, move_ar_assoc, move_ar, clear]

lemma rise_v (hi : i ∈ J) :
    ((w.rise w' le).v hi).hom =
      twLE (𝟙 V.obj) (le i) :=
  On.ofHom_hom (X := scalar V R' i)
    (Y := scalar V R i) _

variable {I'' : Finset ι} (s : I' ⊆ I) (u : I'' ⊆ I')

/-- Stage transition for increasing pins and extending inner prefixes. -/
abbrev link (s : I' ⊆ I) (u : I'' ⊆ I') :
    Link [] (w'.span (u.trans s)) (w.span s) :=
  Coeval.stage (s := u) (w'.span (u.trans s)) (w.span s)
    (w.rise w' le) fun {i x} hi hx _ e => by
      apply On.tri e .nil .refl .refl
      have h : Forest [(x,i)] := by simp
      apply Bundle.cancel_invest (w'.cell hi hi (s (u hx)) h)
      dsimp only [span,cap,rise]
      rw [clear_assoc, cover_ar, cover_ar]

@[reassoc]
lemma fwd_link :
    (w'.fwd (u.trans s)).hom ≫ ((w.link w' le s u).pair.map .nil).hom =
      (w.fwd s).hom := by
  refine ((w.link w' le s u).emit (h := w.fits) (k := w'.fits)
    .id (fun i _ => ?_) (.refl (F := []))).trans (Category.id_comp _)
  exact (clear V le i []).trans (Category.id_comp _).symm

@[reassoc]
lemma basic_back :
    E.back.hom ≫ (w.basic.pair.map .nil).hom =
      (w.span (Finset.Subset.refl _)).back.hom := by
  have b : w.basic.base = PosSys.Hom.id (X := G.base) := G.res_id
  apply (w.basic.back (.refl (F := []))).trans
  rw [b, PosSys.Hom.map_id, On.id_ar]
  exact Category.id_comp _

variable {R'' : ι → Cut T} (w'' : Bill E R'') (le' : R'' ≤ R')

lemma rise_comp :
    PosSys.Hom.comp (w'.rise w'' le') (w.rise w' le) = w.rise w'' (le'.trans le) := by
  apply PosSys.Hom.ext
  intro i hi
  apply On.hom_ext
  rw [PosSys.Hom.comp_v, On.comp_hom, rise_v, rise_v, rise_v]
  ext t
  simp only [NatTrans.comp_app, twLE_app, NatTrans.id_app, Category.id_comp]
  erw [← V.obj.map_comp]
  rfl

variable {K : Finset ι} (v : K ⊆ I'')

lemma pair_comp :
    PosSys.Hom.comp
      (w'.link w'' le' (u.trans s) v).pair (w.link w' le s u).pair =
    (w.link w'' (le'.trans le) s (v.trans u)).pair :=
  Link.pair_comp _ _ _ ((G.sub s).res_comp u v) (w.rise_comp w' le w'' le')

lemma scalar_comp :
    PosSys.Hom.comp
      (w'.link w'' le' (u.trans s) v).scalar (w.link w' le s u).scalar =
    (w.link w'' (le'.trans le) s (v.trans u)).scalar :=
  Link.scalar_comp _ _ _ ((G.sub s).res_comp u v) (w.rise_comp w' le w'' le')

end Bill
end Coeval

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
