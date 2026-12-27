module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DayTint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Literalizing copies

Finite bipowers with their coordinate data (`Bipower`).
Suppose a window box is split into copies of another, by arrows on their sections.
Transfer splitting to dressed representatives at a point. With precise support
we can redress to make it literal (concrete block-sum coordinates). If literal
on a family, and the summand's dressing is strict, so is the whole.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Copies indexed by a coefficient-word shape. -/
@[ext]
structure Bipower (n : Shape) (X Y : C) where
  inc : n → (X ⟶ Y)
  pr : n → (Y ⟶ X)
  coord (i j) : inc i ≫ pr j = if i = j then 𝟙 _ else 0
  total : ∑ i, pr i ≫ inc i = 𝟙 _

namespace Bipower
variable {n : Shape} {X Y : C} (c : Bipower n X Y)

@[instance_reducible] def map (F : C ⥤ D) [F.Additive] :
    Bipower n (F.obj X) (F.obj Y) where
  inc i := F.map (c.inc i)
  pr i := F.map (c.pr i)
  coord i j := by rw [← F.map_comp,c.coord]; split <;> simp
  total := by simp only [← F.map_comp,← F.map_sum,c.total,F.map_id]

end Bipower
end

namespace Bipower
open Log
variable {n : BSD.Shape} {R : Type*} [Ring R] {X Y : Raw R} (c : Bipower n X Y)

abbrev blocks : Gauge Y where
  raw := Raw.sum (fun _ : n => X)
  hom := Raw.sumLift c.pr
  inv := Raw.sumDesc c.inc

lemma inc_hom (i) :
    c.inc i ≫ c.blocks.hom = Raw.sumIncl (fun _ : n => X) i := by
  refine Raw.sumProj_ext fun j => ?_
  change (c.inc i ≫ Raw.sumLift c.pr) ≫ _ = _
  rw [Category.assoc, Raw.lift_sumProj,c.coord]
  by_cases h : i = j <;> simp [h]

lemma valid : c.blocks.Valid where
  hom_inv := (Raw.sumLift_sumDesc ..).trans c.total
  inv_hom := by
    refine Raw.sumIncl_ext (fun i => ?_)
    rw [← Category.assoc, show _ ≫ c.blocks.inv = c.inc i from Raw.sumIncl_desc ..,
      c.inc_hom, Category.comp_id]

lemma over {S : Subring R} (hi : ∀ i, (c.inc i).over S)
    (hp : ∀ i, (c.pr i).over S) : c.blocks.Over S :=
  ⟨c.valid, Raw.sumLift_over hp, Raw.sumDesc_over hi⟩

/-- Coordinates are the literal block sum. -/
def Literal : Prop := ∃ e, c.blocks.inv = eqToHom e

lemma literal (d : Bipower n X c.blocks.raw) (eq : ∀ i, c.inc i ≫ c.blocks.hom = d.inc i) :
    d.Literal := by
  refine ⟨rfl, Raw.sumIncl_ext fun i => ?_⟩
  change _ ≫ Raw.sumDesc d.inc = _ ≫ 𝟙 _
  rw [Raw.sumIncl_desc, ← eq, c.inc_hom, Category.comp_id]

end Bipower

namespace WX.Box.SeesG
open P2 Log
variable {C : Context} {W : WX C} {g : Glass C.R} {x y : W.Box} {i : W.α} {X Y : Dress C}
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)

lemma send_add' (a b : x.secG g ⟶ y.secG g) :
    hx.send hy (a+b) = hx.send hy a + hx.send hy b := by
  simp only [send,Functor.map_add,RepBy.send_add]

lemma send_sum' {ι : Type*} (s : Finset ι) (f : ι → (x.secG g ⟶ y.secG g)) :
    hx.send hy (∑ j ∈ s, f j) = ∑ j ∈ s, hx.send hy (f j) :=
  map_sum (AddMonoidHom.mk' (hx.send hy) (hx.send_add' hy)) f s

open Skip

lemma send_regauge_right' {b : Gauge Y.raw} (hb : b.Over (C.inBlock Y.support)) (f) :
    hx.send hy f ≫ g.push.map b.hom = hx.send (hy.regauge hb) f := by
  symm
  rw [send_eq_iff_ray, hy.regauge_ray hb, reassoc (hx.send_ray hy f),
    Functor.map_comp, here_comp]

variable {n : BSD.Shape}

/-- Splitting at a point induced by a splitting of sections. -/
@[instance_reducible] def copies (c : Bipower n (x.secG g) (y.secG g)) :
    Bipower n (X.rawG g) (Y.rawG g) where
  inc j := hx.send hy (c.inc j)
  pr j := hy.send hx (c.pr j)
  coord j k := by rw [← send_comp,c.coord]; split <;> simp [send_id,send_zero]
  total := by simp only [← send_comp,← send_sum',c.total,send_id]

lemma copies_over (c : Bipower n (x.secG g) (y.secG g)) :
    (hx.copies hy c).blocks.Over (g.live (W.support i)) :=
  Bipower.over _ (fun _ => hx.send_over hy _) (fun _ => hy.send_over hx _)

lemma exists_literal (c : Bipower n x.sec y.sec)
    (hx : x.Sees i X) (hy : y.Sees i Y)
    (e : W.support i = C.model.spread Y.support) :
    ∃ Z : Dress C, Z.cell = Y.cell ∧ Z.support = Y.support ∧
      ∃ hz : y.Sees i Z, (hx.copies hz c).Literal := by
  have over := hx.copies_over hy c
  rw [e] at over
  let b : Gauge Y.raw := (hx.copies hy c).blocks
  have h : b.Over (C.inBlock Y.support) := over
  exact ⟨Y.regauge b,rfl,rfl,hy.regauge h,(hx.copies hy c).literal _ (fun j => hx.send_regauge_right' hy h _)⟩

end WX.Box.SeesG

namespace Bipower
open Log VP
variable {I : Type} {n : BSD.Shape} {R : Type*} [Ring R] {L : Plot R}
  {b : Budget I} {S : I → Subring R} {X Y : VP L b S}

/-- Package a list of VP morphisms as a batched morphism. -/
@[instance_reducible] def pack (f : n → (X ⟶ Y)) :
    (fan (fun _ => n)).obj X ⟶ (fan (fun _ => n)).obj Y where
  raw p := (f p.2).raw p.1
  over p := (f p.2).over p.1
  good := by
    let A (j : n) := {p : Σ _ : I, n | p.2 = j}
    refine Good.cover A (fun p => ⟨_,rfl⟩) fun j => ?_
    have e : (fun i : A j => (f i.val.2).raw i.val.1) = (fun i : A j => (f j).raw i.val.1) :=
      funext fun i => congrArg (fun k => (f k).raw i.val.1) i.property
    rw [e]
    exact ((reindex (fun i : A j => i.val.1)).map (f j)).good

lemma strict
    (c : ∀ i, Bipower n (X.raw i) (Y.raw i))
    (d : n → (X ⟶ Y)) (r : n → (Y ⟶ X))
    (ed : ∀ j i, (d j).raw i = (c i).inc j)
    (er : ∀ j i, (r j).raw i = (c i).pr j)
    (lit : ∀ i, (c i).Literal) (h : X.IsConcrete) :
    Y.RelaxedStrict := by
  have bnd : b.Batch (fun _ => n) := Budget.Fits.const _ _
  let Z := (VP.total bnd).obj ((fan (fun _ => n)).obj X)
  have hz : Z.IsConcrete :=
    IsConcrete.total bnd (X.license_pull h Sigma.fst .rfl)
  let f : Z ⟶ Y := batchDesc bnd (pack d)
  let g : Y ⟶ Z := batchLift bnd (pack r)
  have F i : f.raw i = (c i).blocks.inv := congrArg Raw.sumDesc (funext (fun j => ed j i))
  have G i : g.raw i = (c i).blocks.hom := congrArg Raw.sumLift (funext (fun j => er j i))
  let t : Z ≅ Y :=
    ⟨f,g, Hom.ext (fun i => by rw [Hom.raw_comp,F,G,(c i).valid.inv_hom,Hom.raw_id]; rfl),
      Hom.ext (fun i => by rw [Hom.raw_comp,F,G,(c i).valid.hom_inv,Hom.raw_id])⟩
  exact relaxedStrict_of_copy t hz (fun i => (lit i).choose)
    (fun i => (F i).trans (lit i).choose_spec)

end Bipower

namespace WX.Box.CapturesG
open Log
variable {C : Context} {W : WX C} {g : Glass C.R} {x y : W.Box} {X Y : W.α → Dress C}

lemma strict_copies {n : BSD.Shape}
    (c : Bipower n (x.secG g) (y.secG g))
    (hx : x.CapturesG g X) (hy : y.CapturesG g Y)
    (lit : ∀ i, ((hx.sees i).copies (hy.sees i) c).Literal)
    (h : hx.Strict) : hy.Strict :=
  VP.Saturated.concrete hy.saturated <|
    Bipower.strict _
      (fun j => hx.rep.send hy.rep (c.inc j))
      (fun j => hy.rep.send hx.rep (c.pr j))
      (fun _ _ => hx.send_raw hy ..) (fun _ _ => hy.send_raw hx ..)
      lit h

end WX.Box.CapturesG
end BSD.P4
end

/-!
# Gray words

Maps of multiplicity spaces as coefficient operations. Compatible
with step transactions. In particular at any slot, a gray (zero
length constant shape) word is canonically an indexed sum of copies
of the unit word. Such words are relevant also at large scale.
-/
@[expose] public noncomputable section
namespace BSD.P4.WX
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W V : WX C}
    {x y z : W.α → Wrd W.I} {m n k : Shape}

/-- The fixed-shape gray case. -/
structure Gray (W : WX C) (m : Shape) (x : W.α → Wrd W.I) : Prop where
  valid : W.Valid x
  length : ∀ i, (x i).length = 0
  shape : ∀ i, (x i).ι = m

namespace Gray

/-- Transport a matrix between shapes. -/
def rebase {p q : Shape} (s : p = m) (t : q = n)
    (M : Matrix n m ℤ) : Matrix q p ℤ :=
  match p, q, s, t with
  | _, _, rfl, rfl => M

lemma rebase_mul {p q r : Shape} (s : p = m) (t : q = n) (u : r = k)
    (M : Matrix n m ℤ) (N : Matrix k n ℤ) :
    rebase s u (N * M) = rebase t u N * rebase s t M := by subst_vars; rfl

lemma rebase_add {p q : Shape} (s : p = m) (t : q = n) (M N : Matrix n m ℤ) :
    rebase s t (M + N) = rebase s t M + rebase s t N := by subst_vars; rfl

lemma rebase_one {p : Shape} (s : p = m) : rebase s s 1 = 1 := by subst_vars; rfl

lemma rebase_bound {p q : Shape} (s : p = m) (t : q = n) {d : ℤ} {M : Matrix n m ℤ}
    (h : ∀ i j, |M i j| ≤ d) : ∀ i j, |rebase s t M i j| ≤ d := by subst_vars; exact h

variable (hx : W.Gray m x) (hy : W.Gray n y) (hz : W.Gray k z)

abbrev ink (M : Matrix n m ℤ) :=
  fun i => rebase (hx.shape i) (hy.shape i) M

/-- Constant coefficient map on gray words. -/
abbrev mat (M : Matrix n m ℤ) : W.XG (.clear _) x ⟶ W.XG (.clear _) y :=
  W.station.ofMatrix x y (hx.ink hy M)

lemma works (M : Matrix n m ℤ) :
    W.station.WorksCoeff x y (hx.ink hy M) :=
  Station.Basic.uniform hx.valid hy.valid _ (fun i => .scalar (hx.length i) (hy.length i) _)
    (by
      obtain ⟨d,b⟩ := (Set.finite_range (fun p : n × m => |M p.1 p.2|)).bddAbove
      exact ⟨d,fun _ => rebase_bound _ _ (fun i j => b ⟨(i,j),rfl⟩)⟩)

lemma mat_mul (M : Matrix n m ℤ) (N : Matrix k n ℤ) :
    hx.mat hz (N * M) = hx.mat hy M ≫ hy.mat hz N := by
  have e : hx.ink hz (N * M) = fun i => hy.ink hz N i * hx.ink hy M i :=
    funext fun _ => rebase_mul ..
  rw [mat,e]
  exact (hy.works hz N).ofMatrix_mul (hx.works hy M)

lemma mat_one : hx.mat hx 1 = 𝟙 _ := by
  have e : hx.ink hx 1 = 1 := funext fun _ => rebase_one _
  rw [mat,e]
  exact Station.WorksCoeff.ofMatrix_one hx.valid

lemma mat_add (M N : Matrix n m ℤ) :
    hx.mat hy (M + N) = hx.mat hy M + hx.mat hy N := by
  have e : hx.ink hy (M + N) = hx.ink hy M + hx.ink hy N := funext fun _ => rebase_add ..
  rw [mat,e]
  exact (hx.works hy M).ofMatrix_add (hx.works hy N)

lemma mat_zero : hx.mat hy 0 = 0 :=
  map_zero (AddMonoidHom.mk' _ (hx.mat_add hy))

lemma mat_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n m ℤ) :
    hx.mat hy (∑ i ∈ s, f i) = ∑ i ∈ s, hx.mat hy (f i) :=
  map_sum (AddMonoidHom.mk' _ (hx.mat_add hy)) f s

lemma natRel {x' y' : V.α → Wrd V.I}
    (hx' : V.Gray m x') (hy' : V.Gray n y') (s : W.Step V)
    (ex : s.word x = x') (ey : s.word y = y') (M : Matrix n m ℤ) :
    (s.txnToG (.clear _) hx.valid ex).NatRel
      (s.txnToG (.clear _) hy.valid ey) (hx.mat hy M) (hx'.mat hy' M) := by
  subst x' y'
  let w := hx.works hy M
  let v := hx'.works hy' M
  refine Step.Matches.natRelX ?_ w.has v.has rfl rfl
  refine .of_glob w.single v.single (fun i p ℓ => ?_)
  rfl

def col (j : n) : Matrix n Shape.one ℤ :=
  Matrix.of (fun i _ => if i = j then 1 else 0)

abbrev row (j : n) := (col j).transpose

lemma row_col (i j : n) :
    row j * col i = if i = j then 1 else 0 := by
  ext ⟨⟩ ⟨⟩
  by_cases h : i = j <;> simp [h,row,col,Matrix.mul_apply,eq_comm]

lemma col_row :
    ∑ j : n, col j * row j = 1 := by
  ext i j
  simp [row,col,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,eq_comm]

@[instance_reducible] def copies (h : W.Gray .one x) (hy : W.Gray n y) :
    Bipower n (W.XG (.clear _) x) (W.XG (.clear _) y) where
  inc i := h.mat hy (col i)
  pr i := hy.mat h (row i)
  coord i j := by rw [← mat_mul,row_col]; split <;> simp [mat_one,mat_zero]
  total := by simp only [← mat_mul,← mat_sum,col_row,mat_one]

end Gray

namespace Box

/-- Reading an ambient word after cuts. -/
abbrev readAmbient (x : W.Box) :
    Sh W.I W.T (Obj W.vp) ⥤ Obj W.vp :=
  QSlot.functor x.ps ⋙ sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj x.d

lemma additive (x : W.Box) : x.readAmbient.Additive := by
  let F : Sh W.I W.T (Obj W.vp) ⥤ _ := QSlot.functor x.ps
  have : F.Additive := by
    refine ⟨?_⟩
    intro X Y f g
    change QSlot.map x.ps (f+g) = QSlot.map x.ps f + QSlot.map x.ps g
    rw [← cancel_epi (QSlot.π X x.ps), Preadditive.comp_add, QSlot.π_map,QSlot.π_map,
      QSlot.π_map, Preadditive.add_comp]
  change (F ⋙ sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj x.d).Additive
  infer_instance

/-- Change only the ambient word. -/
abbrev dg (b : W.Box) (x : W.α → Wrd W.I) : W.Box := ⟨⟨x,b.ps⟩,b.d⟩

/-- The box at the unit word. -/
abbrev ash (b : W.Box) := b.dg 1

abbrev readMap (b : W.Box) (f : W.XG (.clear _) x ⟶ W.XG (.clear _) y) :
    (b.dg x).sec ⟶ (b.dg y).sec :=
  b.readAmbient.map f

open Skip

lemma readMap_skip {b : W.Box} {b' : V.Box} {x' y' : V.α → Wrd V.I}
    (s : W.Step V)
    (hx : (b.dg x).Blank) (hy : (b.dg y).Blank)
    (hx' : (b'.dg x').Blank) (hy' : (b'.dg y').Blank)
    (ex : s.MatchBox (b.dg x) (b'.dg x')) (ey : s.MatchBox (b.dg y) (b'.dg y'))
    {f g}
    (h : (s.txnToG (.clear _) hx.valid ex.w).NatRel
      (s.txnToG (.clear _) hy.valid ey.w) f g) :
    here (b.readMap f) ≫ₛ s.skip hy hy' ey =
      s.skip hx hx' ex ≫ₛ here (b'.readMap g) := by
  suffices (s.slotTxnG hx hx' ex.toMatchTray).NatRel (s.slotTxnG hy hy' ey.toMatchTray)
      (QSlot.map b.ps f) (QSlot.map b'.ps g) from this.comm_skip ex.d
  apply Txn.natRel_cancel s.rays hy'.pm.toIsWeak (hx.regular.epi_high hx.ambient.conc_high)
    (s.slotTxnG_π hx hx' ex.toMatchTray)
  rw [QSlot.π_map,QSlot.π_map]
  intro t
  rw [Γmap_comp, Γmap_comp, NatTrans.comp_app, NatTrans.comp_app,
    Functor.map_comp_assoc, (s.slotTxnG_π hy hy' ey.toMatchTray).comm, h.comm_assoc]

/-- A gray box. -/
structure Ash (b : W.Box) (n : BSD.Shape) : Prop where
  blank : b.Blank
  scalar : b.ash.Blank
  length : ∀ i, (b.w i).length = 0
  shape : ∀ i, (b.w i).ι = n

namespace Ash
variable {b : W.Box} {b' : V.Box} (a : b.Ash n) (a' : b'.Ash n)
include a

lemma gray : W.Gray n b.w :=
  ⟨a.blank.valid,a.length,a.shape⟩

lemma one : W.Gray .one 1 :=
  ⟨a.scalar.valid,fun _ => rfl,fun _ => rfl⟩

attribute [local instance] additive

def copies : Bipower n b.ash.sec b.sec :=
  (a.one.copies a.gray).map b.readAmbient

lemma skip_inc (s : W.Step V) (e : s.MatchBox b b') (f : s.MatchBox b.ash b'.ash) (j) :
    here (a.copies.inc j) ≫ₛ s.skip a.blank a'.blank e =
      s.skip a.scalar a'.scalar f ≫ₛ here (a'.copies.inc j) :=
  readMap_skip s a.scalar a.blank a'.scalar a'.blank f e
    (a.one.natRel a.gray a'.one a'.gray s f.w e.w (Gray.col j))

lemma skip_pr (s : W.Step V) (e : s.MatchBox b b') (f : s.MatchBox b.ash b'.ash) (j) :
    here (a.copies.pr j) ≫ₛ s.skip a.scalar a'.scalar f =
      s.skip a.blank a'.blank e ≫ₛ here (a'.copies.pr j) :=
  readMap_skip s a.blank a.scalar a'.blank a'.scalar e f
    (a.gray.natRel a.one a'.gray a'.one s e.w f.w (Gray.row j))

lemma send_step (s : W.Step V) (e : s.MatchBox b b')
    {i : V.α} {X Y : Dress C}
    (hx : b.ash.Sees (s.r i) X) (hy : b.Sees (s.r i) Y)
    (hx' : b'.ash.Sees i X) (hy' : b'.Sees i Y) :
    hx.copies hy a.copies = hx'.copies hy' a'.copies := by
  have f : s.MatchBox b.ash b'.ash :=
    ⟨⟨rfl,e.ps⟩,e.d⟩
  exact Bipower.ext
    (funext fun j => hx.send_step s hy hx' hy' f e (a.skip_inc a' s e f j))
    (funext fun j => hy.send_step s hx hy' hx' e f (a.skip_pr a' s e f j))

end Ash
end Box
end BSD.P4.WX
end

/-!
# Sharp tints

A word of positive length is used only on light budgets; here we can
select universal gauges by the score method (`DayTint`). At length
zero we must accommodate all scales. Start with the prescribed sharp
scalar gauge (unit word). Split off copies by the gray coefficient
operations. Literalize this splitting at minimal windows pointwise;
the literalization transfers along steps and hence becomes strict at
*every* budget at which the family forms a shot.
-/

@[expose] public noncomputable section
namespace BSD.P4

variable {C : Context} {n : Shape}

namespace Pebble

abbrev ash (p : Pebble C) : Pebble C :=
  ⟨p.X.tag 1,p.valid.tag _,p.leaves,p.v,p.k,p.l⟩

/-- Gray word of a given shape. -/
structure Gray (p : Pebble C) (n : Shape) : Prop where
  length : p.coeff.length = 0
  shape : p.coeff.ι = n

end Pebble

namespace WX.Shot
variable {W V : WX C} (s : W.Shot)

/-- Change to unit coefficient. -/
@[instance_reducible] def ash : W.Shot where
  X i := (s.X i).tag 1
  root := s.root
  lays :=
    have g := s.lays.geo
    ⟨.make ⟨g.bases,g.edges,.const ..,g.scale,g.inv_scale⟩
      (fun i => (s.lays.valid i).tag _) (.inr fun _ => rfl) s.lays.axes,
      s.lays.root, s.lays.leaves⟩
  v := s.v
  k := s.k
  l := s.l

lemma ashBox : s.ash.box = s.box.ash := rfl

lemma ashCap : s.box.ash.Captures (fun i => (s.peek i).ash.portrait) :=
  s.ash.captures_portraits

lemma ashStrict : s.ashCap.Strict := (s.ash.lit_portraits (fun _ => rfl)).choose_spec

lemma sees {i D} (w : (s.peek i).Wears D) : s.box.Sees i D :=
  ⟨s.sound.blank, w.valid, w.support.le.trans (s.lays.axes i), (s.addr i).trans w.cell.symm⟩

namespace Smog

/-- A gray shot at fixed shape. -/
abbrev Static (s : W.Shot) (n : Shape) :=
  ∀ i, (s.peek i).Gray n

variable {s} (g : Static s n)

include g

lemma ash : s.box.Ash n where
  blank := s.sound.blank
  scalar := s.ashCap.sound.blank
  length i := (WW.length_reaxis _ _).trans (g i).length
  shape i := (g i).shape

/-- At a point, sharp literal coordinates. -/
def Crisp (i : W.α) (D : Dress C) : Prop :=
  ∃ w : (s.peek i).Wears D, ((s.ashCap.sees i).copies (s.sees w) (ash g).copies).Literal

lemma exact {d} (h : ∀ i, Crisp g i (d i)) : s.Exact d :=
  ⟨fun i => (h i).choose, s.ashCap.strict_copies (ash g).copies _
    (fun i => (h i).choose_spec) s.ashStrict⟩

lemma exists_crisp (i) (e : W.support i = C.model.spread (s.peek i).axes) :
    ∃ D, Crisp g i D := by
  have w := (s.peek i).wears
  obtain ⟨D,hD,k,t,l⟩ := (s.ashCap.sees i).exists_literal
    (ash g).copies (s.sees w) (w.support ▸ e)
  exact ⟨D,⟨t.valid,hD.trans w.cell,k.trans w.support⟩,l⟩

lemma of_point (i : W.α) (hu : (s.peek i).Unary)
    {D} (hp : Crisp (s := ((s.peek i).solo_point hu).shot)
      (fun _ => g i) () D) :
    Crisp g i D := by
  let s₀ := ((s.peek i).solo_point hu).shot
  let r : Unit → W.α := fun _ => i
  let s' := s.narrow r
  let t := W.pullStep r _ .rfl
  let V := Pebble.window (Log.Budget.basic (0 : Unit → ℝ)) (fun _ => s.peek i)
  let U := W.pull r (W.b.comp r)
  let e : V.I ↪ U.I := ⟨fun _ => s.root,fun _ _ _ => Subsingleton.elim (α := Unit) ..⟩
  have sub : (V.B ()).Sub e (U.B ()) := by
    refine ⟨U.spread_subset () (s := Set.range (s.peek i).single) ?_, ?_⟩
    · intro x hx
      obtain ⟨_,rfl⟩ := hx
      exact ⟨s.root,s.lays.root i⟩
    · exact fun _ => s.lays.root i
  let u : V.Step U := ⟨id,e,fun _ => sub,Log.Budget.linLe_finite (ι := Unit) ..⟩
  obtain ⟨w,l⟩ := hp
  have g₀ : Static s₀ n := fun _ => g i
  have g' : Static s' n := fun _ => g i
  have e₀ := (ash g₀).send_step (ash g') u (s₀.along u fun _ => rfl)
    (s₀.ashCap.sees ()) (s₀.sees w) (s'.ashCap.sees ()) (s'.sees w)
  have e₁ := (ash g).send_step (ash g') t (s.along t fun _ => rfl)
    (s.ashCap.sees i) (s.sees (i := i) w) (s'.ashCap.sees ()) (s'.sees w)
  refine ⟨w, ?_⟩
  exact (congrArg Bipower.Literal (e₀.trans e₁.symm)).mp l

end Smog
end WX.Shot

namespace Pebble
open WX.Shot.Smog

structure Palette (p : Pebble C) (D : Dress C) : Prop where
  gray (hu : p.Unary) {m : Shape} (gray : p.Gray m) :
    Crisp (s := (p.solo_point hu).shot) (fun _ => gray) () D
  day (pos : p.coeff.length ≠ 0) : Day.tints C p = D

lemma palette (p : Pebble C) : ∃ D, p.Palette D := by
  by_cases h : p.Unary ∧ p.coeff.length = 0
  · obtain ⟨hu,l⟩ := h
    let s := p.solo_point hu
    have g : Static s.shot p.coeff.ι := fun _ => ⟨l,rfl⟩
    obtain ⟨D,c⟩ := exists_crisp g () (congrArg C.model.spread (s.axes ()).symm)
    exact ⟨D,fun _ _ gray => gray.shape ▸ c,fun pos => (pos l).elim⟩
  · exact ⟨_,fun u _ gray => (h ⟨u,gray.length⟩).elim, fun _ => rfl⟩

end Pebble

namespace WX.Shot

variable {W : WX C} (s : W.Shot) {d : Tints C} (hd : ∀ p, Pebble.Palette p (d p))
include hd

lemma palette_fixed (u : s.Unary) (z : WW Unit) (e : ∀ i, (s.X i).coeff.bare = z) :
    s.Exact (fun i => d (s.peek i)) := by
  have shape (i) : (s.peek i).coeff.ι = z.ι := congrArg WW.ι (e i)
  have len (i) : (s.X i).coeff.length = z.length := by rw [← e i]; simp
  by_cases h : ∀ i, (s.X i).coeff.length = 0
  · exact Smog.exact (s := s) (fun i => ⟨h i,shape i⟩)
      (fun i => Smog.of_point _ i (u i) ((hd _).gray (u i) _))
  · have l := s.lays.weight.resolve_right h
    have pos (i) : (s.peek i).coeff.length ≠ 0 :=
      fun hi => h fun j => (len j).trans ((len i).symm.trans hi)
    rw [← funext (fun i => (hd (s.peek i)).day (pos i))]
    exact s.day u l

lemma palette (u : s.Unary) : s.Exact (fun i => d (s.peek i)) :=
  s.exact_fix _ s.lays.geo.coeff.bare (fun _ r => (s.narrow r).palette_fixed hd (fun _ => u _))

end WX.Shot

lemma Tints.sharp_from_palette (C : Context) : ∃ d : Tints C, d.Sharp := by
  choose d h using (fun p : Pebble C => p.palette)
  exact ⟨d,fun s u _ => s.palette h u⟩

end BSD.P4

end
end OAI.NumberTheory.BirchSwinnertonDyer
