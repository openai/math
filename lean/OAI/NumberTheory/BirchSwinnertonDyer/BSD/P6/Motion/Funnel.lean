module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stylus.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# The jet funnel

For the transport test, take finite jets of moment-category arrows.
The jets are *one* real coefficient matrix obtained by multiplying
on the truncated jet space after stylus change of variables. This
gives an additive functor to a hard-precision vertex category whenever
the precision is small compared to soft precision. Pulling back the
edge bimodule along this functor gives the jet equivariance test.

For constant-series matrices this amounts to repetition;
`Funnel.embed` below is the corresponding morphism of bimodules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.Motion

open P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I J D : Type}

namespace Stylus
variable (O : Stylus J)

section
variable (x : ℂ) (b : Bool) (n : ℕ)

theorem twine_const_apply (a : End W) (i j : JetIx n) :
    twine x b n (Formal.const a) i j =
      a * (1 : Matrix (JetIx n) (JetIx n) (End W)) i j := by
  rw [twine_const, Matrix.diagonal_apply, Matrix.one_apply]
  split
  · exact (mul_one a).symm
  · exact (mul_zero a).symm

variable [CostLinear ℝ C] {a d : End (Formal.of W)}

theorem twine_sub (ha : IsEntire a) (hd : IsEntire d) :
    twine x b n (a-d) = twine x b n a - twine x b n d := by
  apply eq_sub_of_add_eq
  exact (twine_add _ _ _ (ha.sub hd) hd).symm.trans
    (congrArg (twine x b n) (sub_add_cancel a d))

theorem twine_sum {ι : Type} {f : ι → End (Formal.of W)} (h : ∀ i, IsEntire (f i))
    (s : Finset ι) :
    twine x b n (∑ i ∈ s, f i) = ∑ i ∈ s, twine x b n (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa using! twine_const x b n (0 : W ⟶ W)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact twine_add _ _ _ (h i) (IsEntire.sum (fun i _ => h i))

theorem twine_mul_const_apply (ha : IsEntire a) (k : End W) (hk : IsEntire (Formal.const k))
    (i j : JetIx n) :
    twine x b n (a * (show End (Formal.of W) from Formal.const k)) i j =
      twine x b n a i j * k := by
  rw [twine_mul _ _ _ ha hk, twine_const]
  exact Matrix.mul_diagonal _ _ _ _

theorem twine_const_mul_apply (ha : IsEntire a) (k : End W) (hk : IsEntire (Formal.const k))
    (i j : JetIx n) :
    twine x b n ((show End (Formal.of W) from Formal.const k) * a) i j =
      k * twine x b n a i j := by
  rw [twine_mul _ _ _ hk ha, twine_const]
  exact Matrix.diagonal_mul _ _ _ _

end

abbrev shape (j : J) : Log.Shape := .of (JetIx (O.order j))

abbrev format (f : J × D → I) (m : I → Log.Shape) (p : J × D) :=
  m (f p) * O.shape p.1

@[instance_reducible]
def mf (f : J × D → I) {m n} (a : PMMF W m n) :
    MF (fun _ => End W) (O.format f m) (O.format f n) :=
  fun p => .of fun i j => O.block p.1 (a (f p) i.1 j.1) i.2 j.2

end Stylus

/-- Parameters allowing the jet funnel. -/
structure Funnel (M : PMBase W I) (f : J × D → I) (O : Stylus J) (A : Base W J) : Prop where
  poly : Poly (fun p => A.u p.1) (fun p => M.u (f p))
  neg : Poly (fun p => A.u p.1) (fun p => M.neg (f p))
  pos : Poly (fun p => A.u p.1) (fun p => M.pos (f p))
  prec : ∀ c : ℝ, 0 < c → ∃ b : ℝ, ∀ p, A.prec p.1 ≤ c * M.prec (f p) + b
  support : ∀ p, M.S (f p) ≤ A.S
  closed : IsClosed (A.S : Set (End W))
  tame : O.Tame A.u
  positive : O.bend = true → ∀ p, M.neg (f p) = 0
  strict : A.strict = false

namespace Base

abbrev scalar (A : Base W J) := A.withSupport ⊥

omit [CostCat C] in
theorem scalarRight (A : Base W J) : A.External A.scalar A := by
  refine ⟨.refl A, A.scalar.changeSupport (S := A.S) bot_le, ?_⟩
  rintro a _ b hb
  obtain ⟨x,rfl⟩ := hb
  exact (Algebra.commutes x a).symm

end Base

namespace Funnel

variable {M : PMBase W I} {A : Base W J} {f : J × D → I} {O : Stylus J}
variable (F : Funnel M f O A)
include F

lemma size : A.Static O.shape := by
  unfold Base.Static MSize ScaledMSize
  simp only [scale_zero, div_one]
  change Moderate _ (fun j => (Fintype.card (Fin (O.order j) × Bool) : ℝ))
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact F.tame.order.mul (.const _ _)

/-- On hard coefficients, ordinary reindexing. -/
theorem reindex : Reindex M.arch.ctrl f (A.arch D).ctrl := by
  have eq : Poly (A.arch D).u (fun _ => scale 0 / scale 0) := Poly.const ..
  refine (M.arch.rePull f).trans ((M.arch.pull f).weakenScaled (A.arch D)
    F.poly eq eq (fun p => F.support p) ?_)
  intro _
  obtain ⟨b,hb⟩ := F.prec 1 zero_lt_one
  refine ⟨F.strict, _, Poly.const _ b, fun p => ?_⟩
  simpa using hb p

variable {m k n : I → Log.Shape}

theorem size_format (hm : M.Size m) : (A.arch D).Size (O.format f m) :=
  ScaledMSize.mul (m := fun p => m (f p)) (F.poly.trans (hm.pull f)) (F.size.pull Prod.fst)

variable [CostLinear ℝ C]
variable {a b : PMMF W m n}

omit F in
theorem entire (M : PMBase W I) (ha : M.Good a) (i x y) :
    IsEntire (a i x y) := by
  obtain ⟨_, _, h⟩ := ha.wt
  exact PMWeight.isEntire h ⟨i,x,y⟩

theorem weight {w : I → ℝ} (ha : PMBase.Envelope M.u M.neg M.pos w a) :
    MWeight (A.arch D).u (fun p => w (f p)) (O.mf f a) := by
  obtain ⟨v, _, h⟩ := ha
  let K := Σ p, (O.format f m p) × (O.format f n p)
  have h' := (h.entryAt (fun k : K => f k.1) (fun k => k.2.1.1) (fun k => k.2.2.1)).mono
    (F.poly.comp Sigma.fst)
  refine (F.tame.pull (fun k : K => k.1.1)).weight
    ((Poly.const _ (-v)).mul (F.neg.comp Sigma.fst)) ((Poly.const _ v).mul (F.pos.comp Sigma.fst))
    ?_ h' (fun k => k.2.1.2) (fun k => k.2.2.2)
  intro hb k
  rw [F.positive hb k.1, mul_zero]

theorem good (ha : M.Good a) : (A.arch D).Good (O.mf f a) := by
  refine ⟨F.size_format ha.row, F.size_format ha.col, fun p x y => ?_, F.weight ha.wt⟩
  exact Stylus.twine_mem _ _ _ (entire M ha (f p) x.1 y.1) A.S.toSubmodule F.closed
    (fun l => F.support p (ha.mem (f p) x.1 y.1 l)) x.2 y.2

theorem small (ha : M.Small a) : (A.arch D).Small (O.mf f a) := by
  refine ⟨F.good ha.good, ?_, fun hs => by cases F.strict.symm.trans hs⟩
  obtain ⟨c,hc,h⟩ := ha.wt
  obtain ⟨b,hb⟩ := F.prec c hc
  refine ScaledWeight.of_le_add (F.weight h) (Poly.const _ b) ?_
  intro k
  change -c * M.prec (f k.1) ≤ -A.prec k.1.1 + b
  linarith [hb k.1]

omit F in
theorem sub (O : Stylus J) (f : J × D → I) (ha : M.Good a) (hb : M.Good b) :
    O.mf f (a-b) = O.mf f a - O.mf f b :=
  MF.ext fun p => Matrix.ext fun i j => Matrix.ext_iff.mpr
    (Stylus.twine_sub _ _ _ (entire M ha (f p) i.1 j.1) (entire M hb (f p) i.1 j.1)) i.2 j.2

omit F in
theorem mul (O : Stylus J) (f : J × D → I) {b : PMMF W n k}
    (ha : M.Good a) (hb : M.Good b) :
    O.mf f (a*b) = O.mf f a * O.mf f b := by
  ext p i j
  change Stylus.twine (O.x _) O.bend _ ((a (f p)*b (f p)) i.1 j.1) i.2 j.2 =
    (O.mf f a p * O.mf f b p) i j
  erw [Matrix.mul_apply, Stylus.twine_sum _ _ _ (fun z =>
    show IsEntire (a (f p) i.1 z * b (f p) z j.1) from
    (entire M hb (f p) z j.1).comp (entire M ha (f p) i.1 z)), Matrix.sum_apply]
  erw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Stylus.twine_mul _ _ _ (entire M ha _ _ z) (entire M hb _ z _)]
  rfl

abbrev transform : Transform M.ctrl (A.arch D).ctrl where
  shape := O.format f
  map := O.mf f
  map_good := F.good
  map_small := F.small
  map_sub ha hb := .of_eq (F.good ha).row (F.good ha).col (sub O f ha hb)
  map_mul ha hb := .of_eq (F.good ha).row (F.good hb).col (mul O f ha hb)

/-- The additive functor looking at jets. -/
abbrev window : M.Cat ⥤ A.Cat D := F.transform.functor

/-- Funnel preserves relabeling. -/
def relabel {X Y : M.Cat} (r : Log.Proj.Relabel X Y) :
    Log.Proj.Relabel (F.window.obj X) (F.window.obj Y) where
  e p := Equiv.prodCongr (r.e (f p)) (Equiv.refl _)
  natural p x y := congrArg
    (fun z : End (Formal.of W) => O.block p.1 z x.2 y.2)
    (r.natural (f p) x.1 y.1)

theorem relabel_hom {X Y : M.Cat} (r : Log.Proj.Relabel X Y) :
    F.window.map r.hom = (F.relabel r).hom :=
  F.transform.map_arrow r.rep

omit [CostLinear ℝ C] in
abbrev shutter : A.scalar.Cat D := A.scalar.free D F.size

/-- The funnel on a static object is repetition by `O.shape`. -/
def focus (X : M.arch.Cat) :
    Log.Proj.Relabel
      ((A.scalarRight.kron D).obj (F.reindex.functor.obj X) F.shutter)
      (F.window.obj (M.static.functor.obj X)) where
  e _ := Equiv.refl _
  natural p x y := Stylus.twine_const_apply _ _ _
    (X.e (f p) x.1 y.1) x.2 y.2

@[reassoc]
theorem focus_natural {X Y : M.arch.Cat} (g : X ⟶ Y) :
    (A.scalarRight.kron D).map (F.reindex.functor.map g) (𝟙 _) ≫ (F.focus Y).hom =
      (F.focus X).hom ≫ F.window.map (M.static.functor.map g) := by
  induction g using Log.Proj.Hom.induction
  rename_i g
  rw [Log.Proj.id_eq, Reindex.map_arrow, Kronecker.map_arrow, Transform.map_arrow, Transform.map_arrow]
  apply Log.Proj.Relabel.square
  exact fun p x y => Stylus.twine_const_apply _ _ _ (g.mat (f p) x.1 y.1) x.2 y.2

variable (G : EdgeKit W D)

/-- Edge bimodule for testing equivariance of moment matrices. -/
abbrev jet : Bimod M.Cat := (G.edge A).pull F.window

/-- Edge bimodule for testing equivariance before embedding constants. -/
abbrev plain : Bimod M.arch.Cat := (G.edge A).pull F.reindex.functor

variable {X Y : M.arch.Cat}

/-- Embedding constants on edge actions. -/
@[instance_reducible]
def embed : Bimod.Map (F.plain G) (F.jet G) M.static.functor where
  edge {X Y} a := (G.edge A).relabel (F.focus X).iso (F.focus Y).iso
    ((G.tensor A.scalarRight).edge a (G.std A.scalar F.size))
  add _ _ := by rw [Bimod.Map₂.add_left, map_add]
  pre {X Y Z} g a := by
    have h := (G.tensor A.scalarRight).pre (F.reindex.functor.map g) a
      (𝟙 _) (G.std A.scalar F.size)
    rw [Bimod.id_pre] at h
    exact (congrArg _ h).trans ((G.edge A).relabel_pre (F.focus X).iso (F.focus Y).iso
      (F.focus Z).iso (F.focus_natural g) _)
  post {X Y Z} a g := by
    have h := (G.tensor A.scalarRight).post a (F.reindex.functor.map g)
      (G.std A.scalar F.size) (𝟙 _)
    rw [Bimod.post_id] at h
    exact (congrArg _ h).trans ((G.edge A).relabel_post (F.focus X).iso (F.focus Y).iso
      (F.focus Z).iso (F.focus_natural g) _)

theorem focus_square (a : (F.plain G).Hom X Y) :
    (G.edge A).Square ((G.tensor A.scalarRight).edge a (G.std A.scalar F.size))
      ((F.embed G).edge a) (F.focus X).hom (F.focus Y).hom :=
  (G.edge A).square_relabel (F.focus X).iso (F.focus Y).iso _

theorem focus_permute (X : M.arch.Cat) :
    (F.focus X).permute = 𝟙 _ := by
  have hi : ∀ m : J × D → Log.Shape,
      MF.insert (m := m) (fun _ => End W) (fun _ x => x) = 1 := by
    intro m; ext; simp [Matrix.one_apply, eq_comm]
  exact FMat.Hom.ext (hi _)

/-- On underlying free shapes the embedding is literally tensor with mask. -/
theorem embed_val (a : (F.plain G).Hom X Y) :
    ((F.embed G).edge a).val = (G.tensorRaw A.scalarRight).edge a.val (G.mask A.scalar F.size) := by
  have h := ((G.raw A).square_relabel_iff ..).mp (F.focus_square G a)
  erw [focus_permute, focus_permute, Bimod.square_id_iff] at h
  exact h.symm

end Funnel

namespace Funnel

variable [CostLinear ℝ C] {M : PMBase W I} {A : Base W J} {O : Stylus J}

section Rebase
variable {K : Type} {N : PMBase W K} {f : J × D → K} {g : K → I}
variable (F : Funnel M (fun p => g (f p)) O A) (H : Funnel N f O A)
variable (G : EdgeKit W D)

/-- Compatibility with reindexing in PM. -/
theorem rebase_map (r : Reindex M.ctrl g N.ctrl) {X Y : M.Cat} (a : X ⟶ Y) :
    H.window.map (r.functor.map a) = F.window.map a := by
  induction a using Log.Proj.Hom.induction
  rfl

@[instance_reducible]
def rebase (r : Reindex M.ctrl g N.ctrl) :
    Bimod.Map (F.jet G) (H.jet G) r.functor where
  edge a := a
  add _ _ := rfl
  pre q a := congrArg (fun h => (G.edge A).pre h a) (F.rebase_map H r q).symm
  post a q := congrArg ((G.edge A).post a) (F.rebase_map H r q).symm

@[instance_reducible]
def rebasePlain (k : Reindex M.arch.ctrl g N.arch.ctrl) :
    Bimod.Map (F.plain G) (H.plain G) k.functor where
  edge a := a
  add _ _ := rfl
  pre q a := congrArg (fun h => (G.edge A).pre h a) (k.map_map H.reindex q).symm
  post a q := congrArg ((G.edge A).post a) (k.map_map H.reindex q).symm

theorem rebase_embed (r : Reindex M.ctrl g N.ctrl) (k : Reindex M.arch.ctrl g N.arch.ctrl)
    {X Y} (a : (F.plain G).Hom X Y) :
    (F.rebase H G r).edge ((F.embed G).edge a) =
      (H.embed G).edge ((F.rebasePlain H G k).edge a) := rfl

theorem rebase_square_iff (r : Reindex M.ctrl g N.ctrl) {X Y X' Y'}
    (a : (F.jet G).Hom X Y) (b : (F.jet G).Hom X' Y') (x : X ⟶ X') (y : Y ⟶ Y') :
    (H.jet G).Square ((F.rebase H G r).edge a) ((F.rebase H G r).edge b)
      (r.functor.map x) (r.functor.map y) ↔
      (F.jet G).Square a b x y := by
  rw [Bimod.Square, ← Bimod.Map.pre, ← Bimod.Map.post]
  rfl

end Rebase

section Change
variable {K : Type} {B : Base W K} {f : J × D → I} {g : K → J}
variable (F : Funnel M f O A) (H : Funnel M (fun p => f (row g p)) (O.pull g) B)
variable (G : EdgeKit W D) (r : A.Change g B)

/-- Compatibility with change of test. -/
theorem change_map {X Y : M.Cat} (q : X ⟶ Y) :
    (r.reindex D).functor.map (F.window.map q) = H.window.map q := by
  induction q using Log.Proj.Hom.induction
  rw [Transform.map_arrow, Transform.map_arrow, Reindex.map_arrow]
  rfl

@[instance_reducible]
def change (r : A.Change g B) : Bimod.Map (F.jet G) (H.jet G) (𝟭 _) where
  edge := (G.pull r).edge
  add := (G.pull r).add
  pre q a := ((G.pull r).pre ..).trans (by rw [F.change_map H r]; rfl)
  post a q := ((G.pull r).post ..).trans (by rw [F.change_map H r]; rfl)

@[instance_reducible]
def changePlain (r : A.Change g B) : Bimod.Map (F.plain G) (H.plain G) (𝟭 _) where
  edge := (G.pull r).edge
  add := (G.pull r).add
  pre q a := ((G.pull r).pre ..).trans (by rw [F.reindex.map_map (r.reindex D) q]; rfl)
  post a q := ((G.pull r).post ..).trans (by rw [F.reindex.map_map (r.reindex D) q]; rfl)

theorem change_embed {X Y} (a : (F.plain G).Hom X Y) :
    (F.change H G r).edge ((F.embed G).edge a) =
      (H.embed G).edge ((F.changePlain H G r).edge a) := by
  let s : A.scalar.Change g B.scalar := ⟨r.poly, le_rfl, r.precision⟩
  apply Subtype.ext
  change (G.pullRaw r).edge ((F.embed G).edge a).val =
    ((H.embed G).edge ((F.changePlain H G r).edge a)).val
  rw [F.embed_val, H.embed_val]
  refine (G.pullRaw_tensor A.scalarRight B.scalarRight r s r
    a.val (G.mask A.scalar F.size)).trans ?_
  rw [G.pullMask]
  rfl

end Change

end Funnel
end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
