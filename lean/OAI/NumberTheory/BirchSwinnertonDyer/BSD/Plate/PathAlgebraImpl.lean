module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Duel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW.Interpret
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth

/-!
# Path operations via the bar and the interval test
-/

@[expose] public noncomputable section

/-! ## Tensor products of path pairing tests -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open scoped TensorProduct

namespace Cord
open Function

variable {G : Mesh}

variable {A B X Y Z : Cord G}

lemma Window.tensor {f g} (hf : A.Window X f) (hg : B.Window Y g) :
    ∃ k, (A.tensor B).Window (X.tensor Y) k ∧
      ∀ v a b x y, k v (a ⊗ₜ[ℚ] b) (x ⊗ₜ[ℚ] y) = f v a x * g v b y := by
  refine ⟨_, ⟨?_, (((over_dualTensorHom A B.dual).trans (over_lift A B (unit _))).comp
    (hf.pair.flip.curry.tensor hg.pair.flip.curry)).uncurry.flip⟩, ?_⟩
  · intro v x y e
    have inj := ((dualTensorHomEquiv ℚ (A v) (B.dual v)).trans
      (TensorProduct.lift.equiv (.id ℚ) (A v) (B v) ((unit G) v))).injective
    exact TensorProduct.map_injective_of_flat_flat _ _ (hf.right v) (hg.right v) (inj e)
  · intro v a b x y
    change (TensorProduct.lift.equiv (.id ℚ) (A v) (B v) ℚ)
      (dualTensorHomEquiv ℚ (A v) (Module.Dual ℚ (B v))
        (TensorProduct.map (f v).flip (g v).flip (x ⊗ₜ[ℚ] y))) (a ⊗ₜ[ℚ] b) = _
    rw [TensorProduct.map_tmul, TensorProduct.lift.equiv_apply,
      dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply]
    rfl

lemma Window.across {f} (hf : A.Window X f) {i} (h : A.Hom Z i)
    (hi : ∀ v, Bijective (i v)) :
    ∃ k, Z.Window X k ∧ ∀ v a, k v (i v a) = f v a := by
  let e v := LinearEquiv.ofBijective (i v) (hi v)
  have he : A.Over Z e := h
  refine ⟨_, ⟨?_, hf.pair.pre he.symm⟩, ?_⟩
  · intro v x y p
    apply hf.right v
    apply LinearMap.ext
    intro a
    obtain ⟨z,rfl⟩ := (e v).symm.surjective a
    exact LinearMap.congr_fun p z
  · exact fun v a => congrArg (f v) ((e v).symm_apply_apply a)

end Cord
end BSD.Plate

/-! ## Interval tests in generic AW syntax -/

namespace BSD.Plate
open CategoryTheory

namespace Bar.AW
open Common TruncPath Function Sing
open scoped Common.Analytic unitInterval TensorProduct
variable {k V : Type} [Field k]

structure Scene (k V : Type) [Field k] where
  X : QP k
  x : X.Seat
  y : X.Seat
  z : X.Seat
  b : V → k →+* Qbar

abbrev arena := TopCat.of I
def half : I := ⟨1/2, by constructor <;> norm_num⟩
abbrev deck := top arena (0 : I) half (1 : I)

namespace Scene
variable (s : Scene k V)

abbrev sit := alg s.X s.x s.y s.z
abbrev view (v : V) := Reader.seq s.sit (QP.ptFunctor (arch (s.b v)))

structure Cut (v : V) where
  f : arena ⟶ s.X.pt (arch (s.b v))
  hx : f (0 : I) = s.x.tip _
  hy : f half = s.y.tip _
  hz : f (1 : I) = s.z.tip _

abbrev pad := One ⟶ Space
abbrev place (a : pad) : arena := deck.map a ()
abbrev point (v : V) (a : pad) : s.X.pt (arch (s.b v)) := s.view v |>.map a ()

local instance : ContractibleSpace arena := contractible_I

namespace Cut

variable {s} {v : V} (c : s.Cut v) (a b z : pad)

abbrev test : deck ⟶ s.view v := through c.f c.hx c.hy c.hz

lemma eq : c.f (place a) = s.point v a :=
  congrArg (fun (f : deck.obj One ⟶ _) => f ()) (c.test.naturality a)

def step : PathQ (s.point v a) (s.point v b) :=
  ((PathQ.some (place a) (place b)).push c.f.hom.continuous).cast
    (c.eq a).symm (c.eq b).symm

open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

lemma step_trans : (c.step a b).trans (c.step b z) = c.step a z := by
  have key {X : TopCat.{0}} {i j k x y z : X} (p : PathQ x y) (q : PathQ y z)
      (hx : i = x) (hy : j = y) (hz : k = z) :
      (p.cast hx hy).trans (q.cast hy hz) = (p.trans q).cast hx hz := by
    induction p using Path.Homotopic.Quotient.ind; induction q using Path.Homotopic.Quotient.ind; rfl
  unfold step
  rw [key, ← PathQ.push_trans, Subsingleton.elim ((PathQ.some _ _).trans _) (PathQ.some _ _)]

lemma step_refl : c.step a a = PathQ.refl _ := by
  let p := c.step a a
  calc
    p = p.trans (p.trans p.symm) := by rw [trans_symm, trans_refl]
    _ = _ := by rw [← trans_assoc, c.step_trans, trans_symm]

lemma step_symm : (c.step a b).symm = c.step b a := by
  rw [← trans_refl (c.step a b).symm, ← c.step_refl, ← c.step_trans a b a, ← trans_assoc,
    symm_trans, refl_trans]

lemma step_eq (p : Path (s.point v a) (s.point v b)) (q : Path (place a) (place b))
    (h : ∀ t, c.f (q t) = p t) :
    c.step a b = PathQ.mk p := by
  unfold step
  rw [Subsingleton.elim (PathQ.some _ _) (PathQ.mk q), PathQ.push_mk, ← mk_cast]
  exact congrArg _ (Path.ext (funext h))

end Cut

def first : Path (0:I) half where
  toFun t := ⟨t/2, by constructor <;> linarith [t.prop.1,t.prop.2]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by change 0/2 = (0:ℝ); norm_num)
  target' := rfl

lemma covers {v : V} (p : PathQ (s.point v start) (s.point v mid))
    (q : PathQ (s.point v mid) (s.point v last)) :
    ∃ c : s.Cut v, c.step start mid = p ∧ c.step mid last = q := by
  induction p using Path.Homotopic.Quotient.ind with | _ p =>
  induction q using Path.Homotopic.Quotient.ind with | _ q =>
  have left (t) : (p.trans q) (first t) = p t := by
    have ht : (first t:ℝ) ≤ 1/2 := (div_le_div_of_nonneg_right t.prop.2 (by norm_num))
    rw [Path.trans_apply, _root_.dite_eq_left ht]
    apply congrArg p
    exact Subtype.ext (show 2 * ((t:ℝ)/2) = t by ring)
  let c : s.Cut v := {
    f := TopCat.ofHom (p.trans q).toContinuousMap
    hx := (p.trans q).source
    hy := (left 1).trans p.target
    hz := (p.trans q).target
  }
  have e := c.step_eq start mid p first left
  have r := c.step_eq start last (p.trans q) Path.id (fun _ => rfl)
  refine ⟨c,e,?_⟩
  rw [← c.step_trans mid start, ← c.step_symm, e, r, Path.Homotopic.Quotient.mk_trans]
  simp [← Path.Homotopic.Quotient.trans_assoc]

open Set in
lemma garden : Rose arena where
  metrizable := inferInstanceAs (TopologicalSpace.MetrizableSpace I)
  connected := inferInstance
  bouquet := by
    have : ContractibleSpace (univ : Set arena) := (Homeomorph.Set.univ _).contractibleSpace
    have h : IsBeaded (univ : Set arena) := .singleton isOpen_univ
    exact ⟨univ,univ,h,h,by rwa [inter_univ], union_univ _⟩

lemma deckFT' {A : Kind} (p : A.Poly) : Sing.FiniteType (A.obj arena) := by
  induction p with
  | unit => exact Sing.FiniteType.subsingleton Unit
  | arg => exact garden.bouquet.finiteType
  | prod _ _ ih ij => exact ih.prod ij

lemma deckFT (D : Dia Ctx) : (D.map deck).FiniteType := fun i => deckFT' (D.X i).poly
lemma deckOk : ProdCat.Preserves deck := preserves_top _ _ _ _

lemma viewOk (v : V) : ProdCat.Preserves (s.view v) := by
  exact ProdCat.Preserves.comp (preserves_alg _ _ _ _) (QP.preserves_ptFunctor _)

end Scene
end Bar.AW
end BSD.Plate

/-! ## The interval test for operations -/

namespace BSD.Plate
open CategoryTheory

namespace Bar.AW
open Common TruncPath Function Sing
open scoped Common.Analytic unitInterval TensorProduct
variable {k V : Type} [Field k]

namespace Scene
variable (s : Scene k V)

abbrev tape (D : Dia Ctx) := (D.map s.sit).cord s.b
abbrev ink {D : Dia Ctx} (u : D ⟶ᵈ dot) :=
  (u.map deck).B ℚ (bOne (deck.obj One) ℚ)

/-- A family of proposed readings of interval paths/cuts, into a cord
accompanied by a bar gadget. The compatibility test uses pullback to
the interval. -/
def Play {D : Dia Ctx} (u : D ⟶ᵈ dot) (X : Cord (Mesh.geo s.b))
    (a : ∀ v, s.Cut v → X v) : Prop :=
  ink u ≠ 0 ∧ ∃ r, (s.tape D).Window X r ∧
    ∀ v (c : s.Cut v) w,
      (D.nat c.test).B ℚ w = r v w (a v c) • ink u

namespace Play

variable {s} {D E : Dia Ctx} {X Y : Cord (Mesh.geo s.b)}
    {u : D ⟶ᵈ dot} {v : E ⟶ᵈ dot}
    {a : ∀ i, s.Cut i → X i} {b : ∀ i, s.Cut i → Y i}

lemma hom (ha : s.Play u X a) (hb : s.Play v Y b)
    (g : ∀ i, X i →ₗ[ℚ] Y i)
    (syntax_arrow : ∃ f : D ⟶ᵈ E, f ≫ᵈ v = u)
    (ext : ∀ i (l r : X i →ₗ[ℚ] ℚ), (∀ c, l (a i c) = r (a i c)) → l = r)
    (hg : ∀ i c, g i (a i c) = b i c) :
    X.Hom Y g := by
  obtain ⟨hu,r,hr,er⟩ := ha
  obtain ⟨-,t,ht,et⟩ := hb
  obtain ⟨f,hf⟩ := syntax_arrow
  have h : (f.map deck).B ℚ (ink v) = ink u := by
    unfold ink
    rw [← postB, ← Dia.Hom.map_post, hf]
  apply ht.mate hr ((f.map s.sit).cord_B _)
  intro i w x
  apply LinearMap.congr_fun (ext i (r i ((f.map (s.view i)).B ℚ w)) (t i w ∘ₗ g i) ?_) x
  intro c
  rw [LinearMap.comp_apply, hg]
  apply smul_left_injective ℚ hu
  beta_reduce
  rw [← er, ← postB, ← Dia.naturality₀, postB, et, map_rat_smul, h]

lemma ink_tensor :
    ink (u.tensor v ≫ᵈ merge) = D.cupAlong E deck ℚ (ink u) (ink v) := by
  have e : dot.cupAlong dot deck ℚ (bOne (deck.obj One) ℚ) (bOne (deck.obj One) ℚ) =
      (merge.map deck).B ℚ (bOne (deck.obj One) ℚ) := Dia.cupAlong_bOne dot One deck ℚ _
  unfold ink
  rw [Dia.Hom.map_post, postB, ← e, Dia.tensor_cupAlong]

private lemma cup_bij (D E : Dia Ctx) (F : Ctx ⥤ TopCat.{0}) (hF : ProdCat.Preserves F)
    (h : (D.map F).FiniteType) :
    Bijective (TensorProduct.lift (D.cupAlong E F ℚ).overQ) := by
  exact (D.cupAlong_kunneth E F ℚ hF (.inl h)).bijective

private lemma tmne {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ M] [Module ℚ N]
    {x : M} {y : N} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℚ] y ≠ 0 := by
  intro h
  apply hx
  apply (Module.Free.chooseBasis ℚ M).eval_injective
  ext f
  have e := congrArg (fun z => TensorProduct.lid ℚ N (LinearMap.rTensor N f z)) h
  simpa [hy] using e

lemma tensor (ha : s.Play u X a) (hb : s.Play v Y b) :
    s.Play (u.tensor v ≫ᵈ merge) (X.tensor Y) (fun i c => a i c ⊗ₜ[ℚ] b i c) := by
  obtain ⟨hu,r,hr,er⟩ := ha
  obtain ⟨hv,t,ht,et⟩ := hb
  constructor
  · rw [ink_tensor]
    have e := (cup_bij D E deck deckOk (deckFT D)).1.ne
      (tmne hu hv)
    rw [TensorProduct.lift.tmul, map_zero] at e
    exact e
  · have cup : (s.tape D).Pair (s.tape E) (s.tape (D.tensor E))
        (fun i => (D.cupAlong E (s.view i) ℚ).overQ) :=
      (D.map s.sit).cord_ptCup (E.map s.sit) s.b
    have bij (i) := cup_bij D E (s.view i) (s.viewOk i)
      (Dia.finiteType_pt (D.map s.sit) _)
    obtain ⟨m,hm,em⟩ := hr.tensor ht
    obtain ⟨n,hn,en⟩ := hm.across cup.lift bij
    refine ⟨n,hn,fun i c w => ?_⟩
    obtain ⟨w,rfl⟩ := (bij i).2 w
    erw [en, ink_tensor]
    beta_reduce
    induction w with
    | add _ _ ih ij => rw [map_add, map_add, ih, ij, map_add, LinearMap.add_apply, add_smul]
    | tmul x y =>
      erw [em, TensorProduct.lift.tmul]
      rw [DG.Pair.overQ_apply, Dia.nat_cupAlong, er, et, Dia.cupAlong_smul_left, Dia.cupAlong_smul_right, mul_smul]

end Play

variable [s.X.Linked]

abbrev P (d : ℕ) (a b : pad) :=
  s.X.path s.b d (s.sit.map a) (s.sit.map b)

def cutPath (d : ℕ) (a b : pad) (i) (c : s.Cut i) : s.P d a b i :=
  cls ℚ d (c.step a b)

lemma play (T : Reader One Space) (d : ℕ) (u : T.W d ⟶ᵈ dot)
    (hu : ink u = (T.map _ deckOk).seed d ℚ 1) :
    s.Play u (s.P d T.a T.z) (s.cutPath d T.a T.z) := by
  let G := T.map s.sit (preserves_alg _ _ _ _)
  let F := T.map _ deckOk
  have r : F.Ends (place T.a) (place T.z) :=
    ⟨⟨⟨()⟩,⟨fun _ _ => rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have : ContractibleSpace arena := contractible_I
  let q := PathQ.some (place T.a) (place T.z)
  refine ⟨?_,_,G.window s.b d,?_⟩
  · rw [hu]
    exact fun e => one_ne_zero ((r.evArc_seed q d (1:ℚ)).symm.trans
      ((congrArg _ e).trans (map_zero _)))
  · intro i c w
    let z := G.ends (arch (s.b i))
    rw [hu]
    apply (r.left ℚ garden d).1
    ext p
    rw [Reader.Ends.pair_cls, Reader.Ends.pair_cls]

    rw [r.evArc_smul, r.evArc_seed, smul_eq_mul, mul_one, Subsingleton.elim p q,
      ← T.through_w deckOk (s.viewOk i)]
    exact (r.evArc_link z _ c.f rfl (c.eq T.a) (c.eq T.z) q w).trans
      (z.pair_cls w (c.step T.a T.z)).symm

variable (d : ℕ)

lemma play_BZ :
    s.Play (BZ.u d) (s.P d mid last) (s.cutPath d mid last) := s.play BZ d _ rfl

lemma ext_BZ (i : V) (l r : s.P d mid last i →ₗ[ℚ] ℚ)
    (h : ∀ c, l (s.cutPath d mid last i c) = r (s.cutPath d mid last i c)) :
    l = r := by
  ext q
  have := s.X.connected (arch (s.b i))
  obtain ⟨c,-,rfl⟩ := s.covers (v := i) (PathQ.some _ _) q
  exact h c

lemma comp_read :
    (s.P d start mid).Pair (s.P d mid last) (s.P d start last) (fun _ => comp) := by
  have h := ((s.play AB d (AB.u d) rfl).tensor (s.play_BZ d)).hom
    (s.play AZ d (AZ.u d) rfl) (fun _ => TensorProduct.lift comp) (concat d)
  refine (h ?_ ?_).curry.congr_apply (fun _ _ _ => TensorProduct.lift.tmul ..)
  · intro i l r h'
    apply TensorProduct.ext
    ext p q
    obtain ⟨c,rfl,rfl⟩ := s.covers (v := i) p q
    exact h' c
  · intro i c
    erw [TensorProduct.lift.tmul, cutPath, cutPath, cutPath, comp_cls]
    exact congrArg (cls ℚ d) (c.step_trans start mid last)

lemma rev_read :
    (s.P d mid last).Hom (s.P d last mid) (fun _ => rev) := by
  refine (s.play_BZ d).hom (s.play ZB d (ZB.u d) rfl) _
    (reversal d) (s.ext_BZ d) (fun i c => ?_)
  erw [cutPath, rev_cls, c.step_symm]
  rfl

lemma duplicate_read (e : ℕ) :
    (s.P (d+e) mid last).Hom ((s.P d mid last).tensor (s.P e mid last))
      (fun _ => duplicate d e) :=
  (s.play_BZ (d+e)).hom ((s.play_BZ d).tensor (s.play_BZ e)) _
    (twice d e) (s.ext_BZ (d+e)) (fun _ _ => duplicate_cls ..)

end Scene
end Bar.AW
end BSD.Plate

/-! ## Algebra operations on path cords -/

namespace BSD.Plate
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]

namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d e : ℕ) (x y z : X.Seat)

theorem impl_path_rev :
    (X.path b d x y).Hom (X.path b d y x) (fun _ => rev) := by
  let s : Bar.AW.Scene k V := ⟨X,x,x,y,b⟩
  have : s.X.Linked := ‹X.Linked›
  exact s.rev_read d

theorem impl_path_comp :
    (X.path b d x y).Pair (X.path b d y z) (X.path b d x z) (fun _ => comp) := by
  let s : Bar.AW.Scene k V := ⟨X,x,y,z,b⟩
  have : s.X.Linked := ‹X.Linked›
  exact s.comp_read d

theorem impl_path_duplicate :
    (X.path b (d+e) x y).Hom ((X.path b d x y).tensor (X.path b e x y))
      (fun _ => duplicate d e) := by
  let s : Bar.AW.Scene k V := ⟨X,x,x,y,b⟩
  have : s.X.Linked := ‹X.Linked›
  exact s.duplicate_read d e

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
