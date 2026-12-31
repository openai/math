module

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pairs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Climb
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shears
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Orientation
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.NumbersAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ComponentCover

/-!
# External characteristic numbers

First the connected case; normalize by mixed divisor products.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R S : Type} [Field K] [Field R] [Field S]
  {T : HTheory K R} {U : HTheory K S}
  {X Y Z : Over (spec K)} {d d' n : ℕ}

variable [ProjectiveFacts K]

lemma Numerical.pb_conn (t : T.Numerical) (s : SPDC X d)
    {V : QC X.left} (v : V.HasRank (n+1)) :
    SPDC (PB X V) (d+n) := by
  refine ⟨s.pb v, t.connected_reflect (s.toSP.pb v) ?_⟩
  have a := t.bundles.hasPower s.toSP v n.succ_pos
  let f := T.pull (pbMap X V)
  have b : Function.Bijective (f 0) := by
    refine ⟨a.injective n.succ_pos _,fun z => ?_⟩
    induction z using a.induction with
    | zero => exact ⟨0,map_zero _⟩
    | add _ _ r u =>
      obtain ⟨x,rfl⟩ := r
      obtain ⟨y,rfl⟩ := u
      exact ⟨_,map_add _ x y⟩
    | cup slot x =>
      obtain ⟨⟨i,_⟩,j,e⟩ := slot
      change j+2*i=0 at e
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      exact ⟨x,(GAlg.cup_one _ rfl _).symm⟩
  have := b.comp (t.connected s.toSP s.connected)
  simpa only [GAlg.Connected,Function.comp_def,map_smul,GAlg.Hom.map_one] using this

variable [CharZero R] [CharZero S]

lemma Numerical.divisor (t : T.Numerical) (s : SPD X d)
    {p : Front X d} {l : Pic X.left} {m : ℕ}
    (hm : 0 < m) (e : p.line = m • l) :
    T.integral X d ((T.H X).pow (T.c X l) d) =
      ((Nat.card p.Dots / (m:ℚ)^d : ℚ) : R) := by
  have v := (t.integrates s).value t.toBasic p
  rw [Front.value,e,map_nsmul,← Nat.cast_smul_eq_nsmul R,GAlg.pow_smul,map_smul] at v
  push_cast
  rw [eq_div_iff (pow_ne_zero _ (by exact_mod_cast hm.ne')),mul_comm]
  exact v

theorem Numerical.climbing [Palette K] [Shears K] (t : T.Numerical) (u : U.Numerical)
    (t' : T.Splits) (u' : U.Splits) : Climbing T U where
  t := t
  u := u
  numbers _ _ s _ _ h := by
    obtain ⟨P,cone,span,num⟩ := Palette.cone s.toSPD
    apply h.numbers P cone span
    intro l hl
    obtain ⟨p,m,hm,e⟩ := num hl
    exact ⟨_,t.divisor s.toSPD hm e,u.divisor s.toSPD hm e⟩
  climb {X d} s {n V} v k := by
    obtain ⟨D,g,L,W,a,w⟩ := Shears.extract v
    let f := pbMap X D
    have hy := t.pb_conn s g
    refine ⟨_, f, hy, ⟨_,_,Ink.power _ _ _ (ProjB.O1 D).cls n,?_,?_⟩, W,w,?_⟩

    · exact (t.bundles.hasPower s.toSP g n.succ_pos).injective_left
        (Fin.last n) _ (Nat.mul_add 2 d n).symm
    · exact (u.bundles.hasPower s.toSP g n.succ_pos).injective_left
        (Fin.last n) _ (Nat.mul_add 2 d n).symm
    · rw [t.pull_ch t.bundles hy.toSP s.toSP f v,u.pull_ch u.bundles hy.toSP s.toSP f v,
        t' hy.toSP a (v.pull _) w, u' hy.toSP a (v.pull _) w]
      refine ⟨_,_,?_,rfl,rfl⟩
      simpa using (Ink.power T U _ L.cls k).smul (k.factorial : ℚ)⁻¹

variable {l : Z ⟶ X} {r : Z ⟶ Y}

omit [ProjectiveFacts K] [CharZero R] in
private lemma product_conn (t : T.Numerical) (x : SPDC X d)
    (y : SPDC Y d') (z : SPD Z (d+d'))
    (sq : IsPullback l.left r.left X.hom Y.hom)
    {k} {v : T.H Z k} (hv : v ≠ 0) : SPDC Z (d+d') := by
  refine ⟨z,t.connected_reflect z.toSP ⟨?_,?_⟩⟩
  · intro a b e
    have eq := congrArg (fun w => (T.H Z).cup rfl v w) e
    simpa [hv] using eq
  · intro w
    have kun := t.kunneth x.toSP y.toSP z.toSP sq
    induction w using kun.induction with
    | zero => exact ⟨0,zero_smul ..⟩
    | add _ _ a b =>
      obtain ⟨i,rfl⟩ := a
      obtain ⟨j,rfl⟩ := b
      exact ⟨_,add_smul i j _⟩
    | @pure i j e a b =>
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
      obtain ⟨m,rfl⟩ := (t.connected x.toSP x.connected).2 a
      obtain ⟨n,rfl⟩ := (t.connected y.toSP y.connected).2 b
      refine ⟨m*n,?_⟩
      beta_reduce
      rw [mul_smul,map_smul _ m,LinearMap.smul_apply,map_smul]
      simp [cross,GAlg.cross]

theorem Climbing.external_conn (c : Climbing T U) (x : SPDC X d)
    (y : SPDC Y d') (z : SPD Z (d+d')) (sq : IsPullback l.left r.left X.hom Y.hom)
    {m} {V W : QC Z.left} (v : V.HasRank m) (w : W.HasRank n) {i j}
    {k} (e : 2*i+2*j=k) (ek : k=2*(d+d')) :
    RatPair
      (T.external l r d d' _ ((T.H Z).cup e (T.ch Z V m i) (T.ch Z W n j)))
      (U.external l r d d' _ ((U.H Z).cup e (U.ch Z V m i) (U.ch Z W n j))) := by
  obtain rfl := ek
  have ex := T.external_cross (c.t.kunneth x.toSP y.toSP z.toSP sq) d d'
    (Nat.mul_add 2 d d').symm
  have ex' := U.external_cross (c.u.kunneth x.toSP y.toSP z.toSP sq) d d'
    (Nat.mul_add 2 d d').symm
  simp only [integ_self] at ex ex'
  obtain ⟨a,ha⟩ := x.emb
  obtain ⟨b,hb⟩ := y.emb
  have ink := Ink.power T U X a d
  have ink' := Ink.power T U Y b d'
  have nt := ne_zero_of_map ((ex _ _).trans_ne
    (mul_ne_zero (c.t.hyper_ne x ha) (c.t.hyper_ne y hb)))
  have nu := ne_zero_of_map ((ex' _ _).trans_ne
    (mul_ne_zero (c.u.hyper_ne x ha) (c.u.hyper_ne y hb)))
  have zc := product_conn c.t x y z sq nt
  refine RatPair.transfer (c.t.int_inj zc) (c.u.int_inj zc) nt nu ?_ ?_ (c.agrees zc v w e)
  · exact c.numbers zc ((ink.pull c.t.toBasic c.u.toBasic x.toSP z.toSP l).cup
      (ink'.pull c.t.toBasic c.u.toBasic y.toSP z.toSP r) (Nat.mul_add ..).symm)
  · rw [ex,ex']
    exact (c.numbers x ink).mul (c.numbers y ink')

omit [CharZero R] in
private lemma external_sum (t : T.Numerical)
    (x : SPD X d) (y : SPD Y d') (z : SPD Z (d+d'))
    (sq : IsPullback l.left r.left X.hom Y.hom)
    {I J : Type} [Fintype I] [Fintype J]
    {A : I → Over (spec K)} {B : J → Over (spec K)}
    {f : ∀ i, A i ⟶ X} {g : ∀ j, B j ⟶ Y}
    (a : ∀ i, SPD (A i) d) (b : ∀ j, SPD (B j) d')
    (hf : Pieces f) (hg : Pieces g)
    {h : ∀ i j, Box (A i) (B j) ⟶ Z}
    (hl : ∀ i j, h i j ≫ l = leftProj ≫ f i)
    (hr : ∀ i j, h i j ≫ r = rightProj ≫ g j)
    (v : T.H Z n) :
    T.external l r d d' n v =
      ∑ i, ∑ j, T.external leftProj rightProj d d' n (T.pull (h i j) n v) := by
  have k := t.kunneth x.toSP y.toSP z.toSP sq
  induction v using k.induction with
  | zero => simp
  | add _ _ s u => simp [s,u,Finset.sum_add_distrib]
  | @pure m o e v w =>
    have pull (i j) : T.pull (h i j) _ (T.cross l r e v w) =
        T.cross leftProj rightProj e (T.pull (f i) _ v) (T.pull (g j) _ w) := by
      simp [cross,GAlg.cross, ← pull_comp_apply,hl,hr]
    rw [T.external_cross k]
    simp_rw [pull, fun (i j) => T.external_cross (t.pairing (a i) (b j))]
    obtain rfl|ne := eq_or_ne m (2*d)
    swap; · simp [T.integ_zero ne]
    obtain rfl|ne := eq_or_ne o (2*d')
    swap; · simp [T.integ_zero ne]
    simp_rw [integ_self]
    rw [t.pieces x a hf,t.pieces y b hg,Finset.sum_mul]
    simp [Finset.mul_sum]

omit [ProjectiveFacts K] in
private lemma rat_sum {I : Type} [Fintype I] {a : I → R} {b : I → S}
    (h : ∀ i, RatPair (a i) (b i)) : RatPair (∑ i, a i) (∑ i, b i) := by
  choose q h g using h
  exact ⟨∑ i, q i, by simp [h], by simp [g]⟩

omit [ProjectiveFacts K] in
private lemma pair_lift (sq : IsPullback l.left r.left X.hom Y.hom)
    {A : Over (spec K)} (f : A ⟶ X) (g : A ⟶ Y) :
    ∃ h, h ≫ l = f ∧ h ≫ r = g := by
  obtain ⟨u,a,b⟩ := sq.exists_lift f.left g.left (by simp)
  have w : u ≫ Z.hom = A.hom := by rw [← Over.w l,← Category.assoc,a,Over.w]
  exact ⟨Over.homMk u w, Over.OverMorphism.ext a, Over.OverMorphism.ext b⟩

theorem Climbing.equal (c : Climbing T U) : T.EqualNumbers U := by
  intro X Y Z d d' x y z l r sq V W m n v w α β e
  obtain ⟨I,_,A,f,hf,a,ac,-⟩ := x.comps
  obtain ⟨J,_,B,g,hg,b,bc,-⟩ := y.comps
  choose h hl hr using fun i j =>
    pair_lift sq (leftProj ≫ f i) (rightProj ≫ g j)

  rw [external_sum c.t x y z sq a b hf hg hl hr,
    external_sum c.u x y z sq a b hf hg hl hr]
  refine rat_sum fun i => rat_sum fun j => ?_
  have s := (a i).box (b j)
  rw [GAlg.Hom.map_cup,GAlg.Hom.map_cup,
    c.t.pull_ch c.t.bundles s.toSP z.toSP _ v,c.t.pull_ch c.t.bundles s.toSP z.toSP _ w,
    c.u.pull_ch c.u.bundles s.toSP z.toSP _ v,c.u.pull_ch c.u.bundles s.toSP z.toSP _ w]
  exact c.external_conn ⟨a i,ac i⟩ ⟨b j,bc j⟩ s (boxSq ..) (v.pull _) (w.pull _) rfl (by omega)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
