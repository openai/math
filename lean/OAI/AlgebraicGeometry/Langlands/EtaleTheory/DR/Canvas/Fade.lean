module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Blend
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Studio.Exhibit
import OAI.NumberTheory.Langlands.AG.Reduced

/-! # The cup product vanishes on relative classes -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space QIdeal Gm

lemma relative_lift {A B : Cx} (g : A.Hom B) (hs : ∀ i, Function.Surjective (g.f i))
    {n} (x : A.H n) (h : g.H n x = 0) :
    ∃ y hy, x = A.cls y hy ∧ g.f n y = 0 := by
  induction x using Cx.induction with
  | cls y hy =>
    rw [Cx.Hom.H_cls] at h
    cases n with
    | zero => exact ⟨y,hy,rfl,B.eq_zero_of_cls h⟩
    | succ n =>
      obtain ⟨z,e⟩ := B.exact_of_cls h
      obtain ⟨a,rfl⟩ := hs n z
      refine ⟨y-A.d n a,by rw [map_sub,hy,A.d_d,sub_self],?_,?_⟩
      · rw [A.cls_sub _ _ hy (A.d_d ..),A.cls_d,sub_zero]
      · rw [map_sub,← g.comm,e,sub_self]

variable {K : Type} [Field K] {X E T : Spc} (u : X ⟶ spec K)
    {P : Family X} (d : Studio P)
    {f : E ⟶ X} {j : T ⟶ X}

include d in
lemma surj (h : ClosedImm f) (i) : Function.Surjective ((advance u P f).total.f i) := by
  intro y
  have step := fun (k : Finset.antidiagonal i) (w : P.Word (k.val.1+1)) =>
    surj_r (P.base w ≫ u) (d.meet w) (h.base (P.pull_isPullback f w).flip) k.val.2 (y k w)
  choose x eq using step
  exact ⟨x,funext fun k => funext (eq k)⟩

include d in
lemma inj (h : OpenImm j) (hd : DenseRange (ptMap j))
    (hx : Reduced X)
    (c : ∀ n (w : P.Word (n+1)), HasSquare (P.base w ≫ u))
    (i) : Function.Injective ((advance u P j).total.f i) := by
  intro x y eq
  funext k w
  obtain ⟨a⟩ := Plot.exists_of (d.meet w)
  exact (c _ w).injective a ((d.base w).reduced hx)
    (h.base (P.pull_isPullback j w).flip).etale
    ((Dense.preimage hd (d.base w).pt.isOpenMap).mono (P.pull_isPullback j w).range_ptMap.symm.subset)
    full _ (congrFun (congrFun eq k) w)

lemma advance_over (j : T ⟶ X) {i n m} (e : i+n=m) (x y) :
    (advance u P j).total.f m ((over u P).total.cup e x y) =
      (over (j ≫ u) (P.pull j)).total.cup e
        ((advance u P j).total.f i x) ((advance u P j).total.f n y) :=
  ((product K (self full)).pull u).refine (P.pullHom j) e x y

lemma erase (s : Stamp X) (e : Frames s.L P) (df : s.ideal.Defines f)
    (hj : s.ideal.pull j = ⊤)
    (hi : ∀ i, Function.Injective ((advance u P j).total.f i))
    {n} (x : (canvas full u P).total.H n)
    (hx : (advance u P f).total.H n x = 0) (d : Studio P) :
    (over u P).total.H (Nat.add_comm 2 n)
      ((canvas full u P).total.cls _ (d_color u (full_tail 1) e.cocycle)) x = 0 := by
  obtain ⟨z,hz,rfl,h⟩ := relative_lift _ (surj u d df.closedImm) x hx
  obtain ⟨w,k⟩ := lifts_shade u s e df (fun _ => d.meet) hj z h
  rw [Cx.Pair.H_cls, ← (canvas full u P).total.cls_d w]
  apply Cx.cls_congr
  apply hi
  rw [advance_over, ← Cx.Hom.comm,k,Cx.Pair.d_cup,advance_color u s e j hj,
    Cx.Hom.comm,hz,map_zero,map_zero,smul_zero,add_zero]

public lemma vanish [Entree] (s : Stamp X) (e : Frames s.L P)
    (df : s.ideal.Defines f) (hd : Dense s.ideal.good)
    (hx : Reduced X) (c : ∀ n (w : P.Word (n+1)), HasSquare (P.base w ≫ u))
    {n} (x : H full (Over.mk u) n)
    (k : pull full (arrow u f) n x = 0) :
    cup (self full) _ (Nat.add_comm 2 n) (swatch u (full_tail 1) e.cocycle d.cover) x = 0 := by
  obtain ⟨y,rfl⟩ := (d.paint_bij u full n).2 x
  have q := d.pull df.closedImm.affine
  have z : (advance u P f).total.H n y = 0 := by
    apply (q.paint_bij (f ≫ u) full n).1
    rw [map_zero, advance, ← pull_paint u d.cover]
    exact k
  let j := (X.onSet s.ideal.good).ι
  have op : OpenImm j := openImm_onSet s.ideal.isOpen_good
  have dj : DenseRange (ptMap j) := hd.mono (range_ptMap_onSet _).symm.subset
  have hj := (QIdeal.pull_eq_top (I:=s.ideal) j).mpr (range_ptMap_onSet _).subset
  rw [swatch,cup_paint]
  exact (congrArg (paint _ full _ _) (erase u s e df hj (inj u d op dj hx c) y z d)).trans
    (map_zero _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
