module
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.State
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Pencil
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.WordLine
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pic
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Pencil

/-!
# The moves up to and including the reverse move

Each evaluated word denotes a state, recording (over events) the
frame class after evaluation of the **doubled** word. The moves are
done simultaneously for all events. They work with any family of
good evaluators into a chart.

The reverse move uses a lift of pencil sections on the universal
surface and two steps of kernel exchange.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open CategoryTheory AG AG.Space C11EC Sheet

section Geometry

variable {X Y : Space KB} {H J K : Line X}

private abbrev Duo (X : Space KB) := Bool → X.Fn

private structure Opens (s : Duo X) (H : Line X) : Prop where
  mem i : s i ∈ H.sects
  gen : IsCoprime (s false) (s true)

private theorem Opens.pull {s : Duo X} (h : Opens s H) (f : Y ⟶ X) :
    Opens (fun i => f.comap (s i)) (H.pull f) :=
  ⟨fun i => H.comap_mem _ (h.mem i), h.gen.map _⟩

private def JointOpen (H J K : Line X) : Prop :=
  ∃ s t r, Opens s H ∧ Opens t J ∧ Opens r K ∧
    ∀ i j, ∃ a ∈ (K+J-H).sects, ∃ b ∈ (K+J-H).sects,
      s false * a + s true * b = r i * t j

private theorem JointOpen.pull (h : JointOpen H J K) (f : Y ⟶ X) :
    JointOpen (H.pull f) (J.pull f) (K.pull f) := by
  obtain ⟨s,t,r,hs,ht,hr,u⟩ := h
  refine ⟨_,_,_,hs.pull f,ht.pull f,hr.pull f,fun i j => ?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := u i j
  rw [← Line.pull_add, ← Line.pull_sub]
  refine ⟨_,Line.comap_mem _ f ha,_,Line.comap_mem _ f hb,?_⟩
  simp only [← map_mul,← map_add,e]

private theorem open_theta [CubeLaw] (f : X ⟶ M) (n : ℕ) (hn : 2 ≤ n) :
    ∃ s, Opens s (n • theta.pull f) := by
  obtain ⟨a,ha,b,hb,h⟩ :=
    ((show theta.HasDiv 1 0 from .theta).nsmul n).exists_coprime
      (by simpa using (Int.ofNat_le.mpr hn))
  have hs : Opens (fun i => cond i b a) (n • theta) :=
    ⟨Bool.rec ha hb,h⟩
  rw [← Line.pull_nsmul]
  exact ⟨_,hs.pull f⟩

private theorem open_surf [CubeLaw] [CodeFacts] :
    let x : surf ⟶ M := axis 0
    let y : surf ⟶ M := axis 1
    JointOpen ((2:ℕ) • theta.pull (x+y)) ((10:ℕ) • theta.pull x) ((10:ℕ) • theta.pull y) := by
  intro x y
  have hz : IsMat (theta.pull (x+y))
      (outer (Pi.single 0 1 + Pi.single 1 1)) := by
    dsimp only [x,y]
    rw [← row_axis, ← row_axis 1, ← row_add]
    exact .row ..
  obtain ⟨s,hs⟩ := open_theta (x+y) 2 le_rfl
  obtain ⟨t,ht⟩ := open_theta x 10 (by decide)
  obtain ⟨r,hr⟩ := open_theta y 10 (by decide)
  refine ⟨s,t,r,hs,ht,hr,fun i j => ?_⟩
  refine CodeFacts.surf_pencil
    ((((isMat_axis 1).nsmul 10).add ((isMat_axis 0).nsmul 10) |>.sub (hz.nsmul 2)).sub
      (hz.nsmul 2)) ?_ (hs.mem false) (hs.mem true) hs.gen ?_
  · simp only [BinPos, Matrix.det_fin_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    norm_num [outer_apply, Matrix.single, Pi.single_apply]
  · rw [sub_add_cancel]
    exact Line.mul_mem (hr.mem i) (ht.mem j)


private theorem open_pair [CubeLaw] [CodeFacts] (x y : X ⟶ M) :
    JointOpen ((2:ℕ) • theta.pull (x+y)) ((10:ℕ) • theta.pull x) ((10:ℕ) • theta.pull y) := by
  have h := JointOpen.pull open_surf (axes ![x,y])
  simp only [Line.pull_nsmul, ← Line.pull_comp] at h
  exact h

end Geometry

variable {C : Sheet} {S : Shell C} {c : Chart S ℝ} (g : FrameBasis c)
variable {X : Space KB}

private def Liftable (c : Chart S ℝ) (A B : S.F) (p r : C.Arr) : Prop :=
  ∃ u, c.Integral A B u ∧ p ⊚ u = r

private theorem Liftable.join {A B : S.F} {p r r' : C.Arr} (law : c.Law)
    (h : Liftable c A B p r) (k : Liftable c A B p r') :
    Liftable c (S.plus A A) B p (r.copair r') := by
  obtain ⟨_,u,rfl⟩ := h
  obtain ⟨_,v,rfl⟩ := k
  exact ⟨_, u.copair law v, Arr.comp_copair p (u.on.tgt.trans v.on.tgt.symm)⟩

variable [C.Ab] [C.Linear KB]

/-- Shorthand for line frame using canonical choice of LFrame. -/
@[expose] public def LF {W : C.Ob} (R : Op W X) (q : S.Shapes) (F : S.F) (L : Line X) : S.F :=
  R.objL q F L (R.lframe L)

section One

variable {W : C.Ob} {R : Op W X} {q : S.Shapes} {F : S.F}
variable (h : R.Good c q F)

local notation "obj" => LF R q F
local notation "dbl " L:max => S.plus (obj L) (obj L)

private abbrev arrow (R : Op W X) (A B : Line X) (a : X.Fn) : C.Arr :=
  (R.val (R.lframe A) (R.lframe B) a).arr

private abbrev pairMap (R : Op W X) (A B : Line X) (s : Duo X) : C.Arr :=
  (arrow R A B (s false)).copair (arrow R A B (s true))

include h

private theorem SES {A B H : Line X} {s}
    (eq : B - A = H) (hs : Opens s H) :
    ∃ i, RowSES c (obj (A-H)) (dbl A) (obj B) i (pairMap R A B s) := by
  have hp := h.pencil (R.lframe_spec (A-H))
    (R.lframe_spec ((A-H)+H)) (R.lframe_spec (((A-H)+H)+H))
    (hs.mem true) (Submodule.neg_mem _ (hs.mem false))
    (bpf_iff_isCoprime.mpr hs.gen.symm.neg_right)
  rw [sub_add_cancel, show A+H = B by rw [← eq]; abel,
    Op.pencilRow, R.val_neg (R.lframe_spec A) (R.lframe_spec B)
      (by rw [eq]; exact hs.mem false),
    ← Ob.Hom.arr_neg, neg_neg] at hp
  exact ⟨_,hp.1,hp.2.1,hp.2.2⟩


private theorem lift_one {B L D T : Line X} {s : Duo X} {r t a b : X.Fn}
    (hs : Opens s (T-L)) (hr : r ∈ (T-D).sects) (ht : t ∈ (D-B).sects)
    (ha : a ∈ (L-B).sects) (hb : b ∈ (L-B).sects)
    (e : s false*a + s true*b = r*t) :
    Liftable c (obj B) (dbl L) (pairMap R L T s)
      (arrow R D T r ⊚ arrow R B D t) := by
  have x := R.lframe_spec B
  have y := R.lframe_spec L
  have z := R.lframe_spec T
  have wa := Line.mul_mem (hs.mem false) ha
  have wb := Line.mul_mem (hs.mem true) hb
  rw [show T-L + (L-B) = T-B by abel] at wa wb
  refine ⟨_, (h.integral_val x y ha).pair h.law (h.integral_val x y hb), ?_⟩
  unfold pairMap arrow
  rw [Arr.copair_pair (by simp) (by simp), ← Ob.Hom.arr_mul, ← Ob.Hom.arr_mul,
    ← R.val_mul x y z ha (hs.mem false), ← R.val_mul x y z hb (hs.mem true),
    ← Ob.Hom.arr_add, ← R.val_add x z wa wb, e,
    R.val_mul x (R.lframe_spec D) z ht hr, Ob.Hom.arr_mul]


private theorem val_double (B : Line X) : g.val (dbl B) = g.val (obj B) + g.val (obj B) :=
  g.val_plus (h.ok_objL (R.lframe_spec B)) (h.ok_objL (R.lframe_spec B))

private theorem reverse {H J K : Line X}
    (B L D T : Line X) (e : T-L = H) (d : D-B = J) (t : T-D = K)
    (op : JointOpen H J K) :
    ∃ z, Splits z
       (g.val (obj (B-J)) + g.val (obj (B-J))) (g.val (obj (D-K))) ∧
      Splits (g.val (obj (L-H)) + (g.val (obj B) + g.val (obj B) +
                                     (g.val (obj B) + g.val (obj B))))
        z (g.val (obj L) + g.val (obj L)) := by
  obtain ⟨s,w,r,hs,hw,hr,hjoint⟩ := op
  obtain ⟨_,line⟩ := SES h e hs
  obtain ⟨_,a⟩ := SES h d hw
  obtain ⟨_,b⟩ := SES h t hr
  have atom (i j) :
      Liftable c (obj B) (dbl L) (pairMap R L T s)
        (arrow R D T (r i) ⊚ arrow R B D (w j)) := by
    obtain ⟨u,hu,v,hv,mul⟩ := hjoint i j
    rw [show K+J-H = L-B by rw [← e, ← d, ← t]; abel] at hu hv
    exact lift_one h (e ▸ hs) (t ▸ hr.mem i) (d ▸ hw.mem j) hu hv mul
  have block (i) :
      Liftable c (dbl B) (dbl L) (pairMap R L T s)
        (arrow R D T (r i) ⊚ pairMap R B D w) := by
    unfold pairMap; rw [Arr.comp_copair _ (by simp [arrow])]
    exact .join h.law (atom i false) (atom i true)
  have whole :
      Liftable c (S.plus (dbl B) (dbl B)) (dbl L) (pairMap R L T s)
        (pairMap R D T r ⊚ (pairMap R B D w ⊞ pairMap R B D w)) := by
    unfold pairMap; rw [Arr.copair_plus (by simp [arrow]) (by simp [arrow])]
    exact .join h.law (block false) (block true)
  obtain ⟨_,hv,mul⟩ := whole
  obtain ⟨_,_,row,ker⟩ := (a.plus h.law a).compose g h.full b
  have sp := line.exchange g row hv mul
  rw [val_double g h] at ker
  rw [g.val_plus a.last.ok_src a.last.ok_src, val_double g h, val_double g h] at sp
  exact ⟨_,ker,sp⟩

end One

variable {I : Type} [Fintype I]

/-- The line evaluated in the state assignment for `Pencils`. -/
@[expose] public def twice : ThetaWord I →+ Line (mp (I × Fin 2)) :=
  wordLine + wordLine

public theorem twice_eq (L : ThetaWord I) :
    twice L = wordLine ((2:ℕ) • L) := by
  rw [two_smul, map_add]; rfl

private theorem twice_letter (u v : Channel I) :
    twice (letter u v) = (2:ℕ) • theta.pull (pairMark (u,v)) := by
  rw [twice_eq, map_nsmul, letter, wordLine_of]

private theorem joint_letter [CodeFacts] [CubeLaw] (u v : Channel I) :
    JointOpen (twice (letter u v)) (twice ((5:ℕ) • letter u 0))
      (twice ((5:ℕ) • letter 0 v)) := by
  rw [map_nsmul, map_nsmul, twice_letter, twice_letter, twice_letter,
      pairMark_apply, pairMark_left, pairMark_right, smul_smul, smul_smul]
  exact open_pair ..

private abbrev mark (u : Channel I) (j : Fin 2) : (mp (I × Fin 2)) ⟶ M :=
  markG u fun i => axis (i,j)

private theorem pic_mixed (u v : Channel I) :
    Line.pic (wordLine (mixed u v)) = (P (mark u 0) (mark v 1)).pic := by
  simp only [mixed, letter, map_sub, wordLine_of, pairMark_left, pairMark_right]
  rw [pairMark_apply, pic_theta_add]
  unfold mark
  abel

private theorem pic_twist [CubeLaw] (x y : X ⟶ M) :
    (P (x ≫ kbRootI.hom) y).pic + (P x (y ≫ kbRootI.hom)).pic = 0 := by
  let r := kbRootI.hom
  have e (f : X ⟶ M) :
      (theta.pull (f ≫ r)).pic = (theta.pull f).pic := by
    rw [Line.pull_comp, Line.pic_pull, Line.pic_pull, kbRootI.pic_theta, Line.pic_pull]
  have neg : (x ≫ r) ≫ r = -x := by
    ext : 1
    simp [r]
  have z := e ((x ≫ r)+y)
  rw [kbRootI.additive.add_comp, pic_theta_add, pic_theta_add, e, e, e, neg,
    pic_P_neg_left] at z
  exact (eq_neg_iff_add_eq_zero.mp (add_left_cancel z).symm)

private theorem mark_add (u v : Channel I) (j) :
    mark (u+v) j = mark u j + mark v j := by simp [mark]


variable {ι : Type*} {W : ι → C.Ob} {R : (i : ι) → Op (W i) (mp (I × Fin 2))}
variable {q : S.Shapes} {F : ι → S.F}

/-- The realization used as a state for the rank bound. -/
@[expose] public def lfState (g : FrameBasis c) (R : (i : ι) → Op (W i) (mp (I × Fin 2)))
    (q : S.Shapes) (F : ι → S.F) (L : ThetaWord I) : ι → g.State :=
  fun i => g.val (LF (R i) q (F i) (twice L))

variable (h : ∀ i, (R i).Good c q (F i))
include h

private theorem reverse_all (L H J K : ThetaWord I)
    (op : JointOpen (twice H) (twice J) (twice K)) :
    ReverseMove (lfState g R q F) L H J K := by
  let f := lfState g R q F
  let T := L+H
  let D := T-K
  let B := D-J
  have sp : ∃ z : ι → g.State,
      Splits z (f (B-J) + f (B-J)) (f (D-K)) ∧
      Splits (f (L-H) + (f B + f B + (f B + f B))) z (f L + f L) := by
    have aux (i : ι) := reverse g (h i)
      (twice B) (twice L) (twice D) (twice T)
      (by rw [← map_sub, show T-L = H by unfold T; abel])
      (by rw [← map_sub, show D-B = J by unfold B; abel])
      (by rw [← map_sub, show T-D = K by unfold D; abel]) op
    simp only [← map_sub] at aux
    choose z hz hz' using aux
    exact ⟨z,hz,hz'⟩
  obtain ⟨_,k,l⟩ := sp
  exact .split l (.split k ((.single _ : GradesTo _ _).add (.single _)) (.single _))
    (GradesTo.add (.single _) (.single _))

private theorem periodic {U : ThetaWord I} (hz : Line.pic (wordLine U) = 0) :
    Function.Periodic (lfState g R q F) U := by
  intro L
  funext i
  have eq : Line.pic (twice (L+U)) = Line.pic (twice L) := by
    rw [map_add,map_add, twice_eq U, map_nsmul,map_nsmul,hz,smul_zero,add_zero]
  obtain ⟨_,a,b⟩ := Line.pic_eq.mp eq
  exact g.val_eq ((h i).isom_val ((R i).lframe_spec _) ((R i).lframe_spec _) a b)

public theorem pencils [CodeFacts] [CubeLaw] :
    Pencils (lfState g R q F) where
  pencil L u v i := by
    obtain ⟨_,_,_,op,-⟩ := joint_letter u v
    obtain ⟨_,r⟩ := SES (h i) (A := twice L)
      (B := twice (L + letter u v)) (by rw [map_add, add_sub_cancel_left]) op
    have s := r.splits g
    rw [← map_sub, val_double g (h i)] at s
    exact s
  reverse_move L u v := ⟨5, reverse_all g h _ _ _ _ (joint_letter u v)⟩

  cube_left u w v := periodic g h (by
    simp only [map_sub,map_add,pic_mixed,mark_add,pic_P_add_left,sub_self])
  cube_right u v w := periodic g h (by
    simp only [map_sub,map_add,pic_mixed,mark_add,pic_P_add_right,sub_self])
  twist u v := periodic g h (by
    rw [map_add,map_add,pic_mixed,pic_mixed]
    simp only [mark,markG_gi_smul,pic_twist])

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
