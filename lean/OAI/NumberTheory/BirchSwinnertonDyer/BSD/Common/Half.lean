module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CharacteristicZero
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The line inducing a symmetric morphism, over an algebraically closed field

Over such a field of characteristic zero, a symmetric bicharacter on a finite
group scheme admits a quadratic refinement. Applying this to the Weil
pairing (on 2-torsion) gives coherent descent data, and a way to bisect
the graph line of a symmetric map of abelian varieties.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

variable {K S T : Type} [Field K] [CommRing S] [CommRing T]
variable {f : K →+* S} {g : K →+* T}

namespace GS.Bichar

variable {G : GS K} (e : G.Bichar G)

structure Quadratic where
  q {S : Type} [CommRing S] (f : K →+* S) : G.pt f → (Gm K).pt f
  add {S : Type} [CommRing S] (f : K →+* S) (x y) :
    q f (x + y) = q f x + q f y + e.app f x y
  naturality {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
      (i : S →+* T) (h : i.comp f = g) (x) :
    q g (G.map i h x) = (Gm K).map i h (q f x)

structure IsSymm : Prop where
  eq : ∀ {S : Type} [CommRing S] (f : K →+* S) (x y), e.app f x y = e.app f y x

namespace Lift

variable {e} (h : e.IsSymm)

def Pair (_ : e.IsSymm) (f : K →+* S) := G.pt f × (Gm K).pt f

instance : Add (Pair h f) := ⟨fun x y => (x.1+y.1, x.2+y.2+e.app f x.1 y.1)⟩
instance : Zero (Pair h f) := ⟨(0,0)⟩
instance : Neg (Pair h f) := ⟨fun x => (-x.1, -(x.2+e.app f (-x.1) x.1))⟩
instance : AddCommGroup (Pair h f) where
  add_assoc x y z := Prod.ext (add_assoc ..) (by
    change x.2+y.2+_+z.2+e.app f (x.1+y.1) _ =
      x.2+(y.2+z.2+_)+e.app f _ (y.1+z.1)
    rw [map_add,map_add,AddMonoidHom.add_apply]
    abel)
  add_comm x y := Prod.ext (add_comm ..) (by
    change x.2+y.2+e.app f x.1 y.1 = y.2+x.2+_
    rw [h.eq,add_comm x.2])
  add_zero x := Prod.ext (add_zero ..) (by change x.2+0+e.app f _ 0 = _; simp)
  zero_add x := Prod.ext (zero_add ..) (by change 0+x.2+e.app f 0 _ = _; simp)
  neg_add_cancel x := Prod.ext (neg_add_cancel ..) (by
    change -(_+_)+x.2+e.app f (-x.1) _ = 0; abel)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[instance_reducible]
def group : GS K where
  pt := Pair h
  map i w := AddMonoidHom.mk' (fun x => (G.map i w x.1, (Gm K).map i w x.2)) fun x y =>
    Prod.ext (map_add ..) (by
      change (Gm K).map i w (x.2+y.2+_) = _
      rw [map_add,map_add,← e.naturality]; rfl)
  representable := (G.prod (Gm K)).representable

def pr : group h ⟶ G where
  app _ := AddMonoidHom.mk' (·.1) (fun _ _ => rfl)
  naturality _ _ _ := rfl

def incl (f : K →+* S) : (Gm K).pt f →+ Pair h f :=
  AddMonoidHom.mk' (fun z => (0,z)) fun x y => Prod.ext (zero_add _).symm (by
    change x+y = x+y+e.app f 0 0
    simp)

lemma split [IsAlgClosed K] (f : K →+* K) :
    ∃ u : G.pt f →+ Pair h f, ∀ x, (u x).1 = x := by
  let : DivisibleBy ((Gm K).pt f) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn z
    let y : Kˣ := Additive.toMul z
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y.val (Nat.pos_of_ne_zero hn)
    have h0 : x ≠ 0 := by rintro rfl; rw [zero_pow hn] at hx; exact y.ne_zero hx.symm
    exact ⟨Additive.ofMul (Units.mk0 _ h0), Additive.toMul.injective (Units.ext hx)⟩)
  let := AddGroup.divisibleByIntOfDivisibleByNat ((Gm K).pt f)
  have := (Module.Baer.of_divisible ((Gm K).pt f)).injective
  obtain ⟨b,hb⟩ := Module.Injective.out (incl h f).toIntLinearMap
    (fun _ _ h => congrArg Prod.snd h) (LinearMap.id (M := (Gm K).pt f))
  let p (x : G.pt f) : Pair h f := (x, -b (x,0))
  refine ⟨AddMonoidHom.mk' p ?_,fun _ => rfl⟩
  intro x y
  refine Prod.ext rfl ?_
  change -b (x+y,0) = -b (x,0) + -b (y,0) + e.app f x y
  let t := e.app f x y
  let l (x : G.pt f) : Pair h f := (x,0)
  have k : l x + l y = l (x+y) + incl h f t :=
    Prod.ext (add_zero _).symm (by change 0+0+t = 0+t+e.app f (x+y) 0; simp)
  change -b (l (x+y)) = -b (l x) + -b (l y) + t
  rw [← neg_add, ← map_add, k, map_add, show b (incl h f t) = t from hb t]
  abel

include h in
lemma quadratic [G.FiniteFree] [IsAlgClosed K] [CharZero K] : Nonempty e.Quadratic := by
  have : (group h).Aff := inferInstanceAs (G.prod (Gm K)).Aff
  obtain ⟨u,hu⟩ := split h (algebraMap K K)
  obtain ⟨j,rfl⟩ := (G.hom_points_charZero (group h)).2 u
  have hj : j ≫ pr h = 𝟙 _ :=
    (G.hom_points_charZero G).1 (DFunLike.ext _ _ hu)
  refine ⟨fun f x => (j.app f x).2, ?_, fun i w x => congrArg Prod.snd (j.naturality i w x)⟩
  intro _ _ f x y
  have w (x) : (j.app f x).1 = x := congr($(hj).app f x)
  rw [map_add]
  change _+e.app f (j.app f x).1 (j.app f y).1 = _
  rw [w,w]

end Lift
end GS.Bichar

namespace FrameGrid
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma splitFrame_vadd (P : FrameGrid S A B) {n : ℕ} {x y}
    (e : P.fst x = P.fst y) (h : n • P.snd x = 0) (k : n • P.snd y = 0) :
    P.splitFrame n (P.v.add x y) = P.v.add (P.splitFrame n x) (P.splitFrame n y) := by
  obtain ⟨r,a⟩ := P.v_mul_unit h
  obtain ⟨s,b⟩ := P.v_mul_unit k
  rw [P.splitFrame_eq a,P.splitFrame_eq b,P.v_add_smul _ _ (by simp [e]),
    P.splitFrame_eq (r := r*s) ?_,P.hmul_vadd _ e,mul_inv]
  rw [P.v.mul_add _ e,a,b]
  simp [e,P.v_add_smul]

end FrameGrid

namespace Biext
open GS
variable {A B : GS K} (P : Biext A B)

lemma split_add_right {n : ℕ} (x : A.pt f) (y z : (B.tors n).pt f) :
    P.split x (y+z) = (P.obj f).v.add (P.split x y) (P.split x z) := by
  have aux {T : Type} [CommRing T] [IsLocalRing T] {g : K →+* T}
      (x : A.pt g) (y z : (B.tors n).pt g) : P.split x (y+z) =
      (P.obj g).v.add (P.split x y) (P.split x z) := by
    rw [P.split_eq (a := (P.obj g).v.add (P.pick x y.val) (P.pick x z.val)) (by simp) (by simp; rfl),
      P.split_local,P.split_local]
    exact (P.obj g).splitFrame_vadd (by simp) (by simp) (by simp)
  apply Sch.pt_ext_local (X := P.space)
  intro _ _ _ i
  rw [space_map,space_map,map_v _ _ _ (by simp),map_split,map_split,map_split,map_add]
  exact aux ..

namespace Half

variable (u : A ⟶ B)

abbrev twoTor (f : K →+* S) (c : (A.tors 2).pt f) : (B.tors 2).pt f := (torsMap 2 u).app f c

def error : (A.tors 2).Bichar (A.tors 2) where
  app f := AddMonoidHom.mk'
    (fun c => ((P.weilPair 2).app f c).comp ((torsMap 2 u).app f))
    fun _ _ => AddMonoidHom.ext fun _ => P.weilVal_left ..
  naturality i h c d := by
    change P.weilVal _ ((torsMap 2 u).app _ _) = _
    rw [(torsMap 2 u).naturality]
    exact (P.map_weilVal ..).symm

lemma two_tor_add (c : (A.tors 2).pt f) : c + c = 0 :=
  Subtype.ext ((two_smul ℕ c.val).symm.trans c.prop)

lemma symm (h : P.IsAdjoint P.flip u u) : (error P u).IsSymm := by
  constructor
  intro _ _ f c d
  let z := (error P u).app f d
  refine (h.related 2 f c d).trans ((P.weilVal_flip ..).trans ?_)
  change -(z c) = z c
  rw [neg_eq_iff_add_eq_zero, ← map_add, two_tor_add, map_zero]

variable {P u} (q : (error P u).Quadratic)

abbrev unit (a : (Gm K).pt f) : Sˣ := Additive.toMul a

def edge (x : A.pt f) (c : (A.tors 2).pt f) : (P.obj f).E :=
  unit (q.q f c) • P.split x (twoTor u f c)

variable (x : A.pt f) (c d : (A.tors 2).pt f)

@[simp] lemma fst : (P.obj f).fst (edge q x c) = (2 : ℕ) • x := by rw [edge,FrameGrid.fst_smul,fst_split]
@[simp] lemma snd : (P.obj f).snd (edge q x c) = u.app f c.val := by rw [edge,FrameGrid.snd_smul,snd_split]; rfl

lemma map (i : S →+* T) (h : i.comp f = g) :
    P.map i h (edge q x c) = edge q (A.map i h x) ((A.tors 2).map i h c) := by
  unfold edge twoTor
  rw [P.map_smul,P.map_split,q.naturality,(torsMap 2 u).naturality]; rfl

lemma covary : edge q (x + c.val) d =
    unit ((error P u).app f c d) • edge q x d := by
  unfold edge
  let y := P.split x (twoTor u f d)
  let r := unit ((error P u).app f c d)
  have a : P.split (x + c.val) (twoTor u f d) = r • y := by
    rw [split_add]
    change (P.obj f).h.add y _ = _
    have he : r • (P.obj f).h.zero ((P.obj f).snd y) = P.split c.val (twoTor u f d) := by
      rw [show (P.obj f).snd y = _ from P.snd_split ..]
      exact P.weilVal_split ..
    have E := (P.obj f).h_add_smul (x := y) (y := (P.obj f).h.zero ((P.obj f).snd y)) 1 r
      (by simp)
    rwa [he, (P.obj f).h.add_zero, one_smul, one_mul] at E
  rw [a]
  exact smul_comm ..

lemma edge_add :
    edge q x (c+d) = (P.obj f).v.add (edge q x c) (edge q (x+c.val) d) := by
  rw [covary]
  unfold edge twoTor
  rw [← mul_smul, (P.obj f).v_add_smul _ _ (by simp), q.add, map_add, split_add_right,
    mul_comm _ (unit (q.q f d)), ← mul_assoc]
  rfl

lemma edge_zero :
    edge q x 0 = (P.obj f).v.zero ((2 : ℕ) • x) := by
  have h := edge_add q x 0 0
  rw [add_zero, show (0 : (A.tors 2).pt f).val = 0 by rfl, add_zero] at h
  simpa using (P.obj f).v.add_self_eq _ h.symm

lemma fourth : (P.obj f).v.mul 4 (edge q x c) = (P.obj f).v.zero ((2 : ℕ) • x) := by
  have he : (unit ((error P u).app f c c)) ^ (2:ℤ) = 1 := by
    rw [show (2:ℤ) = 1+1 from rfl, zpow_add, zpow_one]
    have : (error P u).app f c c + (error P u).app f c c = 0 := by
      rw [← map_add, two_tor_add, map_zero]
    exact congrArg unit this
  have h := congrArg ((P.obj f).v.mul 2) (edge_add q x c c)
  rw [two_tor_add, edge_zero, FrameGrid.Side.mul_zero, covary,
    (P.obj f).v.mul_add _ (by rw [FrameGrid.fst_smul]),
    FrameGrid.v_mul_smul, he, one_smul, ← FrameGrid.Side.add_mul] at h
  exact h.symm

end Half

namespace Halving
variable (u : A ⟶ B)

/-!
For an explicit fpqc descent, collect frames of P(x,u y) over all lifts 2y=x.
Transport from y to y+c by vertical addition of the `edge`, i.e. the Weil
splitting (from moving the scalar 2 across the pairing) corrected by
the refinement q(c). The correction ensures transport composes, so
we have meaningful ratios between these frames; that is a descent
code. On fourth powers the edges disappear.
-/

@[ext]
structure Frame (p : A.space.Arg) where
  y : A.pt p.ι
  val : (P.obj p.ι).E
  eq : (2 : ℕ) • y = p.x
  fst : (P.obj p.ι).fst val = p.x
  snd : (P.obj p.ι).snd val = u.app _ y

variable {p r : A.space.Arg}
variable [A.IsAV] [CharZero K]

@[instance_reducible]
def ctx : Ctx A.space where
  obj := Frame P u
  map i s := {
    y := A.map _ i.base.w s.y
    val := P.map _ i.base.w s.val
    eq := by rw [← map_nsmul,s.eq]; exact i.comm
    fst := by rw [P.fst_map,s.fst]; exact i.comm
    snd := by rw [P.snd_map,s.snd, u.naturality] }
  map_id s := Frame.ext (A.map_id _) (P.space.map_id _)
  map_map i j s := Frame.ext (A.map_map ..) (P.space.map_map ..)
  cover p := by
    obtain ⟨_,_,i,hi,y,hy⟩ :=
      (A.nsmul_finiteIsogeny (n := 2) (by norm_num)).exact.fpqcEpi p.x
    change A.pt (i.comp p.ι) at y
    have e : (2 : ℕ) • y = A.map i rfl p.x := by rw [two_smul] at hy ⊢; exact hy
    obtain ⟨_,_,j,hj,x,hx⟩ := P.proj_fpqcEpi ((2 : ℕ) • y, u.app _ y)
    let y' := A.map (g := j.comp (i.comp p.ι)) j rfl y
    have e' : A.map (g := j.comp (i.comp p.ι)) j rfl ((2 : ℕ) • y) =
        A.map (j.comp i) rfl p.x := by
      rw [e]
      exact A.map_map ..
    exact ⟨_,p.to (.of (j.comp i)), ff_comp hi hj, ⟨y',x,
      (map_nsmul _ _ _).symm.trans e',
      (congrArg Prod.fst hx).trans e',
      (congrArg Prod.snd hx).trans (u.naturality _ _ _).symm⟩⟩

open Half

variable {P u} (q : (error P u).Quadratic) (s t w : ctx P u p)

def diff : (A.tors 2).pt p.ι := ⟨s.y-t.y,by
  change (2 : ℕ) • (s.y-t.y) = 0
  rw [smul_sub,s.eq,t.eq, sub_self]⟩

def step := edge q t.y (diff s t)

lemma step_fst : (P.obj p.ι).fst (step q s t) = p.x := by rw [step,Half.fst,t.eq]

lemma step_link : (P.obj p.ι).fst t.val = (P.obj p.ι).fst (step q s t) :=
  t.fst.trans (step_fst ..).symm

lemma step_trans : (P.obj p.ι).v.add (step q t w) (step q s t) = step q s w := by
  have h : diff t w + diff s t = diff s w := Subtype.ext (by
    change t.y-w.y+(s.y-t.y)=s.y-w.y; abel)
  have k : w.y + (diff t w).val = t.y := by change w.y+(t.y-w.y)=t.y; abel
  unfold step
  rw [← h,edge_add,k]

lemma step_map (i : p ⟶ r) : P.map _ i.base.w (step q s t) =
    step q ((ctx P u).map i s) ((ctx P u).map i t) := by
  unfold step
  rw [Half.map]
  exact congrArg _ (Subtype.ext (map_sub (A.map _ i.base.w) s.y t.y))

def move := (P.obj p.ι).v.add t.val (step q s t)

lemma mf : (P.obj p.ι).fst s.val = (P.obj p.ι).fst (move q s t) := by
  rw [move, FrameGrid.Side.idx_add _ (step_link ..),s.fst,t.fst]

lemma ms : (P.obj p.ι).snd s.val = (P.obj p.ι).snd (move q s t) := by
  rw [move, (P.obj _).v.proj_add (step_link ..),s.snd,t.snd,step,Half.snd, ← map_add]
  exact congrArg _ (by change s.y = t.y + (s.y - t.y); abel)

def weight := (P.obj p.ι).ratio s.val (move q s t)

lemma scale : weight q s t • move q s t = s.val :=
  (P.obj p.ι).ratio_smul (mf ..) (ms ..)

def code : (ctx P u).Code where
  app := weight q
  cocycle s t w := by
    apply (P.obj _).eq_ratio
    rw [mul_smul, move, ← step_trans q s t w,
      ← FrameGrid.Side.assoc _ (step_link ..) (by rw [step_fst,step_fst])]
    change _ • _ • (P.obj _).v.add (move q t w) _ = _
    rw [(P.obj _).smul_v (weight q t w)
      (by rw [← mf]; exact step_link ..), scale]
    exact scale ..
  naturality i s t := by
    unfold weight
    rw [P.map_ratio _ i.base.w (mf ..) (ms ..), move,move,
      P.map_v _ i.base.w (step_link ..), step_map]
    rfl

def token (P : Biext A B) (u : A ⟶ B) : P.panel.Token (ctx P u)
    (Var.gen _) ((2:ℕ) • Var.push u (Var.gen _)) where
  val s := (P.obj _).v.mul 4 s.val
  fst s := ((P.obj _).v.idx_mul ..).trans s.fst
  snd {p} s := by
    change (P.obj _).snd _ = _
    rw [Var.nsmul_app,(P.obj _).v.proj_mul,s.snd]
    change _ = (2 : ℕ) • u.app _ p.x
    rw [← s.eq,map_nsmul,← mul_smul]
    norm_num
    exact natCast_zsmul _ (4:ℕ)
  naturality _ _ := P.map_v_mul ..

lemma move_fourth : (P.obj _).v.mul 4 (move q s t) = (P.obj _).v.mul 4 t.val := by
  rw [move, FrameGrid.Side.mul_add _ _ (step_link ..), step, fourth]
  have e : (2 : ℕ) • t.y = (P.obj _).fst ((P.obj _).v.mul 4 t.val) := by
    rw [(P.obj _).v.idx_mul,t.eq,t.fst]
  rw [e,FrameGrid.Side.add_zero]

lemma token_weight : (token P u).weight = code q ^ (4:ℕ) := by
  apply Panel.Token.weight_eq
  intro p s t
  rw [Ctx.Code.pow_app]
  change weight q s t ^ (4:ℕ) • (P.obj _).v.mul 4 t.val = (P.obj _).v.mul 4 s.val
  rw [← move_fourth q s t, ← zpow_natCast, show ((4:ℕ) : ℤ) = 4 from rfl,
    ← FrameGrid.v_mul_smul,scale]

end Halving

open Halving GS.Var

/-- Obtain a line whose fourth power is the square of the graph line. -/
lemma exists_half [A.IsAV] [CharZero K] [IsAlgClosed K] (u : A ⟶ B)
    (h : P.IsAdjoint P.flip u u) :
    ∃ M : LineBundle A.space, (4:ℕ) • M.cl = (2:ℕ) • (P.diagonal u).cl := by
  have := GS.finiteFree_tors A (n := 2) (by norm_num)
  obtain ⟨q⟩ := GS.Bichar.Lift.quadratic (Half.symm P u h)
  obtain ⟨M,v,e⟩ := (code q).effective
  refine ⟨M,?_⟩
  rw [← LineBundle.cl_pow]
  refine ((v.pow 4).cl_eq (token P u).recipe
    ((v.weight_pow 4).trans (by rw [e]; exact (token_weight q).symm))).trans ?_
  exact P.biPrimitive.right.nsmul_pull ((push u) (gen A)) (gen A) 2

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
