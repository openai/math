module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category HomologicalComplex _root_.CochainComplex CochainComplex
namespace BSD.P4

structure Trine (C : Type*) [Category* C] where
  X : C
  B : C
  N : C
  R : C
  i : X ⟶ B
  j : X ⟶ N
  k : X ⟶ R

namespace Trine

variable {C D : Type*} [Category* C] [Category* D]
variable {U V W : Trine C}

@[ext] structure Hom (U V : Trine C) where
  X : U.X ⟶ V.X
  B : U.B ⟶ V.B
  N : U.N ⟶ V.N
  R : U.R ⟶ V.R
  wi : U.i ≫ B = X ≫ V.i
  wj : U.j ≫ N = X ≫ V.j
  wk : U.k ≫ R = X ≫ V.k

attribute [reassoc] Hom.wi Hom.wj Hom.wk

variable (U) in
def post (F : C ⥤ D) : Trine D where
  X := F.obj U.X
  B := F.obj U.B
  N := F.obj U.N
  R := F.obj U.R
  i := F.map U.i
  j := F.map U.j
  k := F.map U.k

def Hom.post (a : Hom U V) (F : C ⥤ D) : Hom (U.post F) (V.post F) where
  X := F.map a.X
  B := F.map a.B
  N := F.map a.N
  R := F.map a.R
  wi := by simp only [Trine.post, ← F.map_comp, a.wi]
  wj := by simp only [Trine.post, ← F.map_comp, a.wj]
  wk := by simp only [Trine.post, ← F.map_comp, a.wk]

def Hom.comp (a : Hom U V) (b : Hom V W) : Hom U W where
  X := a.X ≫ b.X
  B := a.B ≫ b.B
  N := a.N ≫ b.N
  R := a.R ≫ b.R
  wi := by rw [a.wi_assoc,b.wi,assoc]
  wj := by rw [a.wj_assoc,b.wj,assoc]
  wk := by rw [a.wk_assoc,b.wk,assoc]

structure SES [Abelian C] (a : Hom U V) (b : Hom V W) : Prop where
  X : IsSES a.X b.X
  B : IsSES a.B b.B
  N : IsSES a.N b.N
  R : IsSES a.R b.R

lemma SES.post [Abelian C] [Abelian D] {a : Hom U V} {b : Hom V W} (h : SES a b)
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    SES (a.post F) (b.post F) where
  X := h.X.map F
  B := h.B.map F
  N := h.N.map F
  R := h.R.map F

section Loc

-- Make sum choices uniform across categories.
attribute [local instance] Abelian.hasFiniteBiproducts

variable [Abelian C]
variable (U)

abbrev Loc := U.B ⊞ (U.N ⊞ U.R)

def πB : U.Loc ⟶ U.B := biprod.fst
def πN : U.Loc ⟶ U.N := biprod.snd ≫ biprod.fst
def πR : U.Loc ⟶ U.R := biprod.snd ≫ biprod.snd

def ιB : U.B ⟶ U.Loc := biprod.inl
def ιN : U.N ⟶ U.Loc := biprod.inl ≫ biprod.inr
def ιR : U.R ⟶ U.Loc := biprod.inr ≫ biprod.inr

@[reassoc (attr := simp)]
lemma ιB_πB : U.ιB ≫ U.πB = 𝟙 _ := by simp [ιB, πB]

@[reassoc (attr := simp)]
lemma ιB_πN : U.ιB ≫ U.πN = 0 := by simp [ιB, πN]

@[reassoc (attr := simp)]
lemma ιB_πR : U.ιB ≫ U.πR = 0 := by simp [ιB, πR]

@[reassoc (attr := simp)]
lemma ιN_πB : U.ιN ≫ U.πB = 0 := by simp [ιN, πB]

@[reassoc (attr := simp)]
lemma ιN_πN : U.ιN ≫ U.πN = 𝟙 _ := by simp [ιN, πN]

@[reassoc (attr := simp)]
lemma ιN_πR : U.ιN ≫ U.πR = 0 := by simp [ιN, πR]

@[reassoc (attr := simp)]
lemma ιR_πB : U.ιR ≫ U.πB = 0 := by simp [ιR, πB]

@[reassoc (attr := simp)]
lemma ιR_πN : U.ιR ≫ U.πN = 0 := by simp [ιR, πN]

@[reassoc (attr := simp)]
lemma ιR_πR : U.ιR ≫ U.πR = 𝟙 _ := by simp [ιR, πR]

lemma ext {A : C} {x y : A ⟶ U.Loc}
    (b : x ≫ U.πB = y ≫ U.πB)
    (n : x ≫ U.πN = y ≫ U.πN)
    (r : x ≫ U.πR = y ≫ U.πR) :
    x = y := by
  apply biprod.hom_ext _ _ b
  apply biprod.hom_ext
  · simpa only [assoc] using! n
  · simpa only [assoc] using! r

lemma total :
    U.πB ≫ U.ιB + U.πN ≫ U.ιN + U.πR ≫ U.ιR = 𝟙 _ := by
  apply U.ext <;> simp


def f : U.X ⟶ U.Loc := biprod.lift U.i (biprod.lift U.j U.k)

@[reassoc (attr := simp)]
lemma f_πB : U.f ≫ U.πB = U.i := by simp [f, πB]

@[reassoc (attr := simp)]
lemma f_πN : U.f ≫ U.πN = U.j := by simp [f, πN]

@[reassoc (attr := simp)]
lemma f_πR : U.f ≫ U.πR = U.k := by simp [f, πR]

variable {U} (a : Hom U V)

def Hom.loc : U.Loc ⟶ V.Loc := biprod.map a.B (biprod.map a.N a.R)

namespace Hom

@[reassoc]
lemma loc_πB : a.loc ≫ V.πB = U.πB ≫ a.B := by simp [loc, πB]

@[reassoc]
lemma ιB_loc : U.ιB ≫ a.loc = a.B ≫ V.ιB := by simp [loc, ιB]

@[reassoc]
lemma loc_πN : a.loc ≫ V.πN = U.πN ≫ a.N := by simp [loc, πN]

@[reassoc]
lemma ιN_loc : U.ιN ≫ a.loc = a.N ≫ V.ιN := by simp [loc, ιN]

@[reassoc]
lemma loc_πR : a.loc ≫ V.πR = U.πR ≫ a.R := by simp [loc, πR]

@[reassoc]
lemma ιR_loc : U.ιR ≫ a.loc = a.R ≫ V.ιR := by simp [loc, ιR]

@[reassoc]
lemma w : U.f ≫ a.loc = a.X ≫ V.f := by
  apply V.ext
  · simp [a.loc_πB, a.wi]
  · simp [a.loc_πN, a.wj]
  · simp [a.loc_πR, a.wk]

lemma comp_loc (b : Hom V W) :
    (a.comp b).loc = a.loc ≫ b.loc := by
  simp only [loc, comp]
  ext <;> simp

end Hom
end Loc

attribute [local instance] Abelian.hasFiniteBiproducts

section Cone
variable [Abelian C] {M E L : Trine (CochainComplex C ℤ)}

abbrev cone (M : Trine (CochainComplex C ℤ)) := mappingCone M.f

def Hom.map (a : Hom M E) : M.cone ⟶ E.cone := mappingCone.map _ _ _ _ a.w

lemma Hom.comp_map (a : Hom M E) (b : Hom E L) :
    (a.comp b).map = a.map ≫ b.map := by
  simp only [map, comp_loc]
  exact mappingCone.map_comp ..

variable (M) {A : C}
open mappingCone

def wheel (m : ℤ) (x : A ⟶ M.X.X (m+1))
    (b : A ⟶ M.B.X m) (n : A ⟶ M.N.X m) (r : A ⟶ M.R.X m) :
    A ⟶ M.cone.X m :=
  liftX _ m x (b ≫ M.ιB.f m + n ≫ M.ιN.f m + r ≫ M.ιR.f m)

section
variable (m : ℤ) (x : A ⟶ M.X.X (m+1))
    (b : A ⟶ M.B.X m) (n : A ⟶ M.N.X m) (r : A ⟶ M.R.X m)

@[reassoc (attr := simp)]
lemma wheel_fstX :
    M.wheel m x b n r ≫ fstX _ _ = x := liftX_fstX ..

@[reassoc (attr := simp)]
lemma wheel_B :
    M.wheel m x b n r ≫ sndX _ _ ≫ M.πB.f m = b := by
  rw [wheel, liftX_sndX_assoc]
  simp [← comp_f]

@[reassoc (attr := simp)]
lemma wheel_N :
    M.wheel m x b n r ≫ sndX _ _ ≫ M.πN.f m = n := by
  rw [wheel, liftX_sndX_assoc]
  simp [← comp_f]

@[reassoc (attr := simp)]
lemma wheel_R :
    M.wheel m x b n r ≫ sndX _ _ ≫ M.πR.f m = r := by
  rw [wheel, liftX_sndX_assoc]
  simp [← comp_f]

lemma cone_ext {u v : A ⟶ M.cone.X m}
    (hx : u ≫ fstX _ _ = v ≫ fstX _ _)
    (hb : u ≫ sndX _ _ ≫ M.πB.f m = v ≫ sndX _ _ ≫ M.πB.f m)
    (hn : u ≫ sndX _ _ ≫ M.πN.f m = v ≫ sndX _ _ ≫ M.πN.f m)
    (hr : u ≫ sndX _ _ ≫ M.πR.f m = v ≫ sndX _ _ ≫ M.πR.f m) :
    u = v := by
  refine ext_toX _ _ hx ?_
  have e := congrArg (·.f m) M.total
  simp only [add_f_apply, comp_f, id_f] at e
  rw [← comp_id (sndX ..), ← e]
  simp [reassoc_of% hb, reassoc_of% hn, reassoc_of% hr]

@[reassoc]
lemma wheel_d :
    M.wheel m x b n r ≫ M.cone.d m (m+1) =
      M.wheel (m+1) (-(x ≫ M.X.d _ _))
        (x ≫ M.i.f _ + b ≫ M.B.d _ _)
        (x ≫ M.j.f _ + n ≫ M.N.d _ _)
        (x ≫ M.k.f _ + r ≫ M.R.d _ _) := by
  apply M.cone_ext
  · simp [d_fstX]
  · rw [assoc, d_sndX_assoc, Preadditive.add_comp, assoc, ← comp_f, M.f_πB, assoc, ← M.πB.comm]
    simp [-HomologicalComplex.Hom.comm]
  · rw [assoc, d_sndX_assoc, Preadditive.add_comp, assoc, ← comp_f, M.f_πN, assoc, ← M.πN.comm]
    simp [-HomologicalComplex.Hom.comm]
  · rw [assoc, d_sndX_assoc, Preadditive.add_comp, assoc, ← comp_f, M.f_πR, assoc, ← M.πR.comm]
    simp [-HomologicalComplex.Hom.comm]

@[reassoc]
lemma wheel_map (a : M.Hom E) :
    M.wheel m x b n r ≫ a.map.f m =
      E.wheel m (x ≫ a.X.f _) (b ≫ a.B.f _) (n ≫ a.N.f _) (r ≫ a.R.f _) := by
  apply E.cone_ext
  · simp [Hom.map, map_fstX]
  · rw [assoc, Hom.map, map_sndX_assoc, ← comp_f, a.loc_πB, comp_f]
    simp
  · rw [assoc, Hom.map, map_sndX_assoc, ← comp_f, a.loc_πN, comp_f]
    simp
  · rw [assoc, Hom.map, map_sndX_assoc, ← comp_f, a.loc_πR, comp_f]
    simp
end

@[simp] lemma wheel_zero (m : ℤ) :
    M.wheel (A := A) m 0 0 0 0 = 0 := by apply M.cone_ext <;> simp

variable (E A)

/-- Compatible local lifts. -/
structure Leaf where
  lB : A ⟶ E.B.X 1
  γ : A ⟶ E.N.X 1
  dl : lB ≫ E.B.d 1 2 = 0
  dγ : γ ≫ E.N.d 1 2 = 0

variable {A M E}

namespace Leaf

set_option backward.isDefEq.respectTransparency false

variable (h : E.Leaf A)

def cycle : A ⟶ E.cone.X 1 := E.wheel 1 0 (-h.lB) (-h.γ) 0

lemma cycle_d : h.cycle ≫ E.cone.d 1 2 = 0 := by
  rw [cycle, show (2:ℤ) = 1 + 1 from rfl, wheel_d]
  simp [h.dl, h.dγ]

def cl : A ⟶ E.cone.homology 1 := E.cone.classOf 1 _ h.cycle_d

lemma cycle_map (p : E.Hom L) (k : L.Leaf A)
    (hb : h.lB ≫ p.B.f 1 = k.lB) (hn : h.γ ≫ p.N.f 1 = k.γ) :
    h.cycle ≫ p.map.f 1 = k.cycle := by simp [cycle, wheel_map, hb, hn]

lemma cl_map (p : E.Hom L) (k : L.Leaf A)
    (hb : h.lB ≫ p.B.f 1 = k.lB) (hn : h.γ ≫ p.N.f 1 = k.γ) :
    h.cl ≫ homologyMap p.map 1 = k.cl := by
  simp only [cl, classOf_map, cycle_map h p k hb hn]

structure Above (p : E.Hom L) (w : A ⟶ L.X.X 1) : Prop where
  dw : w ≫ L.X.d 1 2 = 0
  i : h.lB ≫ p.B.f 1 = w ≫ L.i.f 1
  j : h.γ ≫ p.N.f 1 = w ≫ L.j.f 1
  k : w ≫ L.k.f 1 = 0

/-- Four coordinates over M descending the cone cycle
`d (inl y) − inr local_lifts` for a singleton global choice y. -/
structure Descent (a : M.Hom E) (y : A ⟶ E.X.X 1) where
  x : A ⟶ M.X.X 2
  b : A ⟶ M.B.X 1
  n : A ⟶ M.N.X 1
  r : A ⟶ M.R.X 1
  lift_x : x ≫ a.X.f 2 = y ≫ E.X.d 1 2
  lift_b : b ≫ a.B.f 1 = y ≫ E.i.f 1 - h.lB
  lift_n : n ≫ a.N.f 1 = y ≫ E.j.f 1 - h.γ
  lift_r : r ≫ a.R.f 1 = y ≫ E.k.f 1


private lemma sf {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) (m) : IsSES (f.f m) (g.f m) :=
  h.map (eval _ _ m)

variable {a : M.Hom E} {p : E.Hom L}
variable {h} {y : A ⟶ E.X.X 1} (s : SES a p)

include s in
lemma exists_descent (hh : h.Above p (y ≫ p.X.f 1)) :
    Nonempty (h.Descent a y) := by
  have zx : (y ≫ E.X.d 1 2) ≫ p.X.f 2 = 0 := by
    rw [assoc, ← p.X.comm, ← assoc]
    exact hh.dw
  have zb : (y ≫ E.i.f 1 - h.lB) ≫ p.B.f 1 = 0 := by
    rw [Preadditive.sub_comp, hh.i, assoc, assoc, ← comp_f, p.wi, comp_f, sub_self]
  have zn : (y ≫ E.j.f 1 - h.γ) ≫ p.N.f 1 = 0 := by
    rw [Preadditive.sub_comp, hh.j, assoc, assoc, ← comp_f, p.wj, comp_f, sub_self]
  have zr : (y ≫ E.k.f 1) ≫ p.R.f 1 = 0 := by
    rw [assoc, ← comp_f, p.wk, comp_f, ← assoc]
    exact hh.k
  exact ⟨⟨_, _, _, _,
    (sf s.X 2).lift_f _ zx, (sf s.B 1).lift_f _ zb,
    (sf s.N 1).lift_f _ zn, (sf s.R 1).lift_f _ zr⟩⟩

namespace Descent

variable (d : h.Descent a y)

def cycle : A ⟶ M.cone.X 1 := M.wheel 1 (-d.x) d.b d.n d.r

lemma cycle_map :
    d.cycle ≫ a.map.f 1 =
      E.wheel 0 y 0 0 0 ≫ E.cone.d 0 1 + h.cycle := by
  erw [cycle, wheel_map, Preadditive.neg_comp, d.lift_x, d.lift_b,
    d.lift_n, d.lift_r, Leaf.cycle, wheel_d]
  apply E.cone_ext <;> simp [sub_eq_add_neg]

include s

lemma dx : d.x ≫ M.X.d 2 3 = 0 := by
  have := (sf s.X 3).mono
  rw [← cancel_mono (a.X.f 3), assoc, ← a.X.comm, ← assoc, d.lift_x]
  simp

lemma db : d.b ≫ M.B.d 1 2 = d.x ≫ M.i.f 2 := by
  have := (sf s.B 2).mono
  rw [← cancel_mono (a.B.f 2), assoc, ← a.B.comm, ← assoc, d.lift_b, assoc,
    ← comp_f, a.wi, comp_f, ← assoc, d.lift_x]
  simp [h.dl]

lemma dn : d.n ≫ M.N.d 1 2 = d.x ≫ M.j.f 2 := by
  have := (sf s.N 2).mono
  rw [← cancel_mono (a.N.f 2), assoc, ← a.N.comm, ← assoc, d.lift_n, assoc,
    ← comp_f, a.wj, comp_f, ← assoc, d.lift_x]
  simp [h.dγ]

lemma dr : d.r ≫ M.R.d 1 2 = d.x ≫ M.k.f 2 := by
  have := (sf s.R 2).mono
  rw [← cancel_mono (a.R.f 2), assoc, ← a.R.comm, ← assoc, assoc d.x,
    ← comp_f, a.wk, comp_f, ← assoc d.x, d.lift_x, d.lift_r]
  simp

lemma cycle_d : d.cycle ≫ M.cone.d 1 2 = 0 := by
  erw [cycle, wheel_d, Preadditive.neg_comp, Preadditive.neg_comp, Preadditive.neg_comp,
    Preadditive.neg_comp, d.dx s, d.db s, d.dn s, d.dr s]
  simp

def cl : A ⟶ M.cone.homology 1 :=
  M.cone.classOf 1 d.cycle (d.cycle_d s)

lemma cl_map : d.cl s ≫ homologyMap a.map 1 = h.cl := by
  rw [cl, Leaf.cl, classOf_map, ← cancel_mono (E.cone.homologyι 1),
    classOf_ι, classOf_ι, cycle_map]
  simp

end Descent

end Leaf
end Cone
end Trine
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
