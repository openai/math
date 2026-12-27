module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Atlas.Subdivide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideBerth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# Changing categories
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory Wide

universe v v' u u'

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

namespace Tide

variable (T : Tide V C)

theorem canPush (q : ℝ) : (T.X q).CanPush F :=
  (T.X q).canPush_of_split F (T.split q)

@[instance_reducible]
def push : Tide V D where
  X q := (T.X q).push F (T.canPush F q)
  split q := ((T.split q).basis.pushBasis F).isSplit
  inc h := (T.inc h).push F (T.canPush F _) (T.canPush F _)
  fits h := (T.fits h).push F _ _
  inc_refl _ := by simp
  inc_inc h k := by rw [← Wide.Hom.push_comp, T.inc_inc]

@[simp] theorem push_X (q) : (T.push F).X q = (T.X q).push F (T.canPush F q) := rfl

@[simp] theorem push_inc {q r} (h : q ≤ r) :
    (T.push F).inc h = (T.inc h).push F (T.canPush F q) (T.canPush F r) := rfl


variable {q r : ℝ}

@[reassoc (attr := simp)]
theorem push_alpha {a} (h : q ≤ r) (ha : (T.X q).High a) (hb : (T.X r).High a) :
    (T.push F).alpha h ha hb = F.map (T.alpha h ha hb) :=
  (T.inc h).push_onE F _ _ ha hb ((T.fits h).refl a)

@[reassoc (attr := simp)]
theorem push_alphaBand (h : q ≤ r) (w : V) (k l) :
    (T.push F).alphaBand h w k l = F.map (T.alphaBand h w k l) :=
  ((T.inc h).localMap w).push_app F _ _ ((T.fits h w).refl k) ((T.fits h w).refl l)

variable {T}

theorem Regular.push (H : T.Regular) : (T.push F).Regular := by
  intro q r h w k l
  have := H h w k l
  rw [push_alphaBand]
  infer_instance

namespace Port

variable (P : T.Port v) (hP : P.B.CanPush F)

@[instance_reducible]
def push : (T.push F).Port v where
  B := P.B.push F hP
  beta q := (P.beta q).push F ((T.canPush F q).band v) hP
  fits q := (P.fits q).push F _ _
  regular q k l := by
    have := P.regular q k l
    rw [(P.beta q).push_app F _ _ ((P.fits q).refl k) ((P.fits q).refl l)]
    infer_instance
  comm h := by
    rw [push_inc, Wide.Hom.localMap_push, ← Band.Hom.push_comp, P.comm]


@[simp] theorem push_B : (P.push F hP).B = P.B.push F hP := rfl

@[simp] theorem push_beta (q) :
    (P.push F hP).beta q = (P.beta q).push F ((T.canPush F q).band v) hP := rfl

@[reassoc (attr := simp)]
theorem push_betaBand (q k l) :
    (P.push F hP).betaBand q k l = F.map (P.betaBand q k l) :=
  (P.beta q).push_app F _ _ ((P.fits q).refl k) ((P.fits q).refl l)

end Port

namespace Hom
variable {U W : Tide V C}

def push (f : T ⟶ U) : T.push F ⟶ U.push F where
  app q := (f.app q).push F (T.canPush F q) (U.canPush F q)
  comm h := by rw [push_inc, push_inc, ← Wide.Hom.push_comp, ← Wide.Hom.push_comp, f.comm]

@[simp]
theorem push_app (f : T ⟶ U) (q) :
    (f.push F).app q = (f.app q).push F (T.canPush F q) (U.canPush F q) := rfl

@[simp]
theorem push_id : push F (𝟙 T) = 𝟙 _ :=
  hom_ext (by simp)

theorem push_comp (f : T ⟶ U) (g : U ⟶ W) : push F (f ≫ g) = push F f ≫ push F g :=
  hom_ext (fun q => Wide.Hom.push_comp F (T.canPush F q) (U.canPush F q)
    (W.canPush F q) (f.app q) (g.app q))


@[simp]
theorem push_zero : push F (0 : T ⟶ U) = 0 :=
  hom_ext (by simp)

@[simp]
theorem push_add (f g : T ⟶ U) : push F (f + g) = push F f + push F g :=
  hom_ext (by simp)

@[reassoc]
theorem push_onE (f : T ⟶ U) (q) {a b}
    (ha : (T.X q).High a) (hb : (U.X q).High b) (hf : (f.app q).Allows a b) :
    ((f.push F).app q).onE ha hb (hf.push F _ _) = F.map ((f.app q).onE ha hb hf) :=
  (f.app q).push_onE F _ _ ha hb hf

end Hom

def pushFunctor : Tide V C ⥤ Tide V D where
  obj T := T.push F
  map f := f.push F
  map_id _ := Hom.push_id F
  map_comp := Hom.push_comp F

instance : (pushFunctor (V := V) F).Additive where
  map_add := Hom.push_add F _ _

variable {U : Tide V C} {K L : C}

@[instance_reducible]
def Form.push (R : T.Form K) : (T.push F).Form (F.obj K) where
  atE t _ ha := F.map (R.atE t ha)
  inc_atE _ _ _ _ _ := by simp [← F.map_comp]
  alpha_atE _ _ := by simp [← F.map_comp]

@[simp]
theorem Form.push_atE (R : T.Form K) (t) {a} (ha : (T.X t).High a) :
    (R.push F).atE t ha = F.map (R.atE t ha) := rfl

theorem Form.push_post (R : T.Form K) (g : K ⟶ L) :
    (R.post g).push F = (R.push F).post (F.map g) := by ext; simp


theorem Form.push_pre (R : U.Form K) (f : T ⟶ U) :
    (R.pre f).push F = (R.push F).pre (f.push F) := by
  ext t a ha
  obtain ⟨b,hb,hf,_⟩ := (f.app t).both_high (f.app t) a
  rw [← (R.push F).onE_atE _ t ha hb
    (show ((f.push F).app t).Allows a b from hf.push F _ _), f.push_onE F t ha hb hf]
  simp [← F.map_comp, R.onE_atE]

variable {h : q ≤ r}

namespace Step

@[instance_reducible]
def push (S : T.Step h) : (T.push F).Step h where
  K := F.obj S.K
  read := S.read.push F
  splits ha hb := by
    rw [push_alpha]
    exact ⟨(S.splits ha hb).some.map F⟩

@[simp] theorem push_K (S : T.Step h) : (S.push F).K = F.obj S.K := rfl
@[simp] theorem push_read (S : T.Step h) : (S.push F).read = S.read.push F := rfl

namespace Respects
variable {S : T.Step h} {R : U.Step h} {f : T ⟶ U} (hf : S.Respects R f)

include hf
theorem push : (S.push F).Respects (R.push F) (f.push F) :=
  ⟨F.map hf.map, by rw [push_read, push_read, ← Form.push_post, hf.read_map, Form.push_pre]⟩

theorem push_map : (hf.push F).map = F.map hf.map :=
  (S.push F).ext (by rw [(hf.push F).read_map, push_read, push_read, ← Form.push_post,
    hf.read_map, Form.push_pre])

end Respects
end Step


namespace Atlas
variable (A : T.Atlas)

@[instance_reducible]
def push : (T.push F).Atlas where
  step h := (A.step h).push F
  nested h h' hq hr := ⟨F.map (A.proj h h' hq hr), fun _ _ _ => by
    simp [← F.map_comp]⟩

@[simp] theorem push_step (h : q ≤ r) : (A.push F).step h = (A.step h).push F := rfl
@[simp] theorem push_K (h : q ≤ r) : (A.push F).K h = F.obj (A.K h) := rfl
@[simp] theorem push_read (h : q ≤ r) : (A.push F).read h = (A.read h).push F := rfl

@[simp]
theorem push_proj {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    (A.push F).proj h h' hq hr = F.map (A.proj h h' hq hr) :=
  ((A.push F).step h).ext (by
    change ((A.push F).read h).post _ = ((A.push F).read h).post _
    rw [post_proj, push_read, push_read, ← Form.push_post, post_proj])

@[simp]
theorem push_inject {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    (A.push F).inject h h' hq hr = F.map (A.inject h h' hq hr) :=
  (A.push F).proj_ext₃ h h' hq hr
    (by rw [inject_left, push_proj, ← F.map_comp, inject_left, F.map_zero])
    (by rw [inject_proj, push_proj, ← F.map_comp, inject_proj, F.map_id]; rfl)
    (by rw [inject_right, push_proj, ← F.map_comp, inject_right, F.map_zero])

variable {A} {B : U.Atlas} {f : T ⟶ U}

theorem Respects.push (hf : A.Respects B f) :
    (A.push F).Respects (B.push F) (f.push F) :=
  fun h => (hf h).push F

end Atlas

namespace Berth
variable (B : T.Berth h)

@[instance_reducible]
def push : (T.push F).Berth h where
  pole := B.pole
  hq := B.hq
  hr := B.hr
  K := F.obj B.K
  π := F.map B.π
  splits := by rw [push_alpha]; exact ⟨B.splits.some.map F⟩


@[simp] theorem push_pole : (B.push F).pole = B.pole := rfl
@[simp] theorem push_K : (B.push F).K = F.obj B.K := rfl
@[simp] theorem push_π : (B.push F).π = F.map B.π := rfl

end Berth

end Tide

namespace XTide
variable (X : XTide v C)

@[instance_reducible]
def push : XTide v D where
  toTide := X.toTide.push F
  frame q := (X.frame q).push F
  port := X.port.push F (X.basis.canPush F)
  basis := X.basis.push F

@[simp] theorem push_toTide : (X.push F).toTide = X.toTide.push F := rfl
@[simp] theorem push_frame (q) : (X.push F).frame q = (X.frame q).push F := rfl
@[simp] theorem push_port : (X.push F).port = X.port.push F (X.basis.canPush F) := rfl
@[simp] theorem push_basis : (X.push F).basis = X.basis.push F := rfl

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
