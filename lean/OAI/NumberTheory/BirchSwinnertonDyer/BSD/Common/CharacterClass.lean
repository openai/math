module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CodeEffective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y : Sch R}

namespace Ctx.Code

variable {C D : Ctx X}

/-- The Picard class obtained by gluing. -/
def cl (c : C.Code) : X.Pics := c.effective.choose.cl

lemma cl_eq (c : C.Code) {L : LineBundle X} (v : C.Recipe L) (h : v.weight = c) :
    c.cl = L.cl :=
  let ⟨u,t⟩ := c.effective.choose_spec
  u.cl_eq v (t.trans h.symm)

@[simp] lemma cl_weight {L : LineBundle X} (v : C.Recipe L) : v.weight.cl = L.cl :=
  cl_eq _ v rfl

lemma exists_recipe (c : C.Code) {L : LineBundle X} (h : c.cl = L.cl) :
    ∃ v : C.Recipe L, v.weight = c := by
  obtain ⟨u,t⟩ := c.effective.choose_spec
  obtain ⟨f⟩ := LineBundle.cl_eq.mp h
  exact ⟨u.map f,by simp [t]⟩

@[simp] lemma cl_one : (1 : C.Code).cl = 0 :=
  cl_eq _ (Recipe.one C) Recipe.weight_one

@[simp] lemma cl_mul (a b : C.Code) : (a*b).cl = a.cl + b.cl := by
  obtain ⟨_,u,rfl⟩ := a.effective
  obtain ⟨_,v,rfl⟩ := b.effective
  rw [cl_weight,cl_weight,← u.weight_mul v,cl_weight,LineBundle.cl_mul]

@[simp] lemma cl_restrict (c : C.Code) (u : D ⟶ C) : (restrict u c).cl = c.cl := by
  obtain ⟨_,v,rfl⟩ := c.effective
  rw [cl_weight, ← v.weight_restrict, cl_weight]

@[simp] lemma cl_pull (c : C.Code) (u : Y ⟶ X) : (pull u c).cl = u.pullCls c.cl := by
  obtain ⟨_,v,rfl⟩ := c.effective
  rw [cl_weight, ← v.weight_pull, cl_weight]; rfl

@[simp] lemma cl_bc (c : C.Code) (f : R →+* S) : (bc f c).cl = X.bcCls f c.cl := by
  obtain ⟨_,v,rfl⟩ := c.effective
  rw [cl_weight, ← v.weight_bc, cl_weight]; rfl

end Ctx.Code

namespace GS.FpqcExact

variable {T G A : GS R} {i : T ⟶ G} {π : G ⟶ A} (h : FpqcExact i π)

@[instance_reducible] def ctx : Ctx A.space := Ctx.lifts π.space h.fpqcEpi

variable {p q : A.space.Arg}

/-- Underlying lift of a point. -/
abbrev val (s : h.ctx p) : G.pt p.ι := s.1

lemma diff_exists (s t : h.ctx p) : ∃ z, i.app _ z = h.val s - h.val t :=
  (h.exact _ _).mp (by
    rw [map_sub,sub_eq_zero]
    exact s.2.trans t.2.symm)

def diff (s t : h.ctx p) := (h.diff_exists s t).choose

lemma diff_image (s t : h.ctx p) : i.app _ (h.diff s t) = h.val s - h.val t :=
  (h.diff_exists s t).choose_spec

lemma diff_add_diff (s t u : h.ctx p) : h.diff s t + h.diff t u = h.diff s u := by
  apply h.injective _
  rw [map_add,diff_image,diff_image,diff_image,sub_add_sub_cancel]

lemma diff_map (j : p ⟶ q) (s t : h.ctx p) :
    h.diff (h.ctx.map j s) (h.ctx.map j t) = T.map j.φ j.base.w (h.diff s t) := by
  apply h.injective _
  rw [diff_image,i.naturality,diff_image,map_sub]
  rfl

def charCode (χ : T ⟶ Gm R) : h.ctx.Code where
  app s t := Additive.toMul (χ.app _ (h.diff s t))
  cocycle s t u := by rw [← diff_add_diff h s t u,map_add]; rfl
  naturality j s t := by rw [h.diff_map,χ.naturality]; rfl

lemma charCode_add (χ ψ : T ⟶ Gm R) :
    h.charCode (χ + ψ) = h.charCode χ * h.charCode ψ := rfl

/-- The Picard class associated to a character of the kernel. -/
def charClass : (T ⟶ Gm R) →+ A.space.Pics :=
  AddMonoidHom.mk' (fun χ => (h.charCode χ).cl)
    fun _ _ => by rw [charCode_add,Ctx.Code.cl_mul]

lemma charClass_eq (χ) {L : LineBundle A.space} (v : h.ctx.Recipe L)
    (hv : v.weight = h.charCode χ) : h.charClass χ = L.cl :=
  (h.charCode χ).cl_eq v hv

variable {T' G' A' : GS R} {i' : T' ⟶ G'} {π' : G' ⟶ A'} (h' : FpqcExact i' π')

section

variable (a : T ⟶ T') (b : G ⟶ G') (c : A ⟶ A')
  (l : i ≫ b = a ≫ i') (r : b ≫ π' = π ≫ c)

def ctxMap (r : b ≫ π' = π ≫ c) : h.ctx ⟶ h'.ctx.pull c.space where
  app s := ⟨b.app _ (h.val s),
    (congr($(r).app _ (h.val s))).trans (congrArg (c.space.app _) s.2)⟩
  naturality _ _ := Subtype.ext (b.naturality _ _ _)

include l

lemma diff_ctxMap (s t : h.ctx p) :
    h'.diff ((h.ctxMap h' b c r).app s) ((h.ctxMap h' b c r).app t) =
      a.app _ (h.diff s t) := by
  apply h'.injective _
  rw [diff_image]
  refine Eq.trans ?_ (congr($(l).app _ (h.diff s t)))
  change _ = b.app _ (i.app _ (h.diff s t))
  rw [diff_image,map_sub]
  rfl

lemma code_ctxMap (χ) :
    Ctx.Code.restrict (h.ctxMap h' b c r) (Ctx.Code.pull c.space (h'.charCode χ)) =
      h.charCode (a ≫ χ) :=
  Ctx.Code.ext fun _ s t =>
    congrArg (fun z => Additive.toMul (χ.app _ z)) (h.diff_ctxMap h' a b c l r s t)

include r

lemma pull_charClass (χ) :
    c.space.pullCls (h'.charClass χ) = h.charClass (a ≫ χ) := by
  have e := congrArg Ctx.Code.cl (h.code_ctxMap h' a b c l r χ)
  rw [Ctx.Code.cl_restrict,Ctx.Code.cl_pull] at e
  exact e

end

lemma primitive (χ) : A.Primitive (h.charClass χ) := by
  apply Primitive.of_prod
  let x := prodFst A A
  let y := prodSnd A A
  change (x+y).space.pullCls (h.charClass χ) =
    x.space.pullCls (h.charClass χ) + y.space.pullCls (h.charClass χ)
  rw [(h.prod h).pull_charClass h (prodFst ..) (prodFst ..) x rfl rfl,
      (h.prod h).pull_charClass h (prodSnd ..) (prodSnd ..) y rfl rfl,
      (h.prod h).pull_charClass h (prodFst .. + prodSnd ..) (prodFst .. + prodSnd ..) (x+y)]
  · rw [Preadditive.add_comp,map_add]
  · rw [Preadditive.comp_add, Preadditive.add_comp]; rfl
  · rw [Preadditive.comp_add, Preadditive.add_comp]; rfl

end GS.FpqcExact

open GS.Var

namespace Biext

variable {A B : GS R} (P : Biext A B)

/-- Second point classified as a line bundle class on the first factor. -/
def pointClass : B.pts R →+ A.space.Pics :=
  AddMonoidHom.mk' (fun y => pairCls (gen A) (const y) P.line.cl)
    (fun _ _ => by rw [map_add,P.biPrimitive.right_add])

lemma pointClass_def (y) :
    P.pointClass y = pairCls (gen A) (const y) P.line.cl := rfl

@[simp] lemma pull_pointClass (y) (a : A.Var X) :
    a.pullCls (P.pointClass y) = pairCls a (const y) P.line.cl := by
  rw [pointClass_def,pullCls_pairCls]; rfl

lemma primitive_pointClass (y) : A.Primitive (P.pointClass y) :=
  P.biPrimitive.left.primitive y

lemma bc_pointClass (y) (i : R →+* S) :
    A.space.bcCls i (P.pointClass y) =
      (P.bc i).pointClass (B.map i rfl y) := by
  rw [pointClass_def,bcCls_pair,bc_const]; rfl

lemma push_const {B' : GS R} (v : B' ⟶ B) (y : B'.pts R) :
    push v (const (X := X) y) = const (v.app _ y) :=
  GS.Var.ext fun _ _ => v.naturality _ _ _

variable {P} {A' B' : GS R}

lemma IsAdjoint.pointClass {Q : Biext A' B'} {u : A ⟶ A'} {v : B' ⟶ B}
    (h : P.IsAdjoint Q u v) (y : B'.pts R) :
    P.pointClass (v.app _ y) = u.space.pullCls (Q.pointClass y) := by
  rw [pointClass_def,← push_const,h.pair_eq,pointClass_def,pull_pairCls]
  rfl

variable (P) {T G : GS R}

/-- A splitting along π at y. -/
structure Splitting (π : G ⟶ A) (y : B.pts R) where
  val {S : Type} [CommRing S] {f : R →+* S} (z : G.pt f) : (P.obj f).E
  fst {S : Type} [CommRing S] {f : R →+* S} (z : G.pt f) : (P.obj f).fst (val z) = π.app _ z
  snd {S : Type} [CommRing S] {f : R →+* S} (z : G.pt f) : (P.obj f).snd (val z) = B.map f rfl y
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (j : S →+* T) (e : j.comp f = g) (z : G.pt f) :
    P.map j e (val z) = val (G.map j e z)
  add {S : Type} [CommRing S] {f : R →+* S} (z w : G.pt f) :
    val (z+w) = (P.obj f).h.add (val z) (val w)

variable {P} {i : T ⟶ G} {π : G ⟶ A} {y : B.pts R}

namespace Splitting

variable (u : P.Splitting π y)

/-- Restriction to T coincides with χ in units. -/
def On (i : T ⟶ G) (χ : T ⟶ GS.Gm R) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (z : T.pt f), u.val (i.app _ z) =
    (Additive.toMul (χ.app _ z) : Sˣ) • (P.obj f).h.zero (B.map f rfl y)

variable (h : GS.FpqcExact i π)

def token : P.panel.Token h.ctx (gen A) (const y) where
  val s := u.val (h.val s)
  fst s := (u.fst _).trans s.2
  snd _ := u.snd _
  naturality _ _ := u.naturality _ _ _

lemma weight_token {χ} (e : u.On i χ) : (u.token h).weight = h.charCode χ := by
  refine (u.token h).weight_eq _ fun p s t => ?_
  change (Additive.toMul (χ.app _ (h.diff s t)) : pˣ) • u.val (h.val t) = u.val (h.val s)
  have H : h.val s = i.app _ (h.diff s t) + h.val t := by rw [h.diff_image,sub_add_cancel]
  rw [H,u.add,e,← FrameGrid.smul_h,FrameGrid.Side.zero_add_of _ (u.snd _)]
  simp [u.snd]

lemma val_zero (f : R →+* S) :
    u.val (0 : G.pt f) = (P.obj f).h.zero (B.map f rfl y) := by
  have e := u.add (0 : G.pt f) 0
  rw [add_zero] at e
  exact ((P.obj f).h.add_self_eq _ e.symm).trans (by rw [u.snd])

lemma on_of_weight {χ} (e : (u.token h).weight = h.charCode χ) : u.On i χ := by
  intro S _ f z
  let p : A.space.Arg := .of (0 : A.pt f)
  let s : h.ctx p := ⟨i.app _ z,(h.exact _ _).mpr ⟨z,rfl⟩⟩
  let t : h.ctx p := ⟨(0 : G.pt f),map_zero (π.app _)⟩
  have hz : h.diff s t = z :=
    h.injective _ ((h.diff_image s t).trans (sub_zero _))
  have w := (u.token h).weight_smul s t
  rw [e] at w
  change (Additive.toMul (χ.app _ (h.diff s t)) : Sˣ) • u.val (0 : G.pt f) = _ at w
  rw [hz,u.val_zero] at w
  exact w.symm

lemma char_eq {χ} (e : u.On i χ) :
    h.charClass χ = P.pointClass y :=
  h.charClass_eq _ (u.token h).recipe (u.weight_token h e)

end Splitting

namespace SplittingBuild

variable {h : GS.FpqcExact i π} (x : P.panel.Token h.ctx (gen A) (const y))

def value {S : Type} [CommRing S] {f : R →+* S} (z : G.pt f) : (P.obj f).E :=
  x.val (p := .of (π.app _ z)) ⟨z,rfl⟩

lemma val_eq {p : A.space.Arg} (s : h.ctx p) : x.val s = value x (h.val s) := by
  rcases p with ⟨S,p⟩
  rcases s with ⟨z,e⟩
  change G.pt S.ι at z
  change π.app _ z = p at e
  subst p; rfl

lemma naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (j : S →+* T) (e : j.comp f = g) (z : G.pt f) :
    P.map j e (value x z) = value x (G.map j e z) :=
  x.naturality (Sch.Arg.hom j e (π.naturality j e z).symm) ⟨z,rfl⟩

section
open GS

def square (b : G.prod G ⟶ G) (c : A.prod A ⟶ A)
    (r : b ≫ π = prodMap π π ≫ c) :
    P.panel.Token (h.prod h).ctx (ofMor c.space) (const y) :=
  (x.pull c.space).restrict ((h.prod h).ctxMap h b c r)

lemma weight_square {χ} (e : x.weight = h.charCode χ)
    (a : T.prod T ⟶ T) (b : G.prod G ⟶ G) (c : A.prod A ⟶ A)
    (l : prodMap i i ≫ b = a ≫ i)
    (r : b ≫ π = prodMap π π ≫ c) :
    (square x b c r).weight = (h.prod h).charCode (a ≫ χ) := by
  refine ((x.pull c.space).weight_restrict ((h.prod h).ctxMap h b c r)).trans ?_
  rw [Panel.Token.weight_pull,e]
  exact (h.prod h).code_ctxMap h a b c l r χ

lemma square_val (b : G.prod G ⟶ G) (c : A.prod A ⟶ A)
    (r : b ≫ π = prodMap π π ≫ c) {p} (s : (h.prod h).ctx p) :
    (square x b c r).val s = value x (b.app _ ((h.prod h).val s)) :=
  val_eq x (((h.prod h).ctxMap h b c r).app s)

lemma add {χ} (e : x.weight = h.charCode χ)
    (rigid : Function.Injective ((A.prod A).eval (0 : (A.prod A).pts R)))
    (norm : value x (0 : G.pts R) = (P.obj (algebraMap R R)).h.zero y)
    {S : Type} [CommRing S] {f : R →+* S} (z w : G.pt f) :
    value x (z+w) = (P.obj f).h.add (value x z) (value x w) := by
  let U := square x (prodFst ..) (prodFst ..) rfl
  let V := square x (prodSnd ..) (prodSnd ..) rfl
  let W := square x (prodFst .. + prodSnd ..) (prodFst .. + prodSnd ..)
    (by rw [Preadditive.add_comp,Preadditive.comp_add]; rfl)
  have hw : W.weight = (P.join.token U V).weight := by
    unfold W U V
    rw [Panel.Join.weight_token, weight_square x e (prodFst .. + prodSnd ..),
      weight_square x e (prodFst ..), weight_square x e (prodSnd ..),
      Preadditive.add_comp,FpqcExact.charCode_add]
    · rfl
    · rfl
    · rw [Preadditive.add_comp,Preadditive.comp_add]; rfl
  let o := Sch.Arg.of (X := (A.prod A).space) (0 : (A.prod A).pts R)
  let s : (h.prod h).ctx o := ⟨(0 : (G.prod G).pts R),map_zero ((prodMap π π).app _)⟩
  have hs : W.val s = (P.join.token U V).val s := by
    unfold W U V
    rw [Panel.Join.token_val, square_val, square_val, square_val]
    change value x ((0 : G.pts R) + 0) = (P.obj _).h.add (value x 0) (value x 0)
    rw [add_zero,norm]
    simp
  let p := Sch.Arg.of (X := (A.prod A).space) (f := f) (π.app f z,π.app f w)
  let t : (h.prod h).ctx p := ⟨(z,w),rfl⟩
  have ht := W.coincide (P.join.token U V) rfl rfl hw (p := o) rigid s hs t
  unfold W U V at ht
  rw [Panel.Join.token_val, square_val, square_val, square_val] at ht
  exact ht

end
end SplittingBuild

open SplittingBuild in
lemma exists_splitting (h : GS.FpqcExact i π) (χ)
    (rigid : Function.Injective ((A.prod A).eval (0 : (A.prod A).pts R)))
    (k : h.charClass χ = P.pointClass y) : ∃ u : P.Splitting π y, u.On i χ := by
  obtain ⟨v,hv⟩ := (h.charCode χ).exists_recipe (L := P.panel.onPair (gen A) (const y)) k
  let z : G.pts R := 0
  let o := Sch.Arg.of (X := A.space) (π.app _ z)
  let s : h.ctx o := ⟨z,rfl⟩
  obtain ⟨x,e,t⟩ := P.panel.realize (gen A) (const y) v rfl o.x s
    ((P.obj _).h.zero y)
    (((P.obj _).h.proj_zero y).trans (map_zero (π.app _)).symm)
    (((P.obj _).h.idx_zero y).trans (B.map_id y).symm)
  have w := e.trans hv
  let u : P.Splitting π y := {
    val := value x
    fst z := x.fst (p := .of (π.app _ z)) ⟨z,rfl⟩
    snd z := x.snd (p := .of (π.app _ z)) ⟨z,rfl⟩
    naturality := naturality x
    add := add x w rigid t }
  have eq : u.token h = x := Panel.Token.ext fun _ _ => (val_eq x _).symm
  exact ⟨u,u.on_of_weight h (eq.symm ▸ w)⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
