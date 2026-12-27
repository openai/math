module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {G H G' H' : GS R} {C D : Ctx X}
variable {f : R →+* S} {g : R →+* T} {p q : X.Arg}

open GS.Var

/-- Frame grid without laws: a presentation of the frames on a product. -/
structure Panel (G H : GS R) where
  line : LineBundle (G.space.prod H.space)
  E {S : Type} [CommRing S] (f : R →+* S) : Type
  [action {S : Type} [CommRing S] {f : R →+* S} : MulAction Sˣ (E f)]
  fst {S : Type} [CommRing S] {f : R →+* S} : E f → G.pt f
  snd {S : Type} [CommRing S] {f : R →+* S} : E f → H.pt f
  map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) :
    E f → E g
  frame {S : Type} [CommRing S] {f : R →+* S} : E f ≃ line.Total f
  point_frame {S : Type} [CommRing S] {f : R →+* S} (x : E f) : (frame x).point = (fst x,snd x)
  frame_smul {S : Type} [CommRing S] {f : R →+* S} (r : Sˣ) (x : E f) : frame (r • x) = r • frame x
  frame_map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x) :
    frame (map i h x) = line.mapTotal i h (frame x)

attribute [instance] Panel.action

@[instance_reducible] def Biext.panel (P : Biext G H) : Panel G H where
  line := P.line
  E f := (P.obj f).E
  fst := (P.obj _).fst
  snd := (P.obj _).snd
  map := P.map
  frame := P.frame
  point_frame := P.point_frame
  frame_smul := P.frame_smul
  frame_map := P.frame_map

namespace Panel

@[instance_reducible] def canonical (L : LineBundle (G.space.prod H.space)) : Panel G H where
  line := L
  E := L.Total
  fst x := x.point.1
  snd x := x.point.2
  map := L.mapTotal
  frame := Equiv.refl _
  point_frame _ := rfl
  frame_smul _ _ := rfl
  frame_map _ _ _ := rfl

variable (P : Panel G H)

open Biext.Exchange in
@[instance_reducible] def flip : Panel H G where
  line := P.line.pull (swap ..)
  E := P.E
  fst := P.snd
  snd := P.fst
  map := P.map
  frame := P.frame.trans (equivalence P.line)
  point_frame x := congrArg Prod.swap (P.point_frame x)
  frame_smul r x := congrArg (equivalence P.line) (P.frame_smul r x)
  frame_map i h x := congrArg (equivalence P.line) (P.frame_map i h x)

lemma panel_flip (Q : Biext G H) : Q.flip.panel = Q.panel.flip := rfl

abbrev fiber (a : G.pt f) (b : H.pt f) := P.line.fiber (f := f) (a,b)

/-- Encode a frame. -/
def enc (a : G.pt f) (b : H.pt f) (u : (P.fiber a b).Frame) : P.E f :=
  P.frame.symm ⟨_,u⟩

variable (a : G.pt f) (b : H.pt f)

@[simp] lemma frame_enc (u) : P.frame (P.enc a b u) = ⟨_,u⟩ :=
  P.frame.apply_symm_apply _

lemma enc_injective : Function.Injective (P.enc a b) := by
  intro u v h
  have := congrArg P.frame h
  rw [frame_enc,frame_enc] at this
  exact (LineBundle.TotalRaw.mk.inj this).2.eq

@[simp] lemma fst_enc (u) : P.fst (P.enc a b u) = a :=
  congrArg Prod.fst (show (_,_) = (a,b) by rw [← P.point_frame,frame_enc])

@[simp] lemma snd_enc (u) : P.snd (P.enc a b u) = b :=
  congrArg Prod.snd (show (_,_) = (a,b) by rw [← P.point_frame,frame_enc])

lemma enc_smul (u) (r : Sˣ) : P.enc a b (r • u) = r • P.enc a b u :=
  P.frame.injective (by rw [frame_smul,frame_enc,frame_enc]; rfl)

lemma map_enc {a' : G.pt g} {b' : H.pt g} (u) (i : S →+* T) (h : i.comp f = g)
    (e : (G.space.prod H.space).map i h (a,b) = (a',b')) :
    P.map i h (P.enc a b u) = P.enc a' b' ((P.line.map i h e).frame u) := by
  apply P.frame.injective
  rw [frame_map,frame_enc,frame_enc]
  exact (LineBundle.Total.mapTo_eq _ i h e).symm

@[elab_as_elim] lemma induction {M : P.E f → Prop}
    (step : ∀ a b u, M (P.enc a b u)) (x : P.E f) : M x := by
  obtain ⟨⟨⟨a,b⟩,u⟩,rfl⟩ := P.frame.symm.surjective x
  exact step a b u

variable {a b}

lemma decode (x : P.E f) (ha : P.fst x = a) (hb : P.snd x = b) :
    ∃ u, P.enc a b u = x := by
  induction x using P.induction with
  | _ c d u =>
    rw [fst_enc] at ha
    rw [snd_enc] at hb
    subst a b
    exact ⟨_,rfl⟩

@[simp] lemma fst_smul (r : Sˣ) (x : P.E f) : P.fst (r • x) = P.fst x := by
  induction x using P.induction
  rw [← enc_smul,fst_enc,fst_enc]

@[simp] lemma snd_smul (r : Sˣ) (x : P.E f) : P.snd (r • x) = P.snd x :=
  P.flip.fst_smul r x

@[simp] lemma fst_map (i : S →+* T) (h : i.comp f = g) (x) :
    P.fst (P.map i h x) = G.map i h (P.fst x) := by
  induction x using P.induction
  rw [P.map_enc _ _ _ _ _ rfl,fst_enc,fst_enc]
  rfl

@[simp] lemma snd_map (i : S →+* T) (h : i.comp f = g) (x) :
    P.snd (P.map i h x) = H.map i h (P.snd x) :=
  P.flip.fst_map i h x

lemma smul_injective (x : P.E f) : Function.Injective (fun r : Sˣ => r • x) := by
  induction x using P.induction with
  | _ a b u =>
    intro r s e
    beta_reduce at e
    rw [← enc_smul,← enc_smul] at e
    exact u.smul_injective (P.enc_injective a b e)

lemma exists_smul {x y : P.E f} (ha : P.fst x = P.fst y) (hb : P.snd x = P.snd y) :
    ∃ r : Sˣ, r • y = x := by
  induction y using P.induction with
  | _ a b u =>
    rw [fst_enc] at ha
    rw [snd_enc] at hb
    obtain ⟨v,rfl⟩ := P.decode x ha hb
    exact ⟨v.ratio u,by rw [← enc_smul,LineMod.Frame.ratio_smul]⟩

variable (a : G.Var X) (b : H.Var X)

abbrev onPair : LineBundle X := P.line.pull (pair a b)

/-- In context C, a natural family of frames with coordinates a,b. -/
structure Token (C : Ctx X) (a : G.Var X) (b : H.Var X) where
  val {p : X.Arg} : C p → P.E p.ι
  fst {p : X.Arg} (s : C p) : P.fst (val s) = a.app _ p.x
  snd {p : X.Arg} (s : C p) : P.snd (val s) = b.app _ p.x
  naturality {p q : X.Arg} (i : p ⟶ q) (s : C p) :
    P.map i.φ i.base.w (val s) = val (C.map i s)

abbrev encode (p : X.Arg) : ((P.onPair a b).modAt p).Frame → P.E p.ι :=
  P.enc (a.app _ p.x) (b.app _ p.x)

lemma encode_smul (r : pˣ) (v) :
    P.encode a b p (r • v) = r • P.encode a b p v :=
  P.enc_smul ..

lemma encode_map (i : p ⟶ q) (v) :
    P.encode a b q (((P.onPair a b).transport i).frame v) =
      P.map i.φ i.base.w (P.encode a b p v) :=
  (P.map_enc _ _ _ _ _ (Sch.Arg.naturality (pair a b) i)).symm

@[instance_reducible] def ctx : Ctx X where
  obj p := {x : P.E p.ι // P.fst x = a.app _ p.x ∧ P.snd x = b.app _ p.x}
  map i x := ⟨P.map i.φ i.base.w x.val,
    by rw [fst_map,x.2.1]; exact Sch.Arg.naturality a.mor i,
    by rw [snd_map,x.2.2]; exact Sch.Arg.naturality b.mor i⟩
  map_id x := Subtype.ext (P.frame.injective
    ((P.frame_map _ _ _).trans (LineBundle.mapTotal_id _)))
  map_map i j x := by
    refine Subtype.ext (P.frame.injective ?_)
    change P.frame (P.map _ _ (P.map _ _ _)) = P.frame (P.map _ _ _)
    rw [frame_map,frame_map,frame_map,LineBundle.mapTotal_mapTotal]
    rfl
  cover p := by
    obtain ⟨q,i,h,⟨v⟩⟩ := (P.onPair a b).frameCtx.cover p
    exact ⟨q,i,h,⟨P.encode a b q v,P.fst_enc ..,P.snd_enc ..⟩⟩

def taut : P.Token (P.ctx a b) a b where
  val s := s.val
  fst s := s.2.1
  snd s := s.2.2
  naturality _ _ := rfl

def token (v : C.Recipe (P.onPair a b)) : P.Token C a b where
  val s := P.encode a b _ (v.app s)
  fst _ := P.fst_enc ..
  snd _ := P.snd_enc ..
  naturality _ _ := by rw [← encode_map,v.naturality]

namespace Token

variable {P a b}

/- We don't use simp attributes for fst/snd: the variables aren't
recoverable when applying these via definitional equality. -/

@[ext] theorem ext {x y : P.Token C a b}
    (h : ∀ (p : X.Arg) (s : C p), x.val s = y.val s) : x = y := by
  cases x; cases y; congr; funext; apply h

variable (x : P.Token C a b)

def restrict (f : D ⟶ C) : P.Token D a b where
  val s := x.val (f.app s)
  fst s := x.fst _
  snd s := x.snd _
  naturality _ _ := by rw [x.naturality,f.naturality]

def flip : P.flip.Token C b a where
  val := x.val
  fst := x.snd
  snd := x.fst
  naturality := x.naturality

def pull (u : Y ⟶ X) :
    P.Token (C.pull u) (precomp u a) (precomp u b) where
  val := x.val
  fst := x.fst
  snd := x.snd
  naturality i := x.naturality (i.push u)

lemma decode : ∃ v : C.Recipe (P.onPair a b),
    ∀ (p : X.Arg) (s : C p), P.encode a b p (v.app s) = x.val s := by
  have h (p : X.Arg) (s : C p) : ∃ u, P.encode a b p u = x.val s :=
    P.decode _ (x.fst s) (x.snd s)
  choose u hu using h
  refine ⟨⟨u _, fun {p q} i s => ?_⟩, hu⟩
  have : Function.Injective (P.encode a b q) := P.enc_injective ..
  apply this
  rw [encode_map,hu,hu,x.naturality]

def recipe : C.Recipe (P.onPair a b) := x.decode.choose

lemma recipe_val (s : C p) : P.encode a b p (x.recipe.app s) = x.val s :=
  x.decode.choose_spec _ s

@[simp] lemma token_recipe : P.token a b x.recipe = x :=
  ext fun _ s => x.recipe_val s

@[simp] lemma recipe_token (v : C.Recipe (P.onPair a b)) :
    (P.token a b v).recipe = v :=
  Ctx.Recipe.ext fun _ s => P.enc_injective _ _ ((P.token a b v).recipe_val s)

def weight : C.Code := x.recipe.weight

@[simp] lemma weight_token (v : C.Recipe (P.onPair a b)) :
    (P.token a b v).weight = v.weight := by rw [weight,recipe_token]

lemma weight_smul (s t : C p) : x.weight.app s t • x.val t = x.val s := by
  rw [← recipe_val, ← encode_smul, weight, Ctx.Recipe.weight_smul, recipe_val]

lemma weight_eq (c : C.Code) (h : ∀ (p : X.Arg) (s t : C p),
    c.app s t • x.val t = x.val s) : x.weight = c :=
  Ctx.Code.ext fun p s t => P.smul_injective _ ((x.weight_smul s t).trans (h p s t).symm)

@[simp] lemma weight_flip : x.flip.weight = x.weight :=
  weight_eq _ _ fun _ _ _ => x.weight_smul _ _

@[simp] lemma weight_restrict (f : D ⟶ C) :
    (x.restrict f).weight = Ctx.Code.restrict f x.weight :=
  weight_eq _ _ fun _ _ _ => x.weight_smul _ _

@[simp] lemma weight_pull (u : Y ⟶ X) : (x.pull u).weight = Ctx.Code.pull u x.weight :=
  weight_eq _ _ fun _ _ _ => x.weight_smul _ _

/-- Identity test. Compare weights and a single value, provided that point
detects global functions. -/
lemma coincide {a' : G.Var X} {b' : H.Var X} (y : P.Token C a' b')
    (ha : a = a') (hb : b = b') (hw : x.weight = y.weight)
    (hp : Function.Injective p.eval) (s : C p) (hs : x.val s = y.val s) (t : C q) :
    x.val t = y.val t := by
  subst a' b'
  rw [← x.recipe_val, ← y.recipe_val] at hs ⊢
  rw [x.recipe.rigid y.recipe hw p hp s (P.enc_injective _ _ hs)]

end Token

end Panel

/-! ### Points detecting functions -/

section
variable {K : Type} [Field K]

open AlgebraicGeometry

lemma Sch.Arg.rigid_eval {X : Sch K} [UniversallyClosed X.scheme.hom]
    [AlgebraicGeometry.IsIntegral X.scheme.left]
    (p : X.Arg) [Nontrivial p] : Function.Injective p.eval := by
  have h : IsField X.Func := X.funcGamma.isField (isField_of_universallyClosed K X.scheme.hom)
  let := h.toField
  exact p.eval.injective

lemma GS.rigid_eval (G : GS K) [G.IsAV] (p : G.space.Arg) [Nontrivial p] :
    Function.Injective p.eval :=
  @Sch.Arg.rigid_eval K _ G.space
    (inferInstanceAs (UniversallyClosed G.scheme.hom))
    (GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom)
    p _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
