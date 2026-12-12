import OAI.Algebra.Graded.KoszulDuality.HochschildComplex

/-!
Bigraded differential categories, functors and families of transformations with the Koszul sign
rule.
-/

/-! A small strict dg 2-calculus for the trace computation. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

universe u v u' v' u'' v''

def paritySign (w : Degree) := sign w.1
def koszulSign (w v : Degree) := sign (w.1 * v.1)

@[scoped simp] lemma paritySign_zero : paritySign 0 = 1 := sign_zero
@[scoped simp] lemma paritySign_qp (i) : paritySign (intShift i) = 1 := sign_zero
@[scoped simp] lemma paritySign_up : paritySign homShift = -1 := sign_one
@[scoped simp] lemma paritySign_add (w v) : paritySign (w+v) = paritySign w * paritySign v := sign_add ..
@[scoped simp] lemma paritySign_sq (w) : paritySign w * paritySign w = 1 := sign_sq _
@[scoped simp] lemma paritySign_neg (w) : paritySign (-w) = paritySign w := by
  rw [←one_mul (paritySign (-w)),←paritySign_sq w,mul_assoc,←paritySign_add]
  simp
@[scoped simp] lemma koszulSign_zero (w) : koszulSign 0 w = 1 := by simp [koszulSign]
@[scoped simp] lemma koszulSign_qp (i w) : koszulSign (intShift i) w = 1 := by simp [koszulSign]
@[scoped simp] lemma koszulSign_add (u v w) : koszulSign (u+v) w = koszulSign u w * koszulSign v w := by
  simp [koszulSign,add_mul,sign_add]

@[scoped simp] lemma koszulSign_sq (u v) : koszulSign u v * koszulSign u v = 1 := sign_sq _
@[scoped simp] lemma koszulSign_up (u) : koszulSign homShift u = paritySign u := by simp [koszulSign,paritySign]
@[scoped simp] lemma koszulSign_neg (u v) : koszulSign (-u) v = koszulSign u v := by
  rw [←one_mul (koszulSign (-u) v),←koszulSign_sq u v,mul_assoc,←koszulSign_add]
  simp
lemma koszulSign_comm (u v) : koszulSign u v = koszulSign v u := by unfold koszulSign; rw [mul_comm]
@[scoped simp] lemma koszulSign_zero' (w) : koszulSign w 0 = 1 := by rw [koszulSign_comm,koszulSign_zero]
@[scoped simp] lemma koszulSign_qp' (w i) : koszulSign w (intShift i) = 1 := by rw [koszulSign_comm,koszulSign_qp]
@[scoped simp] lemma koszulSign_add' (u v w) : koszulSign u (v+w) = koszulSign u v * koszulSign u w := by
  simp [koszulSign,mul_add,sign_add]
@[scoped simp] lemma koszulSign_up' (u) : koszulSign u homShift = paritySign u := by rw [koszulSign_comm,koszulSign_up]

structure DGCategory where
  obj : Type u
  H : obj → obj → Type v
  [addG : ∀ x y, AddCommGroup (H x y)]
  [moduleG : ∀ x y, Module ℂ (H x y)]
  gradedPiece : ∀ x y, Degree → Submodule ℂ (H x y)
  d : ∀ x y, H x y →ₗ[ℂ] H x y
  compose : ∀ x y z, H y z →ₗ[ℂ] H x y →ₗ[ℂ] H x z
  identity : ∀ x, H x x
  d_degree : ∀ {x y w a}, a ∈ gradedPiece x y w → d x y a ∈ gradedPiece x y (w+homShift)
  comp_degree : ∀ {x y z w v a b}, a ∈ gradedPiece y z w → b ∈ gradedPiece x y v →
    compose x y z a b ∈ gradedPiece x z (w+v)
  id_degree : ∀ x, identity x ∈ gradedPiece x x 0
  d_sq : ∀ x y a, d x y (d x y a) = 0
  assoc : ∀ x y z t a b c, compose x y t (compose y z t a b) c = compose x z t a (compose x y z b c)
  id_comp : ∀ x y a, compose x y y (identity y) a = a
  comp_id : ∀ x y a, compose x x y a (identity x) = a
  d_id : ∀ x, d x x (identity x) = 0
  leibniz : ∀ {x y z w a}, a ∈ gradedPiece y z w → ∀ b,
    d x z (compose x y z a b) = compose x y z (d y z a) b + paritySign w • compose x y z a (d x y b)

attribute [instance] DGCategory.addG DGCategory.moduleG
instance : CoeSort DGCategory (Type _) := ⟨DGCategory.obj⟩

variable {C : DGCategory} {x y z t : C} {w v s : Degree}

abbrev hom (x y : C) := C.H x y
scoped infix:25 " ⇾ₐ " => hom

def comp (a : hom y z) (b : hom x y) : hom x z := C.compose _ _ _ a b
def differential (a : hom x y) : hom x y := C.d _ _ a
def id (x : C) : hom x x := C.identity x

scoped infixr:74 " ◆ " => comp
def Homogeneous (w : Degree) (a : hom x y) := a ∈ C.gradedPiece _ _ w

lemma Homogeneous.comp {a : hom y z} {b : hom x y} (ha : Homogeneous w a) (hb : Homogeneous v b) :
    Homogeneous (w+v) (a ◆ b) := C.comp_degree ha hb

lemma Homogeneous.retag {a : hom x y} (ha : Homogeneous w a) (h : w=v) : Homogeneous v a := h ▸ ha
lemma Homogeneous.zero : Homogeneous w (0 : hom x y) := (C.gradedPiece _ _ w).zero_mem
lemma Homogeneous.id (x : C) : Homogeneous 0 (id x) := C.id_degree x
lemma Homogeneous.differential {a : hom x y} (ha : Homogeneous w a) : Homogeneous (w+homShift) (differential a) := C.d_degree ha
lemma Homogeneous.add {a b : hom x y} (ha : Homogeneous w a) (hb : Homogeneous w b) : Homogeneous w (a+b) :=
  (C.gradedPiece _ _ w).add_mem ha hb
lemma Homogeneous.neg {a : hom x y} (ha : Homogeneous w a) : Homogeneous w (-a) :=
  (C.gradedPiece _ _ w).neg_mem ha
lemma Homogeneous.sub {a b : hom x y} (ha : Homogeneous w a) (hb : Homogeneous w b) : Homogeneous w (a-b) :=
  (C.gradedPiece _ _ w).sub_mem ha hb
lemma Homogeneous.smul {a : hom x y} (ha : Homogeneous w a) (k : ℂ) : Homogeneous w (k • a) :=
  (C.gradedPiece _ _ w).smul_mem k ha

@[scoped simp] lemma differential_id : differential (id x) = 0 := C.d_id x
@[scoped simp] lemma differential_twice (a : hom x y) : differential (differential a) = 0 := C.d_sq _ _ _

lemma differential_comp {a : hom y z} (ha : Homogeneous w a) (b : hom x y) :
    differential (a ◆ b) = differential a ◆ b + paritySign w • (a ◆ differential b) := C.leibniz ha b

@[scoped simp] lemma comp_assoc (a : hom z t) (b : hom y z) (c : hom x y) :
    (a ◆ b) ◆ c = a ◆ b ◆ c := C.assoc ..

@[scoped simp] lemma id_comp (a : hom x y) : id y ◆ a = a := C.id_comp ..
@[scoped simp] lemma comp_id (a : hom x y) : a ◆ id x = a := C.comp_id ..
@[scoped simp] lemma differential_zero :
    differential (0 : hom x y) = 0 := by
  simp [differential]
@[scoped simp] lemma differential_neg (a : hom x y) :
    differential (-a) = -(differential a) := by
  simp [differential]
@[scoped simp] lemma differential_add (a b : hom x y) :
    differential (a+b) = differential a + differential b := by
  simp [differential]
@[scoped simp] lemma differential_sub (a b : hom x y) :
    differential (a-b) = differential a - differential b := by
  simp [differential]
@[scoped simp] lemma differential_smul (a : hom x y) (k : ℂ) :
    differential (k • a) = k • (differential a) := by
  simp [differential]
@[scoped simp] lemma zero_comp (c : hom x y) :
    (0 : hom y z) ◆ c = 0 := by
  simp [comp]
@[scoped simp] lemma neg_comp (c : hom x y) (a : hom y z) :
    (-a) ◆ c = -(a ◆ c) := by
  simp [comp]
@[scoped simp] lemma add_comp (c : hom x y) (a b : hom y z) :
    (a+b) ◆ c = a ◆ c + b ◆ c := by
  simp [comp]
@[scoped simp] lemma sub_comp (c : hom x y) (a b : hom y z) :
    (a-b) ◆ c = a ◆ c - b ◆ c := by
  simp [comp]
@[scoped simp] lemma smul_comp (c : hom x y) (a : hom y z) (k : ℂ) :
    (k • a) ◆ c = k • (a ◆ c) := by
  simp [comp]
@[scoped simp] lemma comp_zero (c : hom y z) :
    c ◆ (0 : hom x y) = 0 := by
  simp [comp]
@[scoped simp] lemma comp_neg (c : hom y z) (a : hom x y) :
    c ◆ (-a) = -(c ◆ a) := by
  simp [comp]
@[scoped simp] lemma comp_add (c : hom y z) (a b : hom x y) :
    c ◆ (a+b) = c ◆ a + c ◆ b := by
  simp [comp]
@[scoped simp] lemma comp_sub (c : hom y z) (a b : hom x y) :
    c ◆ (a-b) = c ◆ a - c ◆ b := by
  simp [comp]
@[scoped simp] lemma comp_smul (c : hom y z) (a : hom x y) (k : ℂ) :
    c ◆ (k • a) = k • (c ◆ a) := by
  simp [comp]

lemma comp_congr_left {a b : hom y z} (h : a=b) {x : C} (c : hom x y) : a ◆ c = b ◆ c := by rw [h]

scoped syntax:max "more% " term:max : term

open Lean Elab Term Meta in
elab_rules : term
  | `(more% $p:term) => do
  let e ← instantiateMVars (← elabTerm p none)
  let mut thms : SimpTheorems := {}
  for lem in #[``comp_assoc, ``id_comp, ``zero_comp, ``neg_comp, ``add_comp, ``sub_comp,
      ``smul_comp] do
    thms ← thms.addConst lem
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  forallTelescope (← inferType e) fun xs _ => do
    let pf ← mkAppM ``comp_congr_left #[mkAppN e xs]
    let pf ← simpType (fun t => Prod.fst <$> simp t ctx) pf
    mkLambdaFVars xs pf

structure ClosedHom (w : Degree) (a : hom x y) : Prop where
  homogeneous : Homogeneous w a
  closed : differential a = 0

lemma ClosedHom.id (x : C) : ClosedHom 0 (id x) := ⟨Homogeneous.id _,differential_id⟩

lemma ClosedHom.retag {a : hom x y} (ha : ClosedHom w a) (h : w = v) : ClosedHom v a := h ▸ ha
lemma ClosedHom.zero : ClosedHom w (0 : hom x y) := ⟨Homogeneous.zero,differential_zero⟩

lemma ClosedHom.comp {a : hom y z} {b : hom x y} (ha : ClosedHom w a) (hb : ClosedHom v b) :
    ClosedHom (w+v) (a ◆ b) := ⟨ha.homogeneous.comp hb.homogeneous,by simp [differential_comp ha.homogeneous,ha.closed,hb.closed]⟩

lemma ClosedHom.open_left {a : hom y z} (ha : ClosedHom 0 a) (b : hom x y) :
    differential (a ◆ b) = a ◆ differential b := by simp [differential_comp ha.homogeneous,ha.closed]
lemma ClosedHom.open_right {a : hom y z} {b : hom x y} (hb : ClosedHom v b) (ha : Homogeneous w a) :
    differential (a ◆ b) = differential a ◆ b := by simp [differential_comp ha,hb.closed]

/-- DG functor. -/
structure DGFunctor (C : DGCategory) (D : DGCategory) where
  obj : C → D
  mapLinear : ∀ x y, hom x y →ₗ[ℂ] hom (obj x) (obj y)
  map_degree : ∀ {x y w a}, Homogeneous w a → Homogeneous w (mapLinear x y a)
  map_id : ∀ x, mapLinear x x (id x) = id _
  map_comp : ∀ x y z a b, mapLinear x z (a ◆ b) = mapLinear y z a ◆ mapLinear x y b
  map_d : ∀ x y a, differential (mapLinear x y a) = mapLinear x y (differential a)

instance {D : DGCategory} : CoeFun (DGFunctor C D) (fun _ => C → D) where coe := DGFunctor.obj

variable {D : DGCategory} {E : DGCategory}

def DGFunctor.map (F : DGFunctor C D) (a : hom x y) : hom (F x) (F y) := F.mapLinear _ _ a

section
variable (F : DGFunctor C D)

@[scoped simp] lemma map_id : F.map (id x) = id (F x) := F.map_id ..
@[scoped simp] lemma map_comp (a : hom y z) (b : hom x y) :
    F.map (a ◆ b) = F.map a ◆ F.map b := F.map_comp ..
@[scoped simp] lemma differential_map (a : hom x y) : differential (F.map a) = F.map (differential a) := F.map_d ..
lemma Homogeneous.map {a : hom x y} (ha : Homogeneous w a) : Homogeneous w (F.map a) := F.map_degree ha
@[scoped simp] lemma fmap_zero :
    F.map (0 : hom x y) = 0 := by
  simp [DGFunctor.map]
@[scoped simp] lemma fmap_neg (a : hom x y) :
    F.map (-a) = -(F.map a) := by
  simp [DGFunctor.map]
@[scoped simp] lemma fmap_add (a b : hom x y) :
    F.map (a+b) = F.map a + F.map b := by
  simp [DGFunctor.map]
@[scoped simp] lemma fmap_sub (a b : hom x y) :
    F.map (a-b) = F.map a - F.map b := by
  simp [DGFunctor.map]
@[scoped simp] lemma fmap_smul (a : hom x y) (k : ℂ) :
    F.map (k • a) = k • (F.map a) := by
  simp [DGFunctor.map]

lemma ClosedHom.map {a : hom x y} (ha : ClosedHom w a) : ClosedHom w (F.map a) :=
  ⟨ha.homogeneous.map F,by simp [ha.closed]⟩
end

@[implicit_reducible] def idFunctor (C : DGCategory) : DGFunctor C C where
  obj x := x
  mapLinear _ _ := { toFun := fun x => x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  map_degree h := h
  map_id _ := rfl
  map_comp := by intros; exact rfl
  map_d := by intros; exact rfl

@[implicit_reducible] def compFunctor (J : DGFunctor D E) (F : DGFunctor C D) : DGFunctor C E where
  obj x := J (F x)
  mapLinear x y := {
    toFun a := (J.mapLinear _ _).toFun ((F.mapLinear x y).toFun a)
    map_add' a b := ((J.mapLinear _ _).comp (F.mapLinear x y)).map_add a b
    map_smul' k a := ((J.mapLinear _ _).comp (F.mapLinear x y)).map_smul k a }
  map_degree h := (h.map F).map J
  map_id x := by
    change J.map (F.map (id _)) = _
    rw [map_id,map_id]
  map_comp _ _ _ _ _ := by
    change J.map (F.map (_ ◆ _)) = J.map _ ◆ J.map _
    rw [map_comp,map_comp]
    rfl
  map_d _ _ _ := by
    change differential (J.map (F.map _)) = _
    rw [differential_map,differential_map]
    rfl

scoped infixr:80 " ◇ " => compFunctor

private abbrev HomFamily (F G : DGFunctor C D) := ∀ x, hom (F x) (G x)

private def GradedTrans (F G : DGFunctor C D) (w : Degree) : Submodule ℂ (HomFamily F G) where
  carrier := {a | (∀ x, Homogeneous w (a x)) ∧
    ∀ {x y v} {b : hom x y}, Homogeneous v b →
      a y ◆ F.map b = koszulSign w v • (G.map b ◆ a x)}
  zero_mem' := ⟨fun _ => Homogeneous.zero,fun _ => by simp⟩
  add_mem' ha hb := ⟨fun x => (ha.1 x).add (hb.1 x),fun h => by simp [ha.2 h,hb.2 h,smul_add]⟩
  smul_mem' k _ ha := ⟨fun x => (ha.1 x).smul k,fun h => by simp [ha.2 h,smul_comm k]⟩

private lemma gradedTrans_differential {F G : DGFunctor C D} {a : HomFamily F G}
    (ha : a ∈ GradedTrans F G w) : (fun x => differential (a x)) ∈ GradedTrans F G (w+homShift) := by
  refine ⟨fun x => (ha.1 x).differential,?_⟩
  intro x y v b hb
  have e := congrArg differential (ha.2 hb)
  rw [differential_comp (ha.1 _), differential_map, ha.2 hb.differential, koszulSign_add', koszulSign_up',
    mul_comm (koszulSign ..), smul_smul,←mul_assoc,paritySign_sq,one_mul] at e
  rw [differential_smul, differential_comp (hb.map G), differential_map, smul_add, smul_smul,add_comm] at e
  rw [koszulSign_add,koszulSign_up]
  exact add_left_cancel e

private lemma gradedTrans_comp {F G H : DGFunctor C D} {a : HomFamily G H} {b : HomFamily F G}
    (ha : a ∈ GradedTrans G H w) (hb : b ∈ GradedTrans F G v) :
    (fun x => a x ◆ b x) ∈ GradedTrans F H (w+v) := by
  refine ⟨fun x => (ha.1 x).comp (hb.1 x),?_⟩
  intro x y s c hc
  rw [comp_assoc,hb.2 hc,comp_smul,more% (ha.2 hc),smul_smul,mul_comm,koszulSign_add]

@[implicit_reducible] def functorCategory (C : DGCategory) (D : DGCategory) : DGCategory where
  obj := DGFunctor C D
  H := HomFamily
  gradedPiece := GradedTrans
  d F G := {
    toFun a x := differential (a x)
    map_add' _ _ := funext fun _ => differential_add ..
    map_smul' _ _ := funext fun _ => differential_smul ..
  }

  compose F G H := {
    toFun a := {
      toFun b x := a x ◆ b x
      map_add' _ _ := funext fun _ => comp_add ..
      map_smul' _ _ := funext fun _ => comp_smul ..
    }
    map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_comp ..
    map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => smul_comp ..
  }
  identity F x := id (F x)
  d_degree h := gradedTrans_differential h
  comp_degree := gradedTrans_comp
  id_degree F := ⟨fun _ => Homogeneous.id _,fun _ => by simp⟩
  d_sq _ _ _ := funext fun _ => differential_twice ..
  assoc _ _ _ _ _ _ _ := funext fun _ => comp_assoc ..
  id_comp _ _ _ := funext fun _ => id_comp ..
  comp_id _ _ _ := funext fun _ => comp_id ..
  d_id _ := funext fun _ => differential_id
  leibniz ha _ := funext fun x => differential_comp (ha.1 x) _

abbrev NatHom (F G : DGFunctor C D) := @hom (functorCategory C D) F G
scoped infix:25 " ⇉ₛ " => NatHom

variable {F G : DGFunctor C D} {a : F ⇉ₛ G}

@[implicit_reducible] def evaluation (x : C) : DGFunctor (functorCategory C D) D where
  obj F := DGFunctor.obj F x
  mapLinear _ _ := {
    toFun a := a x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_degree h := h.1 x
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_d _ _ _ := rfl

abbrev app (a : F ⇉ₛ G) (x : C) : hom (F x) (G x) := a x

lemma app_ext {a b : F ⇉ₛ G} (h : ∀ x, app a x = app b x) : a = b := funext h

lemma Homogeneous.app (ha : Homogeneous w a) (x : C) : Homogeneous w (app a x) := ha.1 x
lemma ClosedHom.app (ha : ClosedHom w a) (x : C) : ClosedHom w (app a x) := ha.map (evaluation x)
lemma Homogeneous.comm (ha : Homogeneous w a) {b : hom x y} (hb : Homogeneous v b) :
    HochschildTrace.app a y ◆ F.map b = koszulSign w v • (G.map b ◆ HochschildTrace.app a x) := ha.2 hb

lemma Homogeneous.comm_q {q} (ha : Homogeneous (intShift q) a) {b : hom x y} (hb : Homogeneous v b) :
    HochschildTrace.app a y ◆ F.map b = G.map b ◆ HochschildTrace.app a x := by rw [ha.comm hb,koszulSign_qp,one_smul]

@[implicit_reducible] def postcompose (K : DGFunctor D E) : DGFunctor (functorCategory C D) (functorCategory C E) where
  obj F := K ◇ F
  mapLinear _ _ := {
    toFun a x := K.map (a x)
    map_add' _ _ := funext fun _ => fmap_add ..
    map_smul' _ _ := funext fun _ => fmap_smul ..
  }
  map_degree {F G w a} h := by
    refine ⟨fun x => (h.1 x).map K,?_⟩
    intro x y v b hb
    have e := congrArg K.map (h.2 hb)
    rw [map_comp,fmap_smul,map_comp] at e
    exact e
  map_id _ := funext fun _ => map_id ..
  map_comp _ _ _ _ _ := funext fun _ => map_comp ..
  map_d _ _ a := funext fun x => differential_map K (a x)

@[implicit_reducible] def precompose (K : DGFunctor E C) : DGFunctor (functorCategory C D) (functorCategory E D) where
  obj F := F ◇ K
  mapLinear _ _ := {
    toFun a x := a (K x)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_degree h := ⟨fun _ => h.1 _,fun hb => h.2 (hb.map K)⟩
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_d _ _ _ := rfl

def whiskerTarget (K : DGFunctor D E) (a : F ⇉ₛ G) : (K ◇ F) ⇉ₛ (K ◇ G) := (postcompose K).map a
def whiskerSource (a : F ⇉ₛ G) (K : DGFunctor E C) : (F ◇ K) ⇉ₛ (G ◇ K) := (precompose K).map a

scoped infixr:78 " ⋙ₛ " => whiskerTarget
scoped infixl:79 " ⋘ₛ " => whiskerSource

lemma Homogeneous.whiskerTarget (K : DGFunctor D E) (h : Homogeneous w a) : Homogeneous w (K ⋙ₛ a) := h.map (postcompose K)
lemma ClosedHom.whiskerTarget (K : DGFunctor D E) (h : ClosedHom w a) : ClosedHom w (K ⋙ₛ a) := h.map (postcompose K)
lemma Homogeneous.whiskerSource (h : Homogeneous w a) (K : DGFunctor E C) : Homogeneous w (a ⋘ₛ K) := h.map (precompose K)
lemma ClosedHom.whiskerSource (h : ClosedHom w a) (K : DGFunctor E C) : ClosedHom w (a ⋘ₛ K) := h.map (precompose K)

lemma Homogeneous.swap {U V : DGFunctor E C} {b : U ⇉ₛ V}
    (ha : Homogeneous w a) (hb : Homogeneous v b) :
    a ⋘ₛ V ◆ F ⋙ₛ b = koszulSign w v • (G ⋙ₛ b ◆ a ⋘ₛ U) := app_ext fun x => ha.comm (hb.app x)

abbrev idTrans (F : DGFunctor C D) : F ⇉ₛ F := @id (functorCategory C D) F

variable {H : DGFunctor C D}

@[scoped simp] lemma whiskerTarget_comp (K : DGFunctor D E) (a : G ⇉ₛ H) (b : F ⇉ₛ G) :
    K ⋙ₛ (a ◆ b) = K ⋙ₛ a ◆ K ⋙ₛ b := map_comp (postcompose K) a b
@[scoped simp] lemma whiskerSource_comp (K : DGFunctor E C) (a : G ⇉ₛ H) (b : F ⇉ₛ G) :
    (a ◆ b) ⋘ₛ K = a ⋘ₛ K ◆ b ⋘ₛ K := map_comp (precompose K) a b

@[scoped simp] lemma whiskerTarget_id (K : DGFunctor D E) (F : DGFunctor C D) :
    K ⋙ₛ (@id (functorCategory C D) F) = @id (functorCategory C E) _ := map_id (postcompose (C:=C) K) (C:=functorCategory C D) (x:=F)
@[scoped simp] lemma whiskerSource_id (K : DGFunctor E C) (F : DGFunctor C D) :
    (@id (functorCategory C D) F) ⋘ₛ K = @id (functorCategory E D) _ := map_id (precompose (D:=D) K) (C:=functorCategory C D) (x:=F)

@[scoped simp] lemma whiskerTarget_zero (K : DGFunctor D E)  :
    K ⋙ₛ (0 : F ⇉ₛ G) = 0 := by
  simp [whiskerTarget]
@[scoped simp] lemma whiskerTarget_neg (K : DGFunctor D E) (a : F ⇉ₛ G) :
    K ⋙ₛ (-a) = -(K ⋙ₛ a) := by
  simp [whiskerTarget]

@[scoped simp] lemma whiskerTarget_sub (K : DGFunctor D E) (a b : F ⇉ₛ G) :
    K ⋙ₛ (a-b) = K ⋙ₛ a - K ⋙ₛ b := by
  simp [whiskerTarget]
@[scoped simp] lemma whiskerTarget_smul (K : DGFunctor D E) (a : F ⇉ₛ G) (k : ℂ) :
    K ⋙ₛ (k • a) = k • (K ⋙ₛ a) := by
  simp [whiskerTarget]
@[scoped simp] lemma whiskerSource_zero (K : DGFunctor E C)  :
    (0 : F ⇉ₛ G) ⋘ₛ K = 0 := by
  simp [whiskerSource]
@[scoped simp] lemma whiskerSource_neg (K : DGFunctor E C) (a : F ⇉ₛ G) :
    (-a) ⋘ₛ K = -(a ⋘ₛ K) := by
  simp [whiskerSource]
@[scoped simp] lemma whiskerSource_add (K : DGFunctor E C) (a b : F ⇉ₛ G) :
    (a+b) ⋘ₛ K = a ⋘ₛ K + b ⋘ₛ K := by
  simp [whiskerSource]
@[scoped simp] lemma whiskerSource_sub (K : DGFunctor E C) (a b : F ⇉ₛ G) :
    (a-b) ⋘ₛ K = a ⋘ₛ K - b ⋘ₛ K := by
  simp [whiskerSource]
@[scoped simp] lemma whiskerSource_smul (K : DGFunctor E C) (a : F ⇉ₛ G) (k : ℂ) :
    (k • a) ⋘ₛ K = k • (a ⋘ₛ K) := by
  simp [whiskerSource]

abbrev asFunctorObj (F : DGFunctor C D) : functorCategory C D := F

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
