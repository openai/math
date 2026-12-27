module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {G H G' H' : GS R} {C D : Ctx X}
variable {f : R →+* S} {g : R →+* T} {p q : X.Arg}

open GS.Var

namespace Panel

/-- Candidate horizontal addition. -/
structure Join (P : Panel G H) where
  add {S : Type} [CommRing S] {f : R →+* S} : P.E f → P.E f → P.E f
  fst {S : Type} [CommRing S] {f : R →+* S} {x y : P.E f} (e : P.snd x = P.snd y) : P.fst (add x y) = P.fst x + P.fst y
  snd {S : Type} [CommRing S] {f : R →+* S} {x y : P.E f} (e : P.snd x = P.snd y) : P.snd (add x y) = P.snd x
  smul {S : Type} [CommRing S] {f : R →+* S} {x y : P.E f} (r s : Sˣ) (e : P.snd x = P.snd y) :
    add (r • x) (s • y) = (r*s) • add x y
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) {x y : P.E f}
    (e : P.snd x = P.snd y) :
    P.map i h (add x y) = add (P.map i h x) (P.map i h y)

namespace Join

variable {P : Panel G H} (J : P.Join)
variable {x y : P.E f}

lemma smul_left (r : Sˣ) (e : P.snd x = P.snd y) :
    J.add (r • x) y = r • J.add x y := by simpa using J.smul r 1 e

lemma smul_right (r : Sˣ) (e : P.snd x = P.snd y) :
    J.add x (r • y) = r • J.add x y := by simpa using J.smul 1 r e

variable {a a' : G.Var X} {b : H.Var X} (x : P.Token C a b) (y : P.Token C a' b)

def token : P.Token C (a+a') b where
  val s := J.add (x.val s) (y.val s)
  fst s := by rw [J.fst, x.fst, y.fst]; rfl; rw [x.snd,y.snd]
  snd s := by rw [J.snd,x.snd]; rw [x.snd,y.snd]
  naturality _ _ := by rw [J.naturality,x.naturality,y.naturality]; rw [x.snd,y.snd]

lemma token_val (s : C p) :
    (J.token x y).val s = J.add (x.val s) (y.val s) := rfl

@[simp] lemma weight_token : (J.token x y).weight = x.weight * y.weight := by
  apply Token.weight_eq
  intro p s t
  rw [Ctx.Code.mul_app,token_val,← J.smul,x.weight_smul,y.weight_smul,token_val]
  rw [x.snd,y.snd]

include J in
lemma hPrimitive : G.HPrimitive H P.line.cl := by
  intro X a a' b
  let x := (P.taut a b).restrict (Ctx.fst _ (P.ctx a' b))
  let y := (P.taut a' b).restrict (Ctx.snd (P.ctx a b) _)
  exact (J.token x y).recipe.cl_eq (x.recipe.mul y.recipe)
    (by rw [Ctx.Recipe.weight_mul]; exact J.weight_token x y)

end Join
end Panel

def Biext.join (P : Biext G H) : P.panel.Join where
  add := (P.obj _).h.add
  fst := (P.obj _).h.proj_add
  snd := (P.obj _).h.idx_add
  smul := (P.obj _).h_add_smul
  naturality := P.map_h

lemma Biext.biPrimitive (P : Biext G H) : G.BiPrimitive H P.line.cl :=
  ⟨P.join.hPrimitive, P.flip.join.hPrimitive⟩

namespace Panel

variable {P : Panel G H}

def Join.vtoken (V : P.flip.Join)
    {a : G.Var X} {b b' : H.Var X} (x : P.Token C a b) (y : P.Token C a b') :
    P.Token C a (b+b') :=
  (V.token x.flip y.flip).flip

@[simp] lemma Join.weight_vtoken (V : P.flip.Join)
    {a : G.Var X} {b b' : H.Var X} (x : P.Token C a b) (y : P.Token C a b') :
    (V.vtoken x y).weight = x.weight * y.weight := by
  refine (V.token x.flip y.flip).weight_flip.trans ?_
  simp

/-- Frame at the double origin. -/
structure Origin (P : Panel G H) where
  val : P.E (.id R)
  fst : P.fst val = 0
  snd : P.snd val = 0

def Origin.flip (u : P.Origin) : P.flip.Origin := ⟨u.val,u.snd,u.fst⟩

lemma Origin.exists_local (P : Panel G H) [IsLocalRing R] : Nonempty P.Origin :=
  ⟨⟨P.enc 0 0 (Classical.ofNonempty), P.fst_enc .., P.snd_enc ..⟩⟩

/-- Build a token with prescribed weight, normalized at a chosen point. -/
lemma realize (P : Panel G H) (a : G.Var X) (b : H.Var X) {L : LineBundle X}
    (v : C.Recipe L) (h : L.cl = pairCls a b P.line.cl)
    (x₀ : X.pt (.id R)) (s : C (.of x₀))
    (z : P.E (.id R)) (hz : P.fst z = a.app _ x₀) (kz : P.snd z = b.app _ x₀) :
    ∃ t : P.Token C a b, t.weight = v.weight ∧ t.val (p := .of x₀) s = z := by
  obtain ⟨e,k⟩ := P.decode z hz kz
  obtain ⟨f,d⟩ := LineBundle.Iso.exists_normalized (M := P.onPair a b)
    h x₀ (v.app s) e
  exact ⟨P.token a b (v.map f), by simp, (congrArg (P.enc _ _) d).trans k⟩

lemma Token.eq_weight_val {a : G.Var X} {b : H.Var X} (x : P.Token C a b)
    (s t : C p) (r : pˣ) (h : x.val s = r • x.val t) :
    x.weight.app s t = r :=
  P.smul_injective _ ((x.weight_smul s t).trans h)

namespace Build

open GS Rows

variable (P)

abbrev ctx := (P.ctx (x G H) (b G H)).prod (P.ctx (y G H) (b G H))

def left : P.Token (ctx P) (x G H) (b G H) := (P.taut ..).restrict (Ctx.fst ..)

def right : P.Token (ctx P) (y G H) (b G H) := (P.taut ..).restrict (Ctx.snd ..)

variable {P} {p : (rows G H).Arg}

abbrev Output (P : Panel G H) := P.Token (ctx P) (x G H + y G H) (b G H)

abbrev arg (u v : P.E f) : (rows G H).Arg :=
  .of (f := f) (P.fst u, P.fst v, P.snd u)

def lift (u v : P.E f) (h : P.snd u = P.snd v) : ctx P (arg u v) :=
  (⟨u,rfl,rfl⟩, ⟨v,rfl,h.symm⟩)

variable (z : Output P)

open Classical in
def add (u v : P.E f) : P.E f :=
  if h : P.snd u = P.snd v then z.val (lift u v h) else u

lemma add_eq (s : ctx P p) :
    add z ((left P).val s) ((right P).val s) = z.val s := by
  rcases p with ⟨S, a,a',c⟩
  rcases s with ⟨⟨u,h,k⟩,⟨v,i,j⟩⟩
  change P.E S.ι at u v
  change P.fst u = a at h
  change P.snd u = c at k
  change P.fst v = a' at i
  change P.snd v = c at j
  subst a c a'
  change add z u v = _
  rw [add,_root_.dite_eq_left j.symm]
  rfl

lemma add_lift (u v : P.E f) (h : P.snd u = P.snd v) :
    add z u v = z.val (lift u v h) := add_eq z (lift u v h)

def join (h : z.weight = (left P).weight * (right P).weight) : P.Join where
  add := add z
  fst e := by rw [add_lift z _ _ e,z.fst]; rfl
  snd e := by rw [add_lift z _ _ e,z.snd]; rfl
  smul := by
    intro S _ f u v r s e
    let t : ctx P (arg u v) :=
      (⟨r • u,P.fst_smul ..,P.snd_smul ..⟩,
        ⟨s • v,P.fst_smul ..,(P.snd_smul ..).trans e.symm⟩)
    refine (add_eq z t).trans ?_
    rw [add_lift z _ _ e, ← z.weight_smul t (lift u v e), h, Ctx.Code.mul_app,
      (left P).eq_weight_val _ _ r rfl, (right P).eq_weight_val _ _ s rfl]
  naturality := by
    intro S T _ _ f g i k u v e
    subst g
    let j := (arg u v).to (.of i)
    rw [add_lift z _ _ e]
    exact (z.naturality j _).trans (add_eq z _).symm

end Build

open GS GS.Rows in
lemma join_exists (h : G.HPrimitive H P.line.cl) (e : P.Origin) :
    ∃ J : P.Join, J.add e.val e.val = e.val := by
  let o : (rows G H).pt (.id R) := (0 : (G.prod (G.prod H)).pt _)
  let s : Build.ctx P (.of o) := (⟨e.val,e.fst,e.snd⟩,⟨e.val,e.fst,e.snd⟩)
  obtain ⟨z,hz,kz⟩ := P.realize (x G H + y G H) (b G H)
    ((Build.left P).recipe.mul (Build.right P).recipe) (h _ _ _).symm
    o s e.val (e.fst.trans (add_zero _).symm) e.snd
  rw [Ctx.Recipe.weight_mul] at hz
  exact ⟨Build.join z hz, (Build.add_eq z s).trans kz⟩

end Panel

lemma LineBundle.ofPt_cl_zero (L : LineBundle X) (x : X.pt f) :
    (X.ofPt x).pullCls L.cl = 0 ↔ Nonempty (L.fiber x).Frame := by
  constructor
  · intro h
    obtain ⟨e⟩ := (L.pull (X.ofPt x)).cl_eq_zero.mp h
    have : Nonempty (L.fiber ((X.ofPt x).app _ (Sch.specId f))).Frame :=
      ⟨LineMod.Frame.o.map (e.symm.app _)⟩
    rwa [X.ofPt_app_id] at this
  · rintro ⟨v⟩
    exact (L.trivializeOfPt x v).cl

def GS.Var.ofPt : G.pt f →+ G.Var (Sch.spec f) :=
  AddMonoidHom.mk' (fun x => ofMor (G.space.ofPt x))
    (fun _ _ => ext fun _ i => map_add (G.map i.val i.prop) _ _)

namespace Panel

lemma populated (P : Panel G H) (a : G.pt f) (b : H.pt f) :
    (∃ x, P.fst x = a ∧ P.snd x = b) ↔ pairCls (ofPt a) (ofPt b) P.line.cl = 0 := by
  refine Iff.trans ?_ (P.line.ofPt_cl_zero (a,b)).symm
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨u,_⟩ := P.decode x h k
    exact ⟨u⟩
  · rintro ⟨u⟩
    exact ⟨P.enc a b u,P.fst_enc ..,P.snd_enc ..⟩

namespace Join

variable {P : Panel G H} (J : P.Join)

/-- Solve in each row, even when frames needn't always exist. -/
lemma solve {x y : P.E f} (e : P.snd x = P.snd y) :
    ∃ z, P.snd z = P.snd x ∧ J.add x z = y := by
  have hx := (P.populated (P.fst x) (P.snd x)).mp ⟨x,rfl,rfl⟩
  have hy := (P.populated (P.fst y) (P.snd x)).mp ⟨y,rfl,e.symm⟩
  have hs : pairCls (ofPt (-P.fst x + P.fst y)) (ofPt (P.snd x)) P.line.cl = 0 := by
    rw [map_add,map_neg,J.hPrimitive _ _ _,J.hPrimitive.neg_pull,hx,hy,neg_zero,add_zero]
  obtain ⟨z,h,k⟩ := (P.populated ..).mpr hs
  obtain ⟨r,t⟩ := P.exists_smul (x := y) (y := J.add x z)
    (by rw [J.fst k.symm,h,add_neg_cancel_left])
    (by rw [J.snd k.symm,e])
  exact ⟨r • z,by rw [P.snd_smul,k],by rw [J.smul_right _ k.symm,t]⟩

structure Laws (f : R →+* S) : Prop where
  comm {x y : P.E f} : P.snd x = P.snd y → J.add x y = J.add y x
  assoc {x y z : P.E f} : P.snd x = P.snd y → P.snd y = P.snd z →
    J.add (J.add x y) z = J.add x (J.add y z)

lemma identity (h : J.Laws f) (b : H.pt f) :
    ∃ e, P.snd e = b ∧ ∀ x, P.snd x = b → J.add x e = x := by
  obtain ⟨x,-,rfl⟩ := (P.populated 0 b).mpr (by rw [map_zero,J.hPrimitive.zero_pull])
  obtain ⟨e,k,t⟩ := J.solve (x := x) rfl
  refine ⟨e,k,fun y hy => ?_⟩
  obtain ⟨z,u,rfl⟩ := J.solve hy.symm
  rw [h.comm u.symm, h.assoc u k.symm, t]

def zero (h : J.Laws f) (b : H.pt f) := (J.identity h b).choose

lemma neg_exists (h : J.Laws f) (x : P.E f) :
    ∃ y, P.snd y = P.snd x ∧ J.add x y = J.zero h (P.snd x) :=
  J.solve (J.identity h _).choose_spec.1.symm

def side (h : J.Laws f) :
    FrameGrid.Side (@Panel.snd _ _ _ _ P _ _ f) P.fst where
  add := J.add
  zero := J.zero h
  neg x := (J.neg_exists h x).choose
  idx_add := J.snd
  idx_zero b := (J.identity h b).choose_spec.1
  idx_neg x := (J.neg_exists h x).choose_spec.1
  assoc := h.assoc
  comm := h.comm
  add_zero x := (J.identity h _).choose_spec.2 x rfl
  add_neg x := (J.neg_exists h x).choose_spec.2
  proj_add := J.fst

end Join

end Panel

/-- Class of group schemes on which global functions are constant.
The examples of interest are abelian varieties and their flat models. -/
structure RigidDomain (R : Type) [CommRing R] where
  good : GS R → Prop
  prod {G H : GS R} : good G → good H → good (G.prod H)
  rigid {G : GS R} : good G →
    Function.Injective (Sch.Arg.of (X := G.space) (f := .id R) (0 : G.pt (.id R))).eval

def RigidDomain.av (K : Type) [Field K] : RigidDomain K where
  good G := G.IsAV
  prod h k := by infer_instance
  rigid h := GS.rigid_eval _ _

namespace Panel

section Abelian

variable {K : Type} [CommRing K] {A B : GS K}
variable (d : RigidDomain K) (ha : d.good A) (hb : d.good B)
variable {P : Panel A B} (e : P.Origin)
variable (J : P.Join) (h : J.add e.val e.val = e.val)
variable {f : K →+* S}

include ha hb e

open GS.Rows in
lemma Join.comm {u v : P.E f} (huv : P.snd u = P.snd v) :
    J.add u v = J.add v u := by
  let o : (A.prod (A.prod B)).pt (.id K) := 0
  let s : Build.ctx P (.of o) := (⟨e.val,e.fst,e.snd⟩,⟨e.val,e.fst,e.snd⟩)
  exact (J.token (Build.left P) (Build.right P)).coincide
    (J.token (Build.right P) (Build.left P)) (add_comm ..) rfl
    (by simp [mul_comm]) (d.rigid (d.prod ha (d.prod ha hb))) s rfl
    (Build.lift u v huv)

include h

open GS.Rows in
lemma Join.assoc {u v w : P.E f}
    (huv : P.snd u = P.snd v) (hvw : P.snd v = P.snd w) :
    J.add (J.add u v) w = J.add u (J.add v w) := by
  let G := A.prod (A.prod (A.prod B))
  let a := GS.Var.fst A (GS.rows A B)
  let c := precomp (Sch.prodSnd A.space _) (x A B)
  let w' := precomp (Sch.prodSnd A.space _) (y A B)
  let b' := precomp (Sch.prodSnd A.space _) (b A B)
  let C := (P.ctx a b').prod ((P.ctx c b').prod (P.ctx w' b'))
  let U : P.Token C a b' := (P.taut ..).restrict (Ctx.fst ..)
  let V : P.Token C c b' := (P.taut ..).restrict (Ctx.snd .. ≫ Ctx.fst ..)
  let W : P.Token C w' b' := (P.taut ..).restrict (Ctx.snd .. ≫ Ctx.snd ..)
  let o : G.pt (.id K) := 0
  let s : C (.of o) :=
    (⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩)
  let r : G.pt f := (P.fst u,P.fst v,P.fst w,P.snd v)
  let t : C (.of r) := (⟨u,rfl,huv⟩,⟨v,rfl,rfl⟩,⟨w,rfl,hvw.symm⟩)
  refine (J.token (J.token U V) W).coincide (J.token U (J.token V W)) (add_assoc ..) rfl
    (by simp [mul_assoc]) (d.rigid (d.prod ha (d.prod ha (d.prod ha hb)))) s ?_ t
  change J.add (J.add e.val e.val) e.val = J.add e.val (J.add e.val e.val)
  rw [h]

lemma Join.laws (f : K →+* S) : J.Laws f where
  comm := J.comm d ha hb e
  assoc := J.assoc d ha hb e h

variable (D : P.flip.Join) (k : D.add e.val e.val = e.val)

include k

lemma interchange {u v w z : P.E f}
    (p : P.snd u = P.snd v) (q : P.snd w = P.snd z)
    (r : P.fst u = P.fst w) (l : P.fst v = P.fst z) :
    D.add (J.add u v) (J.add w z) = J.add (D.add u w) (D.add v z) := by
  let G := (A.prod A).prod (B.prod B)
  let a := precomp (Sch.prodFst _ (B.space.prod B.space)) (GS.Var.fst A A.space)
  let a' := precomp (Sch.prodFst _ (B.space.prod B.space)) (GS.Var.snd A.space A)
  let b := precomp (Sch.prodSnd (A.space.prod A.space) _) (GS.Var.fst B B.space)
  let b' := precomp (Sch.prodSnd (A.space.prod A.space) _) (GS.Var.snd B.space B)
  let C := ((P.ctx a b).prod (P.ctx a' b)).prod ((P.ctx a b').prod (P.ctx a' b'))
  let U : P.Token C a b := (P.taut ..).restrict (Ctx.fst .. ≫ Ctx.fst ..)
  let V : P.Token C a' b := (P.taut ..).restrict (Ctx.fst .. ≫ Ctx.snd ..)
  let W : P.Token C a b' := (P.taut ..).restrict (Ctx.snd .. ≫ Ctx.fst ..)
  let Z : P.Token C a' b' := (P.taut ..).restrict (Ctx.snd .. ≫ Ctx.snd ..)

  let o : G.pt (.id K) := 0
  let s : C (.of o) :=
    ((⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩),⟨_,e.fst,e.snd⟩,⟨_,e.fst,e.snd⟩)
  let s₂ : G.pt f := ((P.fst u,P.fst v),P.snd u,P.snd z)
  let t : C (.of s₂) :=
    ((⟨u,rfl,rfl⟩,⟨v,rfl,p.symm⟩),⟨w,r.symm,q⟩,⟨z,l.symm,rfl⟩)
  refine (D.vtoken (J.token U V) (J.token W Z)).coincide
    (J.token (D.vtoken U W) (D.vtoken V Z)) rfl rfl
    (by simp; exact mul_mul_mul_comm ..)
    (d.rigid (d.prod (d.prod ha ha) (d.prod hb hb))) s ?_ t
  change D.add (J.add e.val e.val) (J.add e.val e.val) =
    J.add (D.add e.val e.val) (D.add e.val e.val)
  rw [h,k,h]

def grid (f : K →+* S) : FrameGrid S (A.pt f) (B.pt f) where
  E := P.E f
  fst := P.fst
  snd := P.snd
  h := J.side (J.laws d ha hb e h f)
  v := D.side (D.laws d hb ha e.flip k f)
  interchange := interchange d ha hb e J h D k
  fst_smul := P.fst_smul
  snd_smul := P.snd_smul
  torsor a b :=
    let ⟨_,s⟩ := P.exists_smul a b
    ⟨_,s,fun _ t => P.smul_injective _ (t.trans s.symm)⟩
  smul_h r _ _ h' := (J.smul_left r h').symm
  smul_v r _ _ h' := (D.smul_left r h').symm

def biext : Biext A B where
  obj := grid d ha hb e J h D k
  map := P.map
  fst_map := P.fst_map
  snd_map := P.snd_map
  map_h := J.naturality
  map_v := D.naturality
  line := P.line
  frame := P.frame
  point_frame := P.point_frame
  frame_smul := P.frame_smul
  frame_map := P.frame_map

end Abelian
end Panel

namespace RigidDomain

variable (d : RigidDomain R) (hg : d.good G) (hh : d.good H)

include d hg hh

lemma exists_normalized
    (L : LineBundle (G.space.prod H.space)) (h : G.BiPrimitive H L.cl)
    (e : (L.fiber (f := .id R) (0 : (G.prod H).pt _)).Frame) :
    ∃ P : Biext G H, (⟨P.line, P.frame ((P.obj _).h.zero 0)⟩ :
      Σ M : LineBundle (G.space.prod H.space), M.Total (.id R)) =
      ⟨L, ⟨_,e⟩⟩ := by
  let Q := Panel.canonical L
  let a : Q.Origin := ⟨⟨(0 : (G.prod H).pt _),e⟩,rfl,rfl⟩
  obtain ⟨J,k⟩ := Panel.join_exists h.left a
  obtain ⟨D,r⟩ := Panel.join_exists h.right a.flip
  let P := Panel.biext d hg hh a J k D r
  refine ⟨P, ?_⟩
  have eq : (P.obj (.id R)).h.zero 0 = a.val := ((P.obj _).h.add_self_eq _ k).symm
  rw [eq]
  rfl

lemma exists_of_line (L : LineBundle (G.space.prod H.space)) (h : G.BiPrimitive H L.cl) :
    ∃ P : Biext G H, P.line = L := by
  have : Nonempty (L.fiber (f := .id R) (0 : (G.prod H).pt _)).Frame := by
    rw [← L.ofPt_cl_zero]
    change pairCls (ofPt (0 : G.pt (.id R))) (ofPt (0 : H.pt (.id R))) _ = 0
    rw [map_zero,h.left.zero_pull]
  obtain ⟨P,e⟩ := d.exists_normalized hg hh L h this.some
  exact ⟨P,congrArg Sigma.fst e⟩

lemma exists_biext_iff (p : (G.space.prod H.space).Pics) :
    (∃ P : Biext G H, P.line.cl = p) ↔ G.BiPrimitive H p := by
  refine ⟨by rintro ⟨P,rfl⟩; exact P.biPrimitive,?_⟩
  induction p using Sch.Pics.induction
  intro h
  obtain ⟨P,rfl⟩ := d.exists_of_line hg hh _ h
  exact ⟨P,rfl⟩

end RigidDomain

namespace Biext

variable {K : Type} [Field K] {A B : GS K} [ha : A.IsAV] [hb : B.IsAV]

lemma exists_of_line (L : LineBundle (A.space.prod B.space))
    (h : A.BiPrimitive B L.cl) : ∃ P : Biext A B, P.line = L :=
  (RigidDomain.av K).exists_of_line ha hb L h

lemma exists_iff (p : (A.space.prod B.space).Pics) :
    (∃ P : Biext A B, P.line.cl = p) ↔ A.BiPrimitive B p :=
  (RigidDomain.av K).exists_biext_iff ha hb p

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
