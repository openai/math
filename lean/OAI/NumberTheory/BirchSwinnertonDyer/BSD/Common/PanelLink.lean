module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange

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

/-- Adjunction of frames, before compatibility with the biextension laws. -/
structure Link (P : Panel G H) (Q : Panel G' H') (u : G ⟶ G') (v : H' ⟶ H) where
  rel {S : Type} [CommRing S] {f : R →+* S} (x : P.E f) (y : Q.E f) : Prop
  fst {S : Type} [CommRing S] {f : R →+* S} {x : P.E f} {y : Q.E f} :
    rel x y → Q.fst y = u.app _ (P.fst x)
  snd {S : Type} [CommRing S] {f : R →+* S} {x : P.E f} {y : Q.E f} :
    rel x y → P.snd x = v.app _ (Q.snd y)
  forth {S : Type} [CommRing S] {f : R →+* S} (x : P.E f) (b) :
    P.snd x = v.app _ b → ∃! y, Q.snd y = b ∧ rel x y
  back {S : Type} [CommRing S] {f : R →+* S} (y : Q.E f) (a) :
    Q.fst y = u.app _ a → ∃! x, P.fst x = a ∧ rel x y
  smul {S : Type} [CommRing S] {f : R →+* S} (r : Sˣ) {x : P.E f} {y : Q.E f} :
    rel x y → rel (r • x) (r • y)
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) {x : P.E f} {y : Q.E f} :
    rel x y → rel (P.map i h x) (Q.map i h y)

variable {P : Panel G H} {Q : Panel G' H'} {u : G ⟶ G'} {v : H' ⟶ H}

namespace Link

variable (L : Link P Q u v)

def flip : Link Q.flip P.flip v u where
  rel y x := L.rel x y
  fst := L.snd
  snd := L.fst
  forth := L.back
  back := L.forth
  smul r _ _ := L.smul r
  naturality i h _ _ := L.naturality i h

lemma uniq {x : P.E f} {y y'} (h : L.rel x y) (k : L.rel x y')
    (e : Q.snd y = Q.snd y') : y = y' :=
  (L.forth x _ (L.snd k)).unique ⟨e,h⟩ ⟨rfl,k⟩

variable {a : G.Var X} {b : H'.Var X} (x : P.Token C a (push v b))

lemma exists_token :
    ∃ y : Q.Token C (push u a) b, ∀ (p : X.Arg) (s : C p), L.rel (x.val s) (y.val s) := by
  choose y hy h using fun {p : X.Arg} (s : C p) =>
    (L.forth (x.val s) (b.app _ p.x) (x.snd s)).exists
  refine ⟨⟨y,?_,hy,?_⟩,fun _ => h⟩
  · intro p s
    rw [L.fst (h s),x.fst,push_app]
  · intro p q i s
    refine L.uniq ?_ (h _) ?_
    · rw [← x.naturality]
      exact L.naturality _ _ (h s)
    · rw [snd_map,hy,hy]
      exact Sch.Arg.naturality b.mor i

def token := (L.exists_token x).choose

lemma rel_token (s : C p) : L.rel (x.val s) ((L.token x).val s) :=
  (L.exists_token x).choose_spec _ s

lemma token_eq (s : C p) (y) (h : L.rel (x.val s) y) (e : Q.snd y = b.app _ p.x) :
    (L.token x).val s = y :=
  L.uniq (L.rel_token x s) h (((L.token x).snd s).trans e.symm)

@[simp] lemma weight_token : (L.token x).weight = x.weight := by
  apply Token.weight_eq
  intro p s t
  refine Eq.symm (L.token_eq _ _ _ ?_ ?_)
  · rw [← x.weight_smul s t]
    exact L.smul _ (L.rel_token ..)
  · rw [snd_smul,Token.snd]

include L in
lemma pair_eq (a : G.Var X) (b : H'.Var X) :
    pairCls a (push v b) P.line.cl = pairCls (push u a) b Q.line.cl :=
  let z := P.taut a (push v b)
  z.recipe.cl_eq (L.token z).recipe (L.weight_token z).symm

/-- Preservation of horizontal sums. -/
def Preserves (J : P.Join) (D : Q.Join) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} {x x' : P.E f} {y y'}, L.rel x y → L.rel x' y' → Q.snd y = Q.snd y' →
    L.rel (J.add x x') (D.add y y')

end Link

section

variable {K : Type} [CommRing K] {A B A' B' : GS K}
variable {M : Panel A B} {N : Panel A' B'} {u : A ⟶ A'} {v : B' ⟶ B}
variable (D₀ : RigidDomain K) (ha : D₀.good A) (hb : D₀.good B')
include ha hb

open GS GS.Rows in
lemma Link.preserves (L : Link M N u v)
    (J : M.Join) (D : N.Join) (e : M.Origin) (d : N.Origin)
    (he : J.add e.val e.val = e.val)
    (hd : D.add d.val d.val = d.val) (h : L.rel e.val d.val) : L.Preserves J D := by
  let G := A.prod (A.prod B')
  let C := (M.ctx (x A B') (push v (b A B'))).prod
    (M.ctx (y A B') (push v (b A B')))
  let X : M.Token C (x A B') _ := (M.taut ..).restrict (Ctx.fst ..)
  let Y : M.Token C (y A B') _ := (M.taut ..).restrict (Ctx.snd ..)
  let U := L.token (J.token X Y)
  let V := D.token (L.token X) (L.token Y)
  let o : G.pt (.id K) := 0
  have es : M.snd e.val = v.app _ 0 := by rw [map_zero,e.snd]
  let s : C (.of o) := (⟨_,e.fst,es⟩,⟨_,e.fst,es⟩)
  have hs : U.val s = V.val s := by
    unfold V
    rw [D.token_val,L.token_eq X s _ h d.snd,L.token_eq Y s _ h d.snd,hd]
    refine L.token_eq _ _ _ ?_ d.snd
    change L.rel (J.add e.val e.val) d.val
    rwa [he]
  intro S _ f a a' b b' k k' w
  let p : G.pt f := (M.fst a,M.fst a',N.snd b)
  have es' : M.snd a' = v.app _ (N.snd b) := by rw [w,L.snd k']
  let t : C (.of p) := (⟨a,rfl,L.snd k⟩,⟨a',rfl,es'⟩)
  have ht := U.coincide V (map_add ..) rfl (by simp [U,V]) (D₀.rigid (D₀.prod ha (D₀.prod ha hb))) s hs t
  unfold V at ht
  rw [D.token_val,L.token_eq X t _ k rfl,L.token_eq Y t _ k' w.symm] at ht
  rw [← ht]
  exact L.rel_token (J.token X Y) t

end

namespace LinkBuild

abbrev base (G H' : GS R) := G.space.prod H'.space

abbrev l₁ (G H' : GS R) : G.Var (base G H') := GS.Var.fst G _
abbrev r₂ (G H' : GS R) : H'.Var (base G H') := GS.Var.snd _ H'
abbrev l₂ (G : GS R) (v : H' ⟶ H) := push v (r₂ G H')
abbrev r₁ (u : G ⟶ G') (H' : GS R) := push u (l₁ G H')

abbrev left (P : Panel G H) (v : H' ⟶ H) := P.onPair (l₁ G H') (l₂ G v)
abbrev right (Q : Panel G' H') (u : G ⟶ G') := Q.onPair (r₁ u H') (r₂ G H')

variable (m : (left P v).Iso (right Q u))

/-- Graph of the induced isomorphism of frames, in a fiber. -/
def fiber (p : (base G H').Arg) (x : P.E p.ι) (y : Q.E p.ι) : Prop :=
  ∃ e, P.encode (l₁ G H') (l₂ G v) p e = x ∧
    Q.encode (r₁ u H') (r₂ G H') p (e.map (m.atArg p)) = y

def rel (x : P.E f) (y : Q.E f) : Prop :=
  fiber m (.of (f := f) (P.fst x,Q.snd y)) x y

variable {p q : (base G H').Arg}

lemma coords {x : P.E p.ι} {y : Q.E p.ι} (h : fiber m p x y) :
    P.fst x = p.x.1 ∧ Q.snd y = p.x.2 ∧
      Q.fst y = u.app _ p.x.1 ∧ P.snd x = v.app _ p.x.2 := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨P.fst_enc ..,Q.snd_enc ..,Q.fst_enc ..,P.snd_enc ..⟩

lemma fiber_rel {x : P.E p.ι} {y : Q.E p.ι} (h : fiber m p x y) : rel m x y := by
  obtain ⟨a,b,_⟩ := coords m h
  rw [rel,a,b]
  exact h

lemma smul {x : P.E p.ι} {y : Q.E p.ι} (h : fiber m p x y) (r : pˣ) :
    fiber m p (r • x) (r • y) := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨r • e,P.encode_smul ..,by rw [LineMod.Frame.smul_map,Q.encode_smul]⟩

lemma map {x : P.E p.ι} {y : Q.E p.ι} (h : fiber m p x y) (i : p ⟶ q) :
    fiber m q (P.map i.φ i.base.w x) (Q.map i.φ i.base.w y) := by
  obtain ⟨e,rfl,rfl⟩ := h
  refine ⟨_,P.encode_map _ _ i e,?_⟩
  rw [← Q.encode_map _ _ i]
  exact congrArg _ (LineMod.Frame.ext (m.transport i _).symm)

lemma forth (x : P.E f) (b) (h : P.snd x = v.app _ b) :
    ∃! y, Q.snd y = b ∧ rel m x y := by
  let p : (base G H').Arg := .of (f := f) (P.fst x,b)
  obtain ⟨e,t⟩ : ∃ e, P.encode (l₁ G H') (l₂ G v) p e = x := P.decode x rfl h
  refine ⟨_,⟨?_, fiber_rel m (p := p) ⟨e,t,rfl⟩⟩,?_⟩
  · exact Q.snd_enc ..
  rintro y ⟨k,r⟩
  rw [rel,k] at r
  change fiber m p x y at r
  obtain ⟨d,s,rfl⟩ := r
  rw [P.enc_injective _ _ (s.trans t.symm)]

lemma back (y : Q.E f) (a) (h : Q.fst y = u.app _ a) :
    ∃! x, P.fst x = a ∧ rel m x y := by
  let p : (base G H').Arg := .of (f := f) (a,Q.snd y)
  obtain ⟨e,t⟩ : ∃ e, Q.encode (r₁ u H') (r₂ G H') p e = y := Q.decode y h rfl
  refine ⟨_,⟨?_, fiber_rel m (p := p) ⟨e.map (m.atArg p).symm,rfl,?_⟩⟩,?_⟩
  · exact P.fst_enc ..
  · simpa using t
  rintro x ⟨k,r⟩
  rw [rel,k] at r
  change fiber m p x y at r
  obtain ⟨d,rfl,s⟩ := r
  rw [← Q.enc_injective _ _ (s.trans t.symm)]
  simp

def link : Link P Q u v where
  rel := rel m
  fst h := (coords m h).2.2.1
  snd h := (coords m h).2.2.2
  forth := forth m
  back := back m
  smul r _ _ h := fiber_rel m (smul m h r)
  naturality := by
    intro S T _ _ f g i w x y h
    subst g
    let p : (base G H').Arg := .of (f := f) (P.fst x,Q.snd y)
    exact fiber_rel m (map m h (p.to (.of i)))

lemma exists_link (h : (left P v).cl = (right Q u).cl)
    (a : P.Origin) (b : Q.Origin) : ∃ L : Link P Q u v, L.rel a.val b.val := by
  let o : (base G H').pt (.id R) := (0 : (G.prod H').pt _)
  let p := Sch.Arg.of o
  obtain ⟨e,t⟩ : ∃ e, P.encode (l₁ G H') (l₂ G v) p e = a.val :=
    P.decode _ a.fst (a.snd.trans (map_zero (v.app _)).symm)
  obtain ⟨e',t'⟩ : ∃ e, Q.encode (r₁ u H') (r₂ G H') p e = b.val :=
    Q.decode _ (b.fst.trans (map_zero (u.app _)).symm) b.snd
  obtain ⟨m,rfl⟩ := LineBundle.Iso.exists_normalized h o e e'
  exact ⟨link m, fiber_rel m (p := p) ⟨_,t,t'⟩⟩

end LinkBuild
end Panel

namespace Biext

def origin (P : Biext G H) : P.panel.Origin where
  val := (P.obj _).h.zero 0
  fst := (P.obj _).h.proj_zero _
  snd := (P.obj _).h.idx_zero _

lemma h_origin (P : Biext G H) :
    P.join.add P.origin.val P.origin.val = P.origin.val :=
  (P.obj _).h.add_zero_of ((P.obj _).h.idx_zero 0)

lemma v_origin (P : Biext G H) :
    P.flip.join.add P.origin.val P.origin.val = P.origin.val := by
  have h : P.origin.val = P.flip.origin.val := (P.obj _).zero_eq
  rw [h]
  exact P.flip.h_origin

variable {P : Biext G H} {Q : Biext G' H'} {u : G ⟶ G'} {v : H' ⟶ H}

def Adjoint.link (A : P.Adjoint Q u v) : P.panel.Link Q.panel u v where
  rel := (A.graph _).rel
  fst := (A.graph _).fst
  snd := (A.graph _).snd
  forth := (A.graph _).forth
  back := (A.graph _).back
  smul := (A.graph _).smul
  naturality := A.naturality

lemma IsAdjoint.pair_eq (h : P.IsAdjoint Q u v) (a : G.Var X) (b : H'.Var X) :
    pairCls a (push v b) P.line.cl = pairCls (push u a) b Q.line.cl :=
  h.elim fun A => A.link.pair_eq a b

def adjoint_of_link (L : P.panel.Link Q.panel u v)
    (h : L.Preserves P.join Q.join) (k : L.flip.Preserves Q.flip.join P.flip.join) :
    P.Adjoint Q u v where
  graph _ := {
    rel := L.rel
    fst := L.fst
    snd := L.snd
    forth := L.forth
    back := L.back
    smul := L.smul
    add_h := h
    add_v a b c := k a b c }
  naturality := L.naturality

end Biext

namespace RigidDomain

open Biext

variable {K : Type} [CommRing K] {A B A' B' : GS K}
variable {P : Biext A B} {Q : Biext A' B'} {u : A ⟶ A'} {v : B' ⟶ B}
variable (D₀ : RigidDomain K) (ha : D₀.good A) (hb : D₀.good B')
include ha hb

lemma isAdjoint_iff :
    P.IsAdjoint Q u v ↔
      pairCls (fst A _) (push v (snd _ B')) P.line.cl =
        pairCls (push u (fst A _)) (snd _ B') Q.line.cl := by
  refine ⟨fun h => h.pair_eq _ _, fun h => ?_⟩
  obtain ⟨L,hL⟩ := Panel.LinkBuild.exists_link (P := P.panel) (Q := Q.panel)
    (u := u) (v := v) h P.origin Q.origin
  exact ⟨adjoint_of_link L
    (L.preserves D₀ ha hb P.join Q.join P.origin Q.origin P.h_origin Q.h_origin hL)
    (L.flip.preserves D₀ hb ha Q.flip.join P.flip.join Q.origin.flip P.origin.flip
      Q.v_origin P.v_origin hL)⟩

end RigidDomain

namespace Biext

variable {K : Type} [Field K] {A B A' B' : GS K}
variable {P : Biext A B} {Q : Biext A' B'} {u : A ⟶ A'} {v : B' ⟶ B}
variable [ha : A.IsAV] [hb : B'.IsAV]

/-- A Picard class test for adjunction. The sources of u and v need to be
abelian varieties (for rigidity). -/
lemma isAdjoint_iff :
    P.IsAdjoint Q u v ↔
      pairCls (fst A _) (push v (snd _ B')) P.line.cl =
        pairCls (push u (fst A _)) (snd _ B') Q.line.cl :=
  (RigidDomain.av K).isAdjoint_iff ha hb

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
