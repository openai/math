module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Grow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Pro

/-!
Raw chart categories admit particularly simple refinements (no move,
epi base). Using these we show spread (left Kan extension) behaves well
on presheaves inverting vertical arrows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Record Chart Opposite

variable {k : Type} [CommRing k] {s : Size}
variable {κ : Cardinal.{0}} {X : Chart κ (Aff k)}

namespace Raw

variable {T A B : X.raw.Test}

lemma ext {f g : T ⟶ A} (b : f.base = g.base) (m : f.move = g.move) :
    f = g := by cases f; cases g; congr

structure Plain (a : T ⟶ A) : Prop where
  epi : Epi a.base
  id : a.move = Placement.refl _

lemma Plain.cancel {a : T ⟶ A} (h : Plain a) {f g : A ⟶ B}
    (e : a ≫ f = a ≫ g) : f = g := by
  have := h.epi
  apply ext
  · exact (cancel_epi a.base).1 (congrArg Square.base e)
  · have m : a.move.thenPlace f.move = a.move.thenPlace g.move :=
      congrArg Square.move e
    rw [h.id] at m
    exact m

lemma Plain.factor {a : T ⟶ A} (h : Plain a) (b : T ⟶ B)
    (p : A.base ⟶ B.base) (e : a.base ≫ p = b.base) :
    ∃ f : A ⟶ B, a ≫ f = b := by
  have := h.epi
  refine ⟨⟨p, b.move, ?_⟩, ext e ?_⟩
  · rw [← cancel_epi a.base, ← Category.assoc, ← Category.assoc, e,
      ← a.square,h.id,X.act_refl,Category.comp_id,b.square]
  · change a.move.thenPlace b.move = _
    rw [h.id]; rfl

variable (hk : s.fits k) (hx : s.ok X.obj)
include hk hx

lemma make {C} (p : T.base ⟶ C) (hc : s.ok C) :
    ∃ (A : X.raw.Test) (a : T ⟶ A) (q : A.base ⟶ C),
      s.ok A.base ∧ Plain a ∧ a.base ≫ q = p := by
  obtain ⟨B,c,b,q,h,s,e,w⟩ := grow hk T.data.val p hx hc
  exact ⟨⟨B, ⟨b⟩⟩,⟨c,.refl _, by rw [X.act_refl,Category.comp_id]; exact e.symm⟩,
    q,h,⟨s.epi,rfl⟩,w⟩

lemma improve (a : T ⟶ A) (h : s.ok A.base) :
    ∃ (C : X.raw.Test) (c : T ⟶ C) (p : C ⟶ A),
      s.ok C.base ∧ Plain c ∧ c ≫ p = a := by
  obtain ⟨_,c,q,h,n,e⟩ := make hk hx (T := T) a.base h
  obtain ⟨p,w⟩ := n.factor a q e
  exact ⟨_,c,p,h,n,w⟩

theorem refines : Refines s X.raw where
  hit T := by
    obtain ⟨_,c,_,h,_⟩ := make hk hx (T := T) T.data.val hx
    exact ⟨_,c,h⟩
  pair {T A B} a b ha hb := by
    obtain ⟨_,t,p,q,h,_,e,w⟩ := grow hk a.base b.base ha hb
    obtain ⟨_,c,r,h,n,v⟩ := make hk hx (T := T) t h
    obtain ⟨i,i'⟩ := n.factor a (r ≫ p) (by rw [← Category.assoc,v,e])
    obtain ⟨j,j'⟩ := n.factor b (r ≫ q) (by rw [← Category.assoc,v,w])
    exact ⟨_,c,i,j,h,i',j'⟩
  eq a f g ha _ e := by
    obtain ⟨_,c,p,h,n,w⟩ := improve hk hx a ha
    rw [← w,Category.assoc,Category.assoc] at e
    exact ⟨_,c,p,h,w,n.cancel e⟩

omit hk hx in
lemma square {v : T ⟶ A} (hv : X.Vertical v)
    {c : T ⟶ B} (hb : s.ok B.base) (n : Plain c) :
    ∃ (D : X.raw.Test) (d : A ⟶ D) (u : B ⟶ D), s.ok D.base ∧ X.Vertical u ∧
      v ≫ d = c ≫ u ∧
      ∀ {E : X.raw.Test} (b : A ⟶ E) (p : B ⟶ E), c ≫ p = v ≫ b →
        ∃ q : D ⟶ E, d ≫ q = b ∧ u ≫ q = p := by
  cases hv with
  | @mk S t a m e =>
    let A : X.raw.Test := ⟨S,a⟩
    let D : X.raw.Test := ⟨_,⟨B.data.val ≫ X.act m⟩⟩
    let d : A ⟶ D := ⟨c.base,.refl _, by
      rw [X.act_refl,Category.comp_id]
      change a.val = _ ≫ B.data.val ≫ _
      rw [← Category.assoc,← c.square,n.id,X.act_refl,Category.comp_id]
      exact (e.trans (Category.id_comp _)).symm⟩
    let u : B ⟶ D := ⟨𝟙 _,m,(Category.id_comp _).symm⟩
    have nd : Plain d := ⟨n.epi,rfl⟩
    let v : (⟨_, t⟩ : X.raw.Test) ⟶ A := ⟨𝟙 _,m,e⟩
    have w : v ≫ d = c ≫ u := by
      refine ext ((Category.id_comp c.base).trans (Category.comp_id _).symm) ?_
      change m = c.move.thenPlace m
      rw [n.id]; rfl
    refine ⟨D,d,u,hb,.mk (a := B.data) (b := D.data) m u.square,w, ?_⟩
    intro E b p h
    change _ = v ≫ b at h
    obtain ⟨q,f⟩ := nd.factor b p.base ((congrArg Square.base h).trans
      (Category.id_comp _))
    exact ⟨q,f,n.cancel (by rw [← Category.assoc,← w,Category.assoc,f,h])⟩

open Function

variable (F : (small s X.raw).Psh)

lemma surj (x : ((spread s _).obj F).obj (op T)) :
    ∃ (C : (small s X.raw).Test) (c : T ⟶ val C),
      Plain c ∧ ∃ y, germ F c y = x := by
  obtain ⟨A,a,y,rfl⟩ := germ_surj F x
  obtain ⟨_,c,p,h,n,rfl⟩ := improve hk hx a A.data.property
  exact ⟨cut _ h,c,n,_,(germ_move F c (A := cut _ h) (B := A) p y).symm⟩

lemma eq {A B : (small s X.raw).Test} {a : T ⟶ val A} {b : T ⟶ val B} {x y}
    (e : germ F a x = germ F b y) :
    ∃ (C : (small s X.raw).Test) (c : T ⟶ val C) (p : C ⟶ A) (q : C ⟶ B),
      Plain c ∧ c ≫ valMap p = a ∧ c ≫ valMap q = b ∧ F.map p.op x = F.map q.op y := by
  have := refines hk hx
  obtain ⟨D,d,p,q,rfl,rfl,w⟩ := germ_eq F e
  obtain ⟨C,c,r,h,n,rfl⟩ := improve hk hx d D.data.property
  let u : cut C h ⟶ D := r
  exact ⟨cut C h,c,u ≫ p,u ≫ q,n,(Category.assoc c r (valMap p)).symm,(Category.assoc c r (valMap q)).symm,by
    simp only [op_comp,Functor.map_comp_apply,w]⟩

theorem invert (hF : ∀ ⦃C D⦄ (u : C ⟶ D), X.Vertical (valMap u) →
      Bijective (F.map u.op))
    {v : T ⟶ A} (hv : X.Vertical v) :
    Bijective (((spread s _).obj F).map v.op) := by
  constructor
  · intro x y e
    obtain ⟨B,a,x,rfl⟩ := germ_surj F x
    obtain ⟨B',b,y,rfl⟩ := germ_surj F y
    rw [← germ_comp, ← germ_comp] at e
    obtain ⟨C,c,p,q,n,i,j,w⟩ := eq hk hx F e
    obtain ⟨D,d,u,h,hu,_,lift⟩ := square hv C.data.property n
    obtain ⟨p',rfl,hp⟩ := lift a _ i
    obtain ⟨q',rfl,hq⟩ := lift b _ j
    let f : cut D h ⟶ B := p'
    let g : cut D h ⟶ B' := q'
    let t : C ⟶ cut D h := u
    have z : F.map f.op x = F.map g.op y := by
      have xf : t ≫ f = p := hp
      have xg : t ≫ g = q := hq
      rw [← xf, ← xg] at w
      apply (hF t hu).1
      simpa only [op_comp,Functor.map_comp_apply] using w
    exact ((germ_move F d f x).trans (congrArg _ z)).trans (germ_move F d g y).symm
  · intro x
    obtain ⟨C,c,n,y,rfl⟩ := surj hk hx F x
    obtain ⟨D,d,u,h,hu,w,_⟩ := square hv C.data.property n
    let t : C ⟶ cut D h := u
    obtain ⟨z,rfl⟩ := (hF t hu).2 y
    exact ⟨germ F d z,by
      erw [← germ_comp]
      exact (congrArg (fun f => germ F f z) w).trans (germ_move F c t z)⟩
