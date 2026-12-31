module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Cache
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cart

/-! Cartesian replacement on coefficients. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Function

variable {X Y Z U : Spc} (S : Site) (A : Coeff X)

def tame : Coeff X where
  val x := A.stalk S x
  r x f :=
    { f := fun i => ((A.term i).cart S).r x f
      comm := fun i s => (((A.d i).cart S).natural x f s).symm }
  laws := ⟨fun x i => ((A.term i).cart S).r_id x,
           fun x f g i => ((A.term i).cart S).r_r x f g⟩

def loosen : (tame S A).Hom A where
  app x :=
    { f := fun i => ((A.term i).ε S).app x
      comm := fun i s => ((A.d i).cart_ε S s).symm }
  natural x f i := ((A.term i).ε S).natural x f

lemma loose_germ {x : Y ⟶ X} (M : S.Nhd x) (i a) :
    ((loosen S A).app x).f i ((A.germ M).f i a) = (A.res _ M.w).f i a :=
  (A.term i).specialize_germ ..

def tameBase (u : Y ⟶ X) : ((tame S A).pull u).Hom (tame S (A.pull u)) where
  app x := A.base S u (y := x) rfl
  natural x f i := ((A.term i).cartBase S u).natural x f

lemma loose_chart {u : Y ⟶ X} (h : S.Chart u) (i) :
    Bijective (((loosen S A).app u).f i) :=
  (A.term i).cart_ε_chart S h

lemma loose_local : (loosen S A).Local S :=
  Coeff.Hom.local_of (fun _ _ hu => Cx.Hom.qi_of_bijective _ (loose_chart S A hu))

variable {A} {B C : Coeff X} {D : Coeff Y}

def tameMap (f : A.Hom B) : (tame S A).Hom (tame S B) where
  app := f.stalk S
  natural x g i := ((f.term i).cart S).natural x g

def tameArrow (u : Y ⟶ X) (f : (A.pull u).Hom D) :
    ((tame S A).pull u).Hom (tame S D) :=
  (tameMap S f).comp (tameBase S A u)

def tamePair (p : A.Pair B C) : (tame S A).Pair (tame S B) (tame S C) where
  app := p.stalk S
  natural x g _ _ _ e := ((p.term e).cart S).natural x g

lemma loose_map (f : A.Hom B) (u : Y ⟶ X) (i a) :
    ((loosen S B).app u).f i (((tameMap S f).app u).f i a) =
      (f.app u).f i (((loosen S A).app u).f i a) :=
  (f.term i).cart_ε S a

lemma loose_pair (p : A.Pair B C) :
    (tamePair S p).Comm p (loosen S A) (loosen S B) (loosen S C) :=
  fun _ _ _ _ _ e => (p.term e).cart_ε S

lemma loose_base (u : Y ⟶ X) (v : U ⟶ Y) (i a) :
    ((loosen S _).app v).f i (((tameBase S A u).app v).f i a) =
      ((loosen S A).app (v ≫ u)).f i a :=
  (A.term i).cartBase_ε S v a

lemma loose_arrow (u : Y ⟶ X) (f : (A.pull u).Hom D)
    (v : U ⟶ Y) (i a) :
    ((loosen S D).app v).f i (((tameArrow S u f).app v).f i a) =
      (f.app v).f i (((loosen S A).app (v ≫ u)).f i a) := by
  rw [tameArrow, Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.comp_apply,
    loose_map, loose_base]

lemma cart_pull (P : Psh X) (u : Y ⟶ X) (x : Z ⟶ Y) :
    Bijective (((P.cart S).pull u).specialize S x) := by
  let T := (P.cart S).pull u
  constructor
  · refine (injective_iff_map_eq_zero _).mpr (fun s h => ?_)
    obtain ⟨⟨V,v,hv,t,rfl⟩,a,rfl⟩ := T.exists_germ s
    rw [Psh.specialize_germ] at h
    obtain ⟨N,hN⟩ := P.cart_zero (S := S) (u := v ≫ u) (f := t) a h
    exact (T.germ_eq_zero _ _).mpr
      ⟨⟨_,_, S.comp N.chart hv, _, congrArg (· ≫ v) N.w⟩,⟨_,rfl,N.w⟩,hN⟩
  · intro s
    obtain ⟨N,a,h⟩ := P.cart_lift (S := S) (u := u) x s
    exact ⟨T.germ N a,(T.specialize_germ ..).trans h⟩

lemma tame_stiff (u : Y ⟶ X) (x : Z ⟶ Y) :
    ((loosen S ((tame S A).pull u)).app x).QI :=
  Cx.Hom.qi_of_bijective _ (fun i => cart_pull S (A.term i) u x)

lemma tame_local {f : A.Hom B} (h : f.Local S) (u : Y ⟶ X) :
    ((tameMap S f).pull u).Local S := by
  intro q
  let g := (tameMap S f).pull u
  apply (tame_stiff (A := B) S u q.x).of_comp
  have e : ((loosen S _).app q.x).comp (g.stalk S q.x) =
      (g.app q.x).comp ((loosen S _).app q.x) := by
    ext; exact loose_map S g _ _ _
  rw [e]
  exact Cx.Hom.QI.comp (show (g.app q.x).QI from h (q.map u)) (tame_stiff S u q.x)

lemma loose_cache (M : Ab) (x : Y ⟶ X) (i) :
    Bijective (((loosen S (cache X M)).app x).f i) := by
  let C := cache X M
  have id {Z} (u : Z ⟶ X) (v : Y ⟶ Z) (e : v ≫ u = x) (a) :
      (C.res v e).f i a = a := by
    subst x; cases i <;> rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr (fun s h => ?_)
    obtain ⟨N,a,rfl⟩ := (C.term i).exists_germ s
    have : a = 0 := ((loose_germ S C N i a).trans (id ..)).symm.trans h
    rw [this, map_zero]
    rfl
  · exact fun a => ⟨_,(loose_germ S C (.self S x) i a).trans (id ..)⟩

variable {M N P : Ab}

def threading (f : (cache X M).Hom A) : (cache X M).Hom (tame S A) :=
  (tameMap S f).comp ((loosen S _).inv (fun _ => loose_cache S M))

lemma loose_thread (f : (cache X M).Hom A) (x : Y ⟶ X) (i a) :
    ((loosen S A).app x).f i (((threading S f).app x).f i a) =
      (f.app x).f i a := by
  rw [threading, Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.comp_apply, loose_map]
  exact congrArg _ ((AddEquiv.ofBijective _ (loose_cache S M x i)).apply_symm_apply _)

private lemma comp_local (g : B.Hom C) (f : A.Hom B) (u : Y ⟶ X)
    (h : (g.pull u).Local S) (hf : ∀ {V} (v : V ⟶ X) (i), Bijective ((f.app v).f i)) :
    ((g.comp f).pull u).Local S := by
  have t : (f.pull u).Local S :=
    Coeff.Hom.local_of (fun _ v _ => Cx.Hom.qi_of_bijective _ (hf (v ≫ u)))
  rw [show (g.comp f).pull u = (g.pull u).comp (f.pull u) from rfl]
  exact h.comp t

lemma threading_local {f : (cache X M).Hom A} (h : f.Local S) (u : Y ⟶ X) :
    ((threading S f).pull u).Local S :=
  comp_local S _ _ u (tame_local S h u) (fun v => (loosen S _).inv_bijective _ v)

lemma thread_knit (m : M →+ N →+ P) (p : A.Pair B C)
    (f : (cache X M).Hom A) (g : (cache X N).Hom B) (h : (cache X P).Hom C)
    (c : (knit X m).Comm p f g h) :
    (knit X m).Comm (tamePair S p) (threading S f) (threading S g) (threading S h) := by
  apply knit_comm
  intro x y
  unfold item Coeff.Hom.atX Coeff.Pair.atX
  apply (loose_chart S C (S.id X) 0).1
  erw [loose_thread S h, loose_pair S p (𝟙 X) (show 0+0=0 from rfl), loose_thread S f,
    loose_thread S g]
  exact c (𝟙 X) (show 0+0=0 from rfl) x y

lemma thread_arrow (m : M →+ N) (u : Y ⟶ X) (a : (A.pull u).Hom D)
    (f : (cache X M).Hom A) (g : (cache Y N).Hom D)
    (c : ∀ x, a.atX.f 0 ((f.app u).f 0 x) = item g (m x)) :
    (tameArrow S u a).comp ((threading S f).pull u) =
      (threading S g).comp (stash Y m) := by
  apply cache_ext
  intro x
  change ((tameArrow S u a).app (𝟙 Y)).f 0 (((threading S f).app (𝟙 Y ≫ u)).f 0 x) =
    ((threading S g).app (𝟙 Y)).f 0 (m x)
  apply (loose_chart S D (S.id Y) 0).1
  erw [loose_arrow, loose_thread, loose_thread]
  exact c x

lemma tame_comm {A' B' C' : Coeff X}
    {p : A.Pair B C} {q : A'.Pair B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (c : p.Comm q f g h) :
    (tamePair S p).Comm (tamePair S q) (tameMap S f) (tameMap S g) (tameMap S h) := by
  intro U u i j k e x y
  obtain ⟨W,x,y,rfl,rfl⟩ :=
    ((A.term i).colim S u).rep₂ ((B.term j).colim S u) x y
  change (h.stalk S u).f k ((p.stalk S u).cup e ((A.germ W).f i x) ((B.germ W).f j y)) =
    (q.stalk S u).cup e ((f.stalk S u).f i ((A.germ W).f i x))
      ((g.stalk S u).f j ((B.germ W).f j y))
  rw [← p.stalk_germ, h.stalk_germ, f.stalk_germ, g.stalk_germ, ← q.stalk_germ,
    c W.u e]

lemma tame_square {D' : Coeff Y} (u : Y ⟶ X)
    {f : A.Hom B} {g : D.Hom D'} {a : (A.pull u).Hom D} {b : (B.pull u).Hom D'}
    (c : b.comp (f.pull u) = g.comp a) :
    (tameArrow S u b).comp ((tameMap S f).pull u) =
      (tameMap S g).comp (tameArrow S u a) := by
  ext U v i x
  change (b.stalk S v).f i ((B.base S u (y:=v) rfl).f i ((f.stalk S (v ≫ u)).f i x)) = _
  erw [f.base_stalk]
  have e := congrArg (fun z => z.stalk S v) c
  rw [Coeff.Hom.stalk_comp, Coeff.Hom.stalk_comp] at e
  exact congrArg (fun z => z.f i ((A.base S u (y:=v) rfl).f i x)) e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
