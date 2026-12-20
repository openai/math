module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Raw

/-!
# Total PP functors and natural transformations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {C D E : Sheet} {Q : Shape}

/-- A PP functor, including the cut action. -/
structure Fun (C D : Sheet) extends C.Map D where
  [total : toMap.Total]
  [pp : toMap.PP]

attribute [instance] Fun.total Fun.pp

namespace Fun

@[instance_reducible] def id (C) : Fun C C := ⟨idMap C⟩

@[instance_reducible] def comp (G : Fun D E) (F : Fun C D) : Fun C E :=
  ⟨G.toMap.comp F.toMap⟩

lemma comp_ob (G : Fun D E) (F : Fun C D) (X) : (G.comp F).ob X = G.ob (F.ob X) := rfl
lemma comp_arr (G : Fun D E) (F : Fun C D) (f) : (G.comp F).arr f = G.arr (F.arr f) := rfl
lemma comp_cut (G : Fun D E) (F : Fun C D) (U) : (G.comp F).cut U = G.cut (F.cut U) := rfl

abbrev Strict (F : Fun C D) := Two F.toMap

lemma strict_id : (id C).Strict := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

lemma strict_comp {G : Fun D E} {F : Fun C D} (g : G.Strict) (f : F.Strict) :
    (G.comp F).Strict where
  ob _ _ := by rw [comp_ob, f.ob, g.ob]; rfl
  fst _ _ := by rw [comp_arr, f.fst, g.fst]; rfl
  snd _ _ := by rw [comp_arr, f.snd, g.snd]; rfl

lemma ext {F G : Fun C D} (arr : ∀ f, F.arr f = G.arr f)
    (cut : ∀ U, F.cut U = G.cut U) : F = G := by
  have eq : F.toMap = G.toMap := Map.ext_total arr
  rcases F with @⟨F,_,p⟩
  rcases G with @⟨G,_,q⟩
  cases eq
  have : p = q := Map.PP.ext cut
  cases this
  rfl

end Fun

/-- Unbundled natural transformation. -/
structure Natural (F G : Fun C D) (m : C.Ob → D.Arr) : Prop where
  on (X) : m X :ₒ F.ob X ⟶ G.ob X
  nat (f) : G.arr f ⊚ m f.src = m f.tgt ⊚ F.arr f

namespace Natural
variable {F G H : Fun C D} {m n : C.Ob → D.Arr} (h : Natural F G m)

@[instance_reducible] def trans : F.toMap.Trans G.toMap :=
  ⟨by simp, m, h.on, fun f _ _ => h.nat f⟩

lemma of_trans (η : F.toMap.Trans G.toMap) : Natural F G η.app :=
  ⟨η.on, fun f => η.natural' f (by simp) (by simp)⟩

lemma refl (F : Fun C D) : Natural F F (fun X => (F.ob X).id) :=
  of_trans (Map.Trans.refl _)

include h

lemma nat_on {X Y} {f} (hf : f :ₒ X ⟶ Y) :
    G.arr f ⊚ m X = m Y ⊚ F.arr f := by
  rw [← hf.src, ← hf.tgt, h.nat]

lemma comp {K} (i : Natural K F n) : Natural K G (fun X => m X ⊚ n X) :=
  of_trans (h.trans.comp i.trans)

lemma pre (L : Fun E C) : Natural (F.comp L) (G.comp L) (fun X => m (L.ob X)) :=
  of_trans (F := F.comp L) (G := G.comp L) (h.trans.pre L.toMap)

lemma post (L : Fun D E) : Natural (L.comp F) (L.comp G) (fun X => L.arr (m X)) :=
  of_trans (F := L.comp F) (G := L.comp G) (h.trans.post L.toMap (by simp))

end Natural

namespace Generated
variable {c : Rep Q C} (g : Generated c)
    {F G : Fun C D} {m n : C.Ob → D.Arr} (h : Natural F G m)
include g

lemma natural {a : Q.Lane → D.Arr} (on : ∀ x, a x :ₒ F.ob (c.ob x) ⟶ G.ob (c.ob x))
    (nat : ∀ ⦃x y⦄ (p : Q.Edge x y),
      G.arr (c.arr p) ⊚ a x = a y ⊚ F.arr (c.arr p)) :
    ∃ m, Natural F G m ∧ ∀ x, m (c.ob x) = a x := by
  obtain ⟨η,h⟩ := g.trans (F := F.toMap) (G := G.toMap) ⟨on,nat⟩
  exact ⟨_,.of_trans η,h⟩

include h in
lemma carry {A : C.Ob} {U} (hu : U ≤ A.full) :
    (m A).map (F.cut U) ≤ G.cut U :=
  g.pres h.trans A (by simp) U hu

include h in
lemma ext (j : Natural F G n) (a : ∀ x, m (c.ob x) = n (c.ob x)) (A) : m A = n A := by
  have t : h.trans = j.trans := g.trans_ext a
  exact congrArg (fun η => η.app A) t

lemma of_arr (arr : ∀ f, F.arr f = G.arr f) : F = G := by
  refine Fun.ext arr fun U => ?_
  induction U using Cut.induction_sup with
  | single A U h =>
    obtain ⟨X,rfl⟩ := g.bij.2 A
    obtain ⟨u,rfl⟩ := g.formula h
    have l : (c.eval u.eqn).ker ≤ (c.eval u.out).src.full := by
      rw [(g.valid.eval _).src, ← (g.valid.eval u.eqn).src]
      exact Arr.ker_le_full _
    rw [Formula.val, F.cut_mapT l, G.cut_mapT l, F.cut_kerT, G.cut_kerT, arr, arr]
  | sup _ _ ha hb => rw [F.cut_sup, G.cut_sup, ha, hb]

lemma strict (s : F.Strict) (t : G.Strict)
    (o : ∀ x, F.ob (c.ob x) = G.ob (c.ob x))
    (a : ∀ ⦃x y⦄ (f : Q.Edge x y), F.arr (c.arr f) = G.arr (c.arr f)) :
    F = G := by
  have obj : ∀ A, F.ob A = G.ob A :=
    g.induction o (by intros; rw [s.ob, t.ob]; congr 1)
  obtain ⟨m,h,q⟩ := g.natural (F := F) (G := G)
    (a := fun x => (F.ob (c.ob x)).id)
    (by simp [obj])
    (by intro x y p; rw [a, Arr.comp_id, Arr.id_comp] <;>
          simp [obj,(g.valid _).src,(g.valid _).tgt])
  have e : ∀ A, m A = (F.ob A).id := by
    refine g.induction q fun A B ha hb => ?_
    have p : m (A ⊞ B) = m A ⊞ m B := s.app t h.trans A B
    rw [p, ha, hb, s.ob, Arr.id_plus_id]
  refine g.of_arr fun f => ?_
  have k := h.nat f
  rw [e,e, Arr.id_comp (by simp), Arr.comp_id (by simp [obj])] at k
  exact k.symm

end Generated

namespace Fun

lemma box_add {f g a b : C.Arr} (p : f.Par g) (q : a.Par b) :
    (f + g) ⊞ (a + b) = (f ⊞ a) + (g ⊞ b) := by
  refine Arr.ext (by simp) (by simp) fun z => ?_
  rw [Arr.add_apply (by simp [p.src,p.tgt,q.src,q.tgt])]
  simp only [Arr.plus_apply, Arr.add_apply p, Arr.add_apply q,
    Arr.src_add, Arr.tgt_add, p.src, p.tgt, q.src, q.tgt, Ob.zip_add]

variable (F G : Fun C D)

@[instance_reducible] def sumMap : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := F.ob X ⊞ G.ob X
  arr f := F.arr f ⊞ G.arr f
  src_arr _ := by simp
  tgt_arr _ := by simp
  arr_id' _ _ := by rw [F.arr_idT, G.arr_idT, Arr.id_plus_id]
  arr_add' _ _ p _ _ := by
    rw [F.arr_addT p, G.arr_addT p, box_add (F.arr_par p) (G.arr_par p)]
  arr_comp' _ _ e _ _ _ := by
    rw [F.arr_compT e, G.arr_compT e, Arr.plus_comp_plus] <;> simp [e]

def sumData : (sumMap F G).PPData where
  cut A U := (F.ob A).box (G.ob A) (F.cut U) (G.cut U)
  bot _ := by simp
  full _ := by rw [F.cut_fullT,G.cut_fullT,Ob.box_full_full]; rfl
  sup _ _ _ := by rw [F.cut_sup,G.cut_sup,Ob.box_sup]
  inf _ hu hv := by rw [F.cut_infT hu hv,G.cut_infT hu hv,Ob.box_inf]
  map {f U} _ _ hu := by
    rw [F.cut_mapT hu,G.cut_mapT hu]
    exact ((F.arr_on f.on_self).map_plus_box (G.arr_on f.on_self) ..).symm
  comap {f U} _ _ hu := by
    rw [F.cut_comapT hu,G.cut_comapT hu]
    exact ((F.arr_on f.on_self).comap_plus_box (G.arr_on f.on_self) ..).symm

@[instance_reducible] def sum : Fun C D where
  toMap := sumMap F G
  total := ⟨fun _ => trivial⟩
  pp := (sumData F G).pp

end Fun

/-- PP in each variable. -/
structure Bi (C D E : Sheet) where
  L : C.Ob → Fun D E
  R : D.Ob → Fun C E
  ob (X Y) : (R Y).ob X = (L X).ob Y
  square (f g) :
    (L f.tgt).arr g ⊚ (R g.src).arr f =
      (R g.tgt).arr f ⊚ (L f.src).arr g

namespace Bi

variable (b : Bi C D E)

lemma sq {X X' Y Y'} {f g} (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    (b.L X').arr g ⊚ (b.R Y).arr f = (b.R Y').arr f ⊚ (b.L X).arr g := by
  rw [← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt, b.square]

lemma natR {X X'} {f} (hf : f :ₒ X ⟶ X') :
    Natural (b.L X) (b.L X') (fun Y => (b.R Y).arr f) where
  on Y := by rw [← b.ob, ← b.ob]; exact (b.R Y).arr_on hf
  nat g := b.sq hf g.on_self

@[instance_reducible] def flip : Bi D C E :=
  ⟨b.R, b.L, fun _ _ => (b.ob ..).symm, fun _ _ => (b.square ..).symm⟩

lemma natL {Y Y'} {g} (hg : g :ₒ Y ⟶ Y') :
    Natural (b.R Y) (b.R Y') (fun X => (b.L X).arr g) :=
  b.flip.natR hg

variable {W : Sheet}

@[instance_reducible] def pre (F : Fun W C) : Bi W D E where
  L X := b.L (F.ob X)
  R Y := (b.R Y).comp F
  ob _ _ := b.ob _ _
  square f g := b.sq (F.arr_on f.on_self) g.on_self

@[instance_reducible] def post (F : Fun E W) : Bi C D W where
  L X := F.comp (b.L X)
  R Y := F.comp (b.R Y)
  ob _ _ := congrArg F.ob (b.ob ..)
  square f g := by
    simp only [Fun.comp_arr]
    rw [← F.arr_compT, ← F.arr_compT, b.square] <;> simp [b.ob]

structure Nat (b b' : Bi C D E) (m : C.Ob → D.Ob → E.Arr) : Prop where
  left (Y) : Natural (b.R Y) (b'.R Y) (m · Y)
  right (X) : Natural (b.L X) (b'.L X) (m X)

variable {b} {b' b'' : Bi C D E} {m n : C.Ob → D.Ob → E.Arr}

lemma refl (b : Bi C D E) : b.Nat b (fun X Y => ((b.L X).ob Y).id) where
  left Y := by
    simp only [← b.ob]
    exact .refl _
  right X := .refl _

lemma Nat.comp (h : b'.Nat b'' m) (i : b.Nat b' n) :
    b.Nat b'' (fun X Y => m X Y ⊚ n X Y) :=
  ⟨fun Y => (h.left Y).comp (i.left Y), fun X => (h.right X).comp (i.right X)⟩

lemma Nat.flip (h : b.Nat b' m) : b.flip.Nat b'.flip (fun Y X => m X Y) :=
  ⟨h.right,h.left⟩

variable {c : Rep Q C} (hc : Generated c) {d : Rep Q D} (hd : Generated d)
include hc hd

lemma unique (h : b.Nat b' m) (i : b.Nat b' n)
    (eq : ∀ x y, m (c.ob x) (d.ob y) = n (c.ob x) (d.ob y)) (X Y) :
    m X Y = n X Y :=
  hc.ext (h.left Y) (i.left Y)
    (fun x => hd.ext (h.right _) (i.right _) (eq x) Y) X

lemma extend (a : Q.Lane → Q.Lane → E.Arr)
    (on : ∀ x y, a x y :ₒ (b.L (c.ob x)).ob (d.ob y) ⟶ (b'.L (c.ob x)).ob (d.ob y))
    (hl : ∀ {x x'} (p : Q.Edge x x') y, (b'.R (d.ob y)).arr (c.arr p) ⊚ a x y =
      a x' y ⊚ (b.R (d.ob y)).arr (c.arr p))
    (hr : ∀ x {y y'} (p : Q.Edge y y'), (b'.L (c.ob x)).arr (d.arr p) ⊚ a x y =
      a x y' ⊚ (b.L (c.ob x)).arr (d.arr p)) :
    ∃ m, b.Nat b' m ∧ ∀ x y, m (c.ob x) (d.ob y) = a x y := by
  choose n hn en using fun x => hd.natural (on x) (@hr x)
  have nat (Y) {x x'} (p : Q.Edge x x') :
      (b'.R Y).arr (c.arr p) ⊚ n x Y = n x' Y ⊚ (b.R Y).arr (c.arr p) :=
    hd.ext ((b'.natR (hc.valid p)).comp (hn x)) ((hn x').comp (b.natR (hc.valid p)))
      (by simp [en, hl]) Y
  choose m hm em using fun Y =>
    hc.natural (fun x => by rw [b.ob, b'.ob]; exact (hn x).on Y) (@nat Y)
  refine ⟨fun X Y => m Y X, ⟨hm, ?_⟩, fun x y => (em ..).trans (en ..)⟩
  intro X
  refine ⟨fun Y => ?_, fun g => ?_⟩
  · rw [← b.ob, ← b'.ob]
    exact (hm Y).on X
  · exact hc.ext ((b'.natL g.on_self).comp (hm g.src)) ((hm g.tgt).comp (b.natL g.on_self))
      (fun x => by rw [em, em]; exact (hn x).nat g) X

end Bi

end OAI.NumberTheory.BSD.RADCOM.C06.PP
