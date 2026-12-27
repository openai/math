module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Divide
open SharedCat QSlot

/-! ## Abstracting the passage through quotient slots
We work with the same shapes of quotient diagrams even after
exact base changes. The Deck structure saves an iso layer, allowing
us to refer directly to a slot, its projections, and Sat restriction
independently of the chosen presentation as a quotient.
-/

open P2

section
variable {T C D : Type*} [AddCommGroup T] [Preorder T]
variable {ps qs rs : List (Cut T)} {p q : Cut T}

def Press (ps qs : List (Cut T)) : Prop :=
  ∀ p ∈ ps, ∃ q ∈ qs, q ≤ p

namespace Press

lemma of_sub (h : ps ⊆ qs) : Press ps qs :=
  fun p hp => ⟨p,h hp,le_rfl⟩

@[refl] lemma refl : Press ps ps := .of_sub (by exact fun _ h => h)

lemma nil : Press [] ps := .of_sub (List.nil_subset _)

lemma more : Press ps (p::ps) := .of_sub (List.subset_cons_of_subset _ (fun _ h => h))

lemma trans (h : Press ps qs) (k : Press qs rs) : Press ps rs := by
  intro p hp
  obtain ⟨q,hq,le⟩ := h _ hp
  obtain ⟨r,hr,l⟩ := k _ hq
  exact ⟨_,hr,l.trans le⟩

lemma single (h : q ≤ p) : Press [p] [q] := by simpa [Press]

lemma of_mem (h : p ∈ ps) : Press [p] ps := .of_sub (by simpa)

lemma head : Press [p] (p::ps) := of_mem (List.mem_cons_self ..)

end Press

variable [IsOrderedAddMonoid T] [Category* C] [Abelian C] [Category* D] [Abelian D]

open scoped Cut
lemma Press.left : Press [p+q] [p] := .single (self_le_add_right ..)
lemma Press.right : Press [p+q] [q] := .single le_add_self

lemma Press.restrict (h : Press ps qs) (X : T ⥤ C) : Restr X ps qs := by
  intro p hp
  obtain ⟨q,hq,l⟩ := h p hp
  exact (killed X hq).mono l

variable (T C) in
structure Deck where
  slot : List (Cut T) → T ⥤ C
  drop {ps qs : _} : Press ps qs → (slot ps ⟶ slot qs)
  chain {ps qs rs : _} (e : Press ps qs) (l : Press qs rs) :
    drop e ≫ drop l = drop (e.trans l)
  quot {ps qs : _} (e : Press ps qs) : IsQuotient (slot ps) qs (drop e)

namespace Deck

variable (X : Deck T C)

lemma killed (h : p ∈ ps) : Killed (X.slot ps) p :=
  (X.quot Press.nil).killed h

instance epi_drop_app (e : Press ps qs) (x) : Epi ((X.drop e).app x) :=
  (X.quot e x).epi

instance epi_drop (e : Press ps qs) : Epi (X.drop e) :=
  (X.quot e).epi

@[reassoc]
lemma chain_app (e : Press ps qs) (l : Press qs rs) (x) :
    (X.drop e).app x ≫ (X.drop l).app x = (X.drop (e.trans l)).app x :=
  NatTrans.congr_app (X.chain _ _) _

@[simp] lemma refl : X.drop (Press.refl (ps:=ps)) = 𝟙 _ := by
  rw [← cancel_epi (X.drop .refl),chain,Category.comp_id]

def Joins (p q : Cut T) : Prop :=
  IsPullback (X.drop (Press.left (p:=p) (q:=q))) (X.drop .right)
    (X.drop .more (qs:=[q,p])) (X.drop .head)

/-- Standard deck. -/
abbrev plain (F : T ⥤ C) : Deck T C where
  slot := QSlot F
  drop e := res F _ _ (e.restrict F)
  chain _ _ := res_comp ..
  quot _ := res_isQuotient _

lemma plain_joins (F : T ⥤ C) (h : Reg (QSlot F [p]) q) :
    (plain F).Joins p q :=
  isPullback_shrink F h

lemma plain_nil (F : T ⥤ C) (ps) :
    (plain F).drop (Press.nil (ps:=ps)) = π F ps := by
  rw [← cancel_epi (π F [])]
  exact (π_res F [] ps (Press.nil.restrict F)).trans (Category.id_comp _).symm

end Deck

variable {X Y Z : Deck T C} {a b : T}

/-- Restrict an operation to smaller support (more or smaller cuts). -/
def dip (e : Press ps qs) (f : Sat (X.slot ps) (Y.slot ps) a) :
    Sat (X.slot qs) (Y.slot qs) a :=
  (X.quot e).descSat (f.append (Y.drop e)) fun _ _ _ _ hp =>
    (Y.killed hp).comp_zero _ _ _ _

variable (f g : Sat (X.slot ps) (Y.slot ps) a)

@[reassoc]
lemma dip_app (e : Press ps qs) (x y : T) (h) :
    (X.drop e).app x ≫ (dip e f).app x y h = f.app x y h ≫ (Y.drop e).app y :=
  (X.quot e).fac_descSat (f.append _) _ _ _ _

lemma dip_eq (e : Press ps qs) (k : Sat (X.slot qs) (Y.slot qs) a) :
    dip e f = k ↔ ∀ x y h, (X.drop e).app x ≫ k.app x y h =
      f.app x y h ≫ (Y.drop e).app y := by
  refine ⟨by rintro rfl; exact dip_app f e,fun v => Sat.ext ?_⟩
  intro x y h
  rw [← cancel_epi ((X.drop e).app x),dip_app,v]

lemma dip_eq_of (e : Press ps qs) (k : Sat (X.slot qs) (Y.slot qs) a)
    (h : f.append (Y.drop e) = k.prepend (X.drop e)) : dip e f = k :=
  (dip_eq ..).mpr fun x y l => congrArg (fun f => f.app x y l) h.symm

lemma dip_append (e : Press ps qs) :
    f.append (Y.drop e) = (dip e f).prepend (X.drop e) :=
  Sat.ext (fun _ _ _ => (dip_app ..).symm)

lemma dip_refl : dip .refl f = f := by
  simp [dip_eq]

lemma dip_dip (e : Press ps qs) (l : Press qs rs) :
    dip l (dip e f) = dip (e.trans l) f := by
  refine ((dip_eq ..).mpr ?_).symm
  intro x y h
  rw [← Deck.chain_app X e l,Category.assoc,dip_app,dip_app_assoc,Deck.chain_app]

lemma dip_relax (e : Press ps qs) (h : a ≤ b) :
    dip e (f.relax h) = (dip e f).relax h :=
  (dip_eq ..).mpr fun _ _ _ => dip_app ..

lemma dip_comp (e : Press ps qs) (k : Sat (Y.slot ps) (Z.slot ps) b) :
    dip e (f.comp k) = (dip e f).comp (dip e k) := by
  rw [dip_eq]
  intro x y h
  rw [Sat.comp_app',Sat.comp_app',dip_app_assoc,dip_app,Category.assoc]

lemma dip_id (e : Press ps qs) : dip e (Sat.id (X.slot ps)) = Sat.id _ :=
  (dip_eq ..).mpr fun _ _ _ => ((X.drop e).naturality _).symm

lemma dip_zero (e : Press ps qs) :
    dip e (0 : Sat (X.slot ps) (Y.slot ps) a) = 0 := by
  simp [dip_eq]

lemma dip_inverted (e : Press ps qs)
    {f : Sat (X.slot ps) (Y.slot ps) a} {k : Sat (Y.slot ps) (X.slot ps) b}
    (h : f.InvertedBy k) :
    (dip e f).InvertedBy (dip e k) :=
  ⟨h.nonneg, by rw [← dip_comp,h.left,dip_relax,dip_id],
    by rw [← dip_comp,h.right,dip_relax,dip_id]⟩

lemma dip_iso (e : Press ps qs)
    {f : Sat (X.slot ps) (Y.slot ps) a}
    (h : f.IsInvertible) : (dip e f).IsInvertible :=
  (dip_inverted _ h.invertedBy).isInvertible

lemma dip_plain {F G : T ⥤ C} (g : Sat (QSlot F ps) (QSlot G ps) a)
    (e : Press ps qs) :
    dip (X := .plain F) (Y := .plain G) e g =
      g.descend (e.restrict _) (e.restrict _) := rfl

private lemma dip_lift {l : Press ps qs} (s : Sat.translateBack a ⋙ X.slot ps ⟶ Y.slot ps)
    (k : Sat (X.slot qs) (Y.slot qs) a)
    (e : s ≫ Y.drop l = (k.prepend (X.drop l)).asNat') :
    dip l (Sat.ofAsNat' s) = k := by
  apply dip_eq_of
  have : ((Sat.ofAsNat' s).append (Y.drop l)).asNat' =
      (k.prepend (X.drop l)).asNat' := by
    rw [← e]
    simpa only [Sat.asNat'_ofAsNat'] using
      (show ((Sat.ofAsNat' s).append (Y.drop l)).asNat' =
      (Sat.ofAsNat' s).asNat' ≫ Y.drop l from rfl)
  simpa only [Sat.ofAsNat'_asNat'] using congrArg Sat.ofAsNat' this

lemma Deck.Joins.patch (joins : Y.Joins p q)
    (f : Sat (X.slot [p]) (Y.slot [p]) a) (k : Sat (X.slot [q]) (Y.slot [q]) a)
    (e : dip (qs:=[q,p]) .more f = dip .head k) :
    ∃ v : Sat (X.slot [p+q]) (Y.slot [p+q]) a,
      dip .left v = f ∧ dip .right v = k := by
  unfold Deck.Joins at joins
  refine ⟨Sat.ofAsNat' (joins.lift _ _ ?_),dip_lift _ _ (joins.lift_fst ..),
    dip_lift _ _ (joins.lift_snd ..)⟩
  change (Sat.asNat' ((f.prepend (X.drop .left)).append (Y.drop .more))) =
    Sat.asNat' ((k.prepend (X.drop .right)).append (Y.drop .head))
  apply congrArg
  ext x y h
  simp only [Sat.append_app,Sat.prepend_app]
  rw [Category.assoc,Category.assoc,← dip_app,← dip_app,e,
    ← Category.assoc,Deck.chain_app,← Category.assoc ((X.drop _).app _) ((X.drop _).app _),Deck.chain_app]

/-! ### Comparing paid operations -/

variable {F G H K : T ⥤ C} {c d e : T}

/-- Agree at total price c. -/
structure Trail (c : T) (f : Sat F G a) (g : Sat F G b) : Prop where
  l : a ≤ c
  r : b ≤ c
  eq : f.relax l = g.relax r

namespace Trail

omit [Abelian C] in section

variable {f : Sat F G a} {g : Sat F G b} {k : Sat F G d}

lemma self (f : Sat F G a) : Trail a f f :=
  ⟨le_rfl,le_rfl,rfl⟩

lemma symm (h : Trail c f g) : Trail c g f := ⟨h.r,h.l,h.eq.symm⟩

lemma trans (h : Trail c f g) (i : Trail c g k) : Trail c f k :=
  ⟨h.l,i.r,h.eq.trans i.eq⟩

instance : Trans (fun f : Sat F G a => fun g : Sat F G b => Trail c f g)
    (fun g : Sat F G b => fun k : Sat F G d => Trail c g k)
    (Trail c) := ⟨trans⟩

lemma mono (h : Trail c f g) (le : c ≤ d) : Trail d f g :=
  ⟨h.l.trans le,h.r.trans le, congrArg (Sat.relax · le) h.eq⟩

lemma relax (f : Sat F G a) (le : a ≤ b) : Trail b f (f.relax le) :=
  ⟨le,le_rfl,rfl⟩

lemma relax_left (h : Trail c f g) {le : a ≤ d} (l : d ≤ c) : Trail c (f.relax le) g :=
  ⟨l,h.r,h.eq⟩

lemma comp {f' : Sat G H d} {g' : Sat G H e} {c'}
    (h : Trail c f g) (i : Trail c' f' g') :
    Trail (c+c') (f.comp f') (g.comp g') := by
  refine ⟨add_le_add h.l i.l,add_le_add h.r i.r,?_⟩
  rw [← Sat.relax_comp _ _ h.l i.l,h.eq,i.eq,Sat.relax_comp]

lemma pre (h : Trail c f g) (k : Sat H F d) : Trail (d+c) (k.comp f) (k.comp g) :=
  (self _).comp h

lemma post (h : Trail c f g) (k : Sat G H d) : Trail (c+d) (f.comp k) (g.comp k) :=
  h.comp (self _)

lemma id_comp (f : Sat F G a) : Trail a ((Sat.id F).comp f) f := by
  rw [Sat.id_comp]
  exact (self f).relax_left (zero_add _).le

lemma comp_id (f : Sat F G a) : Trail a (f.comp (Sat.id G)) f := by
  rw [Sat.comp_id]
  exact (self f).relax_left (add_zero _).le

lemma assoc (f : Sat F G a) (g : Sat G H b) (k : Sat H K d) :
    Trail (a+b+d) ((f.comp g).comp k) (f.comp (g.comp k)) :=
  ⟨le_rfl,(add_assoc ..).ge,Sat.assoc ..⟩

lemma left {k : Sat G F b} (h : f.InvertedBy k) :
    Trail (a+b) (f.comp k) (Sat.id F) :=
  ⟨le_rfl,h.nonneg,h.left⟩

lemma app (h : Trail c f g) {x y} (le : x+c ≤ y) :
    f.app x y ((add_le_add_right h.l _).trans le) =
      g.app x y ((add_le_add_right h.r _).trans le) :=
  congrArg (fun f => f.app x y le) h.eq

omit [Abelian D] in
lemma map (h : Trail c f g) (U : C ⥤ D) :
    Trail c (f.map U) (g.map U) :=
  ⟨h.l,h.r,congrArg (Sat.map · U) h.eq⟩

lemma append (h : Trail c f g) (l : G ⟶ H) : Trail c (f.append l) (g.append l) :=
  ⟨h.l,h.r,congrArg (Sat.append · l) h.eq⟩

lemma prepend (h : Trail c f g) (l : H ⟶ F) : Trail c (f.prepend l) (g.prepend l) :=
  ⟨h.l,h.r,congrArg (Sat.prepend · l) h.eq⟩

lemma rebate {p : Cut T} (h : Trail c f g)
    (l : a ≤ d) (r : b ≤ d) (le : c ≤ d+p) (reg : Reg G p) :
    Trail d f g := by
  refine ⟨l,r,Sat.ext fun x y m => ?_⟩
  let i : y ⟶ y+p := homOfLE (le_add_of_nonneg_right p.property)
  have := reg.mono_map i le_rfl
  rw [Sat.relax_app,Sat.relax_app, ← cancel_mono (G.map i),f.post,g.post]
  exact h.app ((add_le_add_right le x).trans (by rw [← add_assoc]; gcongr))

end

lemma on {f : Sat (X.slot ps) (Y.slot ps) a} {g : Sat (X.slot ps) (Y.slot ps) b}
    (h : Trail c f g) (l : Press ps qs) :
    Trail c (dip l f) (dip l g) := by
  refine ⟨h.l,h.r,?_⟩
  rw [← dip_relax,← dip_relax,h.eq]

end Trail

end

/-! ### Deck of precision slots -/

section

variable {I T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D]

variable (F : C ⥤ D) [PreservesFiniteColimits F]

abbrev Deck.push (X : Deck T (Chart I ⥤ C)) : Deck T (Chart I ⥤ D) where
  slot ps := (Sh.push F).obj (X.slot ps)
  drop e := (Sh.push F).map (X.drop e)
  chain e l := by rw [← Functor.map_comp,X.chain]
  quot e := (X.quot e).push F

variable {X Y : Deck T (Chart I ⥤ C)} {ps qs : List (Cut T)} {p q : Cut T}

lemma Deck.Joins.push [PreservesFiniteLimits F] (h : X.Joins p q) :
    (X.push F).Joins p q := by
  unfold Deck.Joins at h
  have : PreservesFiniteLimits (Sh.push (I:=I) (T:=T) F) := by infer_instance
  exact h.map (Sh.push F)

lemma dip_push {a} (g : Sat (X.slot ps) (Y.slot ps) a) (e : Press ps qs) :
    dip (X:=X.push F) (Y:=Y.push F) e (g.push F) = (dip e g).push F := by
  refine (dip_eq ..).mpr fun x y h => ?_
  let G := (Functor.whiskeringRight (Chart I) C D).obj F
  exact (G.map_comp _ _).symm.trans
    ((congrArg G.map (dip_app ..)).trans (G.map_comp ..))

end

variable {C : Context} (W : WX C)

abbrev earth (w : W.α → Wrd W.I) := Deck.plain (W.XQ w)
abbrev sky (w : W.α → Wrd W.I) := (earth W w).push W.changeArch
abbrev sea (N : W.α → ℝ) (w : W.α → Wrd W.I) := (sky W w).push (W.changeMist N)

variable {W} {w v : W.α → Wrd W.I} {ps qs : List (Cut W.T)} {a : W.T}

/-- Precision Sat operation. -/
abbrev Oar (N : W.α → ℝ) (w v : W.α → Wrd W.I) (ps : List (Cut W.T)) (a : W.T) :=
  Sat ((sea W N w).slot ps) ((sea W N v).slot ps) a

/-- From exact Sat. -/
abbrev fog (N : W.α → ℝ) (g : Sat ((sky W w).slot ps) ((sky W v).slot ps) a) :
    Oar N w v ps a :=
  g.push (W.changeMist N)

/-- From rat Sat. -/
abbrev sail (N : W.α → ℝ) (g : Sat (QSlot (W.XQ w) ps) (QSlot (W.XQ v) ps) a) :
    Oar N w v ps a :=
  WX.paidSat N g

variable (N : W.α → ℝ)

lemma dip_fog (g : Sat ((sky W w).slot ps) ((sky W v).slot ps) a) (e : Press ps qs) :
    dip e (fog N g) = fog N (dip e g) :=
  dip_push _ g e

variable (g : Sat (QSlot (W.XQ w) ps) (QSlot (W.XQ v) ps) a)

lemma dip_sail (e : Press ps qs) :
    dip e (sail N g) = sail N (g.descend (e.restrict _) (e.restrict _)) :=
  (dip_push _ (X:=sky W w) (Y:=sky W v) (g.push W.changeArch) e).trans
    (congrArg (Sat.push · _) (dip_push (X:=earth W w) (Y:=earth W v) _ g e))

lemma sea_joins {p q} (h : Reg (QSlot (W.XQ w) [p]) q) :
    (sea W N w).Joins p q :=
  ((Deck.plain_joins _ h).push _).push _

lemma reg_sea {p} (h : Reg (QSlot (W.XQ w) ps) p) :
    Reg ((sea W N w).slot ps) p :=
  WX.reg_prec N h

lemma sail_relax {b} (h : a ≤ b) :
    sail N (g.relax h) = (sail N g).relax h := rfl

private abbrev pour :=
  ((Functor.whiskeringRight (Chart W.I) _ _).obj W.changeArch) ⋙
    ((Functor.whiskeringRight _ _ _).obj (W.changeMist N))
lemma sail_comp {b u} (k : Sat (QSlot (W.XQ v) ps) (QSlot (W.XQ u) ps) b) :
    sail N (g.comp k) = (sail N g).comp (sail N k) := by
  ext1
  exact (pour N).map_comp ..

lemma sail_id :
    sail N (Sat.id (QSlot (W.XQ w) ps)) = Sat.id _ := rfl

lemma sail_zero :
    sail N (0 : Sat (QSlot (W.XQ w) ps) (QSlot (W.XQ v) ps) a) = 0 := by
  ext1
  exact (pour N).map_zero ..

lemma Trail.sail {b c} {g : Sat (QSlot (W.XQ w) ps) (QSlot (W.XQ v) ps) a}
    {k : Sat (QSlot (W.XQ w) ps) (QSlot (W.XQ v) ps) b}
    (h : Trail c g k) : Trail c (sail N g) (sail N k) :=
  (h.map _).map _

variable {b d : W.T} {w' : W.α → Wrd W.I}

lemma Trail.ofNat {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] {F G H : T ⥤ D} {d}
    (f : Sat F G d) (g : G ⟶ H) :
    Trail d (f.append g) (f.comp (Sat.ofNat g)) := by
  refine ⟨le_rfl,(add_zero _).le,Sat.ext fun x y h => ?_⟩
  rw [Sat.relax_app,Sat.relax_app,Sat.comp_app _ _ h (add_zero _).le]
  simp

lemma fog_comp {u} (k : Sat ((sky W w).slot ps) ((sky W w').slot ps) a)
    (j : Sat ((sky W w').slot ps) ((sky W u).slot ps) b) :
    fog N (k.comp j) = (fog N k).comp (fog N j) := by
  ext1
  exact ((Functor.whiskeringRight _ _ _).obj (W.changeMist N)).map_comp ..

lemma Trail.fog {k : Sat ((sky W w).slot ps) ((sky W w').slot ps) a}
    {j : Sat ((sky W w).slot ps) ((sky W w').slot ps) b}
    (h : Trail d k j) :
    Trail d (fog N k) (fog N j) :=
  h.map _

lemma fog_ofNat {ps} (N : W.α → ℝ)
    (f : (sky W w).slot ps ⟶ (sky W w').slot ps) :
    fog N (Sat.ofNat f) = Sat.ofNat ((W.shMist N).map f) := by
  ext1
  exact ((Functor.whiskeringRight _ _ _).obj (W.changeMist N)).map_comp ..

lemma dip_ofNat {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {X Y : Deck T D}
    {ps qs} (e : Press ps qs) (f : X.slot ps ⟶ Y.slot ps) (g : X.slot qs ⟶ Y.slot qs)
    (h : f ≫ Y.drop e = X.drop e ≫ g) :
    dip e (Sat.ofNat f) = Sat.ofNat g := by
  rw [dip_eq]
  intro x y l
  rw [Sat.ofNat_app,Sat.ofNat_app,← Category.assoc,
    ← NatTrans.comp_app,← h,NatTrans.comp_app,Category.assoc,
    ← NatTrans.naturality,← Category.assoc]

end BSD.P4.Divide

end OAI.NumberTheory.BirchSwinnertonDyer
