import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps

/-!
An external tensor factor allows a derived coend to be computed in two steps while tracking
specified cohomology classes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing
open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule

structure MarkedComplex (S : Type*) where
  base : Cochain
  mark : S → GrassmannH base

variable {S : Type*}
section
variable {L M N : MarkedComplex S}

def MarkedEquiv (L M : MarkedComplex S) : Prop :=
  ∃ f : Morita.CohomologyMap L.base M.base, Function.Bijective f ∧ ∀ s,
    GrassmannH.map f (L.mark s) = M.mark s

namespace MarkedEquiv

theorem trans : MarkedEquiv L M → MarkedEquiv M N → MarkedEquiv L N := by
  rintro ⟨f, b, h⟩ ⟨g, c, i⟩
  exact ⟨g.comp f, c.comp b, by intro s; rw [GrassmannH.map_comp, h, i]⟩

theorem symm (h : MarkedEquiv L M) : MarkedEquiv M L := by
  obtain ⟨f, b, h⟩ := h
  refine ⟨f.inv b, ⟨?_, fun x => ⟨_, f.inv_apply b x⟩⟩, ?_⟩
  · intro y z
    obtain ⟨y, rfl⟩ := b.2 y
    obtain ⟨z, rfl⟩ := b.2 z
    rw [f.inv_apply, f.inv_apply]
    exact congrArg _
  · intro s
    rw [← h s]
    exact Grassmann.ext fun _ => f.inv_apply b _

theorem arrow (f : L.base ⟶ M.base) (w : WeakEq f)
    (h : ∀ s, GrassmannH.arrow f (L.mark s) = M.mark s) : MarkedEquiv L M :=
  ⟨Morita.CohomologyMap.ofMap f, (quasi_iff_total f).mp w, h⟩

end MarkedEquiv
end

open GrassmannH

variable {A B : DG.DGCat}

/-- Module action. -/
def actH {a b : A.Obj} (N : DGModule A)
    (x : GrassmannHomH A a b) (n : GrassmannH (N.C a)) : GrassmannH (N.C b) :=
  post (N.act a b) x n

lemma actH_class {N : DGModule A} {a b : A.Obj} {x y n m}
    (h : Represents x y) (h' : Represents n m) :
    Represents (Grassmann.act N (a := a) (b := b) x n) (actH N y m) :=
  h.bi h' _

def mapH {M N : DGModule A} (f : M ⟶ N) (a) : GrassmannH (M.C a) → GrassmannH (N.C a) :=
  GrassmannH.arrow (f.app a)

section
variable {M N P : DGModule A} {a b : A.Obj}

lemma mapH_class {n m} (h : Represents n m) (f : M ⟶ N) :
    Represents (Grassmann.send f a n) (BarGluing.mapH f a m) :=
  h.map _

lemma mapH_id (x : GrassmannH (M.C a)) :
    BarGluing.mapH (𝟙 M) a x = x :=
  arrow_id x

lemma mapH_comp (f : M ⟶ N) (g : N ⟶ P) (x : GrassmannH (M.C a)) :
    BarGluing.mapH (f ≫ g) a x = BarGluing.mapH g a (BarGluing.mapH f a x) :=
  arrow_comp _ _ _

lemma mapH_bij {f : M ⟶ N} (w : WeakEq f) (a) :
    Function.Bijective (BarGluing.mapH f a) :=
  (arrow_bij _).mpr (w a)

lemma mapH_actH (f : M ⟶ N) (x : GrassmannHomH A a b) (m : GrassmannH (M.C a)) :
    BarGluing.mapH f b (actH M x m) = actH N x (BarGluing.mapH f a m) := by
  apply (mapH_class (actH_class (N := M) (represents_rep x) (represents_rep m)) f).unique
  rw [Grassmann.send_act]
  exact actH_class (represents_rep x) (mapH_class (represents_rep m) f)

abbrev resolveRight (N : DGModule A) := (cofibrantReplacement _).obj N

def liftMark (N : DGModule A) (a) (n : GrassmannH (N.C a)) : GrassmannH ((resolveRight N).C a) :=
  (mapH_bij (weakEq_augment N) a).2 n |>.choose

lemma mapH_liftMark (N : DGModule A) (a) (n : GrassmannH (N.C a)) :
    BarGluing.mapH (augment.app N) a (liftMark N a n) = n :=
  (mapH_bij (weakEq_augment N) a).2 n |>.choose_spec

lemma liftMark_actH (N : DGModule A) (x : GrassmannHomH A a b) (n : GrassmannH (N.C a)) :
    liftMark N b (actH N x n) = actH (resolveRight N) x (liftMark N a n) := by
  apply (mapH_bij (weakEq_augment N) b).1
  rw [mapH_liftMark, mapH_actH, mapH_liftMark]
  rfl

end

structure CoendTerm (M : DGModule (opp.obj A)) (N : DGModule A) where
  center : A.Obj
  rightClass : GrassmannH (M.C center)
  leftClass : GrassmannH (N.C center)

variable {M : DGModule (opp.obj A)} {N : DGModule A}
  {P : DGModule (opp.obj B)} {Q : DGModule B}

def coendClass (M : DGModule (opp.obj A)) (N : DGModule A) (a : A.Obj)
    (m : GrassmannH (M.C a)) (n : GrassmannH (N.C a)) : GrassmannH (balancedTensor M N) :=
  GrassmannH.arrow (coend.leg (N.externalTensor M) a) (pair n m)

lemma coendClass_class {a : A.Obj} {m m' n n'} (h : Represents m m') (k : Represents n n') :
    Represents (Grassmann.balancedPair M N a m n) (coendClass M N a m' n') :=
  (k.pair h).map _

lemma coendClass_balance {a b : A.Obj} (x : GrassmannHomH A a b)
    (m : GrassmannH (M.C b)) (n : GrassmannH (N.C a)) :
    coendClass M N a (actH (A := opp.obj A) M (a := b) (b := a) x m) n =
    coendClass M N b m (actH N x n) := by
  have xo : Represents (Grassmann.op (rep x)) (X := (opp.obj A).homComplex b a) x :=
    represents_rep x
  apply (coendClass_class (M := M) (N := N) (a := a)
    (actH_class (N := M) (a := b) (b := a) xo (represents_rep m)) (represents_rep n)).unique
  rw [Grassmann.balancedPair_balance]
  exact coendClass_class (represents_rep m) (actH_class (represents_rep x) (represents_rep n))

lemma coendClass_over {F : A ⟶ B} (f : M ⟶ restrict (opp.map F) P)
    (g : N ⟶ restrict F Q) (a : A.Obj) (m : GrassmannH (M.C a)) (n : GrassmannH (N.C a)) :
    GrassmannH.arrow (balancedTensor.over f g) (coendClass M N a m n) =
      coendClass P Q (F.obj a) (BarGluing.mapH f a m) (BarGluing.mapH g a n) := by
  apply ((coendClass_class (M := M) (N := N) (a := a) (represents_rep m) (represents_rep n)).map
      (balancedTensor.over f g)).unique
  rw [balancedTensor.over_balancedPair]
  exact coendClass_class (mapH_class (represents_rep m) f) (mapH_class (represents_rep n) g)

lemma coendClass_map {P : DGModule (opp.obj A)} {Q : DGModule A} (f : M ⟶ P) (g : N ⟶ Q)
    (a : A.Obj) (m : GrassmannH (M.C a)) (n : GrassmannH (N.C a)) :
    GrassmannH.arrow (balancedTensor.map f g) (coendClass M N a m n) =
      coendClass P Q a (BarGluing.mapH f a m) (BarGluing.mapH g a n) := by
  apply ((coendClass_class (M := M) (N := N) (a := a) (represents_rep m) (represents_rep n)).map
      (balancedTensor.map f g)).unique
  rw [balancedTensor.map_balancedPair]
  exact coendClass_class (mapH_class (represents_rep m) f) (mapH_class (represents_rep n) g)

def CoendTerm.over (p : CoendTerm M N) {F : A ⟶ B} (f : M ⟶ restrict (opp.map F) P)
    (g : N ⟶ restrict F Q) : CoendTerm P Q :=
  ⟨F.obj p.center, BarGluing.mapH f _ p.rightClass, BarGluing.mapH g _ p.leftClass⟩

def CoendTerm.map (p : CoendTerm M N) {P : DGModule (opp.obj A)} {Q : DGModule A}
    (f : M ⟶ P) (g : N ⟶ Q) : CoendTerm P Q :=
  ⟨p.center, BarGluing.mapH f _ p.rightClass, BarGluing.mapH g _ p.leftClass⟩

def markedCoend (u : S → CoendTerm M N) : MarkedComplex S :=
  ⟨balancedTensor M N, fun s => coendClass M N (u s).center (u s).rightClass (u s).leftClass⟩

def derivedCoend (u : S → CoendTerm M N) : MarkedComplex S :=
  markedCoend (N := resolveRight N) fun s =>
    ⟨(u s).center, (u s).rightClass, liftMark N _ (u s).leftClass⟩

namespace derivedCoend
variable (u : S → CoendTerm M N)

lemma sound (R : MarkedComplex S) (f : balancedTensor M N ⟶ R.base)
    (w : balancedTensor.IsDerivedTensor f)
    (h : ∀ s, GrassmannH.arrow f ((markedCoend u).mark s) = R.mark s) :
      MarkedEquiv (derivedCoend u) R := by
  refine MarkedEquiv.arrow (balancedTensor.map (𝟙 M) (augment.app N) ≫ f) w ?_
  intro s
  dsimp only [derivedCoend, markedCoend]
  erw [arrow_comp]
  refine Eq.trans (congrArg (GrassmannH.arrow f) ?_) (h s)
  erw [coendClass_map]
  exact congr (congrArg (coendClass M N _) (BarGluing.mapH_id _)) (mapH_liftMark N _ _)

lemma equiv_of_hp (ok : ProjectivelyCofibrant M ∨ ProjectivelyCofibrant N) :
    MarkedEquiv (derivedCoend u) (markedCoend u) :=
  sound _ _ (𝟙 (balancedTensor M N)) ((balancedTensor.isDerivedTensor_iff_weakEq _ ok).mpr
      (WeakEq.id _))
    fun _ => arrow_id _

lemma balance (v : S → CoendTerm M N)
    (h : ∀ s, ∃ (a b : A.Obj) (x : GrassmannHomH A a b) (m : GrassmannH (M.C b))
        (n : GrassmannH (N.C a)),
      u s = ⟨a, actH (A := opp.obj A) M (a := b) (b := a) x m, n⟩ ∧
      v s = ⟨b, m, actH N x n⟩) : MarkedEquiv (derivedCoend u) (derivedCoend v) := by
  refine MarkedEquiv.arrow (𝟙 (balancedTensor M (resolveRight N))) (WeakEq.id _) ?_
  intro s
  obtain ⟨a, b, x, m, n, e, k⟩ := h s
  erw [arrow_id]
  dsimp only [derivedCoend, markedCoend]
  rw [e, k]; dsimp only
  rw [liftMark_actH]
  exact coendClass_balance x m _

lemma negative {F : A ⟶ B} (f : M ⟶ restrict (opp.map F) P)
    (g : N ⟶ restrict F Q)
    (wf : UniversalArrow (derivedRestrict (opp.map F)) (ho f)) (wg : WeakEq g)
    (v : S → CoendTerm P Q) (h : ∀ s, (u s).over f g = v s) :
    MarkedEquiv (derivedCoend u) (derivedCoend v) := by
  let k := (pull F).map (augment.app Q)
  have tk : TrivialFibration k := fun a => (trivialFib_iff _).mp (trivialFib_augment Q) (F.obj a)
  have wk : WeakEq k := fun a => (tk a).2
  obtain ⟨i, hi⟩ := projCof_resolve N k tk (augment.app N ≫ g)
  have wi : WeakEq i := wk.left.mp (hi.symm ▸ ((weakEq_augment N).comp wg))
  rw [← universalArrow_pre_weakEq (weakEq_augment M), ProjectivelyCofibrant.universalArrow_iff _
      (projCof_resolve M)] at wf
  refine MarkedEquiv.arrow (balancedTensor.over f i)
    (balancedTensor.over_criterion (.inr (projCof_resolve N)) (.inr (projCof_resolve Q))
      (weakEq_augment M) (projCof_resolve M) wf wi) ?_
  intro s
  dsimp only [derivedCoend, markedCoend]
  rw [← h s]
  dsimp only [CoendTerm.over]
  refine (coendClass_over f i _ _ _).trans (congrArg (coendClass P (resolveRight Q) _ _) ?_)
  apply (mapH_bij wk (u s).center).1
  refine Eq.trans ?_ (mapH_liftMark Q _ _).symm
  erw [← BarGluing.mapH_comp, hi, BarGluing.mapH_comp]
  exact congrArg (BarGluing.mapH g _) (mapH_liftMark _ _ _)

lemma transport {F : A ⟶ B} (w : MoritaEquivalence F)
    (f : M ⟶ restrict (opp.map F) P)
    (g : N ⟶ restrict F Q) (wf : WeakEq f) (wg : WeakEq g)
    (v : S → CoendTerm P Q) (h : ∀ s, (u s).over f g = v s) :
    MarkedEquiv (derivedCoend u) (derivedCoend v) := by
  have := (morita_iff (opp.map F)).mp
    ⟨fun a b => w.1 b a, (splitGenerates_opp F).mpr w.2⟩
  exact negative u f g ((universalArrow_equivalence _ _).mpr wf.isIso) wg v h

lemma weakEq_step {P : DGModule (opp.obj A)} {Q : DGModule A}
    (f : M ⟶ P) (g : N ⟶ Q) (wf : WeakEq f) (wg : WeakEq g)
    (v : S → CoendTerm P Q) (h : ∀ s, (u s).map f g = v s) :
    MarkedEquiv (derivedCoend u) (derivedCoend v) :=
  transport (P := P) (Q := Q) u (F := 𝟙 A) (WeakEq.id A) f g wf wg v h

end derivedCoend

def CoendTerm.flip (p : CoendTerm M N) : CoendTerm (balancedTensor.reflect N) M :=
  ⟨p.center, p.leftClass, p.rightClass⟩

namespace derivedCoend

lemma markedCoend_flip (u : S → CoendTerm M N) :
    MarkedEquiv (markedCoend u) (markedCoend (fun s => (u s).flip)) := by
  refine MarkedEquiv.arrow (balancedTensor.swap M N) (WeakEq.iso (balancedTensor.swapIso M N).hom)
    ?_
  intro s
  dsimp only [markedCoend, CoendTerm.flip]
  apply ((coendClass_class (M := M) (N := N) (a := (u s).center)
    (represents_rep _) (represents_rep _)).map (balancedTensor.swap M N)).unique
  rw [balancedTensor.swap_balancedPair]
  exact coendClass_class (represents_rep _) (represents_rep _)

lemma flip (u : S → CoendTerm M N) :
    MarkedEquiv (derivedCoend u) (derivedCoend (fun s => (u s).flip)) := by
  let t : S → CoendTerm (resolveRight M) N := fun s =>
    ⟨(u s).center, liftMark M _ (u s).rightClass, (u s).leftClass⟩
  refine (weakEq_step t (augment.app M) (𝟙 N) (weakEq_augment M) (WeakEq.id N) u ?_).symm.trans
    ((equiv_of_hp t (.inl (projCof_resolve M))).trans ?_)
  · intro s
    dsimp only [t, CoendTerm.map]
    exact congr (congrArg (CoendTerm.mk (M := M) (N := N) _) (mapH_liftMark _ _ _))
      (BarGluing.mapH_id _)
  exact markedCoend_flip t

/-- Move the positive input forward. -/
lemma positive (u : S → CoendTerm M N) {F : A ⟶ B} (f : M ⟶ restrict (opp.map F) P)
    (g : N ⟶ restrict F Q)
    (wf : WeakEq f) (wg : UniversalArrow (derivedRestrict F) (ho g))
    (v : S → CoendTerm P Q) (h : ∀ s, (u s).over f g = v s) :
    MarkedEquiv (derivedCoend u) (derivedCoend v) := by
  refine (flip u).trans (MarkedEquiv.trans ?_ (flip v).symm)
  let k : balancedTensor.reflect N ⟶ restrict (opp.map (opp.map F)) (balancedTensor.reflect Q) :=
    (pull (oppSquare.inv.app A)).map g
  refine negative _ k f ?_ wf _ (fun s => ?_)
  · have b : BeckChevalley (oppSquare.inv.app A) (opp.map (opp.map F)) F (oppSquare.inv.app B) :=
      BeckChevalley.iso_horiz ⟨rfl⟩
    have e := b.exact wg
    rw [square_ho] at e
    exact e
  rw [← h s]
  rfl

end derivedCoend

end BarGluing

end

end OAI.CategoryTheory.DG

/-! The positive input is a box. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.CoendFubini

open _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory DGModule Grassmann

variable {P D : DG.DGCat}
  (V : DGModule (opp.obj (P ⊗ D))) (K : DGModule P) (M : DGModule D)

def swappedModule : DGModule (opp.obj D ⊗ opp.obj P) :=
  restrict ((β_ _ _).hom ≫ LaxMonoidal.μ opp P D) V

def partialCoend : DGModule (opp.obj D) :=
  convolve (swappedModule V) K

variable {p p' : P.Obj} {d d' : D.Obj}

lemma act_swappedModule (x : GrassmannHom P p p') (y : GrassmannHom D d d')
    (v : GrassmannFiber V (p', d')) :
    act (swappedModule V) (tensorHom (op y) (op x)) v = act V (op (tensorHom x y)) v := by
  unfold swappedModule
  rw [act_restrict, via_comp, via_braiding, via_oppTensor, unop_op, unop_op]

lemma act_row_swappedModule (x : GrassmannHom P p p') (v : GrassmannFiber V (p', d)) :
    act ((swappedModule V).row d) (op x) v = act V (op (tensorHom x (ident D d))) v := by
  rw [act_row, ← op_ident]
  exact act_swappedModule ..

lemma act_column_swappedModule (y : GrassmannHom D d d') (v : GrassmannFiber V (p, d')) :
    act ((swappedModule V).column p) (op y) v = act V (op (tensorHom (ident P p) y)) v := by
  rw [act_column, ← op_ident]
  exact act_swappedModule ..

def toIterated (s : (P ⊗ D).Obj) (v : GrassmannFiber V s) :
    GrassmannFiber (K.externalTensor M) s → Grassmann (balancedTensor (partialCoend V K) M) :=
  tensorLift (fun k m => balancedPair (partialCoend V K) M s.2
      (balancedPair ((swappedModule V).row s.2) K s.1 v k) m)
    (by point_spine_rw) (by point_spine_rw)

lemma toIterated_product (v : GrassmannFiber V (p, d)) (k : GrassmannFiber K p)
    (m : GrassmannFiber M d) :
    toIterated V K M (p, d) v (externalPair K M k m) =
      balancedPair (partialCoend V K) M d (balancedPair ((swappedModule V).row d) K p v k) m := by
  unfold toIterated Grassmann.externalPair; rw [tensorLift_pair]

@[fun_prop] lemma evenLinear_toIterated_right (s) (v) :
    EvenLinear (toIterated V K M s v) := evenLinear_tensorLift ..

@[fun_prop] lemma evenLinear_toIterated_left (s) (z : GrassmannFiber (K.externalTensor M) s) :
    EvenLinear (fun v => toIterated V K M s v z) :=
  Determining.external (externalPair_determining K M) (toIterated V K M s)
    (evenLinear_toIterated_right V K M s)
    (fun _ => by rcases s with ⟨p, d⟩; simp only [toIterated_product]; point_spine_rw) z

lemma toIterated_balanced :
    balancedTensor.Balanced V (K.externalTensor M) (toIterated V K M) := by
  rintro ⟨p, d⟩ ⟨p', d'⟩ z v m
  revert z
  refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x y
  revert m
  refine externalPair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro k m
  rw [act_externalPair, toIterated_product, toIterated_product, ← act_swappedModule,
      act_tensorHom', balancedPair_balance _ K]

  symm
  rw [← balancedPair_balance]
  unfold partialCoend
  rw [act_convolve]

def toIteratedMap : balancedTensor V (K.externalTensor M) ⟶ balancedTensor (partialCoend V K) M :=
  balancedTensor.liftPairing V _ (toIterated V K M)
    (evenLinear_toIterated_left V K M) (evenLinear_toIterated_right V K M)
      (toIterated_balanced V K M)
    (by
      rintro t ⟨p, d⟩ v
      refine Determining.transform_ext (externalPair_determining (p := (p, d)) K M) t
        (evenLinear_toIterated_right ..)
        (evenLinear_toIterated_right ..) ?_
      intro a; rw [toIterated_product, transform_externalPair, toIterated_product, transform_balancedPair]
      erw [transform_balancedPair _ K]
      rfl)

lemma toIteratedMap_tensorClass (v : GrassmannFiber V (p, d)) (k : GrassmannFiber K p)
    (m : GrassmannFiber M d) :
    Grassmann.map (toIteratedMap V K M) (balancedPair V (K.externalTensor M) (p, d) v
        (externalPair K M k m)) =
      balancedPair (partialCoend V K) M d (balancedPair ((swappedModule V).row d) K p v k) m := by
  rw [toIteratedMap, balancedTensor.liftPairing_balancedPair, toIterated_product]

def ofIterated (d : D.Obj) (m : GrassmannFiber M d) :
    Grassmann (balancedTensor ((swappedModule V).row d) K) → Grassmann
      (balancedTensor V (K.externalTensor M)) :=
  balancedTensor.desc _ _ (fun p v k =>
    balancedPair V (K.externalTensor M) (p, d) v (externalPair K M k m))
    (by point_spine_rw) (by point_spine_rw)
    (by
      intro p q x v k
      dsimp only
      rw [act_row_swappedModule, balancedPair_balance, act_externalPair, act_ident])

lemma ofIterated_tensorClass (v : GrassmannFiber V (p, d)) (k : GrassmannFiber K p)
    (m : GrassmannFiber M d) :
    ofIterated V K M d m (balancedPair ((swappedModule V).row d) K p v k) =
      balancedPair V (K.externalTensor M) (p, d) v (externalPair K M k m) :=
  balancedTensor.desc_balancedPair ..

@[fun_prop] lemma evenLinear_ofIterated_right (d) (m) :
    EvenLinear (ofIterated V K M d m) := balancedTensor.evenLinear_desc ..

@[fun_prop] lemma evenLinear_ofIterated_left (d) (z) :
    EvenLinear (fun m => ofIterated V K M d m z) :=
  balancedPair_external (ofIterated V K M d) (evenLinear_ofIterated_right V K M d)
    (by intros; simp only [ofIterated_tensorClass]; point_spine_rw) z

lemma ofIterated_balanced :
    balancedTensor.Balanced (partialCoend V K) M (fun d z m => ofIterated V K M d m z) := by
  intro d d' y z m
  dsimp only
  change Grassmann (balancedTensor ((swappedModule V).row d') K) at z
  revert z
  refine balancedPair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro p v k
  unfold partialCoend
  rw [act_convolve, ofIterated_tensorClass, ofIterated_tensorClass, act_column_swappedModule,
      balancedPair_balance, act_externalPair, act_ident]

def ofIteratedMap : balancedTensor (partialCoend V K) M ⟶ balancedTensor V (K.externalTensor M) :=
  balancedTensor.liftPairing _ _ (fun d z m => ofIterated V K M d m z)
    (evenLinear_ofIterated_right V K M) (evenLinear_ofIterated_left V K M)
      (ofIterated_balanced V K M)
    (fun t d z m =>
      balancedPair_transform_ext t (evenLinear_ofIterated_right V K M d m)
        (evenLinear_ofIterated_right V K M d (transform t m))
        (by intros; rw [ofIterated_tensorClass,ofIterated_tensorClass,transform_balancedPair,transform_externalPair]; rfl) z)

lemma ofIteratedMap_tensorClass (v : GrassmannFiber V (p, d)) (k : GrassmannFiber K p)
    (m : GrassmannFiber M d) :
    Grassmann.map (ofIteratedMap V K M) (balancedPair (partialCoend V K) M d
        (balancedPair ((swappedModule V).row d) K p v k) m) =
      balancedPair V (K.externalTensor M) (p, d) v (externalPair K M k m) := by
  rw [ofIteratedMap, balancedTensor.liftPairing_balancedPair, ofIterated_tensorClass]

def fubiniIso : balancedTensor V (K.externalTensor M) ≅ balancedTensor (partialCoend V K) M where
  hom := toIteratedMap V K M
  inv := ofIteratedMap V K M
  hom_inv_id := balancedTensor.ext (by
    rintro ⟨p, d⟩ v
    refine externalPair_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro k m
    rw [Grassmann.map_comp, toIteratedMap_tensorClass, ofIteratedMap_tensorClass, Grassmann.map_id])
  inv_hom_id := balancedTensor.ext (by
    intro d z m
    change Grassmann (balancedTensor ((swappedModule V).row d) K) at z
    revert z
    refine balancedPair_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro p v k
    rw [Grassmann.map_comp, ofIteratedMap_tensorClass, toIteratedMap_tensorClass, Grassmann.map_id])

variable {K} {K' : DGModule P} (f : K' ⟶ K)

def partialCoendMap : partialCoend V K' ⟶ partialCoend V K :=
  convolve.map (swappedModule V) f

lemma partialCoendMap_square :
    balancedTensor.map (𝟙 V) (externalMap f (𝟙 M)) ≫ toIteratedMap V K M =
    toIteratedMap V K' M ≫ balancedTensor.map (partialCoendMap V f) (𝟙 M) := by
  apply balancedTensor.ext
  rintro ⟨p, d⟩ v
  refine externalPair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro k m
  rw [Grassmann.map_comp, Grassmann.map_comp, toIteratedMap_tensorClass,
      balancedTensor.map_balancedPair, balancedTensor.map_balancedPair, send_id,
      send_boxVert, send_id, toIteratedMap_tensorClass]
  rw [partialCoendMap]
  erw [convolve.send_map]

lemma partialCoendMap_weakEq (rows : ∀ d : D.Obj, ProjectivelyCofibrant ((swappedModule V).row d))
    (w : WeakEq f) :
    WeakEq (partialCoendMap V f) :=
  fun d => balancedTensor.weakEq_left (rows d) w

variable (K)

lemma sound (rows : ∀ d : D.Obj, ProjectivelyCofibrant ((swappedModule V).row d))
    (m : ProjectivelyCofibrant M) :
    balancedTensor.IsDerivedTensor (toIteratedMap V K M) := by
  rw [balancedTensor.isDerivedTensor_iff_map_second _
        (weakEq_externalMap (weakEq_augment K) (WeakEq.id M))
        (ProjectivelyCofibrant.externalTensor (projCof_resolve K) m)]
  erw [partialCoendMap_square V M]
  exact (WeakEq.iso (fubiniIso V _ M).hom).comp
    (balancedTensor.weakEq_right m (partialCoendMap_weakEq V _ rows (weakEq_augment K)))

lemma toIteratedMap_coendClass (v : GrassmannH (V.C (p, d))) (k : GrassmannH (K.C p))
    (m : GrassmannH (M.C d)) :
    GrassmannH.arrow (toIteratedMap V K M)
      (coendClass V (K.externalTensor M) (p, d) v (GrassmannH.pair k m)) =
    coendClass (partialCoend V K) M d (coendClass ((swappedModule V).row d) K p v k) m := by
  have a :
      GrassmannH.Represents (externalPair K M (GrassmannH.rep k) (GrassmannH.rep m))
        (GrassmannH.pair k m) :=
    (GrassmannH.represents_rep k).pair (GrassmannH.represents_rep m)
  apply ((coendClass_class (M := V) (N := K.externalTensor M) (a := (p, d))
        (GrassmannH.represents_rep v) a).map (toIteratedMap V K M)).unique
  rw [toIteratedMap_tensorClass]
  exact coendClass_class
    (coendClass_class (M := (swappedModule V).row d) (N := K) (a := p)
      (GrassmannH.represents_rep v) (GrassmannH.represents_rep k)) (GrassmannH.represents_rep m)

lemma derivedFubini (rows : ∀ d : D.Obj, ProjectivelyCofibrant ((swappedModule V).row d))
    (m : ProjectivelyCofibrant M)
    {S : Type*} (u : S → CoendTerm V (K.externalTensor M)) (w : S → CoendTerm (partialCoend V K) M)
    (h : ∀ s, ∃ (p : P.Obj) (d : D.Obj) (v : GrassmannH (V.C (p, d)))
        (k : GrassmannH (K.C p)) (b : GrassmannH (M.C d)),
      u s = ⟨(p, d), v, GrassmannH.pair k b⟩ ∧
      w s = ⟨d, coendClass ((swappedModule V).row d) K p v k, b⟩) :
    MarkedEquiv (derivedCoend u) (derivedCoend w) := by
  refine MarkedEquiv.trans ?_ (derivedCoend.equiv_of_hp w (.inr m)).symm
  refine derivedCoend.sound _ _ _ (sound V K M rows m) ?_
  intro s
  obtain ⟨p, d, v, k, b, e, f⟩ := h s
  dsimp only [markedCoend]
  rw [e, f]
  exact toIteratedMap_coendClass V K M v k b

end BarGluing.CoendFubini

end

end OAI.CategoryTheory.DG
