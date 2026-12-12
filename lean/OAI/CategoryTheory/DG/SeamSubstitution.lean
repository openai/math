import OAI.CategoryTheory.DG.MarkedAdjunctions

/-!
Substituting terms into a context relates insertion of a marked generator to whiskering and
composition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing

variable {C : Type u} [SubstitutionSystem.{v} C]
  {x y z w t : TermContext C} {a b c : C}

/-- Active arrow. -/
abbrev ActiveMap (x y : TermContext C) := ActiveCat.mk x ⟶ ActiveCat.mk y

open SubstitutionSystem ContextPartition

theorem fst_term (h : x ⟶ y.cons a) :
    (h ≫ (ContextPartition.first a y).fst).term 0 = h.term 0 :=
  SubstitutionSystem.var_sub 0 h.term h.apart

theorem snd_term (h : x ⟶ y.cons a) (i : y.Pos) :
    (h ≫ (ContextPartition.first a y).snd).term i = h.term i.succ :=
  SubstitutionSystem.var_sub i.succ h.term h.apart

theorem fork_ext {f g : ActiveMap x (y.cons a)}
    (h : f.underlying ≫ (ContextPartition.first a y).fst = g.underlying ≫ (ContextPartition.first a y).fst)
    (k : f.underlying ≫ (ContextPartition.first a y).snd = g.underlying ≫ (ContextPartition.first a y).snd) :
    f = g := by
  apply ActiveCat.Hom.ext; apply TermContext.hom_ext
  refine Fin.cases ?_ (fun i => ?_)
  · rw [← fst_term, ← fst_term g.underlying, h]
  · rw [← snd_term, ← snd_term g.underlying, k]

section
variable (f : x ⟶ ctx⟦a⟧) (g : x ⟶ y) (e : live g = (live f)ᶜ)

def fork : ActiveMap x (y.cons a) where
  underlying := {
    term := Fin.cases (f.term 0) g.term
    apart := by
      have apart {j i} (h : j ∈ used (f.term 0)) (k : j ∈ used (g.term i)) : False := by
        have hj : j ∈ live g := ⟨i, (TermContext.slotMap_some_iff ..).mpr k⟩
        rw [e] at hj
        exact hj ⟨(0 : Fin 1), (TermContext.slotMap_some_iff ..).mpr h⟩
      intro i i' j
      cases i using Fin.cases <;> cases i' using Fin.cases
      · exact fun _ _ => rfl
      · exact fun h k => (apart h k).elim
      · exact fun k h => (apart h k).elim
      · exact fun h k => congrArg Fin.succ (g.apart h k)
  }
  active := (TermContext.active_iff _).mpr <| by
    intro i
    by_cases h : i ∈ live f
    · obtain ⟨j, hj⟩ := h
      cases j using Fin.cases with
      | zero => exact ⟨0,(TermContext.slotMap_some_iff f _ 0).mp hj⟩
      | succ j => exact Fin.elim0 j
    · have hg : i ∈ live g := by rw [e]; exact h
      obtain ⟨j, hj⟩ := hg
      exact ⟨j.succ, (TermContext.slotMap_some_iff g _ j).mp hj⟩

theorem fork_fst :
    (fork f g e).underlying ≫ (ContextPartition.first a y).fst = f :=
  TermContext.hom_ext <| Fin.cases (fst_term _) (fun i => Fin.elim0 i)

theorem fork_snd :
    (fork f g e).underlying ≫ (ContextPartition.first a y).snd = g :=
  TermContext.hom_ext <| snd_term _

end

section
variable (c : ContextPartition x y z) (f : ActiveMap y ctx⟦a⟧) (g : ActiveMap z w)

def splitMap : ActiveMap x (w.cons a) :=
  fork (c.fst ≫ f.underlying) (c.snd ≫ g.underlying)
    (by rw [g.active.live_comp, f.active.live_comp]; exact c.cuts.compl)

theorem splitMap_fst : (splitMap c f g).underlying ≫ (ContextPartition.first a w).fst = c.fst ≫ f.underlying :=
  fork_fst ..

theorem splitMap_snd : (splitMap c f g).underlying ≫ (ContextPartition.first a w).snd = c.snd ≫ g.underlying :=
  fork_snd ..

theorem splitMap_comp (u : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (v : ActiveMap w t) :
    splitMap c f g ≫ splitMap (ContextPartition.first a w) u v =
      splitMap c (f ≫ u) (g ≫ v) := by
  apply fork_ext <;>
    rw [ActiveCat.underlying_comp, assoc]
  · rw [splitMap_fst, ← assoc, splitMap_fst, splitMap_fst, assoc, ActiveCat.underlying_comp]
  · rw [splitMap_snd, ← assoc, splitMap_snd, splitMap_snd, assoc, ActiveCat.underlying_comp]

end

/-- Parallel action. -/
def consMap (f : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (g : ActiveMap x y) :
    ActiveMap (x.cons a) (y.cons b) := splitMap (ContextPartition.first a x) f g

theorem consMap_id (a : C) (x : TermContext C) :
    consMap (𝟙 (ActiveCat.mk ctx⟦a⟧)) (𝟙 (ActiveCat.mk x)) = 𝟙 _ := by
  apply fork_ext <;> simp [consMap, splitMap_fst, splitMap_snd]

def insertOp (p : NullaryOp ctx⟦a⟧) (x : TermContext C) : ActiveMap x (x.cons a) :=
  splitMap (leftEmpty x) p (𝟙 _)

private theorem splitMap_east (p : NullaryOp ctx⟦a⟧) (v : ActiveMap x y) :
    splitMap (leftEmpty x) p v = v ≫ insertOp p y := by
  have ew : (leftEmpty x).fst = v.underlying ≫ (leftEmpty y).fst :=
    TermContext.hom_ext fun i => Fin.elim0 i
  apply fork_ext <;> rw [insertOp, ActiveCat.underlying_comp, assoc]
  · rw [splitMap_fst, splitMap_fst, ew, assoc]
  · rw [splitMap_snd, splitMap_snd]
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

theorem insertOp_consMap (p : NullaryOp ctx⟦a⟧) (f : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (g : ActiveMap x y) :
    insertOp p x ≫ consMap f g = g ≫ insertOp (p ≫ f) y := by
  rw [insertOp, consMap, splitMap_comp, id_comp, splitMap_east]

open MonoidalCategory

namespace BundledGrassmannHom
variable {A B : DG.DGCat}

private def tensorHom {x x' : A.Obj} {y y' : B.Obj} (v : GrassmannHomH A x x')
    (w : GrassmannHomH B y y') :
    GrassmannHomH (A ⊗ B) (x, y) (x', y') :=
  GrassmannH.pair v w

private theorem unitor_seed :
    GrassmannH.ident (𝟙_ DG.DGCat) () = GrassmannH.unitVec :=
  (GrassmannH.represents_one (Morita.IndexedCategory.ofCategory (𝟙_ DG.DGCat)) ()).unique
    GrassmannH.represents_unitVec

private theorem unitor_step {x y : A.Obj} (v : GrassmannHomH A x y) :
    GrassmannH.via (λ_ A).hom (tensorHom (GrassmannH.ident (𝟙_ DG.DGCat) ()) v) = v := by
  rw [unitor_seed]
  exact GrassmannH.arrow_leftUnitor v

theorem left_unit (u : BundledGrassmannHom A) :
    ((one (A := 𝟙_ DG.DGCat) ()).pair u).map (λ_ A).hom = u :=
  congrArg put (unitor_step _)

theorem left_unit_inv (u : BundledGrassmannHom A) :
    u.map (λ_ A).inv = (one (A := 𝟙_ DG.DGCat) ()).pair u := by
  nth_rw 1 [← left_unit u]
  rw [← map_comp, Iso.hom_inv_id, map_id]

theorem map_leftPt (u : BundledGrassmannHom B) (i : A.Obj) :
    u.map (DGCat.leftPt i B) = (one i).pair u := by
  rw [DGCat.leftPt, map_comp, left_unit_inv, map_pair, map_one, map_id]
  rfl

end BundledGrassmannHom

section
variable (F : SplitDiagram (TermContext C) DG.DGCat)

theorem splitMap_split (c : ContextPartition x y z) (f : ActiveMap y ctx⟦a⟧) (g : ActiveMap z w) :
    F.act (splitMap c f g) ≫ F.splitPartition (ContextPartition.first a w) =
    F.splitPartition c ≫ (F.act f ⊗ₘ F.act g) :=
  F.natural _ _ _ _ _ (splitMap_fst ..) (splitMap_snd ..)

theorem insertOp_split (p : NullaryOp ctx⟦a⟧) (x : TermContext C) :
    F.act (insertOp p x) ≫ F.splitPartition (ContextPartition.first a x) =
    DGCat.leftPt (F.nullaryValue p) (F.obj x) := by
  let e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  have h : (F.unit e).inv ≫ F.act p = DGCat.point (F.nullaryValue p) :=
    DGCat.unit_ext rfl
  have k : F.splitPartition (leftEmpty x) ≫ ((F.unit e).hom ⊗ₘ 𝟙 _) = (λ_ _).inv := by
    rw [tensorHom_id]
    exact F.cons _ rfl _
  rw [insertOp, splitMap_split, SplitDiagram.act_id, DGCat.leftPt,
    ← h, ← k, assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, id_comp]

theorem consMap_split (f : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (g : ActiveMap x y) :
    F.act (consMap f g) ≫ F.splitPartition (ContextPartition.first b y) =
      F.splitPartition (ContextPartition.first a x) ≫ (F.act f ⊗ₘ F.act g) :=
  splitMap_split ..

private theorem split_insertOp_obj (p : NullaryOp ctx⟦a⟧) (i : (F.obj x).Obj) :
    (F.splitPartition (ContextPartition.first a x)).obj ((F.act (insertOp p x)).obj i) =
      (F.nullaryValue p, i) :=
  DGCat.obj_congr (insertOp_split ..) i

end

namespace NullaryHom

variable {F G : SplitDiagram (TermContext C) DG.DGCat}
    (s : F.Segal) (k : G.Segal)
    (m : NullaryHom F ctx⟦a⟧) (u : BundledGrassmannHom (F.obj x))

private theorem split_ff (s : F.Segal) (a : C) (x : TermContext C) :
    DGCat.QuasiFullyFaithful (F.splitPartition (ContextPartition.first a x)) :=
  (s _).1

def whisker : BundledGrassmannHom (F.obj (x.cons a)) :=
  BundledGrassmannHom.lift (split_ff s a x)
    ((F.act (insertOp m.src x)).obj u.src)
    ((F.act (insertOp m.dst x)).obj u.dst)
    (m.hom.pair u)
    ((split_insertOp_obj ..).trans (Prod.ext m.first.symm rfl))
    ((split_insertOp_obj ..).trans (Prod.ext m.last.symm rfl))

theorem whisker_src :
    (m.whisker s u).src = (F.act (insertOp m.src x)).obj u.src := rfl

theorem whisker_dst :
    (m.whisker s u).dst = (F.act (insertOp m.dst x)).obj u.dst := rfl

theorem whisker_split :
    (m.whisker s u).map (F.splitPartition (ContextPartition.first a x)) = m.hom.pair u := by
  unfold whisker
  exact BundledGrassmannHom.lift_map ..

theorem whisker_homogeneous {g g' : Degree} (pm : m.Homogeneous g) (pu : u.Homogeneous g') :
    (m.whisker s u).Homogeneous (g+g') := by
  apply BundledGrassmannHom.of_map_homogeneous (split_ff s a x)
  rw [whisker_split]
  exact pm.pair pu

theorem whisker_one (p : NullaryOp ctx⟦a⟧) :
    (one F p).whisker s u = u.map (F.act (insertOp p x)) := by
  refine BundledGrassmannHom.same (split_ff s a x) rfl rfl ?_
  rw [whisker_split, ← BundledGrassmannHom.map_comp, insertOp_split, BundledGrassmannHom.map_leftPt]
  rfl

theorem whisker_dstEqSrc (n : NullaryHom F ctx⟦a⟧) (v : BundledGrassmannHom (F.obj x))
    (e : m.dst = n.src) (h : u.dst = v.src) :
    (m.whisker s u).dst = (n.whisker s v).src := by
  rw [whisker_dst, whisker_src, e, h]

theorem compTotal_whisker (n : NullaryHom F ctx⟦a⟧) (v : BundledGrassmannHom (F.obj x))
    (e : m.dst = n.src) (h : u.dst = v.src) :
    (m.whisker s u).compTotal (n.whisker s v) =
      (m.compTotal n).whisker s (u.compTotal v) := by
  refine BundledGrassmannHom.same (split_ff s a x) rfl rfl ?_
  rw [BundledGrassmannHom.map_compTotal _ (whisker_dstEqSrc s m u n v e h), whisker_split,
      whisker_split, whisker_split, BundledGrassmannHom.compTotal_pair (dst_eq_src e) h]
  rfl

theorem whisker_consMap (f : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (g : ActiveMap x y) :
    (m.whisker s u).map (F.act (consMap f g)) =
      (m.map f).whisker s (u.map (F.act g)) := by
  have ends (p : NullaryOp ctx⟦a⟧) (i : (F.obj x).Obj) :
      (F.act (consMap f g)).obj ((F.act (insertOp p x)).obj i) =
        (F.act (insertOp (p ≫ f) y)).obj ((F.act g).obj i) := by
    have k := congrArg F.act (insertOp_consMap p f g)
    rw [SplitDiagram.act_comp, SplitDiagram.act_comp] at k
    exact DGCat.obj_congr k i
  refine BundledGrassmannHom.same (split_ff s b y) (ends m.src _) (ends m.dst _) ?_
  rw [whisker_split, ← BundledGrassmannHom.map_comp, consMap_split, BundledGrassmannHom.map_comp,
      whisker_split,
      BundledGrassmannHom.map_pair]
  rfl

theorem whisker_mapDiagram (τ : F ⟶ G) :
    (m.whisker s u).map (τ.app _) =
      (m.mapDiagram τ).whisker k (u.map (τ.app _)) := by
  have ends (p : NullaryOp ctx⟦a⟧) (i : (F.obj x).Obj) :
      (τ.app _).obj ((F.act (insertOp p x)).obj i) =
        (G.act (insertOp p x)).obj ((τ.app x).obj i) :=
    DGCat.obj_congr (τ.natural (insertOp p x).active) i
  refine BundledGrassmannHom.same (split_ff k a x) (ends m.src _) (ends m.dst _) ?_
  have nat : τ.app _ ≫ G.splitPartition (ContextPartition.first a x) =
      F.splitPartition (ContextPartition.first a x) ≫ (τ.app _ ⊗ₘ τ.app _) := τ.split _
  rw [whisker_split, ← BundledGrassmannHom.map_comp, nat, BundledGrassmannHom.map_comp,
      whisker_split, BundledGrassmannHom.map_pair]
  rfl

end NullaryHom

def atGenerator (f : ActiveMap (x.cons a) y) (p : NullaryOp ctx⟦a⟧) : ActiveMap x y :=
  insertOp p x ≫ f

variable {F G : SplitDiagram (TermContext C) DG.DGCat}
    (s : F.Segal) (k : G.Segal)
    (f : ActiveMap (x.cons a) y) (m : NullaryHom F ctx⟦a⟧) (u : BundledGrassmannHom (F.obj x))

/-- Apply an operation to a `NullaryHom` and another arrow. -/
def whiskerOp : BundledGrassmannHom (F.obj y) :=
  (m.whisker s u).map (F.act f)

theorem whiskerOp_src :
    (whiskerOp s f m u).src = (F.act (atGenerator f m.src)).obj u.src := by
  rw [atGenerator, SplitDiagram.act_comp]; rfl

theorem whiskerOp_dst :
    (whiskerOp s f m u).dst = (F.act (atGenerator f m.dst)).obj u.dst := by
  rw [atGenerator, SplitDiagram.act_comp]; rfl

theorem whiskerOp_homogeneous {g g' : Degree} (pm : m.Homogeneous g) (pu : u.Homogeneous g') :
    (whiskerOp s f m u).Homogeneous (g+g') :=
  (m.whisker_homogeneous s u pm pu).map _

theorem whiskerOp_one (p : NullaryOp ctx⟦a⟧) :
    whiskerOp s f (NullaryHom.one F p) u = u.map (F.act (atGenerator f p)) := by
  rw [whiskerOp, NullaryHom.whisker_one, atGenerator, SplitDiagram.act_comp,
      BundledGrassmannHom.map_comp]

theorem whiskerOp_compTotal (n : NullaryHom F ctx⟦a⟧) (v : BundledGrassmannHom (F.obj x))
    (e : m.dst = n.src) (h : u.dst = v.src) :
    (whiskerOp s f m u).compTotal (whiskerOp s f n v) =
      whiskerOp s f (m.compTotal n) (u.compTotal v) := by
  rw [whiskerOp, whiskerOp, whiskerOp, ← BundledGrassmannHom.map_compTotal _
      (m.whisker_dstEqSrc s u n v e h),
      m.compTotal_whisker _ _ _ _ e h]

theorem whiskerOp_map (g : ActiveMap y z) :
    (whiskerOp s f m u).map (F.act g) = whiskerOp s (f ≫ g) m u := by
  rw [whiskerOp, whiskerOp, SplitDiagram.act_comp, BundledGrassmannHom.map_comp]

theorem whiskerOp_consMap (b₁ : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (b₂ : ActiveMap x z)
    (r : ActiveMap (z.cons b) y) :
    whiskerOp s (consMap b₁ b₂ ≫ r) m u =
      whiskerOp s r (m.map b₁) (u.map (F.act b₂)) := by
  rw [whiskerOp, whiskerOp, SplitDiagram.act_comp, BundledGrassmannHom.map_comp,
      NullaryHom.whisker_consMap]

theorem NullaryHom.map_id : m.map (𝟙 _) = m :=
  NullaryHom.ext (comp_id _) (comp_id _)
    (by rw [NullaryHom.map_hom, SplitDiagram.act_id, BundledGrassmannHom.map_id])

theorem whiskerOp_mapDiagram (τ : F ⟶ G) :
    (whiskerOp s f m u).map (τ.app _) =
      whiskerOp k f (m.mapDiagram τ) (u.map (τ.app _)) := by
  have h : F.act f ≫ τ.app _ = τ.app _ ≫ G.act f := τ.natural _
  rw [whiskerOp, whiskerOp, ← BundledGrassmannHom.map_comp, h, BundledGrassmannHom.map_comp,
      NullaryHom.whisker_mapDiagram s k]

theorem NullaryHom.one_compTotal : (NullaryHom.one F m.src).compTotal m = m :=
  NullaryHom.ext rfl rfl (by
    change (BundledGrassmannHom.one (F.nullaryValue m.src)).compTotal _ = _
    rw [← m.first, BundledGrassmannHom.one_compTotal])

theorem NullaryHom.compTotal_one : m.compTotal (NullaryHom.one F m.dst) = m :=
  NullaryHom.ext rfl rfl (by
    change m.hom.compTotal (BundledGrassmannHom.one (F.nullaryValue m.dst)) = _
    rw [← m.last, BundledGrassmannHom.compTotal_one])

theorem whiskerOp_slide :
    (u.map (F.act (atGenerator f m.src))).compTotal (whiskerOp s f m
        (BundledGrassmannHom.one u.dst)) =
      (whiskerOp s f m (BundledGrassmannHom.one u.src)).compTotal
        (u.map (F.act (atGenerator f m.dst))) := by
  rw [← whiskerOp_one s, ← whiskerOp_one s, whiskerOp_compTotal s _ _ _ _ _ rfl rfl,
    whiskerOp_compTotal s _ _ _ _ _ rfl rfl, NullaryHom.one_compTotal, NullaryHom.compTotal_one, BundledGrassmannHom.compTotal_one, BundledGrassmannHom.one_compTotal]

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing

variable {C : Type u} [WordGrammar C] {w x y z : TermContext C} {a b : C}

open WordTerm

def mapTerms (f : x ⟶ y) (m : Tuple w x) : Tuple w y :=
  fun i => (terms f i).sub m

theorem mapTerms_id (m : Tuple w x) : mapTerms (𝟙 x) m = m :=
  funext fun i => var_sub m i

theorem mapTerms_comp (f : x ⟶ y) (g : y ⟶ z) (m : Tuple w x) :
    mapTerms (f ≫ g) m = mapTerms g (mapTerms f m) := by
  funext i
  simp only [mapTerms, terms_comp, WordTerm.pullback, WordTerm.sub_sub]
  rfl

theorem mapTerms_var (f : x ⟶ y) : mapTerms f (var x) = terms f :=
  funext fun _ => sub_vars _

theorem mapTerms_ext {f g : x ⟶ y} (h : ∀ (m : Tuple x x), mapTerms f m = mapTerms g m) : f = g :=
  WordTerm.arrow_ext (congrFun ((mapTerms_var f).symm.trans ((h _).trans (mapTerms_var g))))

theorem tuple_nil {P : Tuple w ctx⟦⟧ → Prop} (h : P nil) :
    ∀ m, P m := fun m => (show m = nil from funext fun i => Fin.elim0 i) ▸ h

def head (m : Tuple w (x.cons a)) : WordTerm w a := m 0

theorem head_cons (v : WordTerm w a) (m : Tuple w x) :
    head (cons v m) = v := rfl

theorem tuple_cons {P : Tuple w (x.cons a) → Prop}
    (h : ∀ v m, P (cons v m)) : ∀ m, P m := by
  intro m
  have e : cons (head m) (fun i => m i.succ) = m :=
    funext (Fin.cases rfl (fun _ => rfl))
  exact e ▸ h _ _

def subst (f : ActiveMap x y) (m : Tuple w x) : Tuple w y := mapTerms f.underlying m

theorem subst_ext {f g : ActiveMap x y} (h : ∀ m : Tuple x x, subst f m = subst g m) : f = g :=
  ActiveCat.Hom.ext (mapTerms_ext h)

theorem subst_id (m : Tuple w x) :
    subst (𝟙 (ActiveCat.mk x)) m = m := mapTerms_id _

theorem subst_comp (f : ActiveMap x y) (g : ActiveMap y z) (m : Tuple w x) :
    subst (f ≫ g) m = subst g (subst f m) := mapTerms_comp ..

theorem subst_fork (f : x ⟶ ctx⟦a⟧) (g : x ⟶ y) (e) (m : Tuple w x) :
    subst (fork f g e) m = cons (head (mapTerms f m)) (mapTerms g m) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem subst_splitMap (c : ContextPartition x y z) (f : ActiveMap y ctx⟦a⟧) {t}
    (g : ActiveMap z t) (m : Tuple w x) :
    subst (splitMap c f g) m =
      cons (head (subst f (mapTerms c.fst m))) (subst g (mapTerms c.snd m)) := by
  rw [splitMap, subst_fork, mapTerms_comp, mapTerms_comp]; rfl

theorem mapTerms_fst (v : WordTerm w a) (m : Tuple w x) :
    mapTerms (ContextPartition.first a x).fst (cons v m) = vt⟦v⟧ :=
  funext (Fin.cases (var_sub (cons v m) 0) (fun i => Fin.elim0 i))

theorem mapTerms_snd (v : WordTerm w a) (m : Tuple w x) :
    mapTerms (ContextPartition.first a x).snd (cons v m) = m :=
  funext fun i => var_sub (cons v m) i.succ

theorem subst_consMap (f : ActiveMap ctx⟦a⟧ ctx⟦b⟧) (g : ActiveMap x y) (v : WordTerm w a)
    (m : Tuple w x) :
    subst (consMap f g) (cons v m) = cons (head (subst f vt⟦v⟧)) (subst g m) := by
  rw [consMap, subst_splitMap, mapTerms_fst, mapTerms_snd]

theorem subst_insertOp (p : NullaryOp ctx⟦a⟧) (m : Tuple w x) :
    subst (insertOp p x) m = cons (head (subst p nil)) m := by
  have n : mapTerms (ContextPartition.leftEmpty x).fst m = nil := funext fun i => Fin.elim0 i
  rw [insertOp, subst_splitMap, n, subst_id]
  rw [show (ContextPartition.leftEmpty x).snd = 𝟙 x from rfl, mapTerms_id]

theorem subst_atGenerator (f : ActiveMap (x.cons a) y) (p : NullaryOp ctx⟦a⟧) (m : Tuple w x) :
    subst (atGenerator f p) m = subst f (cons (head (subst p nil)) m) := by
  rw [atGenerator, subst_comp, subst_insertOp]

def substTerms (f : Tuple x y) (m : Tuple w x) : Tuple w y :=
  fun i => (f i).sub m

theorem subst_act (f : Tuple x y) (h) (m : Tuple w x) :
    subst (WordTerm.activeMap f h) m = substTerms f m := rfl

theorem substTerms_cons (v : WordTerm x a) (f : Tuple x y) (m : Tuple w x) :
    substTerms (cons v f) m = cons (v.sub m) (substTerms f m) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem substTerms_nil (m : Tuple w x) : substTerms nil m = nil :=
  funext fun i => Fin.elim0 i

end BarGluing

namespace BarGluing

open Seam Seam.Color WordTerm

variable {s : Seam.{u}} {w : TermContext s.Color} {p q r : s.Node}

theorem generatorTerm_sub (a : NullaryArrow p q) {x : TermContext s.Color} (m : Tuple w x) :
    (a.toTerm x).sub m = a.toTerm w := by
  cases a
  · exact unit_sub ..
  · exact mark_sub ..

theorem subst_generator (a : NullaryArrow p q) :
    subst a.toMap nil = vt⟦a.toTerm w⟧ := by
  cases a
  · rw [NullaryArrow.toMap, Seam.unit, subst_act, substTerms_cons, substTerms_nil, unit_sub]; rfl
  · rw [NullaryArrow.toMap, Seam.mark, subst_act, substTerms_cons, substTerms_nil, mark_sub]; rfl

theorem subst_composite (a : NullaryArrow p q) (b : NullaryArrow q r) :
    subst (a.compose b) nil = vt⟦(a.toTerm w).stack (b.toTerm w)⟧ := by
  rw [NullaryArrow.compose, subst_act, substTerms_cons, substTerms_nil, stack_sub,
      generatorTerm_sub, generatorTerm_sub]

theorem subst_generator_left (a : NullaryArrow p q) (b : WordTerm w (arrow q r)) :
    subst (NullaryArrow.left a r) vt⟦b⟧ = vt⟦(a.toTerm w).stack b⟧ := by
  rw [NullaryArrow.left, subst_act, substTerms_cons, substTerms_nil, stack_sub, generatorTerm_sub, var_sub]; rfl

theorem subst_generator_right (a : NullaryArrow p q) (b : WordTerm w (arrow r p)) :
    subst (NullaryArrow.right a r) vt⟦b⟧ = vt⟦b.stack (a.toTerm w)⟧ := by
  rw [NullaryArrow.right, subst_act, substTerms_cons, substTerms_nil, stack_sub, generatorTerm_sub, var_sub]; rfl

theorem subst_stack (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow q r)) :
    subst (Seam.stack p q r) vt⟦a, b⟧ = vt⟦a.stack b⟧ := by
  rw [Seam.stack, subst_act, substTerms_cons, substTerms_nil, stack_sub, var_sub, var_sub]; rfl

theorem subst_left (a : WordTerm w (arrow p q)) (b : WordTerm w (bimodule q r)) :
    subst (Seam.left p q r) vt⟦a, b⟧ = vt⟦a.left b⟧ := by
  rw [Seam.left, subst_act, substTerms_cons, substTerms_nil, left_sub, var_sub, var_sub]; rfl

theorem subst_right (a : WordTerm w (arrow q r)) (b : WordTerm w (bimodule p q)) :
    subst (Seam.right p q r) vt⟦a, b⟧ = vt⟦b.right a⟧ := by
  rw [Seam.right, subst_act, substTerms_cons, substTerms_nil, right_sub, var_sub, var_sub]; rfl

theorem generatorTerm_unit :
    (NullaryArrow.unit p).toTerm w = WordTerm.unit w p := rfl

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open BarGluing

universe u v u' v'
variable {C : Type u} [SubstitutionSystem.{v} C] {D : Type u'} [SubstitutionSystem.{v'} D]
variable {x y z w : TermContext C}

private theorem denormalize_slotMap (i : x.Pos) : slotMap x.fromNormalized i = some i :=
  (TermContext.slotMap_some_iff ..).mpr <| by
    change i ∈ SubstitutionSystem.used (x.normalize.asVar i _ _)
    rw [TermContext.used_asVar]
    rfl

private theorem normalization_live (f : x ⟶ y) :
    live (TermContext.normalization.map f) = live f := by
  have he : Active y.toNormalized :=
    (TermContext.active_iff _).mpr fun i => ⟨i, by
      change i ∈ SubstitutionSystem.used (y.asVar i _ _)
      rw [TermContext.used_asVar]
      exact rfl⟩
  change live (x.fromNormalized ≫ f ≫ y.toNormalized) = _
  rw [← assoc, he.live_comp]
  ext i
  exact exists_congr fun j => by rw [slotMap_comp,denormalize_slotMap]; rfl

namespace SubstitutionMap
variable {p : C → D} (r : SubstitutionMap p)

theorem functor_live (f : x ⟶ y) : live (r.functor.map f) = live f :=
  (normalization_live _).trans (r.live_raw f)

private theorem color (i : x.Pos) :
    (r.functor.obj x).color i = p (x.color i) :=
  TermContext.normalize_color (r.raw.obj x) i

def partition (c : ContextPartition x y z) :
    ContextPartition (r.functor.obj x) (r.functor.obj y) (r.functor.obj z) where
  leftIndex := c.leftIndex
  rightIndex := c.rightIndex
  left_mono := c.left_mono
  right_mono := c.right_mono
  left_color i := by rw [color,color,c.left_color]
  right_color i := by rw [color,color,c.right_color]
  parts := c.parts

theorem partition_fst (c : ContextPartition x y z) :
    (r.partition c).fst = r.functor.map c.fst := by
  obtain ⟨_, e⟩ := HasProjections.proj_unique (r.partition c).cuts.fst
    (r.preservesSlots.projects c.cuts.fst) (by
      rw [functor_live, ContextPartition.fst, ContextPartition.fst, TermContext.select_live, TermContext.select_live]; rfl)
  simpa using e

theorem partition_snd (c : ContextPartition x y z) :
    (r.partition c).snd = r.functor.map c.snd :=
  r.partition_fst c.swap

variable {a : C}

abbrev activeMap (f : BarGluing.ActiveMap x y) :
    BarGluing.ActiveMap (r.functor.obj x) (r.functor.obj y) :=
  r.preservesSlots.toPreservesCuts.activeCat.map f

theorem map_glue (c : ContextPartition x y z) (f : BarGluing.ActiveMap y ctx⟦a⟧)
    (g : BarGluing.ActiveMap z w) :
    r.activeMap (splitMap c f g) = splitMap (a := p a) (r.partition c) (r.activeMap f)
      (r.activeMap g) := by
  refine fork_ext (a := p a) (y := r.functor.obj w) ?_ ?_
  · rw [splitMap_fst]
    change r.functor.map (splitMap c f g).underlying ≫ (r.partition (ContextPartition.first a w)).fst = (r.partition c).fst ≫ r.functor.map f.underlying
    rw [partition_fst, partition_fst, ← r.functor.map_comp, ← r.functor.map_comp, splitMap_fst]
  · rw [splitMap_snd]
    change r.functor.map (splitMap c f g).underlying ≫ (r.partition (ContextPartition.first a w)).snd = (r.partition c).snd ≫ r.functor.map g.underlying
    rw [partition_snd, partition_snd, ← r.functor.map_comp, ← r.functor.map_comp, splitMap_snd]

theorem activeMap_id (x : TermContext C) : r.activeMap (x := x) (𝟙 _) = 𝟙 _ :=
  r.preservesSlots.toPreservesCuts.activeCat.map_id _

end SubstitutionMap

end

end OAI.CategoryTheory.DG
