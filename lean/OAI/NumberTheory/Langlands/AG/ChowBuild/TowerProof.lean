module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RootTower

public import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB

import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv

/-!
# Tower approximation proof
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


namespace Tower

variable (t : Tower X)

namespace Stage

variable {t} {f : Y ⟶ X} (s r : t.Stage f)

/-- A family of projections to canonical base changes. -/
structure Family where
  q : ∀ j, Y ⟶ (t.sys.baseChange s.g).obj j
  limit : (t.sys.baseChange s.g).IsAffineLimit q
  sq : ∀ j, IsPullback (q j) f (pb.fst _ _) (t.proj j.val)
  comp : ∀ j, q j ≫ pb.snd _ _ = s.q

variable {s}

local instance {α : Type} [Preorder α] [IsDirectedOrder α] (i : α) :
    IsDirectedOrder (Set.Ici i) := ⟨fun j l => by
      obtain ⟨m,h,g⟩ := exists_ge_ge j.val l.val
      exact ⟨⟨m,(show i ≤ j.val from j.property).trans h⟩,h,g⟩⟩

def Family.stage [OrdinaryAPI k] (h : Family s) (j : Set.Ici s.i) : t.Stage f where
  i := j.val
  obj := (t.sys.baseChange s.g).obj j
  qp := OrdinaryAPI.pullback (pb.isPullback _ _)
  g := pb.fst _ _
  q := h.q j
  sq := h.sq j

def Family.refine [OrdinaryAPI k] (h : Family s) (j) : (h.stage j).Refine s :=
  ⟨j.property,_,(pb.isPullback _ _).flip,h.comp j⟩

variable (s) [OrdinaryAPI k] [AffineLimitLaw]

lemma family : Nonempty (Family s) := by
  have := OrdinaryAPI.qcqs s.obj
  obtain ⟨q,h,h'⟩ := t.limit.exists_baseChange s.sq.flip
  exact ⟨q,h,fun j => (h' j).1.flip,fun j => (h' j).2⟩

include s in
lemma appr : Approximable Y := by
  obtain ⟨h⟩ := s.family
  exact ⟨{ Idx := _
           sys := t.sys.baseChange s.g
           proj := h.q
           limit := h.limit
           qp := fun j => (h.stage j).qp
           pe := fun j => (h.stage j).pe }⟩

lemma lift [QP T] (a : Y ⟶ T) (i : t.Idx) :
    ∃ (u : t.Stage f) (_ : u.Refine s), i ≤ u.i ∧ ∃ b, u.q ≫ b = a := by
  have := OrdinaryAPI.pt (k := k)
  obtain ⟨h⟩ := s.family
  obtain ⟨j,hj,hi⟩ := exists_ge_ge s.i i
  obtain ⟨l,e,b,g,-⟩ := (h.limit.law.approx_lfp (OrdinaryAPI.lfp (toPt T))).lift
    (i := ⟨j,hj⟩) a (toPt _) rfl
  exact ⟨_, h.refine l,hi.trans e,b,g⟩

lemma equalize [QP T] (a b : s.obj ⟶ T) (e : s.q ≫ a = s.q ≫ b) :
    ∃ (u : t.Stage f) (h : u.Refine s), h.hom ≫ a = h.hom ≫ b := by
  have := OrdinaryAPI.pt (k := k)
  obtain ⟨h⟩ := s.family
  let i : Set.Ici s.i := ⟨_, le_rfl⟩
  obtain ⟨j,hj,g⟩ := (h.limit.law.approx_lfp (OrdinaryAPI.lfp (toPt T))).uniq
    (i := i) (pb.snd _ _ ≫ a) (pb.snd _ _ ≫ b) rfl
    (by erw [← Category.assoc, ← Category.assoc, h.comp, e])
  have eq : (t.sys.baseChange s.g).map hj ≫ pb.snd _ _ = (h.refine j).hom :=
    rfl
  erw [← Category.assoc, ← Category.assoc, eq] at g
  exact ⟨_, h.refine j,g⟩

lemma stair :
    ∃ (u : t.Stage f) (_ : u.Refine s) (e : r.i ≤ u.i)
      (a : u.obj ⟶ r.obj), u.q ≫ a = r.q ∧ a ≫ r.g = u.g ≫ t.sys.map e := by
  obtain ⟨u,h,e,a,ea⟩ := s.lift r.q r.i
  obtain ⟨v,g,l⟩ := u.equalize (a ≫ r.g) (u.g ≫ t.sys.map e) (by
    rw [← Category.assoc,ea,r.sq.w,← Category.assoc,u.sq.w,Category.assoc,t.limit.comm])
  refine ⟨_,g.trans h,e.trans g.le,g.hom ≫ a,by rw [← Category.assoc,g.comp,ea],?_⟩
  rw [Category.assoc,l,← Category.assoc,g.sq.w,Category.assoc,t.sys.map_trans]

lemma bounce (a : r.obj ⟶ s.obj) (ea : r.q ≫ a = s.q) :
    ∃ (u : t.Stage f) (g : u.Refine s) (e : r.i ≤ u.i)
      (b : u.obj ⟶ r.obj), u.q ≫ b = r.q ∧ b ≫ r.g = u.g ≫ t.sys.map e ∧
      b ≫ a = g.hom := by
  obtain ⟨u,h,e,b,eb,w⟩ := s.stair r
  obtain ⟨v,g,l⟩ := u.equalize (b ≫ a) h.hom (by rw [← Category.assoc,eb,ea,h.comp])
  refine ⟨_,g.trans h,e.trans g.le,g.hom ≫ b,by rw [← Category.assoc,g.comp,eb],?_,
    (Category.assoc ..).trans l⟩
  rw [Category.assoc,w,← Category.assoc,g.sq.w,Category.assoc,t.sys.map_trans]

omit [AffineLimitLaw] in
private lemma cancel {C : Type 1} [Category.{1} C] {W X Y Z S T U V : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    {i : S ⟶ T} {j : T ⟶ U} {l : U ⟶ V}
    {w : W ⟶ S} {x : X ⟶ T} {y : Y ⟶ U} {z : Z ⟶ V}
    (ha : a ≫ x = w ≫ i) (hb : b ≫ y = x ≫ j)
    (s : IsPullback (a ≫ b) w y (i ≫ j)) (r : IsPullback (b ≫ c) x z (j ≫ l)) :
    IsPullback a w x i := by
  refine .mk' ha ?_ ?_
  · intro _ _ _ h g
    exact s.hom_ext (by rw [← Category.assoc,h,Category.assoc]) g
  · intro _ f g e
    obtain ⟨u,hu,hw⟩ := s.exists_lift (f ≫ b) g (by
      rw [Category.assoc,hb,← Category.assoc,e,Category.assoc])
    refine ⟨u,r.hom_ext ?_ ?_,hw⟩
    · rw [← Category.assoc, Category.assoc u, hu, Category.assoc]
    · rw [Category.assoc,ha,← Category.assoc,hw,e]

lemma compare :
    ∃ (u : t.Stage f) (_ : u.Refine s), Nonempty (u.Refine r) := by
  obtain ⟨U,h,i,c,ec,-⟩ := s.stair r
  obtain ⟨V,g,j,b,eb,bw,bc⟩ := r.bounce U c ec
  obtain ⟨W,k,l,a,ea,aw,ab⟩ := U.bounce V b eb
  have sq : IsPullback a W.g V.g (t.sys.map l) := by
    refine cancel (c := c) (l := t.sys.map i) (z := r.g) aw bw ?_ ?_
    · rw [ab,t.sys.map_trans]; exact k.sq
    · rw [bc,t.sys.map_trans]; exact g.sq
  exact ⟨W,k.trans h,⟨(show W.Refine V from ⟨l,a,sq,ea⟩).trans g⟩⟩

end Stage

end Tower

variable [ChowField k] [RootGeoAPI k] [OrdinaryAPI k] [AffineLimitLaw]

theorem towerAPI : TowerAPI k where
  qp X _ := ⟨{
    Idx := Unit
    sys := {
      obj _ := X
      map _ := 𝟙 X
      map_refl _ := rfl
      map_trans _ _ := rfl }
    proj _ := 𝟙 X
    limit := {
      comm _ := rfl
      lift x _ := ⟨x (), fun _ => rfl⟩
      uniq _ _ h := h ()
      stage _ := OrdinaryAPI.qcqs X
      transition _ := Affine.of_isIso (𝟙 X) }
    qp _ := ‹QP X›
    pe _ := .of_isIso _ (𝟙 X) }⟩
  perf X _ := ⟨{
    Idx := ℕ
    sys := X.rootSystem (ringChar k)
    proj := perfection.π _ _
    limit := RT.limit X
    qp := RT.stage X
    pe := PerfectEquiv.root_proj_n _ X }⟩
  factor := by
    intro X Y _ t f
    have := OrdinaryAPI.pt (k := k)
    obtain ⟨i,_,a,h,-⟩ := (t.limit.law.approx_lfp (OrdinaryAPI.lfp (toPt Y))).lift
      (i := Classical.ofNonempty) f (toPt _) rfl
    exact ⟨i,a,h⟩
  stage s := s.appr
  lift s a := by
    obtain ⟨u,g,-,b,e⟩ := s.lift a s.i
    exact ⟨u,g,b,e⟩
  compare s r := s.compare r

end ChowBuild
end OAI.NumberTheory.Langlands.AG
